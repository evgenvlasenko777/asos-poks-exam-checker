#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Проверка практики АСОС и ПОКС в учебных ВМ Debian 13. Python 3.10+, без pip.

Пример: python3 proverka_biletov.py --subject asos --ticket 18
Один файл содержит все 60 билетов. Справка: --help; список: --list.
"""
from __future__ import annotations

import argparse
import copy
import configparser
import csv
import glob
import gzip
import hashlib
import html.parser
import http.client
import ipaddress
import json
import os
import re
import shlex
import signal
import socket
import ssl
import stat
import struct
import subprocess
import sys
import uuid
from dataclasses import dataclass
from datetime import datetime, timezone
from pathlib import Path
from urllib.parse import urljoin, urlsplit
from xml.etree import ElementTree
from zoneinfo import ZoneInfo, ZoneInfoNotFoundError

VERSION = '1.5'
SUBJECTS = {'asos': 'АСОС, МДК 02.01', 'poks': 'ПОКС, МДК 02.02'}
ROLES = {'srv':'сервер', 'client':'клиент', 'srv1':'SRV-1', 'srv2':'SRV-2',
         'pc1':'PC-1', 'pc2':'PC-2', 'rtr1':'RTR-1', 'rtr2':'RTR-2', 'fw1':'FW-1',
         'edge1':'EDGE-1', 'control':'узел управления', 'admin':'разрешённый клиент',
         'limited':'ограниченный клиент', 'local':'узел с результатом'}
GOOD = {'ok', 'manual_ok'}
BAD = {'fail', 'manual_fail'}
DEMO_PROBES = {'manual','ansible_recap'}
LABELS = {'ok':'ВЫПОЛНЕНО', 'fail':'НЕ ВЫПОЛНЕНО', 'pending':'НУЖНА ПРОВЕРКА',
          'manual_ok':'ПОДТВЕРЖДЕНО ВРУЧНУЮ', 'manual_fail':'НЕ ВЫПОЛНЕНО ПО ДЕМОНСТРАЦИИ',
          'other':'НУЖНА ПРОВЕРКА НА ДРУГОМ УЗЛЕ', 'skipped':'ПРОПУЩЕНО'}
BIN_PATH = '/usr/sbin:/usr/bin:/sbin:/bin:/usr/local/sbin:/usr/local/bin'
NET_TIMEOUT = 3.0
SSH_VERSION = re.compile(rb'(?m)^SSH-(?:2\.0|1\.99)-[!-~][ -~]{0,242}\r?\n')
DOCX_MIME = 'application/vnd.openxmlformats-officedocument.wordprocessingml.document'
PRIVATE_NETS = tuple(ipaddress.ip_network(n) for n in ('10.0.0.0/8','172.16.0.0/12','192.168.0.0/16','169.254.0.0/16','127.0.0.0/8','fc00::/7','fe80::/10','::1/128'))

class Pending(Exception):
    """Данных или прав недостаточно, вывод о выполнении сделать нельзя."""

@dataclass(frozen=True)
class Result:
    status: str
    note: str
    evidence: dict | None = None


def result(ok, yes, no):
    return Result('ok' if ok else 'fail', yes if ok else no)


def pending(note):
    return Result('pending', note)


@dataclass(frozen=True)
class Param:
    key: str
    label: str
    default: str | None = None
    optional: bool = False


def I(key, label, default=None):
    return Param(key, label, default)


def O(key, label, default=None):
    return Param(key, label, default, True)


@dataclass(frozen=True)
class Check:
    stage: str
    role: str
    title: str
    probe: str
    args: dict
    proof: str = ''


def Q(stage, role, title, probe, *, proof='', **kw):
    assert role in ROLES and stage in (1, 2)
    return Check(str(stage), role, title, probe, kw, proof)


def M(stage, role, title, proof):
    return Q(stage, role, title, 'manual', proof=proof)


def clean(value, size=240):
    return ' '.join(''.join(c for c in str(value) if c.isprintable() or c in '\t\n').split())[:size]


def ask(prompt):
    try:
        return input(prompt).strip()
    except EOFError:
        return ''


class Context:
    def __init__(self, values, silent):
        self.values = values
        self.silent = silent
        self.cache = {}
        self.auto = {}
        self.notes = []
        self.ticket = None

    def suggest(self, key, value, source):
        if value and key not in self.values and key not in self.auto:
            self.auto[key] = (str(value), source)

    def get(self, key, default=''):
        return self.values.get(key, self.auto.get(key, (default, ''))[0])

    def value(self, item):
        if isinstance(item, tuple):
            return tuple(self.value(x) for x in item)
        if not isinstance(item, Param):
            return item
        if item.key not in self.values:
            default = self.get(item.key, item.default or '')
            if self.silent:
                value = default
            else:
                suffix = f' [{default}]' if default else (' [Enter — пропуск]' if item.optional else '')
                value = ask(f'  {item.label}{suffix}: ')
                if value == '-':
                    value = ''
                else:
                    value = value or default
            self.values[item.key] = value
        value = self.values[item.key]
        if len(value) > 2048 or any(ord(c) < 32 for c in value):
            raise Pending('Некорректное значение параметра ' + item.key)
        if not value and not item.optional:
            raise Pending(f'Не определено автоматически: {item.label}.')
        return value

    def params(self, check):
        return {key:self.value(value) for key,value in check.args.items()}


def binary(*names):
    for name in names:
        if not re.fullmatch(r'[A-Za-z0-9._+-]+', name):
            raise ValueError('Некорректное имя программы')
        for directory in BIN_PATH.split(':'):
            p = Path(directory) / name
            if p.is_file() and os.access(p, os.X_OK):
                return str(p)
    return None


def call(tool, *args, timeout=5.0):
    names = (tool,) if isinstance(tool, str) else tool
    exe = binary(*names)
    if not exe:
        raise Pending('Нет утилиты: ' + ' / '.join(names))
    env = {k:v for k,v in os.environ.items() if k in ('HOME','USER','LOGNAME','DISPLAY','WAYLAND_DISPLAY','XDG_RUNTIME_DIR','XDG_CONFIG_HOME','XDG_DATA_HOME','XDG_DATA_DIRS','DBUS_SESSION_BUS_ADDRESS','XDG_CURRENT_DESKTOP','DESKTOP_SESSION')}
    env.update(PATH=BIN_PATH, LC_ALL='C.UTF-8', LANG='C.UTF-8', SYSTEMD_PAGER='cat', PAGER='cat')
    try:
        return subprocess.run([exe, *map(str, args)], stdin=subprocess.DEVNULL,
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                              env=env, encoding='utf-8', errors='replace', timeout=timeout,
                              check=False)
    except subprocess.TimeoutExpired as e:
        raise Pending(f'Команда {names[0]} не ответила за {timeout:g} с') from e
    except OSError as e:
        raise Pending(f'Не удалось запустить {names[0]}') from e


def output(tool, *args, timeout=5.0, note=None):
    p = call(tool, *args, timeout=timeout)
    if p.returncode:
        name = tool if isinstance(tool, str) else tool[0]
        raise Pending(note or f'{name} не вернул данные (код {p.returncode}); проверьте узел и права')
    return p.stdout


def as_json(s):
    try:
        return json.loads(s)
    except json.JSONDecodeError as e:
        raise Pending('Утилита не вернула ожидаемые структурированные данные') from e


def inspect_file(path, limit=1_000_000, *, tail=False):
    p = Path(path).expanduser().resolve()
    if not p.is_file():
        raise Pending('Нет доступного обычного файла: ' + clean(p))
    try:
        with p.open('rb') as f:
            if tail and p.stat().st_size > limit:
                f.seek(-limit, 2)
            data = f.read(limit + 1)
    except PermissionError as e:
        raise Pending('Нет прав на чтение ' + clean(p)) from e
    if len(data) > limit:
        raise Pending('Файл больше допустимого размера для этой проверки')
    return data


def read_text(path, limit=1_000_000, **opt):
    return inspect_file(path, limit, **opt).decode('utf-8', 'replace')


def portnum(port):
    try:
        n = int(port)
    except (ValueError, TypeError) as e:
        raise Pending('Укажите числовой TCP/UDP-порт') from e
    if not 1 <= n <= 65535:
        raise Pending('Порт должен быть в диапазоне 1–65535')
    return n


def addr(value):
    try:
        return str(ipaddress.ip_address(value))
    except ValueError as e:
        raise Pending('Укажите корректный IP-адрес') from e


def dnsname(value):
    try:
        name = value.rstrip('.').encode('idna').decode('ascii').lower()
    except UnicodeError as e:
        raise Pending('Некорректное DNS-имя') from e
    if not name or len(name) > 253 or not all(re.fullmatch(r'[a-z0-9_][a-z0-9_-]{0,62}', part) for part in name.split('.')):
        raise Pending('Некорректное DNS-имя')
    return name


def lab_ip(ip):
    a = ipaddress.ip_address(ip)
    if a.version == 6 and a.ipv4_mapped:
        a = a.ipv4_mapped
    return not a.is_multicast and not a.is_unspecified and any(a in net for net in PRIVATE_NETS)


def resolve(host):
    host = host.strip('[]')
    try:
        values = [str(ipaddress.ip_address(host))]
    except ValueError:
        try:
            values = list(dict.fromkeys(r[4][0] for r in socket.getaddrinfo(dnsname(host), 0, type=socket.SOCK_STREAM)))
        except OSError as e:
            raise Pending(f'На этом узле не разрешается имя {clean(host)}. Укажите адрес ВМ или проверьте DNS.') from e
    if not values or any(not lab_ip(ip) for ip in values):
        raise Pending('Нужен адрес учебной сети (частный IP или loopback). Внешние адреса не опрашиваются.')
    return values


def hostport(host, port):
    return f'[{host}]:{port}' if ':' in host else f'{host}:{port}'


def connect(host, port):
    last = OSError('Нет адреса')
    for ip in resolve(host)[:3]:
        try:
            return socket.create_connection((ip, portnum(port)), timeout=NET_TIMEOUT)
        except OSError as e:
            last = e
    raise last


def iface_name(s):
    if not re.fullmatch(r'[a-zA-Z0-9_.:-]{1,32}', s) or s.startswith('-'):
        raise Pending('Некорректное имя интерфейса')
    return s


def account(s):
    if not re.fullmatch(r'[\w.][\w.@\\+ -]{0,100}', s, re.UNICODE):
        raise Pending('Некорректное имя учётной записи или группы')
    return s


def machine_addresses():
    return as_json(output('ip','-j','address','show'))


def approved_package(name):
    if not re.fullmatch(r'[a-z0-9][a-z0-9+.-]*(?::[a-z0-9][a-z0-9-]*)?',name):
        raise Pending('Укажите имя пакета Debian, например firefox-esr')
    return name


def installed(pkg):
    p = call('dpkg-query','-W','-f=${db:Status-Status}\t${Version}',approved_package(pkg))
    return p.stdout.strip().split('\t',1)[1] if p.returncode == 0 and p.stdout.startswith('installed\t') else ''


def running_processes():
    proc = Path('/proc')
    for p in proc.iterdir():
        if not p.name.isdigit():
            continue
        try:
            name = (p/'comm').read_text(errors='replace').strip()
            args = (p/'cmdline').read_bytes()[:4096].decode('utf-8','replace').split('\0')
            with (p/'status').open(errors='replace') as f:
                state = next((line.split()[1] for line in f if line.startswith('State:')), '')
            if state not in ('Z','X') and args[0]:
                yield name, args
        except (OSError, IndexError):
            continue


def process_matches(name, argv, names):
    exe = Path(argv[0].split(': ',1)[0]).name
    return name in names or exe in names


def active_unit(name):
    if not binary('systemctl'):
        return False
    p = call('systemctl','is-active',name,timeout=3.0)
    return p.returncode == 0 and p.stdout.strip() == 'active'


def probe_manual(ctx, **kw):
    return pending('Покажите результат преподавателю.')


def probe_tool(ctx, names):
    found = binary(*names)
    return result(found, f'Найдена утилита {Path(found).name if found else ""}.', 'Не найдена утилита: ' + ' / '.join(names))


def probe_packages(ctx, sets):
    found, missing = [], []
    for choices in sets:
        for alt in choices.split('|'):
            v = installed(alt)
            if v:
                found.append(alt + ' ' + clean(v,75))
                break
        else:
            missing.append(choices.replace('|',' / '))
    return result(not missing, 'Установлено: ' + ', '.join(found), 'Пакет не найден: ' + ', '.join(missing) + '. Если установлен иным способом, покажите запуск.')


def probe_distinct(ctx, first, second, third=''):
    values = [x.casefold() for x in (first,second,third) if x]
    if ctx.ticket==('poks',16) and any(k in ctx.auto for k in ('package1','package2','package3')):
        if not all(installed(pkg) for pkg in values):
            return pending('В истории три имени, установка всех трёх не подтверждена.')
    return result(len(set(values))==len(values),'Указаны разные значения.','Часть указанных значений совпадает.')


def probe_service(ctx, units=(), procs=()):
    seen=[]
    if binary('systemctl'):
        for unit in units:
            p=call('systemctl','show','--property=LoadState,ActiveState,SubState,MainPID','--',unit,timeout=3.0)
            props=dict(line.split('=',1) for line in p.stdout.splitlines() if '=' in line)
            if p.returncode or props.get('LoadState')=='not-found': continue
            state=props.get('ActiveState','?'); sub=props.get('SubState','?'); pid=props.get('MainPID','0')
            seen.append(f'{unit}: {state}/{sub}')
            if state=='active' and sub=='running' and pid.isdecimal() and int(pid)>0:
                return Result('ok',f'{unit}: active/running, PID {pid}.')
    for name, av in running_processes():
        if process_matches(name,av,procs):
            return Result('ok', f'Обнаружен работающий процесс {clean(name,50)}.')
    if seen:
        return Result('fail',clean('; '.join(seen))+'. Работающий процесс службы не подтверждён.')
    return Result('fail','Указанная служба или её процесс на выбранном узле не обнаружены.')


def probe_ping(ctx, host):
    ip = resolve(host)[0]
    p = call('ping','-n','-c','1','-W','2','--',ip,timeout=3.5)
    if p.returncode:
        return pending(f'{ip} не подтвердил доступность по ICMP. Если ICMP закрыт, покажите связь по рабочему протоколу.')
    return Result('ok',f'Тестовый ICMP-запрос к {ip} получил ответ.')


def route_source(ip):
    # Read the kernel route for one explicitly identified endpoint.
    try:
        routes=as_json(output('ip','-j','route','get',ip))
        if len(routes)==1:
            val=routes[0].get('prefsrc') or routes[0].get('src')
            if val and lab_ip(val): return addr(val)
    except (Pending,ValueError,TypeError,KeyError): pass
    return ''


def probe_tcp(ctx, host, port, ssh=False, blocked=False):
    if ssh and not blocked and ctx.ticket==('asos',1):
        return ssh_banner(ctx,host,port)
    return tcp_measurement(ctx,host,port,ssh,blocked)


def ssh_banner(ctx,host='',port=''):
    host=host or ctx.value(SRV)
    port=port or ctx.value(SSH)
    key=('ssh-banner',host,str(port))
    if key not in ctx.cache:
        ctx.cache[key]=tcp_measurement(ctx,host,port,True,False)
    return ctx.cache[key]


def tcp_measurement(ctx, host, port, ssh, blocked):
    port=portnum(port)
    ips=resolve(host)
    if blocked and len(ips)!=1:
        return pending('У имени несколько адресов. Укажите один IP для сопоставления доступа с двух ВМ.')
    last=None
    for ip in ips[:3]:
        target=hostport(ip,port)
        try:
            with connect(ip,port) as sock:
                source=addr(sock.getsockname()[0])
                evidence={'kind':'tcp','outcome':'open','ip':ip,'port':port,'source':source}
                if blocked:
                    return Result('fail',f'{target}: TCP-соединение установилось с ограниченного узла.',evidence)
                if ssh:
                    banner=b''
                    while len(banner)<1024 and not SSH_VERSION.search(banner):
                        part=sock.recv(512)
                        if not part: break
                        banner+=part
                    if not SSH_VERSION.search(banner):
                        return Result('fail',f'{target}: TCP открыт, но приветствие SSH не получено.',evidence)
                desc='получено приветствие SSH' if ssh else 'TCP-соединение установилось'
                return Result('ok',f'{target}: {desc}; исходный адрес {source}.',evidence)
        except OSError as e:
            last=e
    if not isinstance(last,(TimeoutError,ConnectionRefusedError)):
        return pending(f'{target}: соединение не проверено. Проверьте маршрут и адрес.')
    outcome='refused' if isinstance(last,ConnectionRefusedError) else 'timeout'
    detail='отказ в соединении' if outcome=='refused' else 'тайм-аут'
    if not blocked:
        return Result('fail',f'{target}: {detail}' + (' либо не получено приветствие SSH.' if ssh else '.'))
    # A timeout or a TCP reset does not identify which device refused traffic.
    source=route_source(ip)
    evidence={'kind':'tcp','outcome':outcome,'ip':ip,'port':port,'source':source}
    note=f'{target}: {detail}' + (f', исходный адрес {source}' if source else '')
    return Result('pending',note+'. Нужен свежий отчёт с успешным доступом к тому же IP и порту с разрешённой ВМ.',evidence)


class VisibleText(html.parser.HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.depth = 0
        self.words = []

    def handle_starttag(self, tag, attrs):
        if tag in ('script','style','template','noscript'):
            self.depth += 1

    def handle_endtag(self, tag):
        if tag in ('script','style','template','noscript'):
            self.depth=max(0,self.depth-1)

    def handle_data(self, data):
        if self.depth==0:
            self.words.append(data)


def parse_url(url):
    if '://' not in url:
        url='http://'+url
    try:
        u=urlsplit(url)
        p=u.port or (443 if u.scheme=='https' else 80)
        h=u.hostname
    except ValueError as e:
        raise Pending('Некорректный адрес HTTP(S)') from e
    if u.scheme not in ('http','https') or not h or u.username or u.password:
        raise Pending('Нужен URL HTTP(S) без логина и пароля')
    # Проверка Host/SNI отдельно от выбранного адреса соединения.
    try:
        h=str(ipaddress.ip_address(h))
    except ValueError:
        h=dnsname(h)
    if any(ord(c)<32 or ord(c)>126 for c in u.path+u.query):
        raise Pending('Используйте обычный URL; пробелы и кириллицу в пути закодируйте')
    return u,h,portnum(p)


def tls_context(ca_file):
    if ca_file:
        ca = Path(ca_file).expanduser().resolve()
        if not ca.is_file():
            raise Pending('Файл учебного корневого сертификата не найден')
        c=ssl.SSLContext(ssl.PROTOCOL_TLS_CLIENT)
        try:
            c.load_verify_locations(cafile=str(ca))
        except (ssl.SSLError,OSError) as e:
            raise Pending('Не удалось прочитать сертификат CA в формате PEM') from e
    else:
        c=ssl.create_default_context()
    c.hostname_checks_common_name=False
    return c


def http_get(url, ip_override='', ca_file='', follow=True):
    u,h,p=parse_url(url)
    initial=(u.scheme,h,p)
    base=url if '://' in url else 'http://'+url
    for _ in range(4):
        u,h,p=parse_url(base)
        # Не используется прокси из окружения и не отправляются пароли, cookies или формы.
        s=connect(ip_override or h,p)
        try:
            if u.scheme=='https':
                s=tls_context(ca_file).wrap_socket(s,server_hostname=h)
            conn=http.client.HTTPConnection(h,p,timeout=NET_TIMEOUT)
            conn.sock=s
            try:
                path=u.path or '/'
                if u.query:
                    path += '?'+u.query
                default_port=443 if u.scheme=='https' else 80
                header_host=('['+h+']' if ':' in h else h) if p==default_port else hostport(h,p)
                conn.request('GET',path,headers={'Host':header_host,'User-Agent':'ExamCheck/1.0','Connection':'close','Accept-Encoding':'identity'})
                resp=conn.getresponse()
                headers={k.lower():v for k,v in resp.getheaders()}
                code=resp.status
                body=resp.read(384_000)
            finally:
                conn.close()
        finally:
            s.close()
        if code in (301,302,303,307,308) and headers.get('location') and follow:
            nxt=urljoin(base,headers['location'])
            nu,nh,np=parse_url(nxt)
            if (nu.scheme,nh,np)!=initial:
                raise Pending(f'HTTP {code}: переход на другой адрес не выполнялся. Укажите конечный URL.')
            base=nxt
        else:
            return code,headers,body
    raise Pending('Страница перенаправляет по кругу либо слишком много раз')


def visible(body, headers):
    m=re.search(r'charset\s*=\s*["\']?([\w-]+)',headers.get('content-type',''),flags=re.I)
    encoding=m[1].lower() if m else 'utf-8'
    if encoding not in ('utf-8','utf8','windows-1251','cp1251','koi8-r','iso-8859-1','us-ascii'):
        encoding='utf-8'
    t=body.decode(encoding,'replace')
    if '<' in t and '>' in t:
        p=VisibleText();p.feed(t);p.close()
        t=' '.join(s.strip() for s in p.words if s.strip())
    return ' '.join(t.split()).casefold()


def probe_http(ctx, url, marker='', address='', ca='', https=False, site='', port=0, mode='ok', custom=False):
    u,h,p=parse_url(url)
    endpoint=hostport(h,p)
    if https and u.scheme!='https':
        return Result('fail','Для этого пункта требуется HTTPS.')
    if site and h!=dnsname(site):
        return Result('fail',f'В билете указан сайт {site}, получено имя {h}.')
    if port and p!=port:
        return Result('fail',f'В билете нужен порт {port}; в URL указан {p}.')
    try:
        code,headers,body=http_get(url,address,ca,mode=='ok')
    except ssl.SSLCertVerificationError:
        return pending(f'{endpoint}: TLS не прошёл проверку имени, срока или цепочки доверия. Укажите учебный CA (PEM) или покажите доверие в браузере.')
    except ssl.SSLError:
        return Result('fail','TLS-соединение с указанным узлом не установилось.')
    except (OSError,http.client.HTTPException):
        return Result('fail','Страница по указанному адресу не ответила на HTTP(S)-запрос с этого узла.')
    if mode=='basic_challenge':
        raw=headers.get('www-authenticate','')
        challenge=re.sub(r'"(?:\\.|[^"\\])*"','""',raw)
        ok=code==401 and bool(re.search(r'(?:^|,)\s*Basic(?:\s|$)',challenge,re.I))
        return result(ok,f'{endpoint}: HTTP 401, запрошена схема Basic.',f'{endpoint}: HTTP {code}; запрос Basic Authentication не подтверждён.')
    if mode=='https_redirect':
        lu,lh,_=parse_url(urljoin(url,headers['location'])) if headers.get('location') else (None,None,None)
        ok=code in (301,302,303,307,308) and lu is not None and lu.scheme=='https' and lh==h
        return result(ok,f'HTTP {code} перенаправляет на HTTPS того же сайта.',f'HTTP {code}: перенаправление на HTTPS того же сайта не подтверждено.')
    if not 200<=code<300:
        return Result('fail',f'{endpoint}: HTTP {code}; успешный ответ приложения не подтверждён.')
    page=visible(body,headers)
    if marker and ' '.join(marker.split()).casefold() not in page:
        if len(body)>=384_000: return pending(f'{endpoint}: HTTP {code}, текст не найден в проверенной части ответа. Укажите адрес короткой контрольной страницы.')
        return Result('fail',f'{endpoint}: HTTP {code}, но указанного текста нет на проверенной странице.')
    if custom and not marker and ('welcome to nginx!' in page or 'apache2 debian default page' in page):
        return Result('fail','Открылась стандартная страница сервера. Укажите адрес страницы студента.')
    if custom and not page and not marker: return pending(f'{endpoint}: HTTP {code}, но текст приложения в ответе не найден. Для сайта на JavaScript покажите страницу в браузере.')
    return Result('ok',f'{endpoint}: HTTP {code}' + (', проверен TLS' if u.scheme=='https' else '') + (', контрольный текст найден.' if marker else ', страница отвечает.'))


# Обычные диагностические запросы DNS. Не выполняет перенос зон или подбор имён.
DNS_TYPES={'A':1,'NS':2,'CNAME':5,'SOA':6,'PTR':12,'AAAA':28,'SRV':33}


def dns_decode(packet, start):
    offset=start; seen=set(); labels=[]; end=None
    while True:
        if offset>=len(packet) or offset in seen or len(seen)>128:
            raise ValueError('Некорректное имя DNS')
        seen.add(offset)
        n=packet[offset];offset+=1
        if n==0:
            return '.'.join(labels).casefold(),end or offset
        if n & 0xC0 == 0xC0:
            if offset>=len(packet): raise ValueError('Неполный указатель DNS')
            if end is None: end=offset+1
            offset=((n&0x3f)<<8)|packet[offset]
        elif n>63 or offset+n>len(packet):
            raise ValueError('Некорректная метка DNS')
        else:
            labels.append(packet[offset:offset+n].decode('ascii'));offset+=n


def exact_read(s,n):
    data=bytearray()
    while len(data)<n:
        part=s.recv(n-len(data))
        if not part:
            raise OSError('Короткий ответ')
        data.extend(part)
    return bytes(data)


def dns_records(packet, txid, name, kind, authoritative=False):
    rid,flags,qd,an,_,_=struct.unpack_from('!HHHHHH',packet)
    if rid!=txid or not flags&0x8000 or qd!=1:
        raise ValueError('Ответ не соответствует запросу')
    question,pos=dns_decode(packet,12)
    qt,qc=struct.unpack_from('!HH',packet,pos);pos+=4
    if question!=name or qt!=kind or qc!=1:
        raise ValueError('Вопрос в ответе DNS не совпал')
    if authoritative and not flags&0x0400:
        raise Pending(f'{name}: DNS ответил без признака авторитетной зоны (AA=0). Проверьте адрес сервера и зону.')
    if flags&0x000f:
        return flags&0x000f,[]
    answers=[]
    for _ in range(min(an,256)):
        owner,pos=dns_decode(packet,pos)
        rr,rc,_,rl=struct.unpack_from('!HHIH',packet,pos);pos+=10
        end=pos+rl
        if end>len(packet): raise ValueError('Короткая запись DNS')
        if rc==1 and rr in (1,28) and rl==(4 if rr==1 else 16):
            answers.append((owner,rr,str(ipaddress.ip_address(packet[pos:end]))))
        elif rc==1 and rr in (2,5,12):
            value,after=dns_decode(packet,pos)
            if after<=end: answers.append((owner,rr,value))
        elif rc==1 and rr==33 and rl>=7:
            srv_port=struct.unpack_from('!H',packet,pos+4)[0]
            value,after=dns_decode(packet,pos+6)
            if after<=end: answers.append((owner,rr,(srv_port,value)))
        elif rc==1 and rr==6:
            primary,after=dns_decode(packet,pos)
            _,after=dns_decode(packet,after)
            if after+20==end: answers.append((owner,rr,(primary,struct.unpack_from('!I',packet,after)[0])))
        pos=end
    return 0,answers


def query_dns(host,port,name,typ,authoritative=False):
    name=dnsname(name); kind=DNS_TYPES[typ]
    txid=int.from_bytes(os.urandom(2),'big')
    packet=struct.pack('!HHHHHH',txid,0 if authoritative else 0x0100,1,0,0,0)+b''.join(bytes([len(c)])+c.encode('ascii') for c in name.split('.'))+b'\0'+struct.pack('!HH',kind,1)
    ip=resolve(host)[0]; port=portnum(port)
    try:
        with socket.socket(socket.AF_INET6 if ':' in ip else socket.AF_INET,socket.SOCK_DGRAM) as s:
            s.settimeout(NET_TIMEOUT); s.connect((ip,port)); s.send(packet); data=s.recv(4096)
        rid,flags=struct.unpack_from('!HH',data)
        if rid==txid and flags&0x8200==0x8200:
            with connect(ip,port) as s:
                s.sendall(struct.pack('!H',len(packet))+packet)
                data=exact_read(s,struct.unpack('!H',exact_read(s,2))[0])
        return dns_records(data,txid,name,kind,authoritative)
    except (OSError,ValueError,struct.error) as e:
        raise Pending(f'DNS {hostport(ip,port)} не дал пригодного ответа для {name}') from e


def probe_dns(ctx, server, name, expected='', typ='A', port=53, zone='', compare=False, authoritative=False):
    qname=ipaddress.ip_address(addr(name)).reverse_pointer if typ=='PTR' else dnsname(name)
    if zone and not qname.endswith('.'+dnsname(zone)):
        return Result('fail',f'Имя должно относиться к зоне {zone}.')
    val=addr(expected) if expected and typ in ('A','AAAA') else dnsname(expected) if expected else None
    code,records=query_dns(server,port,qname,typ,authoritative or bool(zone))
    allowed={qname}
    for _ in range(len(records)):
        extended=allowed|{v for n,t,v in records if n in allowed and t==5}
        if extended==allowed: break
        allowed=extended
    values=[v for n,t,v in records if t==DNS_TYPES[typ] and n in (allowed if typ in ('A','AAAA') else {qname})]
    seen=f'DNS {clean(server,64)}:{port}; {typ} {qname}: '+(clean(', '.join(map(str,values))) or 'ответов нет')+'.'
    if values and compare and not val:
        # A unique A record can be used to query PTR, not as its own reference answer.
        if typ=='A' and zone=='lab.test' and unique(values):
            for name_key,ip_key,default in (('web_name','web_ip','web.lab.test'),('files_name','files_ip','files.lab.test')):
                if qname==ctx.get(name_key,default).lower().rstrip('.') and lab_ip(values[0]):
                    if not ctx.values.get(ip_key):
                        ctx.values.pop(ip_key,None)
                        ctx.suggest(ip_key,values[0],'адрес из A-записи для проверки PTR')
        return pending(seen+' Сверьте адрес со схемой. Если ответ один, проверка PTR использует его автоматически.')
    match=val in values if val is not None else bool(values)
    return result(match,seen,seen+f' Ожидается {val or "запись"}; код DNS {code}.')


def probe_dns_zone(ctx,server,zone,port=53):
    zone=dnsname(zone)
    found={}
    for kind in ('SOA','NS'):
        code,records=query_dns(server,port,zone,kind,authoritative=True)
        values=[v for n,t,v in records if n==zone and t==DNS_TYPES[kind]]
        if not values: return Result('fail',f'Для {zone} у DNS {clean(server,64)} нет авторитетной записи {kind}; код {code}.')
        found[kind]=values
    primary,serial=found['SOA'][0]
    return Result('ok',f'{zone}: авторитетные SOA ({primary}, serial {serial}) и NS ({clean(", ".join(found["NS"]))}).')


def probe_resolve(ctx,name,expected):
    expected=addr(expected) if expected else ''; name=dnsname(name)
    try:
        found={r[4][0] for r in socket.getaddrinfo(name,0,type=socket.SOCK_STREAM)}
    except OSError:
        return Result('fail',f'На этом узле не разрешается {name}.')
    actual=f'Системный резолвер: {name} → {clean(", ".join(sorted(found)))}.'
    if not expected: return pending(actual+' Для сопоставления укажите ожидаемый адрес.')
    return result(expected in found,actual,actual+f' Ожидался {expected}.')


def probe_domain_dns(ctx,server,domain):
    d=dnsname(domain)
    pairs=[('_ldap._tcp.dc._msdcs.'+d,389),('_kerberos._tcp.'+d,88)]
    for query,p in pairs:
        _, rows=query_dns(server,53,query,'SRV')
        if not any(n==query and t==33 and v[0]==p and v[1] for n,t,v in rows):
            return Result('fail',f'Нет записи SRV {query} с портом {p}.')
    return Result('ok','DNS вернул записи обнаружения LDAP и Kerberos для '+d+'.')


def probe_ntp(ctx,host,port=123):
    ip=resolve(host)[0];sport=portnum(port)
    request=bytearray(48); request[0]=0x23
    now=datetime.now().timestamp()+2208988800
    token=struct.pack('!II',int(now)&0xffffffff,int((now-int(now))*2**32))
    request[40:48]=token
    try:
        with socket.socket(socket.AF_INET6 if ':' in ip else socket.AF_INET,socket.SOCK_DGRAM) as s:
            s.settimeout(NET_TIMEOUT);s.connect((ip,sport));s.send(request);r=s.recv(256)
    except OSError:
        return Result('fail',f'{hostport(ip,sport)}: не получен ответ NTP.')
    ok=len(r)>=48 and r[0]&7==4 and r[0]>>6!=3 and 1<=r[1]<=15 and r[24:32]==token and any(r[40:48])
    return result(ok,f'NTP {ip}: сервер ответил на запрос, stratum {r[1] if len(r)>1 else "?"}.','Пришедший ответ NTP не подтверждает синхронизированный источник.')


def probe_chrony(ctx,source):
    expected=set(resolve(source))
    data=output('chronyc','-n','sources',note='chronyc не смог получить состояние синхронизации')
    rows=[cols for row in data.splitlines() if (cols:=row.split()) and len(cols)>=7 and re.fullmatch(r'[\^=#][*+?~x-]',cols[0])]
    if not rows: return pending('В chronyc нет строк с измерениями времени. Проверьте связь с источником и повторите замер.')
    selected=[cols for cols in rows if cols[1] in expected and cols[0] in ('^*','^+','=*','=+') and re.fullmatch(r'[0-7]{1,3}',cols[4]) and int(cols[4],8)]
    if not selected:
        actual=', '.join(f'{c[1]} ({c[0]})' for c in rows[:8])
        return Result('fail',f'Источник {clean(source)} не участвует в синхронизации. Наблюдаются: {clean(actual)}.')
    cols=selected[0]
    tracking=output('chronyc','-n','tracking',note='Не удалось прочитать состояние часов chrony')
    leap=re.search(r'(?im)^Leap status\s*:\s*(.+)$',tracking)
    if not leap or leap[1].strip().casefold() not in ('normal','insert second','delete second'):
        return pending(f'{cols[1]} выбран, но состояние системных часов по tracking не подтверждено.')
    return Result('ok',f'chrony: {cols[1]} ({cols[0]}), stratum {cols[2]}, reach {cols[4]}, последний замер: {clean(" ".join(cols[6:]),120)}.')


def probe_ntp_access(ctx,client,other):
    a,b=addr(client),addr(other)
    if a==b or not lab_ip(a) or not lab_ip(b):
        raise Pending('Нужны два разных адреса учебных узлов.')
    def permission(ip):
        p=call('chronyc','-n','accheck',ip)
        m=re.search(r'(?im)^\s*(208|209)\s+Access\s+(allowed|denied)',p.stdout)
        if not m: raise Pending('chronyc не показал текущие правила доступа. Проверьте права на сокет chrony.')
        return m[2].casefold()
    x,y=permission(a),permission(b)
    return result(x=='allowed' and y=='denied',f'В правилах chrony {a} разрешён, {b} запрещён.','Результат chrony не совпадает с заявленным разделением доступа.')


def ifupdown_files(primary=Path('/etc/network/interfaces')):
    """Follow source globs in order; never run directives or shell expansions."""
    seen=set()
    def walk(path):
        if len(seen)>=48 or path in seen: return
        seen.add(path)
        try:
            if not path.resolve().is_relative_to('/etc/network'): return
            data=read_text(path,150000)
        except (Pending,OSError,RuntimeError): return
        yield path,data
        for line in data.splitlines():
            parts=line.split('#',1)[0].split()
            if not parts or parts[0] not in ('source','source-directory'): continue
            for entry in parts[1:]:
                pat=path.parent/entry
                if '..' in pat.parts or not pat.is_relative_to('/etc/network') or pat.parent!=Path('/etc/network') and glob.has_magic(str(pat.parent)): continue
                for sub in sorted(map(Path,glob.glob(str(pat))))[:48]:
                    if parts[0]=='source-directory':
                        for p in sorted(sub.glob('*'))[:48]:
                            if re.fullmatch(r'[\w-]+',p.name,re.ASCII): yield from walk(p)
                    else: yield from walk(sub)
    yield from walk(primary)


def configured_static_address(interface,ip,prefix=None):
    # Read only stable configuration. A permanent iproute2 lifetime alone could come from `ip addr add`.
    def same(value):
        try:
            net=ipaddress.ip_interface(value)
            return str(net.ip)==ip and (prefix is None or '/' not in value or net.network.prefixlen==prefix)
        except ValueError: return False
    family='inet6' if ':' in ip else 'inet'
    for path,body in ifupdown_files():
        for block in re.split(r'(?m)(?=^\s*(?:iface|mapping|source\S*|auto|allow-\S+)\s+)',body):
            lines=[s.split('#',1)[0].split() for s in block.strip().splitlines()]
            if not lines or lines[0][:2]!=['iface',interface]: continue
            for parts in lines[1:]:
                if len(parts)<2: continue
                if parts[0]=='address' and lines[0][2:] in ([family,'static'],['static'],[]):
                    mask=next((x[1] for x in lines if len(x)==2 and x[0]=='netmask'),'')
                    if same(parts[1]+('/'+mask if mask and '/' not in parts[1] else '')): return str(path)
                if (parts[0] in ('up','post-up','pre-up') and Path(parts[1]).name=='ip'
                    and len(parts)>=7 and parts[2] in ('a','addr','address') and parts[3] in ('add','replace')
                    and same(parts[4]) and parts[5]=='dev' and parts[6] in (interface,'$IFACE')):
                    return str(path)
    if binary('networkctl') and active_unit('systemd-networkd.service'):
        state=call('networkctl','--no-pager','status',interface,timeout=3.0)
        m=re.search(r'(?m)^\s*Network File:\s+(/(?:etc|usr/lib)/systemd/network/[^\n]+\.network)\s*$',state.stdout)
        if not state.returncode and m:
            path=Path(m[1].strip())
            addresses={}
            for f in [path]+sorted((Path('/etc/systemd/network')/(path.name+'.d')).glob('*.conf'))[:24]:
                if not f.is_file(): continue
                for x in re.findall(r'(?m)^[ \t]*Address[ \t]*=([^#\n]*)',read_text(f,150000)):
                    if not x.strip(): addresses.clear()
                    elif same(x.strip()): addresses[ip]=str(f)
            if ip in addresses: return addresses[ip]
    if binary('nmcli') and active_unit('NetworkManager.service'):
        act=call('nmcli','-t','-f','UUID,DEVICE','connection','show','--active',timeout=3.0)
        for line in act.stdout.splitlines():
            uuid,_,dev=line.partition(':')
            if dev!=interface or not re.fullmatch(r'[0-9a-f-]{36}',uuid): continue
            files=call('nmcli','-t','-f','UUID,FILENAME','connection','show',timeout=3.0)
            path=next((x.split(':',1)[1] for x in files.stdout.splitlines() if x.startswith(uuid+':/etc/NetworkManager/system-connections/')),'')
            group='ipv6' if family=='inet6' else 'ipv4'
            fields=call('nmcli','-g',f'{group}.method,{group}.addresses','connection','show','uuid',uuid,timeout=3.0).stdout.splitlines()
            if path and Path(path).is_file() and len(fields)>=2 and fields[0]=='manual' and any(same(v.strip()) for v in fields[1].replace('\\:',':').split(',')):
                return path
    # Optional on hosts managed by Netplan. Do not execute generators.
    if Path('/etc/netplan').is_dir():
        try:
            import yaml
        except ImportError:
            return ''
        files=sorted(Path('/etc/netplan').glob('*.yaml'))[:24]
        for path in files:
            try: net=yaml.safe_load(read_text(path,100000))['network']
            except (OSError,Pending,KeyError,TypeError,yaml.YAMLError,RecursionError): continue
            if not isinstance(net,dict): continue
            for kind in ('ethernets','bridges','bonds','vlans'):
                section=net.get(kind,{})
                if not isinstance(section,dict): continue
                for name,dev in section.items():
                    if not isinstance(dev,dict) or dev.get('set-name',name)!=interface: continue
                    if dev.get('match') and 'set-name' not in dev: continue
                    values=dev.get('addresses')
                    if isinstance(values,list) and any(isinstance(v,str) and same(v) for v in values): return str(path)
    return ''


def probe_ip(ctx, address='', interface='', static=False):
    interfaces=machine_addresses()
    if interface:
        interfaces=[d for d in interfaces if d.get('ifname')==iface_name(interface)]
    if address:
        address=addr(address)
    addresses=[(d.get('ifname'),a) for d in interfaces for a in d.get('addr_info',()) if a.get('scope')=='global' and (not address or a.get('local')==address)]
    if not addresses:
        return Result('fail','На указанном интерфейсе нужный сетевой адрес не найден.')
    if static:
        candidates=[(n,a) for n,a in addresses if not (a.get('dynamic') or 'dynamic' in a.get('flags',()) or a.get('tentative') or a.get('dadfailed'))]
        if not address:
            candidates=[(n,a) for n,a in candidates if not re.match(r'^(?:docker\d+|br-[0-9a-f]{12}|veth|virbr)',n)]
        if not candidates:
            return pending('Адрес есть, но имеющиеся признаки не подтверждают статическое назначение.')
        found=[]
        for n,a in candidates:
            try: config=configured_static_address(iface_name(n),a['local'],a.get('prefixlen'))
            except (OSError,Pending): continue
            if config: found.append(f'{n}: {a["local"]}/{a["prefixlen"]} ({clean(config,110)})')
        if found:
            return Result('ok','Рабочий адрес совпадает с сохранённым: '+'; '.join(found[:4])+'.'+
                          ('' if address else ' Сверьте сам адрес со схемой задания.'))
        n,a=candidates[0]
        return pending(f'{n}: {a["local"]}/{a["prefixlen"]}. Сохранённая настройка не подтверждена; покажите способ настройки интерфейса.')
    n,a=addresses[0]
    return Result('ok',f'{n}: {a["local"]}/{a["prefixlen"]}.')


def saved_hostname():
    try:
        for line in read_text('/etc/hostname',4096).splitlines():
            if line.split('#',1)[0].strip(): return dnsname(line.split('#',1)[0].strip())
    except (OSError,Pending): pass
    return ''


def dhcp_data(interface):
    body=[]
    sysindex=Path('/sys/class/net')/interface/'ifindex'
    try:
        index=sysindex.read_text().strip()
        p=Path('/run/systemd/netif/leases')/index
        if p.is_file(): body.append(read_text(p,65536))
    except (OSError,Pending): pass
    if binary('nmcli'):
        v=call('nmcli','-g','DHCP4.OPTION','device','show',interface,timeout=3.0)
        if not v.returncode: body.append(v.stdout.replace(r'\:', ':'))
    return '\n'.join(body)


def isc_lease_end(value):
    if value.strip()=='never': return True
    m=re.fullmatch(r'\d\s+(\d{4}/\d\d/\d\d\s+\d\d:\d\d:\d\d)',value.strip())
    if not m: return False
    try: stamp=datetime.strptime(m[1],'%Y/%m/%d %H:%M:%S').replace(tzinfo=timezone.utc)
    except ValueError: return False
    return stamp>datetime.now(timezone.utc)


def client_isc_lease(interface,ip):
    paths=[Path('/var/lib/dhcp')/f'dhclient.{interface}.leases',Path('/var/lib/dhcp/dhclient.leases')]
    for path in paths:
        if not path.is_file(): continue
        content=read_text(path,400_000,tail=True)
        for lease in reversed(re.findall(r'(?ms)^\s*lease\s*\{(.*?)^\s*\}',content)):
            if not re.search(r'(?m)^\s*interface\s+"'+re.escape(interface)+r'"\s*;',lease): continue
            m=re.search(r'(?m)^\s*fixed-address\s+(\S+)\s*;',lease)
            if not m or m[1]!=ip: break
            end=re.search(r'(?m)^\s*expire\s+([^;]+);',lease)
            if not end or not isc_lease_end(end[1]): break
            values=re.findall(r'(?m)^\s*option\s+(domain-name-servers|routers)\s+([^;]+);',lease)
            return '\n'.join(k.replace('-','_')+'='+v for k,v in values)
    return ''


def probe_dhcp(ctx,interface='',expected='',dns='',router='',prefix=0):
    if expected: expected=addr(expected)
    candidates=[]
    for link in machine_addresses():
        name=link.get('ifname','')
        if name=='lo' or (interface and name!=iface_name(interface)): continue
        for a in link.get('addr_info',[]):
            if a.get('family')!='inet' or a.get('scope')!='global': continue
            if expected and a.get('local')!=expected: continue
            lease=dhcp_data(iface_name(name))
            leased=bool(re.search(r'(?im)^(?:ADDRESS|ip_address)\s*=\s*'+re.escape(a['local'])+r'\s*$',lease))
            dynamic=bool(a.get('dynamic') or 'dynamic' in a.get('flags',()))
            if dynamic and dns and not re.search(r'(?im)^(?:DNS|domain_name_servers)\s*=',lease):
                try: lease+='\n'+client_isc_lease(name,a['local'])
                except (OSError,Pending): pass
            candidates.append((dynamic or leased,name,a,lease))
    if not candidates:
        return Result('fail','На клиенте не найден ожидаемый IPv4-адрес.')
    status,name,a,lease=max(candidates,key=lambda x:x[0])
    if not status:
        return pending(f'{a["local"]} назначен, но динамическую аренду не удалось подтвердить. Покажите сведения DHCP-клиента.')
    if prefix and a.get('prefixlen')!=prefix:
        return Result('fail',f'Аренда {a["local"]}/{a.get("prefixlen")} на {name}; ожидалась длина префикса /{prefix}.')
    if dns:
        dns=addr(dns)
        lines=re.findall(r'(?im)^(?:DNS|domain_name_servers)\s*=\s*(.*?)\s*$',lease)
        if not lines:
            return pending(f'{a["local"]} получен динамически; опции DNS аренды не видны. Покажите опцию DHCP на клиенте.')
        if not any(dns in set(re.split(r'[,\s]+',line.strip('" '))) for line in lines):
            return Result('fail',f'Клиент получил адрес, но в аренде не найден DNS {dns}.')
    if router:
        router=addr(router)
        routes=as_json(output('ip','-j','route','show','default'))
        if not any(r.get('gateway')==router and r.get('dev')==name for r in routes):
            return Result('fail',f'Клиент не использует ожидаемый шлюз {router} на {name}.')
    return Result('ok',f'Динамический адрес {a["local"]}/{a["prefixlen"]} на {name}' + (f', DHCP DNS {dns}' if dns else '') + (f', шлюз {router}' if router else '') + '.')


def dhcp_hints(ctx):
    """Reservations supply a reference for the live lease, not proof of issuance."""
    reservations=set()
    files=[Path('/etc/dhcp/dhcpd.conf'),Path('/etc/dnsmasq.conf')]
    files+=sorted(Path('/etc/dnsmasq.d').glob('*.conf'))[:24]
    for path in files:
        try: text=re.sub(r'(?m)#.*$', '',read_text(path,256000))
        except (Pending,OSError): continue
        for line in re.findall(r'(?m)^\s*dhcp-host\s*=\s*(.+)$',text):
            fields=line.strip().split(',')
            mac=unique(f.lower() for f in fields if re.fullmatch(r'(?:[\da-fA-F]{2}:){5}[\da-fA-F]{2}',f))
            ip=unique(f for f in fields if remote_ip(ctx,f))
            if ip and mac: reservations.add((ip,mac))
        for block in re.findall(r'(?s)\bhost\s+[\w.-]+\s*\{([^{}]*)\}',text):
            hw=re.search(r'(?i)hardware\s+ethernet\s+([0-9a-f:]{17})\s*;',block)
            fixed=re.search(r'fixed-address\s+([\d.]+)\s*;',block)
            if hw and fixed and remote_ip(ctx,fixed[1]): reservations.add((fixed[1],hw[1].lower()))
    ip='10.20.20.5' if ctx.ticket==('poks',13) else ctx.get('reserved_ip')
    pair=unique(x for x in reservations if not ip or x[0]==ip)
    if pair:
        ctx.suggest('reserved_ip',pair[0],'резервация DHCP')
        ctx.suggest('client_mac',pair[1],'резервация DHCP')
    elif ip:
        events,_=recent_events(ctx,'dhcp',programs=('dnsmasq','dhcpd','kea-dhcp4'),files=('/var/log/syslog','/var/log/daemon.log'))
        peers=set()
        for e in events:
            m=re.search(r'\bDHCPACK(?:\([^)]+\)| on)?\s+([\d.]+)\s+(?:to )?([0-9a-fA-F:]{17})\b',e.message)
            if m and m[1]==ip: peers.add(m[2].lower())
        ctx.suggest('client_mac',unique(peers),'DHCPACK из журнала')


def probe_dhcp_server(ctx,ip='',mac='',leases=''):
    daemon=probe_service(ctx,('dnsmasq.service','isc-dhcp-server.service','dhcpd.service'),('dnsmasq','dhcpd'))
    if daemon.status!='ok': return pending('Не определена активная служба dnsmasq или ISC DHCP по системным данным.')
    listeners=output('ss','-H','-u','-l','-n','sport = :67',note='Не удалось проверить локальный порт DHCP UDP/67')
    if not listeners.strip(): return Result('fail',daemon.note+' Локальный UDP/67 не прослушивается.')
    if not ip: return Result('ok',daemon.note+' Есть слушающий UDP/67.')
    ip=addr(ip); mac=mac.casefold().replace('-',':')
    if not re.fullmatch(r'(?:[0-9a-f]{2}:){5}[0-9a-f]{2}',mac):
        return pending(f'{daemon.note} Для сопоставления аренды {ip} укажите MAC клиента (--set client_mac=…).')
    paths=[Path(leases).expanduser()] if leases else [Path('/var/lib/misc/dnsmasq.leases'),Path('/var/lib/dhcp/dhcpd.leases')]
    for path in paths:
        if not path.is_file(): continue
        try: data=read_text(path,800_000,tail=True)
        except (OSError,Pending): continue
        for row in data.splitlines():
            parts=row.split()
            if len(parts)>=3 and parts[0].isdecimal() and parts[2]==ip and parts[1].casefold()==mac:
                expiry=int(parts[0])
                if expiry==0 or expiry>datetime.now(timezone.utc).timestamp():
                    return Result('ok',f'В {path.name} есть действующая аренда {ip} для {mac}.')
        blocks=re.findall(r'(?ms)^\s*lease\s+'+re.escape(ip)+r'\s*\{(.*?)^\s*\}',data)
        if blocks:
            last=blocks[-1]
            who=re.search(r'(?im)^\s*hardware ethernet\s+([^;]+);',last)
            end=re.search(r'(?im)^\s*ends\s+([^;]+);',last)
            if who and who[1].strip().casefold()==mac and end and isc_lease_end(end[1]) and re.search(r'(?im)^\s*binding state active\s*;',last):
                return Result('ok',f'В {path.name} есть активная аренда {ip} для {mac}.')
    return pending(f'Активная аренда {ip} для {mac} не найдена в доступных файлах. Укажите файл через --set dhcp_leases=… или покажите выдачу на сервере.')


def probe_ospf(ctx, routes=False, area0=False, md5=False, interface=''):
    interface=iface_name(interface) if interface else ''
    info=output('vtysh','-c','show ip ospf neighbor')
    neighbors=[]
    ip4=r'\d{1,3}(?:\.\d{1,3}){3}'
    for line in info.splitlines():
        m=re.match(rf'^\s*({ip4})\s+\d+\s+(Full(?:/\S+)?)\s+(.+)$',line,re.I)
        if not m: continue
        dev=re.search(rf'(?:^|\s){ip4}\s+([A-Za-z0-9_.-]+)(?=[:\s]|$)',m[3])
        neighbors.append((m[1],dev[1] if dev else ''))
    if not neighbors:
        if re.search(r'(?im)\bFull\s*(?:/|\s|$)',info):
            return pending('FRR показывает Full, но не удалось надёжно сопоставить соседа с интерфейсом.')
        return Result('fail','Не найдено соседство OSPF в состоянии Full.')
    if interface:
        neighbors=[(n,d) for n,d in neighbors if d==interface]
        if not neighbors: return Result('fail',f'На {interface} нет подтверждённого соседа Full.')
    elif md5 and not unique(d for _,d in neighbors):
        return pending('Нужно уточнить канал к соседу в --guided. Обнаружены Full: '+clean(', '.join(f'{n} ({d})' for n,d in neighbors)))
    if area0 or md5:
        suffix=' '+interface if interface else ''
        status=output('vtysh','-c','show ip ospf interface'+suffix)
        blocks=re.split(r'(?m)^([A-Za-z0-9_.-]+) is (?:up|down)\b',status)
        interfaces=dict(zip(blocks[1::2],blocks[2::2]))
        valid=set()
        for dev,block in interfaces.items():
            if area0 and not re.search(r'(?im)\bArea\s+(?:0\.0\.0\.0|0)(?=[\s,]|$)',block): continue
            if md5 and not re.search(r'(?im)\bmessage[ -]digest authentication (?:is )?enabled\b|\bauthentication type\s*:?\s*(?:md5|message digest)\b',block): continue
            valid.add(dev)
        neighbors=[(n,d) for n,d in neighbors if d in valid]
        if not neighbors:
            detail='Message Digest' if md5 else 'область 0'
            return pending(f'Найдено соседство Full, но {detail} на том же интерфейсе не подтверждено.')
    learned=[]
    if routes:
        table=output('vtysh','-c','show ip route ospf')
        learned=re.findall(rf'(?m)^\s*O[>*\s]+(?:IA\s+|E[12]\s+|N[12]\s+)?({ip4}/\d{{1,2}})\b',table)
        if not learned:
            return Result('fail','Соседство Full есть, но маршруты OSPF не найдены в выводе FRR.')
    desc='Соседи Full: '+clean(', '.join(f'{n} ({d or "интерфейс не указан"})' for n,d in neighbors))+'.'
    if md5: desc+=' Message Digest включён на том же интерфейсе.'
    if area0: desc+=' Подтверждена область 0.'
    if learned: desc+=f' Маршрутов OSPF: {len(set(learned))}; примеры: '+clean(', '.join(dict.fromkeys(learned)),140)+'.'
    return Result('ok',desc)


def probe_tunnel(ctx,kind,address='',prefix=0,peer='',dest=''):
    links=as_json(output('ip','-j','-details','address','show'))
    candidates=[]
    for link in links:
        li=link.get('linkinfo',{})
        if li.get('info_kind') not in ({'gre'} if kind=='gre' else {'ipip','ip6tnl'}): continue
        if 'UP' not in link.get('flags',[]): continue
        data=li.get('info_data',{})
        remote=data.get('remote','');local=data.get('local','')
        if kind=='ipip' and li.get('info_kind')!='ipip': continue
        if not remote or remote in ('0.0.0.0','::','any'): continue
        if peer and remote!=addr(peer): continue
        if address and not any(a.get('local')==addr(address) and (not prefix or a.get('prefixlen')==prefix) for a in link.get('addr_info',())): continue
        candidates.append((link.get('ifname'),remote))
    if not candidates:
        return Result('fail',f'Нет активного туннеля {kind.upper()} с требуемыми адресами.')
    if dest:
        target=resolve(dest)[0]
        paths=as_json(output('ip','-j','route','get',target))
        candidates=[(dev,remote) for dev,remote in candidates if any(r.get('dev')==dev for r in paths)]
        if not candidates:
            return Result('fail',f'Маршрут к {target} не проходит через указанный тип туннеля.')
    return Result('ok',f'Интерфейс {candidates[0][0]} ({kind.upper()}), внешний адрес соседа {candidates[0][1]}' + (', маршрут идёт через туннель.' if dest else '.'))


def probe_ipsec(ctx):
    candidates=(('swanctl',('--list-sas',)),('ipsec',('statusall',)))
    had_data=False
    for name,args in candidates:
        if not binary(name): continue
        p=call(name,*args)
        if p.returncode: continue
        had_data=True
        if re.search(r'\bESTABLISHED\b',p.stdout) and re.search(r'\bINSTALLED\b',p.stdout) and re.search(r'\bTUNNEL\b',p.stdout,re.I):
            return Result('ok','strongSwan показывает действующие IKE SA и туннельную CHILD SA.')
    return Result('fail','strongSwan не показывает действующий туннель.') if had_data else pending('Не получен статус strongSwan; проверьте права на чтение SA.')


# Read only recent local events. Do not copy log lines, public key hashes,
# web queries, command lines or full environment variables into reports.
LOG_WINDOW = 2*60*60
PAIR_WINDOW = 15*60

@dataclass(frozen=True)
class Event:
    time: float
    source: str
    message: str


def recent_since():
    stamp=now().timestamp()
    try:
        boot=stamp-float(read_text('/proc/uptime',1024).split()[0])
        return max(stamp-LOG_WINDOW,boot-1)
    except (OSError,ValueError,Pending,IndexError):
        return stamp-LOG_WINDOW


def file_event(line, source, stamp):
    """Debian rsyslog (RFC3339 or traditional), fail2ban.log and Apache common dates."""
    try:
        radius=re.match(r'^[A-Z][a-z]{2} ([A-Z][a-z]{2})\s+(\d{1,2}) (\d\d:\d\d:\d\d) (\d{4}) : (.+)$',line)
        if radius:
            month='Jan Feb Mar Apr May Jun Jul Aug Sep Oct Nov Dec'.split().index(radius[1])+1
            t=datetime.fromisoformat(f'{radius[4]}-{month:02d}-{int(radius[2]):02d}T{radius[3]}').timestamp()
            return Event(t,source,radius[5])
        if re.match(r'^\d{4}-\d\d-\d\d[T ]\d\d:',line):
            m=re.match(r'^(\S+[ T]\d\d:\d\d:\d\d[.,0-9+Z:-]*)\s+(.+)$',line)
            if not m: return None
            t=datetime.fromisoformat(m[1].replace(',','.').replace('Z','+00:00')).timestamp()
            return Event(t,source,m[2])
        m=re.match(r'^([A-Z][a-z]{2})\s+(\d{1,2}) (\d\d:\d\d:\d\d) (.+)$',line)
        if m:
            month='Jan Feb Mar Apr May Jun Jul Aug Sep Oct Nov Dec'.split().index(m[1])+1
            date=datetime.fromtimestamp(stamp)
            year=date.year-int(month==12 and date.month==1)
            t=datetime.fromisoformat(f'{year}-{month:02d}-{int(m[2]):02d}T{m[3]}').timestamp()
            return Event(t,source,m[4])
    except (OSError,OverflowError,ValueError): pass
    return None


def recent_events(ctx, name, *, units=(), programs=(), files=(), kernel=False):
    """Prefer current-boot journal metadata. File and journal copies are not independent events."""
    key=('events',name)
    if key in ctx.cache: return ctx.cache[key]
    since=recent_since()
    stamp=now().timestamp()
    events=[]
    readable=[]
    args=['--no-pager','--quiet','-b','--since',f'@{int(since)}','-n','800','-o','json',
          '--output-fields=MESSAGE,_COMM,_SYSTEMD_UNIT,_EXE,_UID,_TRANSPORT']
    if kernel:
        args+=['-k']
    else:
        matches=['_SYSTEMD_UNIT='+u for u in units]+['_COMM='+p for p in programs]
        for j,term in enumerate(matches):
            if j: args.append('+')
            args.append(term)
    if kernel or units or programs:
        try:
            proc=call('journalctl',*args,timeout=3.0)
            if not proc.returncode:
                for raw in proc.stdout.splitlines():
                    try:
                        obj=json.loads(raw)
                        text=obj['MESSAGE']
                        ts=int(obj['__REALTIME_TIMESTAMP'])/1e6
                        if not isinstance(text,str) or not since<=ts<=stamp+1: continue
                        if name=='ssh':
                            exe=obj.get('_EXE','')
                            if not isinstance(exe,str) or exe not in ('/usr/sbin/sshd','/usr/lib/openssh/sshd-session','/usr/lib/openssh/sshd-auth','/usr/libexec/openssh/sshd-session','/usr/local/sbin/sshd'): continue
                        events.append(Event(ts,'journalctl',text[:2048]))
                    except (KeyError,TypeError,ValueError,OverflowError): continue
                if events or os.geteuid()==0: readable.append('journalctl')
        except Pending: pass
    for filename in files:
        for ext in ('','.1'):
            path=Path(filename+ext)
            try:
                if not path.is_file() or path.stat().st_mtime<since: continue
                lines=read_text(path,800_000,tail=True).splitlines()
            except (OSError,Pending): continue
            readable.append(path.name)
            for raw in lines:
                event=file_event(raw[:2048],path.name,stamp)
                if event and since<=event.time<=stamp+1: events.append(event)
    data=sorted(events,key=lambda e:e.time),readable
    ctx.cache[key]=data
    return data


def log_time(stamp):
    return datetime.fromtimestamp(stamp,REPORT_TZ).strftime('%H:%M:%S')


def unique(items):
    values=set(items)
    return next(iter(values)) if len(values)==1 else ''


def local_ips(ctx):
    if 'local_ips' not in ctx.cache:
        try:
            ctx.cache['local_ips']={a['local'] for link in machine_addresses() for a in link.get('addr_info',[]) if 'local' in a}
        except (Pending,KeyError,OSError,TypeError):
            ctx.cache['local_ips']=set()
        if not ctx.cache['local_ips']:
            try: ctx.cache['local_ips']={addr(ip) for ip in output('hostname','-I',timeout=2).split()}
            except Pending: pass
    return ctx.cache['local_ips']


def remote_ip(ctx,value):
    try:
        ip=ipaddress.ip_address(value.split('%')[0])
        if ip.version==6 and ip.ipv4_mapped: ip=ip.ipv4_mapped
        if not ip.is_loopback and lab_ip(str(ip)) and str(ip) not in local_ips(ctx): return str(ip)
    except (ValueError,AttributeError): pass
    return ''


@dataclass(frozen=True)
class Login:
    time: float
    source: str
    accepted: bool
    method: str
    user: str
    peer: str
    port: int  # client source port, never the SSH server's listening port


def ssh_logins(ctx):
    if 'ssh_logins' in ctx.cache: return ctx.cache['ssh_logins']
    events,readable=recent_events(ctx,'ssh',units=('ssh.service','sshd.service'),
        programs=('sshd','sshd-session','sshd-auth'),files=('/var/log/auth.log','/var/log/secure','/var/log/syslog'))
    pattern=re.compile(r'^(Accepted|Failed) (publickey|password|keyboard-interactive(?:/pam)?|none) '
                       r'for ([\w.@-]{1,80}) from (\S+) port (\d{1,5}) ssh2(?:[:\s]|$)')
    logins=[]
    for event in events:
        msg=event.message
        if event.source!='journalctl':
            m=re.match(r'^(?:[\w.:-]+ )?sshd(?:-session|-auth)?\[\d+\]:\s+(.+)$',msg)
            if not m: continue
            msg=m[1]
        m=pattern.match(msg)
        if not m: continue
        peer=remote_ip(ctx,m[4])
        if not peer or not 1<=int(m[5])<=65535: continue
        login=Login(event.time,event.source,m[1]=='Accepted',m[2],m[3],peer,int(m[5]))
        if login.method=='none' and not login.accepted: continue
        # The same entry may be forwarded to several destinations.
        if any(abs(old.time-login.time)<1.1 and old.source!=login.source and
               (old.accepted,old.method,old.user,old.peer,old.port)==(login.accepted,login.method,login.user,login.peer,login.port)
               for old in reversed(logins[-30:])): continue
        logins.append(login)
    ctx.cache['ssh_logins']=logins,readable
    return logins,readable


def scoped_logins(ctx):
    logins,readable=ssh_logins(ctx)
    peer=ctx.get('client_ip')
    user=ctx.get('ssh_user')
    if peer: logins=[s for s in logins if s.peer==peer]
    if user: logins=[s for s in logins if s.user==user]
    return logins,readable


def ssh_summary(ctx):
    logs,readable=scoped_logins(ctx)
    if not logs:
        if not readable: return 'Журналы SSH недоступны. На сервере нужны права на journalctl или /var/log/auth.log.'
        return 'В доступных журналах SSH за текущую загрузку (до 2 ч) подходящих событий с другой учебной ВМ нет.'
    keys=[s for s in logs if s.accepted and s.method=='publickey']
    passwords=[s for s in logs if s.accepted and s.method=='password']
    failed=[s for s in logs if not s.accepted]
    def latest(items):
        if not items: return '0'
        s=items[-1]
        return f'{len(items)} ({s.user} с {s.peer}, {log_time(s.time)}, {s.source})'
    return f'Вход по ключу: {latest(keys)}; по паролю: {latest(passwords)}; отказы: {latest(failed)}.'


def probe_ssh_history(ctx, failures=1, user='', client_addr=''):
    logs,_=scoped_logins(ctx)
    keys=[s for s in logs if s.accepted and s.method=='publickey' and s.user!='root'
          and (not user or s.user==user) and (not client_addr or s.peer==client_addr)]
    matches={}
    for s in keys:
        denied=[d for d in logs if not d.accepted and d.peer==s.peer and d.user==s.user
                and abs(d.time-s.time)<=PAIR_WINDOW]
        if len(denied)>=failures:
            matches[s.user,s.peer]=(s,denied)
    if len(matches)==1:
        s,denied=next(iter(matches.values()))
        return Result('ok',f'{s.user} с {s.peer}: вход по ключу (Accepted publickey) в {log_time(s.time)}, '
                      f'отказов той же записи: {len(denied)}, последний в {log_time(denied[-1].time)}. '
                      f'Источник: {", ".join(sorted({s.source}|{d.source for d in denied}))}.')
    if matches: return pending('В журнале несколько подходящих пар. Уточните пользователя и адрес клиента в --guided.')
    return pending(ssh_summary(ctx)+f' Нужны вход по ключу и отказы (минимум {failures}) для одной учебной записи с одного адреса в пределах 15 мин.')


def socket_endpoint(raw):
    host,_,port=raw.rpartition(':')
    host=host.strip('[]').split('%')[0]
    if host=='*': host='0.0.0.0'
    ip=ipaddress.ip_address(host)
    if ip.version==6 and ip.ipv4_mapped: ip=ip.ipv4_mapped
    return str(ip),portnum(port)


def ssh_connections(ctx):
    if 'ssh_sockets' in ctx.cache: return ctx.cache['ssh_sockets']
    incoming,outgoing,ports=[],[],set()
    for flag in ('-Htnp','-Hltnp'):
        try:
            rows=output('ss',flag,*(['state','established'] if flag=='-Htnp' else []),timeout=2)
        except Pending: continue
        for line in rows.splitlines():
            cols=line.split()
            try:
                offset=1 if cols[0] in ('ESTAB','LISTEN') else 0
                local,port=socket_endpoint(cols[2+offset])
                server=bool(re.search(r'\("sshd(?:-session|-auth)?"[,)]',line))
                if flag=='-Hltnp':
                    if server: ports.add(port)
                    continue
                peer,src=socket_endpoint(cols[3+offset])
                if not remote_ip(ctx,peer) or peer==local: continue
                if server:
                    incoming.append((local,port,peer,src))
                elif '("ssh",' in line:
                    outgoing.append((peer,src))
            except (ValueError,Pending,IndexError): continue
    ctx.cache['ssh_sockets']=(incoming,outgoing,ports)
    return ctx.cache['ssh_sockets']


def inbound_proof(ctx, check):
    """Only for generic client reachability. Never use a local test as a second VM."""
    logs,_=scoped_logins(ctx)
    incoming,_,_=ssh_connections(ctx)
    try: port=portnum(ctx.get('ssh_port','22'))
    except Pending: return None
    target=ctx.get('server_ip') or ctx.get('server')
    matches=[]
    for local,p,peer,src in incoming:
        if p!=port or not lab_ip(local) or ipaddress.ip_address(local).is_loopback: continue
        if target and local!=target: continue
        for s in logs:
            if s.accepted and s.peer==peer and s.port==src and now().timestamp()-s.time<=PAIR_WINDOW:
                matches.append((s,local))
    if not matches or len({(s.peer,ip) for s,ip in matches})>1: return None
    s,ip=max(matches,key=lambda x:x[0].time)
    text=(f'На сервере: текущий сеанс sshd от {s.peer}:{s.port} к {hostport(ip,port)} совпадает '
          f'с успешным входом ({s.method}, {log_time(s.time)}, {s.source}).')
    if check.probe=='ping': return Result('ok',text+' Связь между узлами подтверждена по SSH.')
    return Result('ok',text,{'kind':'ssh_session','ip':ip,'source':s.peer,'port':port,
                             'source_port':s.port,'time':s.time})


def effective_sshd(user,client_addr,port,local_addr=''):
    args=['-T']
    if user:
        if not re.fullmatch(r'[A-Za-z0-9._-]{1,80}',user): raise Pending('Нужно локальное имя SSH-пользователя.')
        spec=f'user={user},lport={portnum(port)}'
        if client_addr:
            ip=addr(client_addr)
            spec+=f',addr={ip},host={ip}'
        if local_addr: spec+=',laddr='+addr(local_addr)
        args+=['-C',spec]
    config=output('sshd',*args,note='sshd -T недоступен. Проверьте конфигурацию на сервере с правами root.')
    vals={}
    for line in config.splitlines():
        words=line.split(maxsplit=1)
        if len(words)==2: vals.setdefault(words[0].lower(),[]).append(words[1])
    return vals


def ssh_keys(ctx, user, client_addr, port):
    # Evaluate Match separately for the student and root, even for password-only sessions.
    logs,_=scoped_logins(ctx)
    user=user or unique(s.user for s in logs if s.accepted and s.user!='root')
    if user=='root': return pending('Укажите обычную учебную запись для проверки входа по ключу.')
    local=ctx.get('server_ip') or unique(x[0] for x in ssh_connections(ctx)[0] if x[2]==client_addr)
    try:
        regular=effective_sshd(user,client_addr,port,local)
        root=effective_sshd('root',client_addr,port,local)
    except Pending as e:
        try:
            base=output('sshd','-G')
            fields=re.findall(r'(?im)^(pubkeyauthentication|permitrootlogin|passwordauthentication)\s+([\w-]+)$',base)
            hint=' Общие параметры файла (sshd -G, без Match): '+', '.join(k+'='+v for k,v in fields)+'.' if fields else ''
        except Pending: hint=''
        return pending(str(e)+hint)
    pub=regular.get('pubkeyauthentication',[''])[0]
    permit=root.get('permitrootlogin',[''])[0]
    pwd=root.get('passwordauthentication',[''])[0]
    kbd=root.get('kbdinteractiveauthentication',[''])[0]
    info=(f'sshd -T: {user or "общий профиль"} — PubkeyAuthentication={pub}; '
          f'root — PermitRootLogin={permit}, PasswordAuthentication={pwd}, KbdInteractiveAuthentication={kbd}.')
    if client_addr: info+=f' Клиент {client_addr}, порт {port}.'
    if not pub or not permit: return pending('Не все параметры видны. '+info)
    if any(s.accepted and s.user=='root' and s.method=='password' and (not client_addr or s.peer==client_addr)
           for s in ssh_logins(ctx)[0]):
        return pending(info+' Найден успешный вход root по паролю в журнале. Сверьте время изменения настроек и перезагрузки службы.')
    methods=' '.join(regular.get('authenticationmethods',('any',))).split()
    keys=pub in ('yes','unbound','host-bound') and any(v=='any' or 'publickey' in v.split(',') for v in methods)
    protected=permit in ('no','prohibit-password','without-password','forced-commands-only') or pwd==kbd=='no'
    if not protected:
        auth=' '.join(root.get('authenticationmethods',('any',))).split()
        protected=bool(auth) and all(v!='any' and all(m.split(':')[0] not in ('password','keyboard-interactive') for m in v.split(',')) for v in auth)
        if protected: info+=' Пароль исключён через AuthenticationMethods.'
    allow=' '.join(root.get('allowusers',[])).split()
    deny=' '.join(root.get('denyusers',[])).split()
    if not protected and ('root' in deny or allow and all(re.fullmatch(r'[\w.-]+',x) and x!='root' for x in allow)):
        protected=True
        info+=' root исключён списком доступа.'
    if not protected and ('allowusers' in root or 'denyusers' in root or 'allowgroups' in root or 'denygroups' in root):
        return pending(info+' Действуют списки доступа; проверьте запрет для root отдельно.')
    return result(keys and protected,info,info+' Условия входа по ключу и запрета пароля root одновременно не подтверждены.')


def probe_sshd(ctx,case,user='',client_addr='',local_port=22):
    if case=='keys':
        return ssh_keys(ctx,user,client_addr,local_port)
    vals=effective_sshd(user,client_addr,local_port)
    first=lambda key: vals.get(key,[''])[0]
    if case=='netuser':
        allowed=' '.join(vals.get('allowusers',[])).split()
        if not allowed or any(x.split('@',1)[0]!='netuser' for x in allowed):
            return pending('AllowUsers не подтверждает вход только netuser. Если используются группы или Match, покажите рабочее правило и отказ другому пользователю.')
        b=first('banner'); tries=first('maxauthtries')
        if tries!='2' or b in ('','none'):
            return Result('fail',f'AllowUsers ограничен netuser, MaxAuthTries={tries or "неизвестно"}; '+('баннер задан.' if b not in ('','none') else 'баннер не задан.'))
        banner=Path(b)
        if not banner.is_absolute() or not banner.is_file() or banner.stat().st_size<=0:
            return Result('fail','Указанный в действующей конфигурации файл баннера отсутствует или пуст.')
        ports=set(vals.get('port',[]))
        # A listener can be inherited through ssh.socket or configured by the service.
        if str(portnum(local_port)) not in ports and portnum(local_port) not in ssh_connections(ctx)[2]:
            return pending(f'AllowUsers и две попытки подтверждены, баннер непустой. sshd -T показывает порты {clean(", ".join(sorted(ports))) or "неизвестно"}, проверьте фактический порт {local_port} с PC-1 и настройки службы.')
        return Result('ok',f'Port={local_port}, AllowUsers допускает только netuser, MaxAuthTries=2, файл баннера непустой.')
    raise ValueError('Неизвестный режим SSH')


def ban_history(ctx,jail='',peer=''):
    name=jail or ctx.get('jail')
    events,_=recent_events(ctx,'ban',units=('fail2ban.service',),programs=('fail2ban-server',),
                           files=('/var/log/fail2ban.log','/var/log/syslog'))
    pairs={}
    for e in events:
        m=re.search(r'\[([\w.-]+)\]\s+(Ban|Unban)\s+([0-9a-fA-F.:]+)\s*$',e.message)
        if not m or (name and name!=m[1]) or (not name and 'ssh' not in m[1].lower()): continue
        ip=remote_ip(ctx,m[3])
        if not ip or peer and ip!=peer: continue
        k=(m[1],ip)
        if m[2]=='Ban': pairs[k]=(e,None)
        elif k in pairs and pairs[k][0].time<e.time: pairs[k]=(pairs[k][0],e)
    return pairs


def probe_ban_history(ctx,jail='',client_addr=''):
    pairs=ban_history(ctx,jail,client_addr)
    if not pairs: return pending('За текущую загрузку (до 2 ч) Ban для нужного адреса и SSH jail не найден в доступных журналах.')
    if len(pairs)!=1: return pending('Обнаружено несколько блокировок. Уточните адрес клиента и jail.')
    (name,ip),(start,end)=next(iter(pairs.items()))
    note=f'{name}, {ip}: Ban {log_time(start.time)} ({start.source}).'
    if not end: return pending(note+' Снятие блокировки пока не подтверждено.')
    note+=f' Unban {log_time(end.time)} ({end.source}), прошло {end.time-start.time:.0f} с.'
    try:
        duration=int(output('fail2ban-client','get',name,'bantime').strip())
    except (ValueError,Pending):
        return pending(note+' Не удалось сопоставить длительность с текущей jail.')
    if duration<=0 or abs(end.time-start.time-duration)>max(3,duration*.1):
        return pending(note+f' Текущий bantime={duration} с. Проверьте причину расхождения.')
    if not any(not s.accepted and s.peer==ip and -1<=start.time-s.time<=PAIR_WINDOW for s in scoped_logins(ctx)[0]):
        return pending(note+' Нужна запись об отказе SSH с того же адреса перед блокировкой.')
    return Result('ok',note+' Есть отказ SSH с этого IP до бана; длительность соответствует bantime.')


def netfilter_note(ctx):
    events,_=recent_events(ctx,'kernel',kernel=True,files=('/var/log/kern.log','/var/log/syslog'))
    found=[]
    for e in events:
        m=re.search(r'\bIN=\S+\s+OUT=\s+.*?\bSRC=(\S+)\s+DST=(\S+).*\bPROTO=TCP\b.*\bDPT=(\d+)\b',e.message)
        if m and remote_ip(ctx,m[1]) and m[2] in local_ips(ctx) and m[3]==str(ctx.get('ssh_port','22')):
            found.append((e,m))
    if not found: return 'Во входном журнале ядра не найдено недавних пакетов на порт SSH этой ВМ.'
    e,m=found[-1]
    return (f'{e.source}, {log_time(e.time)}: входящий TCP с {m[1]} на {m[2]}:{m[3]}, '
            f'записей: {len(found)}. Само журналирование не подтверждает drop/reject.')


def service_history(ctx, units):
    if not units: return ''
    events,_=recent_events(ctx,('units',units),units=units)
    if not events: return ''
    last=events[-1]
    return f'journalctl: {"/".join(units)} — записей за текущую загрузку (до 2 ч): {len(events)}, последняя в {log_time(last.time)}.'


def web_history(service):
    paths={'nginx':'/var/log/nginx','apache':'/var/log/apache2'}
    since=recent_since()
    codes={}
    for path in sorted(Path(paths[service]).glob('*access*.log'))[:12]:
        try:
            if path.stat().st_mtime<since: continue
            lines=read_text(path,250000,tail=True).splitlines()
        except (Pending,OSError): continue
        for line in lines:
            m=re.search(r'\[(\d\d)/([A-Z][a-z]{2})/(\d{4}):(\d\d:\d\d:\d\d [+-]\d{4})\] "(?:GET|HEAD|POST) [^"]+" ([1-5]\d\d) ',line[:4096])
            if not m: continue
            try:
                mo='Jan Feb Mar Apr May Jun Jul Aug Sep Oct Nov Dec'.split().index(m[2])+1
                t=datetime.strptime(f'{m[3]}-{mo}-{m[1]} {m[4]}','%Y-%m-%d %H:%M:%S %z').timestamp()
            except (ValueError,OverflowError,OSError): continue
            if since<=t<=now().timestamp()+1: codes[m[5]]=codes.get(m[5],0)+1
    if not codes: return ''
    return f'{paths[service]}: недавние HTTP-ответы — '+', '.join(f'{k}: {v}' for k,v in sorted(codes.items())[:12])+'.'


def collect_history(ctx,checks,node):
    """Summaries are context for a teacher; they never override a failed live check."""
    here=[c for c in checks if node in ('unknown',c.role)]
    units=tuple(sorted({u for c in here if c.probe=='service' for u in c.args['units']}))
    if units:
        note=service_history(ctx,units)
        if note: ctx.notes.append(note)
        for unit,service in [('nginx.service','nginx'),('apache2.service','apache')]:
            if unit in units and (note:=web_history(service)): ctx.notes.append(note)
    if ctx.ticket in (('asos',9),('asos',20)) and node in ('unknown','srv'):
        ctx.notes.append(netfilter_note(ctx))
    if any(c.probe=='dhcp_server' for c in here):
        events,_=recent_events(ctx,'dhcp',programs=('dnsmasq','dhcpd','kea-dhcp4'),files=('/var/log/syslog','/var/log/daemon.log'))
        for e in reversed(events):
            m=re.search(r'\bDHCPACK(?:\([^)]+\)| on)?\s+([\d.]+)\s+(?:to )?([0-9a-fA-F:]{17})\b',e.message)
            if m and remote_ip(ctx,m[1]):
                ctx.notes.append(f'{e.source}, {log_time(e.time)}: выдача DHCP {m[1]} для {m[2]}. Резервацию и срок аренды проверяйте отдельно.')
                break
    if any(c.probe=='fail2ban' for c in here):
        pairs=ban_history(ctx,peer=ctx.get('client_ip'))
        if pairs:
            (jail,ip),(start,end)=max(pairs.items(),key=lambda x:x[1][0].time)
            ctx.notes.append(f'{start.source}: {jail}, Ban {ip} в {log_time(start.time)}'+(f', Unban {log_time(end.time)}.' if end else '.'))


def probe_fail2ban(ctx,jail='',tries=0,seconds=0):
    main=output('fail2ban-client','status',note='Статус Fail2ban недоступен; проверьте службу и права на её сокет')
    m=re.search(r'(?im)Jail list:\s*([^\n]*)',main)
    names=[v.strip() for v in m[1].split(',') if v.strip()] if m else []
    if not jail:
        ssh=[v for v in names if re.search(r'ssh',v,re.I)]
        jail=ssh[0] if len(ssh)==1 else ''
    if not jail:
        return pending('Не определена активная jail для SSH; укажите её имя (--set jail=…).')
    if not re.fullmatch(r'[a-zA-Z0-9_][a-zA-Z0-9_.-]{0,80}',jail): raise Pending('Некорректное имя jail')
    if jail not in names:
        return Result('fail',f'Jail {jail} не активна.')
    settings={}
    for key in ('maxretry','bantime'):
        val=output('fail2ban-client','get',jail,key).strip()
        if not re.fullmatch(r'-?\d+',val): raise Pending(f'Не удалось прочитать действующий параметр {key}.')
        settings[key]=int(val)
    info=f'{jail}: maxretry={settings["maxretry"]}, bantime={settings["bantime"]} с.'
    if (tries and settings['maxretry']!=tries) or (seconds and settings['bantime']!=seconds):
        return Result('fail',info+' Значения не совпадают с билетом.')
    if settings['maxretry']<=0 or settings['bantime']<=0: return pending(info+' Покажите временную блокировку по билету.')
    status=call('fail2ban-client','status',jail)
    if not status.returncode:
        ban=re.search(r'(?im)Currently banned:\s*(\d+)',status.stdout)
        total=re.search(r'(?im)Total banned:\s*(\d+)',status.stdout)
        if ban and total: info+=f' Сейчас заблокировано: {ban[1]}; всего по jail: {total[1]}.'
    return Result('ok',info)


def probe_ovs(ctx, management=False):
    raw=as_json(output('ovs-vsctl','--timeout=3','--format=json','--columns=name,tag,trunks,vlan_mode','list','Port',note='Не удалось прочитать рабочие порты Open vSwitch'))
    def unwrap(x):
        return x[1] if isinstance(x,list) and len(x)==2 and x[0]=='set' else [x]
    rows=[dict(zip(raw.get('headings',[]),line)) for line in raw.get('data',[])]
    tags={tag for r in rows for tag in unwrap(r.get('tag')) if isinstance(tag,int)}
    need={999} if management else {100,200}
    if not need.issubset(tags):
        if management:
            return pending('Не найден порт с tag=999. Покажите интерфейс управления VLAN 999, если он организован иначе.')
        return Result('fail','В OVS не найдены access-порты с тегами VLAN 100 и 200.')
    if not management:
        trunks=[]
        for r in rows:
            mode=unwrap(r.get('vlan_mode',[])); tr=unwrap(r.get('trunks',[]))
            if ('trunk' in mode or 'native-tagged' in mode or not mode and not unwrap(r.get('tag',[]))) and (not tr or {100,200}.issubset(tr)):
                trunks.append(r.get('name'))
        if not trunks: return pending('Теги 100 и 200 найдены; trunk к маршрутизатору покажите отдельно.')
    return Result('ok','В рабочих портах OVS найдены VLAN '+', '.join(map(str,sorted(need)))+'.')


def mount(path):
    p=Path(path).expanduser().resolve()
    if not p.exists(): raise Pending('Указанный каталог не найден.')
    j=as_json(output('findmnt','--json','--target',str(p),'--output','TARGET,SOURCE,FSTYPE,OPTIONS'))
    if not j.get('filesystems'): raise Pending('Не определена файловая система каталога.')
    return p,j['filesystems'][0]


def probe_file(ctx,path,kind='file',marker=''):
    p=Path(path).expanduser()
    if kind=='dir' or kind=='dir_or_file' and p.is_dir():
        try: ok=p.is_dir() and any(p.iterdir())
        except PermissionError: return pending('Каталог есть, но нет прав на просмотр.')
        return result(ok,'Каталог доступен, внутри есть данные.','Каталог отсутствует или пуст.')
    if not p.is_file() or p.stat().st_size==0:
        return Result('fail','Указанный файл не найден или пуст.')
    if kind in ('pdf','pcap'):
        with p.open('rb') as f: header=f.read(32)
        if kind=='pdf':
            ok=header.startswith(b'%PDF-') and p.stat().st_size>128
        else:
            good={b'\xd4\xc3\xb2\xa1',b'\xa1\xb2\xc3\xd4',b'\x4d\x3c\xb2\xa1',b'\xa1\xb2\x3c\x4d',b'\x0a\x0d\x0d\x0a'}
            ok=header[:4] in good and p.stat().st_size>44
        return result(ok,f'Найден непустой файл с заголовком {kind.upper()} ({p.stat().st_size} байт).',f'Файл не похож на {kind.upper()}.')
    if marker:
        v=read_text(p,1_000_000,tail=True)
        if marker.casefold() not in v.casefold(): return Result('fail','Контрольный текст в указанном файле не найден.')
    return Result('ok',f'Файл доступен: {p.stat().st_size} байт; изменён {datetime.fromtimestamp(p.stat().st_mtime).astimezone().isoformat(timespec="seconds")}.')


def probe_filepair(ctx,first,second):
    a,b=(Path(p).expanduser().resolve() for p in (first,second))
    if not a.is_file() or not b.is_file(): return Result('fail','Один из сравниваемых файлов не найден.')
    if a.samefile(b): return Result('fail','Указан один и тот же файл, нужна отдельная копия.')
    if a.stat().st_size>64*1024**2 or b.stat().st_size>64*1024**2:
        raise Pending('Выберите два небольших контрольных файла (до 64 МБ).')
    def digest(p):
        h=hashlib.sha256()
        with p.open('rb') as f:
            for i,chunk in enumerate(iter(lambda:f.read(1024**2),b'')):
                if i>=64: raise Pending('Файл вырос во время сравнения; выберите небольшой контрольный файл.')
                h.update(chunk)
        return h.digest()
    return result(digest(a)==digest(b),'Два отдельных файла одинаковы по SHA-256.','Содержимое контрольных файлов отличается.')


def probe_current_disk(ctx,path):
    p,m=mount(path); actual=m.get('source',''); root=mount('/')[1].get('source','')
    if actual.startswith('/dev/loop') and actual!=root:
        return Result('fail','Каталог находится на файловой системе файла-образа (loop).')
    if p.stat().st_dev==Path('/').stat().st_dev:
        return Result('ok','Каталог расположен на той же файловой системе, что и /, а не на дополнительном диске.')
    if actual.startswith('/dev/') and root.startswith('/dev/'):
        def disks(src):
            src=src.split('[',1)[0]
            j=as_json(output('lsblk','-s','-J','-p','-o','NAME,TYPE','--',src))
            def collect(nodes):
                for n in nodes:
                    if n.get('type')=='disk': yield n['name']
                    yield from collect(n.get('children',[]))
            return set(collect(j.get('blockdevices',[])))
        a,b=disks(actual),disks(root)
        if a and a==b:
            return Result('ok','По дереву блочных устройств каталог и система используют один диск.')
    return pending(f'{m.get("target")}: {m.get("fstype")}. Покажите, что это исходный диск, раздел для билета не создавался.')


def probe_quota(ctx,path,who,scope='user'):
    p,m=mount(path); target=m['target']; kind=m.get('fstype')
    who=account(who)
    if not re.fullmatch(r'[\w.][\w.-]{0,63}',who) or scope not in ('user','group'):
        raise Pending('Укажите локальное имя и тип квоты: user или group.')
    reports=[]
    if binary('quota'):
        q=call('quota','-w','-f',target,'-u' if scope=='user' else '-g',who)
        # quota может вернуть 1 при превышении квоты.
        if q.returncode in (0,1): reports.append(q.stdout)
    if kind=='xfs' and binary('xfs_quota'):
        x=call('xfs_quota','-x','-c',f'quota -b -{"u" if scope=="user" else "g"} {who}',target)
        if x.returncode==0: reports.append(x.stdout)
    for line in '\n'.join(reports).splitlines():
        fields=line.split()
        if len(fields)>=4 and all(re.fullmatch(r'\d+\*?',x) for x in fields[1:4]):
            use,soft,hard=(int(v.rstrip('*')) for v in fields[1:4])
            if soft or hard:
                return result(0<soft<hard,f'{target}: занято {use}, мягкий лимит {soft}, жёсткий {hard} (единицы утилиты квот).','Не подтверждены оба лимита: требуется 0 < мягкий < жёсткий.')
    return pending('Лимиты для указанного пользователя/группы и точки монтирования не прочитаны. Покажите отчёт действующей квоты.')


def probe_acl(ctx,path,default=True):
    data=output('getfacl','-c','-p','--',str(Path(path).expanduser()))
    named=bool(re.search(r'(?m)^user:[^:]+:[rwx-]{3}',data)) and bool(re.search(r'(?m)^group:[^:]+:[rwx-]{3}',data))
    inherited=bool(re.search(r'(?m)^default:(?:user|group):[^:]+:[rwx-]{3}',data))
    mask='mask::' in data
    ok=named and mask and (inherited or not default)
    return result(ok,'В ACL найдены именованные пользователь и группа, маска и ACL по умолчанию.','Именованные записи, маска или наследуемая ACL не подтверждены.')


def probe_identity(ctx,user,group='',uid='',gid='',nologin=False,session=False,domain=False):
    user=account(user)
    p=call('getent','passwd',user)
    row=p.stdout.strip().split(':')
    if p.returncode or len(row)!=7: return Result('fail','Указанная учётная запись не разрешается в NSS на этом узле.')
    provider=''
    if domain:
        for service in ('sss','winbind'):
            lookup=call('getent','-s',service,'passwd',user,timeout=3.0)
            domain_row=lookup.stdout.strip().split(':')
            if lookup.returncode==0 and len(domain_row)==7 and domain_row[2:4]==row[2:4]:
                provider=service
                break
        if not provider:
            return pending('Учётная запись есть в NSS, но её не подтвердили SSSD или Winbind. Покажите выбранный источник доменных учётных записей.')
    if uid and str(uid)!=row[2]: return Result('fail',f'UID {row[2]} не совпадает с исходным UID {uid}.')
    if gid and str(gid)!=row[3]: return Result('fail',f'GID {row[3]} не совпадает с исходным GID {gid}.')
    if group:
        g=call('getent','group',account(group))
        gfields=g.stdout.strip().split(':')
        if g.returncode or len(gfields)<3: return pending('Группа не разрешилась в NSS; проверьте способ записи доменного имени.')
        ids=output('id','-G','--',user).split()
        if gfields[2] not in ids: return Result('fail','Пользователь не входит в указанную группу по данным NSS.')
    if nologin and Path(row[6]).name not in ('nologin','false'):
        return pending('Оболочка пользователя допускает интерактивный запуск; если вход закрыт иным способом, покажите отказ.')
    if session:
        if str(os.getuid())!=row[2] or not Path(row[5]).is_dir() or not os.access(row[5],os.R_OK|os.X_OK):
            return pending('Запустите проверку в обычной сессии именно проверяемого пользователя и откройте его домашний каталог.')
    return Result('ok',f'{clean(user)}: UID {row[2]}, GID {row[3]}' + (f', источник NSS: {provider}' if provider else '') + (', группа подтверждена' if group else '') + (', проверен каталог пользователя текущего сеанса' if session else '') + (', оболочка неинтерактивная' if nologin else '') + '.')


def probe_access(ctx,path,write=True,nfs_mount=''):
    p=Path(path).expanduser()
    if os.getuid()==0:
        return pending('Проверку доступа запустите в сеансе обычного пользователя; права root её искажают.')
    if nfs_mount:
        base,m=mount(nfs_mount); p,actual=mount(path)
        if (not str(m.get('fstype','')).startswith('nfs') or not p.is_relative_to(base)
            or any(m.get(k)!=actual.get(k) for k in ('target','source','fstype'))):
            return Result('fail','Тестовый путь находится вне проверяемого монтирования NFS.')
        if write and 'ro' in str(actual.get('options','')).split(','):
            return Result('fail','Проверяемый NFS-ресурс смонтирован только для чтения.')
    flags=os.R_OK | (os.W_OK if write else 0) | (os.X_OK if p.is_dir() else 0)
    return result(p.exists() and os.access(p,flags),f'UID {os.getuid()}: ОС разрешает '+('чтение и запись.' if write else 'чтение.'),'Текущему пользователю не хватает прав на указанный путь.')


def probe_nfs(ctx,path,export='/srv/shared',auto=False):
    p,m=mount(path)
    if not str(m.get('fstype','')).startswith('nfs'):
        return Result('fail','Указанный путь сейчас не относится к смонтированному ресурсу NFS.')
    share=str(m.get('source',''))
    if export and not share.endswith(':'+export): return Result('fail',f'Смонтирован другой каталог; ожидается экспорт {export}.')
    if auto:
        f=call('findmnt','--fstab','--json','--output','TARGET,SOURCE,FSTYPE,OPTIONS')
        if not f.returncode:
            entries=as_json(f.stdout).get('filesystems',[])
            for entry in entries:
                if entry.get('target')!=m['target'] or entry.get('source')!=share or not str(entry.get('fstype','')).startswith('nfs'): continue
                opts=str(entry.get('options','')).split(',')
                if 'noauto' not in opts or 'x-systemd.automount' in opts:
                    return Result('ok',f'В fstab для {clean(m["target"])} указан действующий экспорт {clean(share)} и включено автомонтирование.')
        if binary('systemd-escape'):
            unit=output('systemd-escape','--path','--suffix=automount','--',m['target']).strip()
            if active_unit(unit): return Result('ok',f'Активен systemd automount для {m["target"]}.')
        v=call('findmnt','-r','-n','-t','autofs','-o','TARGET')
        targets=[x.strip() for x in v.stdout.splitlines()]
        if any(m['target']==x or m['target'].startswith(x.rstrip('/')+'/') for x in targets if x):
            return Result('ok','Активный NFS-ресурс расположен под точкой автомонтирования autofs.')
        return pending('NFS смонтирован, но способ автоподключения не определён. Покажите автоматическое монтирование.')
    mode='только чтение' if 'ro' in str(m.get('options','')).split(',') else 'чтение и запись по параметрам монтирования'
    return Result('ok',f'{clean(share)} → {clean(m["target"])}; {m["fstype"]}, {mode}.')


def probe_export(ctx,path):
    data=output('exportfs','-s',note='Не удалось прочитать список активных экспортов NFS')
    ok=any(row.split() and row.split()[0]==path for row in data.splitlines())
    return result(ok,f'Экспорт {path} активен.',f'Экспорт {path} в рабочем списке не найден.')


def probe_ldap(ctx,host,base,port=389, replica='', changed_dn=''):
    for name in (base,changed_dn):
        if name and (not re.fullmatch(r'[\w=,.@+ -]{2,400}',name) or '=' not in name):
            raise Pending('Укажите DN каталога/записи (например, dc=college,dc=test)')
    def search(server,dn,scope,attrs):
        endpoint='ldap://'+hostport(resolve(server)[0],portnum(port))
        return output('ldapsearch','-x','-LLL','-H',endpoint,'-o','ldif-wrap=no','-l','4','-z','120','-b',dn,'-s',scope,'(objectClass=*)',*attrs,timeout=6.0,note='LDAP не дал выполнить поиск без учётных данных. Покажите результат под учебной записью.')
    if replica:
        if not changed_dn: raise Pending('Нужен DN добавленной или изменённой записи.')
        if resolve(host)[0]==resolve(replica)[0]: raise Pending('Укажите два разных узла.')
        attrs=('dn','entryUUID','entryCSN')
        def metadata(server):
            data=search(server,changed_dn,'base',attrs)
            return {k.casefold():v.strip() for k,v in re.findall(r'(?im)^(dn|entryUUID|entryCSN):{1,2}\s+([^\n]+)$',data)}
        a,b=(metadata(node) for node in (host,replica))
        if not (a.get('dn') and b.get('dn') and a['dn'].casefold()==b['dn'].casefold()):
            return Result('fail','Контрольную запись не удалось сопоставить между LDAP-узлами.')
        for key in ('entryuuid','entrycsn'):
            if not (a.get(key) and b.get(key)): return pending('DN совпадает, но серверы не отдали служебные атрибуты entryUUID и entryCSN.')
            if a[key]!=b[key]: return Result('fail',f'DN совпадает, но {key} различается. Проверьте происхождение записи и задержку репликации.')
        return Result('ok','DN, entryUUID и entryCSN контрольной записи совпадают на обоих узлах. Изменение в реальном времени и режим записи проверяются отдельно.')
    data=search(host,base,'sub',('dn','objectClass','ou'))
    entries=[x for x in re.split(r'\n\s*\n',data) if re.search(r'(?m)^dn:',x)]
    users=sum(bool(re.search(r'(?im)^objectClass:\s*(?:inetOrgPerson|posixAccount|user|organizationalPerson)\s*$',x)) for x in entries)
    groups=sum(bool(re.search(r'(?im)^objectClass:\s*(?:posixGroup|groupOfNames|groupOfUniqueNames|group)\s*$',x)) for x in entries)
    ous={m.casefold() for m in re.findall(r'(?im)^ou:\s*([^\n]+)',data)}
    return result(users>=2 and groups>=1 and {'students','staff'}<=ous,f'LDAP: найдены students и staff, пользователей {users}, групп {groups}.',f'LDAP: в доступном поиске найдено пользователей {users}, групп {groups}. Проверьте два подразделения и права поиска.')


def probe_domain_group(ctx,group,csv_path='',column='',allow_empty=False):
    members=output('samba-tool','group','listmembers',account(group),note='Членство в группе Samba AD недоступно. Запустите на контроллере с правами чтения.')
    s={r.strip().casefold() for r in members.splitlines() if r.strip()}
    if not csv_path:
        return result(allow_empty or bool(s),f'Группа {group} существует; участников в выводе: {len(s)}.','Группа не содержит видимых участников.')
    txt=read_text(csv_path,2_000_000).lstrip('\ufeff')
    try: dialect=csv.Sniffer().sniff(txt[:4096],delimiters=',;\t')
    except csv.Error: dialect=csv.excel
    reader=csv.DictReader(txt.splitlines(),dialect=dialect)
    choices={k.strip().casefold():k for k in reader.fieldnames or [] if k}
    key=choices.get(column.casefold()) if column else next((choices[k] for k in ('username','samaccountname','user','login','логин') if k in choices),None)
    if not key: return pending('Не удалось определить колонку с логинами. Укажите её через --set csv_login_column=ИмяКолонки.')
    logins={r[key].strip().casefold() for r in reader if r.get(key) and r[key].strip()}
    if not logins: return pending('В CSV не найдено ни одного логина в указанной колонке.')
    found=logins&s
    return result(logins<=s,f'Все логины из CSV входят в {group}: {len(found)} из {len(logins)}.',f'В {group} найдено {len(found)} из {len(logins)} логинов CSV.')


def probe_samba_ou(ctx,expected='students'):
    data=output('samba-tool','ou','list',note='Не получен список подразделений Samba AD')
    ok=bool(re.search(r'(?im)^\s*OU='+re.escape(expected)+r'(,|\s*$)',data))
    return result(ok,f'Подразделение {expected} найдено.',f'Подразделение {expected} не найдено.')


def identifier(s):
    if not s or len(s)>64 or any(ord(c)<32 for c in s): raise Pending('Недопустимое имя базы или таблицы')
    return '`'+s.replace('`','``')+'`'


def sql_value(s):
    return 'CONVERT(0x'+s.encode('utf-8').hex()+' USING utf8mb4)' if s else "''"


def database_query(sql, sock):
    args=['--no-defaults','--protocol=socket','--connect-timeout=3','--batch','--skip-column-names','--default-character-set=utf8mb4']
    if sock: args.append('--socket='+str(Path(sock).expanduser().resolve()))
    return output(('mariadb','mysql'),*args,'--execute',sql,timeout=6.0,note='Локальный SQL недоступен через сокет без пароля. Покажите запросы из учётной записи, которой разрешено чтение.')


def probe_db(ctx, db='', sock='', check='exists', marker=''):
    if not db:
        d=database_query("SELECT SCHEMA_NAME FROM information_schema.SCHEMATA WHERE SCHEMA_NAME NOT IN ('mysql','information_schema','performance_schema','sys');",sock).splitlines()
        if len(d)!=1: return pending(f'Видимых пользовательских БД: {len(d)}. Укажите нужную через --set db=….')
        db=d[0]
    sql=sql_value(db); identifier(db)
    n=database_query(f'SELECT COUNT(*) FROM information_schema.SCHEMATA WHERE SCHEMA_NAME={sql}',sock).strip()
    if n!='1': return Result('fail','Указанная база не найдена в доступном списке MariaDB.')
    if check=='exists': return Result('ok',f'Учебная база {clean(db)} существует.')
    tables=database_query(f"SELECT TABLE_NAME FROM information_schema.TABLES WHERE TABLE_SCHEMA={sql} AND TABLE_TYPE='BASE TABLE' ORDER BY TABLE_NAME;",sock).splitlines()
    if check=='tables': return result(bool(tables),f'В базе {clean(db)} есть {len(tables)} таблиц.','База создана, но таблицы приложения не найдены.')
    if check=='fk':
        n=database_query(f'SELECT COUNT(*) FROM information_schema.KEY_COLUMN_USAGE WHERE TABLE_SCHEMA={sql} AND REFERENCED_TABLE_SCHEMA={sql} AND TABLE_NAME <> REFERENCED_TABLE_NAME;',sock).strip()
        return Result('ok','В базе есть внешний ключ между разными таблицами.') if n.isdigit() and int(n)>0 else pending('Внешний ключ между таблицами не найден. Если связь задана логически, покажите связанные записи.')
    if len(tables)!=2: return Result('fail',f'В базе {clean(db)} найдено таблиц: {len(tables)}; требуются две.')
    sizes=[]
    for t in tables:
        v=database_query(f'SELECT COUNT(*) FROM (SELECT 1 FROM {identifier(db)}.{identifier(t)} LIMIT 3) AS sample;',sock).strip()
        if not v.isdigit(): return pending('Не удалось посчитать записи в обеих таблицах.')
        sizes.append(int(v))
    observation=f'База {clean(db,64)}: '+', '.join(f'{clean(t,64)} — '+(str(n) if n<3 else '3 и более') for t,n in zip(tables,sizes))+'.'
    if sizes!=[2,2]: return Result('fail',observation+' Нужно по 2 записи.')
    if not marker: return pending(observation+' Для проверки фамилии укажите --set surname=… или --student с одной фамилией.')
    found=False
    for t in tables:
        cols=database_query(f"SELECT COLUMN_NAME FROM information_schema.COLUMNS WHERE TABLE_SCHEMA={sql} AND TABLE_NAME={sql_value(t)} AND DATA_TYPE IN ('char','varchar','tinytext','text','mediumtext','longtext','enum','set');",sock).splitlines()
        if cols:
            expr=' OR '.join(f'LOCATE(LOWER({sql_value(marker)}),LOWER(CONVERT({identifier(c)} USING utf8mb4)))>0' for c in cols)
            v=database_query(f'SELECT EXISTS(SELECT 1 FROM {identifier(db)}.{identifier(t)} WHERE {expr});',sock).strip()
            found|=(v=='1')
    return result(found,observation+' Фамилия найдена в текстовом поле.',observation+' Указанная фамилия в текстовых полях не найдена.')


# Метки Compose: docs.docker.com/reference/compose-file/container-spec/

def docker_args(engine):
    if engine!='docker': return []
    rootless=Path(f'/run/user/{os.getuid()}/docker.sock')
    sock=rootless if rootless.is_socket() else Path('/var/run/docker.sock')
    return ['--host','unix://'+str(sock)]


def containers(ctx, compose, engine):
    key=('containers',compose,engine)
    if key in ctx.cache: return ctx.cache[key]
    da=docker_args(engine)
    args=['ps','--quiet','--no-trunc']
    if compose: args+=['--filter','label=com.docker.compose.project']
    ids=output(engine,*da,*args,note=f'Нет доступа к локальному {engine}; запустите от пользователя, которому доступен контейнерный движок.').split()
    if len(ids)>60: raise Pending('Слишком много контейнеров для учебного узла. Покажите нужный проект в его окружении.')
    if any(not re.fullmatch(r'[a-f0-9]{12,64}',i) for i in ids): raise Pending('Не удалось разобрать список контейнеров.')
    columns=['.State.Running','.Image','.Config.Image','.NetworkSettings.Ports','.Mounts']
    if compose: columns += ['(index .Config.Labels "com.docker.compose.project")',
                            '(index .Config.Labels "com.docker.compose.service")','.NetworkSettings.Networks']
    fmt='\t'.join('{{json '+col+'}}' for col in columns)
    if compose: fmt+='\t{{if .State.Health}}{{json .State.Health.Status}}{{else}}null{{end}}'
    data=[]
    if ids:
        for line in output(engine,*da,'inspect','--type','container','--format',fmt,*ids).splitlines():
            fields=[as_json(col) for col in line.split('\t')]
            if len(fields)!=len(columns)+int(compose): raise Pending('Не удалось прочитать параметры локальных контейнеров.')
            running,image_id,image,ports,mounts=fields[:5]
            labels=dict(zip(('com.docker.compose.project','com.docker.compose.service'),fields[5:7]))
            data.append({'State':{'Running':running,'HealthStatus':fields[8] if compose else None},
                         'Image':image_id,'Config':{'Image':image,'Labels':labels},
                         'NetworkSettings':{'Ports':ports,'Networks':fields[7] if compose else {}},'Mounts':mounts})
    ctx.cache[key]=[d for d in data if d.get('State',{}).get('Running')]
    return ctx.cache[key]


def probe_compose(ctx,project='',mode='single',db_service='',web_service='',db_dir='/var/lib/mysql',port=0):
    if mode=='single':
        c=call('docker',*docker_args('docker'),'compose','version')
        if c.returncode and (not binary('docker-compose') or call('docker-compose','--version').returncode):
            return Result('fail','Docker Compose не доступен ни как плагин, ни как отдельная утилита.')
    data=containers(ctx,True,'docker')
    label=lambda d,k:(d.get('Config',{}).get('Labels') or {}).get('com.docker.compose.'+k,'')
    names=sorted({label(d,'project') for d in data if label(d,'project')})
    if not project and len(names)==1: project=names[0]
    if not project and len(names)>1:
        return pending('Найдено несколько проектов Compose: '+clean(', '.join(names))+'. Укажите --set project=имя.')
    items=[d for d in data if project and label(d,'project')==project]
    if not items: return Result('fail','Запущенные контейнеры указанного проекта Compose не найдены.')
    names=', '.join(sorted({label(d,'service') for d in items if label(d,'service')}))
    if mode=='single':
        return Result('ok',f'Compose доступен; проект {clean(project)}: запущено контейнеров {len(items)}; сервисы: {clean(names) or "не указаны"}.')
    def bindings(containers):
        return sorted({(int(p['HostPort']),label(d,'service') or 'без метки',str(p.get('HostIp') or '*'))
                       for d in containers for proto,v in (d['NetworkSettings'].get('Ports') or {}).items()
                       if proto.endswith('/tcp') and isinstance(v,list)
                       for p in v if str(p.get('HostPort','')).isdecimal() and 1<=int(p['HostPort'])<=65535})
    def describe(bound):
        return clean(', '.join(f'{service} → {hostport(ip,port)}' for port,service,ip in bound),250) or 'нет'
    if mode=='publish':
        bound=bindings(items)
        if not bound: return Result('fail','У работающих сервисов проекта нет опубликованных TCP-портов.')
        seen=f'Проект {clean(project)}; опубликованные TCP-порты: {describe(bound)}.'
        if port: bound=[x for x in bound if x[0]==portnum(port)]
        if not bound: return Result('fail',seen+f' Порт {port} отсутствует.')
        for p,service,ip in bound[:5]:
            host={'*':'127.0.0.1','0.0.0.0':'127.0.0.1','::':'::1'}.get(ip,ip)
            try:
                if not lab_ip(host) or not (ipaddress.ip_address(host).is_loopback or host in local_ips(ctx)): continue
                code,_,_=http_get('http://'+hostport(host,p)+'/',follow=False)
                if 200<=code<400 or code in (401,403):
                    return Result('ok',seen+f' {service}: локально HTTP {code} на {p}.')
            except (OSError,ValueError,Pending,http.client.HTTPException): continue
        return pending(seen+' Ответ веб-приложения на опубликованном порту не подтверждён.')
    db_items=[d for d in items if (label(d,'service')==db_service if db_service else 'mariadb' in d.get('Config',{}).get('Image','').casefold())]
    web=[d for d in items if d not in db_items and (not web_service or label(d,'service')==web_service)]
    if len(db_items)!=1:
        return pending('Не удалось однозначно определить MariaDB. Для своего образа укажите имя сервиса (--set db_service=…).')
    if not web: return Result('fail','В том же проекте не найден второй работающий сервис приложения.')
    def nets(cont): return set((cont['NetworkSettings'].get('Networks') or {}).keys())-{'host','none'}
    db=db_items[0]
    peers=[(d,nets(db)&nets(d)) for d in web if nets(db)&nets(d)]
    if not peers:
        return Result('fail',f'Контейнеры работают, но у {clean(label(db,"service"))} и приложения нет общей сети Docker.')
    if port:
        port=portnum(port)
        peers=[(d,n) for d,n in peers if any(p==port for p,_,_ in bindings([d]))]
        if not peers: return Result('fail',f'У приложения в общей сети с БД не опубликован TCP-порт {port}.')
    if len(peers)>1:
        return pending('Несколько сервисов приложения находятся в общей сети с БД. Укажите --set web_service=….')
    app,shared=peers[0]
    desc=f'{clean(project)}: {clean(label(app,"service"))} и {clean(label(db,"service"))}; сеть '+clean(', '.join(sorted(shared)))+'.'
    for cont in (db,app):
        state=cont['State'].get('HealthStatus')
        if state=='unhealthy': return Result('fail',desc+f' Healthcheck {clean(label(cont,"service"))}: unhealthy.')
        if state=='starting': return pending(desc+' Контейнер ещё не прошёл первую проверку готовности.')
    if mode=='pair': return Result('ok',desc+' Доступ к данным проверяется через приложение.')
    if mode=='persist':
        mounts=db.get('Mounts') or []
        match=next((m for m in mounts if m.get('Destination')==db_dir and m.get('Type') in ('volume','bind') and m.get('RW') is True),None)
        if not match: return Result('fail',desc+f' Для {clean(db_dir)} не найден том или доступный на запись bind mount.')
        published=f' Публикация: {describe(bindings([app]))}.' if port else ''
        return Result('ok',desc+f' {clean(db_dir)} подключён как {match["Type"]} с записью.'+published)
    raise ValueError('Неизвестный режим Compose')


def probe_container(ctx,port=0,digest=''):
    for engine in ('docker','podman'):
        if not binary(engine): continue
        try: data=containers(ctx,False,engine)
        except Pending: continue
        for d in data:
            state=d.get('NetworkSettings',{}).get('Ports') or {}
            allowed=not port or any(str(x.get('HostPort'))==str(portnum(port)) for v in state.values() if isinstance(v,list) for x in v)
            image=str(d.get('Image',''))
            if allowed and (not digest or image.removeprefix('sha256:')==digest.removeprefix('sha256:')):
                return Result('ok',f'{engine}: контейнер работает' + (f', опубликован {port}' if port else '') + (f'; ID образа {clean(image)}.' if image else '.'))
    return pending('Не подтверждён запущенный контейнер с указанными параметрами. Проверьте, от какого пользователя запущен движок.')

def probe_docx(ctx):
    if os.getuid()==0:
        return pending('Значение по умолчанию нужно смотреть в графическом сеансе обычного пользователя.')
    if binary('xdg-mime'):
        p=call('xdg-mime','query','default',DOCX_MIME)
        link=p.stdout.strip().splitlines()[-1] if p.stdout.strip() else ''
    elif binary('gio'):
        p=call('gio','mime',DOCX_MIME)
        m=re.search(r'(?im)^Default application[^:]*:\s*(.+)',p.stdout)
        link=m[1].strip() if m else ''
    else:
        return pending('Нет xdg-mime или gio. Покажите открытие DOCX из файлового менеджера.')
    if 'libreoffice' in link.casefold() and 'writer' in link.casefold():
        return Result('ok',f'Для DOCX у текущего пользователя выбран Writer ({clean(link)}).')
    if not link:
        return pending('Не определена ассоциация DOCX. Запустите в сеансе пользователя или покажите открытие файла из менеджера.')
    return Result('fail','DOCX открывается не через профиль Writer: '+clean(link)+'.')


def probe_profile(ctx,application,path='',host='',port=0,user=''):
    if os.getuid()==0 and not path:
        return pending('Укажите файл профиля или запустите в сеансе обычного пользователя.')
    home=Path.home()
    if path:
        paths=[Path(path).expanduser()]
    elif application=='remmina':
        xdg=Path(os.environ.get('XDG_DATA_HOME',str(home/'.local/share')))
        paths=[]
        for parent in (xdg/'remmina',home/'.remmina',home/'.var/app/org.remmina.Remmina/data/remmina'):
            if parent.is_dir(): paths+=list(parent.glob('*.remmina'))[:50]
    else:
        xdg=Path(os.environ.get('XDG_CONFIG_HOME',str(home/'.config')))
        paths=[xdg/'filezilla/sitemanager.xml',home/'.filezilla/sitemanager.xml']
    if not host:
        expected=None
    else:
        expected=set(resolve(host))
    read_any=False
    def host_matches(value):
        if expected is None: return bool(value)
        if value.strip('[]').casefold()==host.strip('[]').casefold(): return True
        try: return str(ipaddress.ip_address(value.strip('[]'))) in expected
        except ValueError: return False
    for p in paths:
        if not p.is_file(): continue
        data=read_text(p,750_000);read_any=True
        if application=='remmina':
            c=configparser.ConfigParser(interpolation=None,strict=False)
            try: c.read_string(data)
            except configparser.Error: continue
            if not c.has_section('remmina'): continue
            c=c['remmina']; server=c.get('server','')
            try:
                u=urlsplit('//'+server); h=u.hostname or ''; pr=u.port or 3389
            except ValueError: continue
            if c.get('protocol','').casefold()=='rdp' and host_matches(h) and (not port or pr==portnum(port)):
                return Result('ok','Найден сохранённый RDP-профиль для указанного узла.')
        else:
            try: root=ElementTree.fromstring(data)
            except ElementTree.ParseError: continue
            if any(row.findtext('Protocol')=='1' and host_matches(row.findtext('Host','')) and (not port or row.findtext('Port')==str(port)) and (not user or row.findtext('User')==user) for row in root.iter('Server')):
                return Result('ok','В менеджере сайтов FileZilla найден подходящий профиль SFTP.')
    return pending('Подходящий сохранённый профиль не распознан. Покажите его в интерфейсе.' if read_any else 'Файл сохранённого профиля не найден; укажите свой путь или покажите профиль.')


def probe_apparmor(ctx,profile='nginx',enforce=False):
    f=Path('/sys/kernel/security/apparmor/profiles')
    try:
        lines=read_text(f,2_000_000).splitlines()
    except (OSError,Pending):
        if not binary('aa-status'): return pending('Список действующих профилей AppArmor недоступен.')
        data=output('aa-status','--json',note='Для просмотра действующих профилей AppArmor нужны права на securityfs')
        profiles=as_json(data).get('profiles',{})
        lines=[f'{name} ({mode})' for name,mode in profiles.items()]
    items=[s for s in lines if s.startswith(profile+' (') or s.startswith('/usr/sbin/'+profile+' (')]
    if enforce:
        if not any(s.endswith(' (enforce)') for s in items):
            return Result('fail','Указанный профиль не найден в режиме enforce.')
        attached=False; visible_any=False
        for pid in Path('/proc').iterdir():
            if not pid.name.isdigit(): continue
            try:
                if (pid/'comm').read_text(errors='replace').strip()!='nginx': continue
                label=(pid/'attr/current').read_text(errors='replace').strip();visible_any=True
            except OSError: continue
            if label in items and label.endswith(' (enforce)'): attached=True
        if not attached:
            return pending('Профиль enforce загружен, но его применение к процессу Nginx '+('не подтверждено.' if visible_any else 'не видно с текущими правами.'))
        return Result('ok','Профиль enforce применяется к работающему процессу Nginx.')
    return result(bool(items),'Профиль присутствует среди загруженных профилей AppArmor.','Указанный профиль не найден среди действующих.')


def probe_cups(ctx,queue='',default=False,virtual=False,remote=False):
    if default or not queue:
        p=call('lpstat','-d')
        m=re.search(r'(?im)^system default destination:\s*(\S+)',p.stdout)
        current=m[1] if m else ''
        if default and (not current or queue and current!=queue):
            return Result('fail','Указанная очередь не выбрана принтером по умолчанию у текущего пользователя.')
        queue=queue or current
    data=output('lpstat','-v',note='Не получен список очередей CUPS на этом узле')
    d=dict(re.findall(r'(?im)^device for (.*?):\s*(\S+)',data))
    def good(v):
        return (not virtual or v.casefold().startswith(('cups-pdf:','pdf:'))) and (not remote or v.casefold().startswith(('ipp:','ipps:','http:','https:','implicitclass:','dnssd:')))
    if queue:
        if queue not in d or not good(d[queue]): return pending('Тип подключения указанной очереди не подтверждён; покажите параметры очереди CUPS.')
        return Result('ok',f'В CUPS найдена очередь {clean(queue)}' + ('; она выбрана по умолчанию.' if default else '.'))
    matches=[n for n,v in d.items() if good(v)]
    return result(bool(matches),'В CUPS найдена подходящая очередь: '+clean(', '.join(matches))+'.','Подходящая очередь CUPS не найдена.')


def dpkg_history():
    base=Path('/var/log')
    paths=[base/'dpkg.log', base/'dpkg.log.1'] + sorted(base.glob('dpkg.log.*.gz'))[:5]
    entries=[]; readable=False
    for p in paths:
        if not p.is_file(): continue
        try:
            if p.suffix=='.gz':
                with gzip.open(p,'rt',encoding='utf-8',errors='replace') as f: content=f.read(4_000_000)
            else: content=read_text(p,4_000_000,tail=True)
            readable=True
        except (OSError,Pending): continue
        for line in content.splitlines():
            obj=line.split()
            if len(obj)>=6 and re.fullmatch(r'\d{4}-\d{2}-\d{2}',obj[0]) and obj[2] in ('upgrade','install','remove','purge'):
                entries.append((obj[0]+' '+obj[1],obj[2],obj[3],obj[4],obj[5]))
    if not readable: raise Pending('История dpkg недоступна с текущими правами или отсутствует.')
    return sorted(entries)


def probe_pkg_history(ctx,pkg='',mode='upgrade'):
    if pkg: pkg=approved_package(pkg)
    key=('dpkg',)
    if key not in ctx.cache: ctx.cache[key]=dpkg_history()
    rows=[r for r in ctx.cache[key] if not pkg or r[2]==pkg or r[2].split(':',1)[0]==pkg]
    if mode=='reinstalled':
        last_remove=max((r for r in rows if r[1] in ('remove','purge')),default=None)
        if last_remove:
            found=next((r for r in reversed(rows) if r[1]=='install' and r[0]>=last_remove[0]),None)
            if found and installed(pkg): return Result('ok',f'В истории есть удаление от {last_remove[0]} и последующая установка от {found[0]}.')
        return pending('Удаление и повторная установка не подтверждены сохранёнными журналами dpkg.')
    for r in reversed(rows):
        if r[1]=='upgrade' and r[3] not in ('<none>','') and r[4] not in ('<none>','') and r[3]!=r[4]:
            if not re.fullmatch(r'[0-9][A-Za-z0-9.+~:-]*',r[3]) or not re.fullmatch(r'[0-9][A-Za-z0-9.+~:-]*',r[4]): continue
            if call('dpkg','--compare-versions',r[3],'lt',r[4]).returncode==0:
                return Result('ok',f'В dpkg записано обновление {clean(r[2])}: {clean(r[3])} → {clean(r[4])}, {r[0]}. Дата относится к журналу, а не к текущему запуску проверки.')
    return pending('В доступной истории dpkg нет перехода на более новую версию. Покажите старую и новую версии или другой журнал.')


def clean_unit(name):
    if not re.fullmatch(r'[A-Za-z0-9_][A-Za-z0-9_.@:-]{0,100}\.(?:timer|service)',name):
        raise Pending('Укажите имя systemd unit, например dnsmasq-restart.timer')
    return name


def probe_schedule(ctx,action,when='daily',timer='',level='daily',match=''):
    if action=='dnsmasq':
        pattern=r'\b(?:systemctl\s+restart\s+dnsmasq(?:\.service)?|service\s+dnsmasq\s+restart)\b'
    elif action=='rsnapshot':
        pattern=r'\brsnapshot\b[^\n;&|]*\b'+re.escape(level)+r'\b'
    else:
        if not match: raise Pending('Укажите имя сценария или точное имя таймера.')
        pattern=re.escape(Path(match).name)
    all_text=[]
    for p in [Path('/etc/crontab')] + list(Path('/etc/cron.d').glob('*'))[:80]:
        if p.is_file():
            try: all_text.append(read_text(p,200_000))
            except (OSError,Pending): pass
    if binary('crontab'):
        r=call('crontab','-l')
        if not r.returncode: all_text.append(r.stdout)
    for data in all_text:
        for line in data.splitlines():
            line=line.split('#',1)[0].strip()
            parts=line.split(maxsplit=5)
            if not parts or not re.search(pattern,line): continue
            if when=='08:00':
                matched=len(parts)==6 and parts[0] in ('0','00') and parts[1] in ('8','08') and parts[2:5]==['*','*','*']
            elif when=='daily':
                matched=parts[0]=='@daily' or len(parts)==6 and parts[0].isdigit() and parts[1].isdigit() and parts[2:5]==['*','*','*']
            else:
                matched=bool(parts[0] in ('@hourly','@daily','@weekly') or len(parts)==6 and all(re.fullmatch(r'[0-9*,/-]+',v) for v in parts[:5]))
            if matched:
                if not (active_unit('cron.service') or active_unit('crond.service') or any(process_matches(n,a,('cron','crond')) for n,a in running_processes())):
                    return pending('Задание cron найдено, но рабочая служба cron не подтверждена.')
                return Result('ok',f'Действует cron; найдено подходящее расписание ({when}).')
    if not timer and binary('systemctl'):
        try:
            data=output('systemctl','list-units','--type=timer','--state=active','--no-legend','--plain','--no-pager',timeout=2)
            names=re.findall(r'(?m)^[ \t]*([\w@.-]+\.timer)\s+',data)
            wanted=action if action!='custom' else Path(match).stem
            for unit in sorted(names,key=lambda s:wanted not in s)[:16]:
                try:
                    check=timer_check(unit,when,pattern)
                    if check.status=='ok': return check
                except Pending: continue
        except Pending: pass
    if timer: return timer_check(timer,when,pattern)
    return pending('В cron и проверенных таймерах подходящее задание не обнаружено. Покажите расписание и результат выполнения.')


def timer_check(timer,when,pattern):
    if not timer.endswith('.timer'): raise Pending('Укажите файл .timer, а не .service')
    timer=clean_unit(timer)
    if not active_unit(timer): return Result('fail','Указанный таймер systemd не активен.')
    content=output('systemctl','cat',timer)
    calendars=[]
    for line in re.findall(r'(?m)^[ \t]*OnCalendar[ \t]*=([^\n]*)',content):
        if not line.strip(): calendars.clear()
        else: calendars.append(line.strip())
    daily=any(re.fullmatch(r'\s*(?:\*-\*-\*\s+)?(?:[0-9]{1,2}:){1,2}[0-9]{2}\s*|\s*(?:daily|midnight)\s*',line) for line in calendars)
    eight=any(re.fullmatch(r'\s*(?:\*-\*-\*\s+)?0?8:00(?::00)?\s*',line) for line in calendars)
    if when=='08:00' and not eight or when=='daily' and not daily:
        return pending('Таймер активен, но его календарь не подтверждает нужную периодичность. Покажите время следующего запуска.')
    if when=='any' and not (calendars or re.search(r'(?m)^\s*On(?:UnitActive|UnitInactive)Sec\s*=',content)):
        return pending('Таймер активен, но повторяемость не подтверждена.')
    m=re.findall(r'(?m)^\s*Unit\s*=\s*(\S+\.service)\s*$',content)
    service=clean_unit(m[-1] if m else timer[:-6]+'.service')
    data=output('systemctl','show','-p','ExecStart','--value',service)
    if re.search(pattern,data): return Result('ok',f'Действует таймер {timer} с подходящим расписанием и действием.')
    return pending('Таймер активен; если действие вынесено в свой сценарий, покажите связь таймера с ним.')


def probe_rsnapshot(ctx,conf='/etc/rsnapshot.conf',level='daily',retention=False):
    p=read_text(conf,300_000)
    items={}; origin=False
    for line in p.splitlines():
        v=line.split('#',1)[0].split()
        if len(v)<2: continue
        if v[0] in ('snapshot_root','retain','interval','backup'):
            items.setdefault(v[0],[]).append(v[1:])
    if retention:
        keep=any(x[:2]==[level,'7'] for z in ('retain','interval') for x in items.get(z,[]))
        return result(keep,f'Для уровня {level} настроено семь поколений.','В конфигурации не найдено хранение семи поколений указанного уровня.')
    root=any(x[0].rstrip('/')=='/var/backups/rsnapshot' for x in items.get('snapshot_root',[]))
    origin=any(x[0].rstrip('/')=='/etc' for x in items.get('backup',[]))
    if not root or not origin: return pending('В основном файле не найдены оба пути. Если используются include, покажите итоговую настройку и копию /etc.')
    dst=Path('/var/backups/rsnapshot')
    try: have=dst.is_dir() and any(p.is_dir() and re.fullmatch(r'[\w-]+\.\d+',p.name) for p in dst.iterdir())
    except PermissionError: return pending('Пути настроены; каталог резервных копий недоступен с текущими правами.')
    return result(have,'Настроено копирование /etc, в нужном каталоге есть поколения.','Пути настроены, но в каталоге не видно созданной копии.')


def probe_atop(ctx,seconds=420):
    for name,args in running_processes():
        if process_matches(name,args,('atop',)) and '-w' in args:
            values=[a for a in args[args.index('-w')+2:] if re.fullmatch(r'\d+',a)]
            if not values: continue
            return result(int(values[0])==seconds,f'Действующий записывающий процесс atop: интервал {seconds} с.',f'Действующий записывающий процесс atop: интервал {values[0]} с, ожидается {seconds} с.')
    return pending('Не виден интервал работающей записи atop. Покажите два последовательных сохранённых отсчёта с разницей 420 секунд.')


def probe_avbase(ctx,path='/var/lib/clamav'):
    p=Path(path).expanduser()
    if not p.is_dir(): return Result('fail','Каталог баз ClamAV не найден.')
    bases=[a for a in p.iterdir() if a.is_file() and a.suffix in ('.cvd','.cld') and a.stat().st_size>0]
    if not bases: return Result('fail','В указанном каталоге не найдены непустые базы ClamAV.')
    newest=max(p.stat().st_mtime for p in bases)
    return Result('ok',f'Найдены файлы баз ClamAV, последняя запись {datetime.fromtimestamp(newest).astimezone().isoformat(timespec="seconds")}.')


def probe_backup_sample(ctx,path,member,original=''):
    # Проверяет готовую копию на диске (каталог). Архив/репозиторий можно показать через его штатное восстановление.
    root=Path(path).expanduser().resolve()
    if not root.is_dir(): return pending('Для архива или репозитория покажите список данных и извлеките небольшой контрольный файл в отдельный каталог.')
    p=(root/member).resolve()
    try: p.relative_to(root)
    except ValueError: return pending('Контрольный путь должен находиться внутри готовой копии.')
    if original:
        return probe_filepair(ctx,original,str(p))
    return probe_file(ctx,str(p))


def probe_journal(ctx,unit='',marker='',purpose=''):
    if unit and not re.fullmatch(r'[A-Za-z0-9_][\w.@-]{0,80}(?:\.service)?',unit):
        raise Pending('Укажите допустимое имя службы')
    radius=unit in ('freeradius','freeradius.service','radiusd','radiusd.service')
    files=('/var/log/freeradius/radius.log','/var/log/radius/radius.log') if radius else ()
    events,readable=recent_events(ctx,('journal',unit),units=(unit,) if unit else (),
                                  programs=('freeradius','radiusd') if radius else (),files=files)
    selected=[e for e in events if marker and marker.casefold() in e.message.casefold()]
    if selected:
        last=selected[-1]
        return Result('ok',f'{last.source}: совпадений {len(selected)}, последнее в {log_time(last.time)}.')
    if not readable: return pending('Записи журнала недоступны на текущем узле или с текущими правами.')
    if radius and not marker:
        matches=[e for e in events if re.search(r'(?i)Access-(?:Accept|Reject)|Login (?:OK|incorrect)',e.message)]
        if matches:
            return pending(f'{matches[-1].source}: найдено событий аутентификации RADIUS: {len(matches)}, '
                           f'последнее в {log_time(matches[-1].time)}. Сверьте с запросом клиента или укажите контрольный фрагмент.')
    return pending('Контрольный фрагмент не задан или не найден в последних доступных записях. Покажите событие в подходящем журнале.')


def probe_artifacts(ctx,inventory,playbook):
    # Только наличие материалов: playbook студента не запускается и не импортируется.
    paths=[Path(x).expanduser().resolve() for x in (inventory,playbook)]
    if paths[0]==paths[1]: return Result('fail','Для inventory и playbook указан один файл.')
    if not paths[1].is_file(): return Result('fail','Для playbook нужен обычный файл.')
    for p in paths:
        if not p.exists() or not (p.is_dir() and any(p.iterdir()) or p.is_file() and p.stat().st_size>0):
            return Result('fail','Один из указанных материалов не найден или пуст.')
    return Result('ok','Указаны существующие inventory и playbook. Результат применения проверяется на целевых узлах или по запуску студента.')

def probe_ansible_recap(ctx,log='',target=''):
    if not log: return pending('Покажите вывод Ansible. Если он сохранён в файл, укажите --set ansible_log=….')
    text=read_text(log,600_000,tail=True)
    text=re.sub(r'\x1b\[[0-9;]*m','',text)
    text=re.sub(r'(?m)^\d{4}-\d\d-\d\d \d\d:\d\d:\d\d[^\n|]{0,160}\|\s*','',text)
    blocks=re.split(r'(?m)^PLAY RECAP\s*\*+\s*$',text)
    if len(blocks)<2: return pending('В предоставленном файле не найден итоговый блок PLAY RECAP.')
    rows={}
    for line in blocks[-1].splitlines():
        m=re.match(r'^\s*([\w.:-]{1,128})\s+:\s+(.*)',line)
        if not m: continue
        values={k:int(v) for k,v in re.findall(r'\b(ok|changed|unreachable|failed|skipped|rescued|ignored)=(\d{1,8})\b',m[2])}
        if {'ok','changed','unreachable','failed'}<=values.keys(): rows[m[1]]=values
    if not target:
        if len(rows)!=1: return pending('В PLAY RECAP нет единственного узла. Укажите его имя в inventory (--set ansible_target=…).')
        target=next(iter(rows))
    if target not in rows: return pending('В PLAY RECAP нет указанного узла inventory.')
    if target in ('localhost','127.0.0.1','::1'): return pending('В PLAY RECAP указан локальный узел. Нужен вывод для управляемой ВМ.')
    info=' '.join(f'{k}={v}' for k,v in rows[target].items())
    return pending(f'В сохранённом PLAY RECAP для {clean(target)}: {info}. Сверьте, к какому запуску относится файл, и подтвердите результат на узле.')


def probe_samba_user(ctx,user,marker='',group_text=''):
    import base64
    data=output('samba-tool','user','show',account(user),note='Не удалось прочитать доменную учётную запись на контроллере Samba AD.')
    found=bool(re.search(r'(?im)^sAMAccountName:{1,2}\s+',data))
    if not found: return pending('В выводе Samba не найдена доменная учётная запись.')
    if marker or group_text:
        m=re.search(r'(?im)^displayName(:{1,2})\s*(.*)$',re.sub(r'\n ','',data))
        value=''
        if m:
            try: value=base64.b64decode(m[2],validate=True).decode('utf-8') if m[1]=='::' else m[2]
            except (ValueError,UnicodeError): value=''
        ok=all(x.casefold() in value.casefold() for x in (marker,group_text) if x)
        return result(ok,'В отображаемом имени доменной записи найдены указанные фамилия и группа.','Фамилия или группа в отображаемом имени не найдены.')
    return Result('ok','Доменная учётная запись найдена на контроллере.')


def probe_nft(ctx,restricted=False):
    tables=as_json(output('nft','-j','list','ruleset',note='Для просмотра действующей политики nftables нужны права на этом узле'))
    entities=tables.get('nftables',[])
    hooks={(c.get('family'),c.get('table'),c.get('name')):c for e in entities if (c:=e.get('chain')) and c.get('hook')=='input' and c.get('family') in ('inet','ip','ip6')}
    rules=[r for e in entities if (r:=e.get('rule')) and (r.get('family'),r.get('table'),r.get('chain')) in hooks]
    if not hooks or not rules: return Result('fail','Входные цепочки nftables с правилами не найдены.')
    summary=clean(', '.join(f'{f} {t}/{n}: policy {c.get("policy","?")}' for (f,t,n),c in hooks.items()),350)
    info=f'Входные цепочки ({len(hooks)}), правил {len(rules)}: {summary}.'
    if not restricted: return Result('ok',info)
    blocks=sum(c.get('policy')=='drop' for c in hooks.values())
    explicit=sum(any('drop' in expr or 'reject' in expr for expr in r.get('expr',[])) for r in rules)
    logs=sum(any('log' in expr for expr in r.get('expr',[])) for r in rules)
    if (blocks or explicit) and logs:
        return Result('ok',info+f' Политики drop: {blocks}; явные drop/reject: {explicit}; правил с log: {logs}. Порядок и попадание под правило сверяются по демонстрации.')
    return pending(info+' Отсечение и журналирование в этих цепочках не подтверждены. Покажите переходы в пользовательские цепочки, если они используются.')

def probe_certificate(ctx,leaf,ca,name):
    p,q=(str(Path(x).expanduser().resolve()) for x in (leaf,ca))
    if p==q or not Path(p).is_file() or not Path(q).is_file():
        raise Pending('Укажите отдельные открытые сертификаты сайта и центра в PEM.')
    name=dnsname(name)
    san=output('openssl','x509','-in',p,'-noout','-ext','subjectAltName',note='Из файла сайта не удалось прочитать сертификат PEM')
    if name not in {v.lower() for v in re.findall(r'(?i)DNS:([A-Za-z0-9.-]+)',san)}:
        return Result('fail','В SAN сертификата нет имени '+name+'.')
    r=call('openssl','verify','-CAfile',q,'-no-CApath','-no-CAstore','-purpose','sslserver','-verify_hostname',name,p)
    return result(r.returncode==0,f'Сертификат для {name} выдан указанным доверенным центром и проходит проверку срока/цепочки.','Сертификат не прошёл проверку сроков, назначения или цепочки указанного CA.')


# Правила привязаны к номерам Word-билетов, а не к нумерации единого бланка ПОКС.
ROLES['rtr3']='третий маршрутизатор'
PLANS={}

def T(subject,n,title,*checks):
    assert (subject,n) not in PLANS and {c.stage for c in checks}=={'1','2'}
    PLANS[subject,n]=(title,checks)

def S(stage,role,title,units=(),procs=()): return Q(stage,role,title,'service',units=units,procs=procs)

def B(stage,role,title,*names): return Q(stage,role,title,'tool',names=names)

def PK(stage,role,title,*packages): return Q(stage,role,title,'packages',sets=packages)

def W(stage,role,title,url,**kw): return Q(stage,role,title,'http',url=url,**kw)

def C(stage,role,title,host,port,**kw): return Q(stage,role,title,'tcp',host=host,port=port,**kw)

def F(stage,role,title,path,**kw): return Q(stage,role,title,'file',path=path,**kw)

SRV=I('server','IP или имя сервера')
SRV1=I('srv1','IP или имя SRV-1')
SRV2=I('srv2','IP или имя SRV-2')
WEB=I('web_url','URL нужной страницы приложения')
WEB2=I('second_url','URL второго сайта или узла')
NAME=I('surname','Фамилия студента в проверяемых данных')
MARK=I('marker','Отличимый текст на нужной странице')
SSH=I('ssh_port','Порт SSH','22')
CLIENT=O('client_ip','IP учебного клиента для проверки Match')
DNS=I('dns','IP или имя DNS-сервера')
DNSS=I('dns_port','Порт DNS','53')
TIME=I('time_source','IP или имя учебного источника времени')
USER=I('user','Имя учебной учётной записи')
GROUP=I('group','Имя учебной группы')
DIR=I('data_dir','Абсолютный путь к учебному каталогу')
IFACE=O('interface','Имя интерфейса клиента, если их несколько')
INV=I('inventory','Путь к файлу или каталогу inventory')
PLAY=I('playbook','Путь к playbook студента')
RECAP=O('ansible_log','Файл с сохранённым выводом Ansible, Enter — показ студентом')
ANSIBLE_TARGET=O('ansible_target','Имя управляемого узла в PLAY RECAP, Enter — определить')
CLIENT_MAC=O('client_mac','MAC учебного DHCP-клиента')
LEASES_FILE=O('dhcp_leases','Файл аренд DHCP, Enter — стандартное расположение')
DB=O('db','Имя учебной БД, Enter — если она одна')
DBSOCK=O('db_socket','Путь к сокету SQL, Enter — системный')
DBHOST=I('db_host','IP или имя сервера MariaDB')
DBPORT=I('db_port','Порт MariaDB','3306')
PROJECT=O('project','Имя проекта Docker Compose, Enter — определить')
DBSERVICE=O('db_service','Имя сервиса MariaDB, Enter — найти по образу')
WEBSERVICE=O('web_service','Имя сервиса сайта, Enter — определить')
CA=O('ca_file','Путь к сертификату учебного CA в PEM, Enter — доверие ОС')
QUEUE=O('queue','Имя очереди CUPS, Enter — определить')
RDP=I('rdp_port','Порт RDP','3389')
NG= ('nginx.service',)
AP= ('apache2.service','httpd.service')
CH= ('chrony.service','chronyd.service')
NFS= ('nfs-server.service','nfs-kernel-server.service')
F2B= ('fail2ban.service',)
CUPS= ('cups.service',)
SMB= ('samba-ad-dc.service','samba.service')

# АСОС
T('asos',1,'Постоянный адрес и доступ по SSH',
  Q(1,'srv','Постоянный адрес сервера','ip',address=O('server_ip','IP сервера по схеме, Enter — проверить сохранённые адреса'),static=True),
  Q(1,'client','Сервер доступен со второго узла','ping',host=SRV),
  C(2,'client','Сервер отвечает по SSH',SRV,SSH,ssh=True),
  Q(2,'srv','Включены ключи и закрыт парольный вход root','sshd',case='keys',client_addr=CLIENT,user=O('ssh_user','Учебный пользователь SSH'),local_port=SSH),
  Q(2,'srv','Вход по ключу и журнал входов','ssh_history',user=O('ssh_user','Учебный пользователь SSH'),client_addr=CLIENT,
    proof='Покажите на сервере записи об успешном входе по ключу и отказе.'))
T('asos',2,'Прямая и обратная зоны BIND9',
  S(1,'srv','Работает BIND9',('named.service','bind9.service'),('named',)),
  Q(1,'client','DNS авторитетен для lab.test и отдаёт SOA и NS','dns_zone',server=DNS,port=DNSS,zone='lab.test'),
  Q(1,'client','Прямая A-запись веб-сервера','dns',server=DNS,port=DNSS,name=I('web_name','Имя веб-сервера в lab.test','web.lab.test'),expected=O('web_ip','Ожидаемый IP веб-сервера'),zone='lab.test',compare=True),
  Q(1,'client','Прямая A-запись файлового сервера','dns',server=DNS,port=DNSS,name=I('files_name','Имя файлового сервера в lab.test','files.lab.test'),expected=O('files_ip','Ожидаемый IP файлового сервера'),zone='lab.test',compare=True),
  Q(1,'client','Клиент разрешает имя в рабочей настройке','resolve',name=I('web_name','Имя веб-сервера','web.lab.test'),expected=O('web_ip','Ожидаемый IP веб-сервера')),
  Q(2,'client','PTR веб-сервера','dns',server=DNS,port=DNSS,typ='PTR',name=I('web_ip','Ожидаемый IP веб-сервера'),expected=I('web_name','Имя веб-сервера','web.lab.test'),authoritative=True),
  Q(2,'client','PTR файлового сервера','dns',server=DNS,port=DNSS,typ='PTR',name=I('files_ip','Ожидаемый IP файлового сервера'),expected=I('files_name','Имя файлового сервера','files.lab.test'),authoritative=True),
  Q(2,'client','Псевдоним CNAME ведёт на веб-сервер','dns',server=DNS,port=DNSS,typ='CNAME',name=I('alias','Имя псевдонима в lab.test','www.lab.test'),expected=I('web_name','Имя веб-сервера','web.lab.test'),zone='lab.test'),
  M(2,'client','Объяснение последствий ошибки записи','Попросите объяснить, чем ошибочный A, CNAME или PTR изменил бы наблюдаемый результат.'))
T('asos',3,'DHCP и резервирование адреса',
  Q(1,'srv','На сервере работает DHCP и слушается UDP/67','dhcp_server'),
  Q(1,'client','На клиенте есть динамическая аренда','dhcp',interface=IFACE,dns=O('lease_dns','DNS из условий стенда, если известен')),
  M(1,'srv','Заданы пул, маска и DNS','Покажите на DHCP-сервере диапазон, параметры и запись о выданной аренде клиента.'),
  Q(2,'client','Клиент получил зарезервированный адрес','dhcp',interface=IFACE,expected=I('reserved_ip','Полный зарезервированный IP клиента')),
  Q(2,'srv','На сервере видна аренда нужного IP для MAC клиента','dhcp_server',ip=I('reserved_ip','Полный зарезервированный IP клиента'),mac=CLIENT_MAC,leases=LEASES_FILE),
  M(2,'srv','Резервация по MAC и обновление аренды','Покажите совпадение MAC, исключение адреса из общего пула и повторную выдачу по журналу.'))
T('asos',4,'Пользователи отделов и делегирование прав',
  Q(1,'srv','Пользователь входит в нужную группу отдела','identity',user=USER,group=GROUP),
  Q(1,'srv','Пользователь второго отдела существует','identity',user=I('other_user','Имя пользователя второго отдела'),group=I('other_group','Группа второго отдела')),
  Q(1,'srv','Общая папка доступна обычному участнику','access',path=DIR,write=False),
  M(1,'srv','Права соответствуют двум отделам','Покажите доступ участника и отказ пользователю другого отдела.'),
  Q(2,'srv','Служебная запись без интерактивной оболочки','identity',user=I('service_user','Служебная учётная запись'),nologin=True),
  M(2,'srv','Ограниченное действие sudo и журнал','Покажите одно разрешённое действие, отказ для непредусмотренного действия и соответствующие события.'))
T('asos',5,'Права Linux, ACL и наследование',
  F(1,'srv','Проектная папка содержит контрольные данные',DIR,kind='dir'),
  Q(1,'srv','Обнаружена учётная запись роли чтения','identity',user=I('reader','Имя пользователя с ролью чтения')),
  Q(1,'srv','Обнаружена учётная запись роли записи','identity',user=I('writer','Имя пользователя с ролью изменения')),
  M(1,'srv','Базовые права двух ролей','Под обычными пользователями покажите чтение и различие в праве изменить файл.'),
  Q(2,'srv','Именованные ACL, маска и наследуемые права','acl',path=DIR),
  M(2,'srv','Права новых файлов и действие маски','Покажите ACL нового файла и фактический доступ обеих ролей. Объясните маску.'))
T('asos',6,'Контроллер Samba AD и доступ к общему ресурсу',
  S(1,'srv','Работает контроллер Samba AD',SMB,('samba',)),
  Q(1,'srv','На контроллере найдена доменная запись','samba_user',user=USER),
  Q(1,'client','DNS обнаруживает службы edu.test','domain_dns',server=DNS,domain='edu.test'),
  Q(2,'srv','В созданной доменной группе есть участники','domain_group',group=GROUP),
  Q(2,'client','Доменная запись доступна через NSS','identity',user=I('domain_login','Имя входа доменного пользователя на Debian'),group=O('domain_group','Имя доменной группы в NSS, если отличается'),domain=True),
  M(2,'client','Доменный вход и доступ к папке','Войдите под участником и неучастником группы, покажите успешный доступ и отказ к одному ресурсу.'))
T('asos',7,'OpenLDAP и репликация',
  Q(1,'srv2','LDAP содержит два подразделения, пользователей и группу','ldap',host=SRV1,base='dc=college,dc=test',port=I('ldap_port','Порт LDAP','389')),
  Q(2,'srv2','Контрольная LDAP-запись совпадает на обоих узлах','ldap',host=SRV1,replica=SRV2,base='dc=college,dc=test',port=I('ldap_port','Порт LDAP','389'),changed_dn=I('ldap_dn','DN контрольной добавленной/изменённой записи')),
  M(2,'srv2','Изменения приходят на реплику только для чтения','Покажите изменение и добавление с основного узла, оба результата на реплике, её режим и записи синхронизации.'))
T('asos',8,'FreeRADIUS и политика доступа',
  S(1,'srv','Работает FreeRADIUS',('freeradius.service','radiusd.service'),('freeradius','radiusd')),
  M(1,'client','Разрешённая учётная запись получает Access-Accept','Покажите успешный запрос тестового клиента с учебными учётными данными.'),
  Q(2,'srv','Событие найдено в журнале RADIUS','journal',unit=I('radius_unit','Имя службы RADIUS','freeradius.service'),marker=O('radius_log_marker','Отличимый фрагмент тестового события')),
  M(2,'client','Политика различает запросы и клиентов','Покажите допустимый и отклонённый запросы с двух учебных клиентов и сопоставьте их с журналом.'))
T('asos',9,'Доступ разных клиентов и SSH через IPsec',
  C(1,'admin','Разрешённый клиент видит SSH',SRV,SSH,ssh=True),
  W(1,'admin','Разрешённый клиент открывает HTTP-сайт',WEB),
  W(1,'limited','Ограниченный клиент открывает HTTP-сайт',WEB),
  C(1,'limited','С ограниченного клиента TCP SSH не устанавливается',SRV,SSH,blocked=True),
  M(1,'srv','Отклонённые попытки записаны в журнал','Покажите журнал фильтра для проверенных запрещённых подключений.'),
  Q(2,'srv','Поднят защищённый туннель strongSwan','ipsec'),
  C(2,'admin','SSH отвечает по адресу через туннель',I('tunnel_ssh_host','Учебный адрес SSH, доступный через IPsec'),SSH,ssh=True),
  M(2,'srv','SSH разрешён именно через туннель','Покажите недоступность SSH вне туннеля, срабатывание правила и защищённый трафик в захвате.'))
T('asos',10,'FRR, OSPF и резервный маршрут',
  Q(1,'rtr1','На RTR-1 есть соседство и маршруты OSPF area 0','ospf',routes=True,area0=True),
  Q(1,'rtr2','На RTR-2 есть соседство и маршруты OSPF area 0','ospf',routes=True,area0=True),
  Q(2,'rtr3','Третий маршрутизатор участвует в OSPF','ospf',routes=True,area0=True),
  M(2,'rtr1','Переключение и возврат маршрута','Студент показывает предпочтительный путь, сам отключает учебный канал, показывает новый маршрут и трафик, затем возвращает канал и показывает журнал.'))
T('asos',11,'CUPS и права на очередь печати',
  S(1,'srv','Работает CUPS',CUPS,('cupsd',)),
  Q(1,'srv','Настроена очередь CUPS','cups',queue=QUEUE),
  M(1,'client','Печать документа с фамилией','Покажите отправку задания с клиента и результат печати или сформированный PDF.'),
  M(2,'srv','Разные права печати и управления','Покажите отправку от участника, отказ обычному пользователю без права печати и действия оператора по журналу/очереди.'))
T('asos',12,'Квоты на текущем диске',
  Q(1,'srv','Каталог связан с текущим системным диском','current_disk',path=DIR),
  F(1,'srv','В существующем каталоге есть тестовые данные',DIR,kind='dir'),
  Q(2,'srv','Назначены мягкий и жёсткий лимиты','quota',path=DIR,who=I('quota_name','Имя пользователя или группы с квотой'),scope=I('quota_type','Вид квоты: user или group','user')),
  M(2,'srv','Лимиты реально срабатывают','На учебных данных покажите состояние после превышения мягкой квоты и отказ на жёстком лимите. Скрипту не нужно заполнять диск.'))
T('asos',13,'Сайты Apache и виртуальные хосты',
  S(1,'srv','Работает Apache',AP,('apache2','httpd')),
  W(1,'client','На первом сайте найдена фамилия',WEB,marker=NAME),
  W(2,'client','Открывается отдельная страница второго виртуального хоста',WEB2,marker=I('second_marker','Текст, отличающий второй сайт от первого')),
  Q(2,'client','У двух сайтов разные адреса','distinct',first=WEB,second=WEB2),
  M(2,'srv','Apache различает сайты и пишет журналы','Покажите выбор двух сайтов по имени, соответствующие запросы и назначение журнала ошибок.'))
T('asos',14,'Nginx как обратный прокси и HTTPS',
  S(1,'srv2','Nginx работает на узле прокси',NG,('nginx',)),
  W(1,'client','С клиента доступен результат приложения через прокси',WEB,marker=MARK),
  W(2,'client','Имя и цепочка TLS проверяются при доступе к приложению',I('https_url','Полный HTTPS-адрес сайта на прокси'),marker=MARK,https=True,ca=CA),
  W(2,'client','HTTP ведёт на HTTPS того же сайта',WEB,mode='https_redirect'),
  M(2,'srv2','Прокси связан с отдельным приложением и журналом','Покажите узел приложения, выбранный upstream и записи запросов на прокси.'))
T('asos',15,'MariaDB: две таблицы по две записи',
  Q(1,'srv','В базе две таблицы по две записи, найдена фамилия','db',db=DB,sock=DBSOCK,check='counts',marker=O('surname','Фамилия студента в проверяемых данных')),
  Q(1,'srv','Две таблицы связаны','db',db=DB,sock=DBSOCK,check='fk',proof='Если связь логическая, покажите ключи и совпадающие значения связанных записей.'),
  C(2,'client','С другого узла доступен порт MariaDB',DBHOST,DBPORT),
  M(2,'client','У приложения есть ограниченный доступ к БД','Под отдельной записью со второго узла покажите чтение, допустимое изменение тестовой записи и отказ в административной операции.'))
T('asos',16,'База данных и сайт Moodle',
  Q(1,'srv','База Moodle существует','db',db=DB,sock=DBSOCK,check='exists'),
  M(1,'srv','Учётная запись Moodle подключается к своей БД','Студент показывает успешное подключение приложения и границы прав без передачи пароля скрипту.'),
  W(2,'client','Сайт Moodle доступен с клиента',WEB,custom=True),
  M(2,'client','Курс или запись сохраняется','Покажите фамилию в курсе/записи Moodle и её наличие после перезапуска служб.'))
T('asos',17,'Веб-контейнер и перенос собственного образа',
  Q(1,'srv1','На первом узле работает контейнер','container'),
  W(1,'client','Страница контейнера содержит фамилию',WEB,marker=NAME),
  Q(2,'srv2','На втором узле работает контейнер из исходного образа','container',digest=I('image_id','Полный ID собственного образа с первого узла')),
  W(2,'client','Приложение на втором узле отдаёт страницу',WEB2,marker=NAME),
  M(2,'srv2','Образ собран и перенесён без внешнего реестра','Покажите исходный образ и материалы локальной сборки и переноса.'))
T('asos',18,'Docker Compose: простой контейнер и веб-приложение',
  Q(1,'srv','Compose установлен и запустил контейнер','compose',project=PROJECT),
  Q(2,'srv','Порт веб-приложения опубликован контейнером Compose','compose',project=PROJECT,mode='publish',port=O('published_port','Порт, опубликованный для веб-приложения')),
  W(2,'client','Веб-приложение открывается по сети, фамилия найдена',WEB,marker=NAME))
T('asos',19,'Ansible, развёртывание сайта и повторный запуск',
  B(1,'control','Ansible доступен','ansible'),
  F(1,'control','Файл или каталог inventory подготовлен',INV,kind='dir_or_file'),
  C(1,'control','Управляемый узел отвечает по SSH',SRV,SSH,ssh=True),
  M(1,'control','Управляемый узел отвечает Ansible','Студент показывает успешное обращение к узлу из своего inventory.'),
  Q(2,'control','Сохранены inventory и playbook','artifacts',inventory=INV,playbook=PLAY),
  W(2,'control','Развёрнутая страница содержит фамилию',WEB,marker=NAME),
  Q(2,'control','Повторный запуск объяснён','ansible_recap',log=RECAP,target=ANSIBLE_TARGET,proof='Студент показывает результат повторного запуска playbook и объясняет строки changed/ok.'))
T('asos',20,'Входная политика nftables',
  Q(1,'srv','В ядре действуют входные цепочки nftables','nft'),
  C(1,'admin','С административного узла открыт SSH',SRV,SSH,ssh=True),
  W(1,'admin','С соседнего узла доступен HTTP',WEB),
  C(2,'limited','Клиент без права администрирования не соединяется по SSH',SRV,SSH,blocked=True),
  W(2,'limited','HTTP доступен обычному клиенту',WEB),
  Q(2,'srv','Во входной политике есть признаки отсечения и журналирования','nft',restricted=True),
  M(2,'srv','Прочие подключения отсекаются и журналируются','Покажите правило, порядок обработки и соответствующую запись о запрещённом соединении.'))
T('asos',21,'Полная, инкрементальная и дифференциальная копии',
  Q(1,'srv2','В полной копии есть контрольный файл данных','backup_sample',path=I('backup_dir','Каталог готовой полной копии'),member=I('sample_relative','Относительный путь контрольного файла в копии')),
  M(1,'srv2','Охват полной копии и размещение на втором сервере','Покажите перечень сохранённых данных с фамилией и место хранения на втором узле.'),
  Q(2,'srv1','Контрольный восстановленный файл совпадает с исходным','filepair',first=I('original','Исходный контрольный файл'),second=I('restored','Контрольный файл из отдельного каталога восстановления')),
  M(2,'srv2','Корректно построены оба вида частичных копий','Покажите зависимости копий, состав и объём каждой, путь восстановления актуального состояния.'))
T('asos',22,'Восстановление приложения после потери данных',
  W(1,'srv1','Приложение отдаёт страницу с тестовой записью',WEB,marker=NAME),
  F(1,'srv2','На втором узле есть артефакт резервной копии',I('backup_result','Путь к файлу или каталогу готовой копии'),kind='dir_or_file'),
  W(2,'client','После восстановления с клиента открывается та же запись',WEB,marker=NAME),
  M(2,'client','Восстановление выполнено из копии','Покажите потерю исходных данных в учебном сценарии, восстановление из копии, сохранение записи и сравнение времени с RPO/RTO.'))
T('asos',23,'Графики ресурсов и пороговое уведомление',
  W(1,'client','Панель мониторинга доступна',I('monitor_url','URL учебной панели мониторинга'),custom=True),
  M(1,'client','Есть графики CPU, памяти и диска','Покажите свежие данные именно первого сервера по трём показателям.'),
  M(2,'client','Второй узел, порог и событие','Покажите сбор показателей второго Debian, порог, график/уведомление и объясните отличие пика от устойчивой нагрузки.'))
T('asos',24,'Анализ DNS/HTTP и сетевой неисправности',
  Q(1,'client','Есть учебный DNS-ответ','dns',server=DNS,name=I('dns_name','Имя из учебного обмена DNS'),expected=O('dns_ip','Ожидаемый IP, если известен')),
  W(1,'client','С клиента работает HTTP-обмен',WEB),
  M(1,'client','Два инструмента показывают трафик','Покажите адреса, протоколы, порты и объём обмена в двух утилитах.'),
  F(2,'client','Сохранён файл захвата',I('capture','Путь к учебному файлу pcap или pcapng'),kind='pcap'),
  M(2,'client','Пакеты инцидента сопоставлены с журналом','Покажите небольшой захват, фильтр выбранного инцидента и запись той же службы в тот же момент.'))
T('asos',25,'Ключевой SSH-доступ и Fail2ban',
  C(1,'client','Доступен учебный сервер SSH',SRV,SSH,ssh=True),
  Q(1,'srv','Пользователь входит по ключу, журнал фиксирует события','ssh_history',failures=2,
    user=O('ssh_user','Учебный пользователь SSH'),client_addr=CLIENT,proof='Покажите вход по ключу и несколько отказов для этой записи.'),
  Q(2,'srv','Действует временная защита SSH Fail2ban','fail2ban',jail=O('jail','Имя SSH jail, Enter — определить')),
  Q(2,'srv','Блокировка подтверждена журналом','ban_history',jail=O('jail','Имя SSH jail'),client_addr=CLIENT,
    proof='Покажите событие временной блокировки учебного адреса и её длительность.'))
T('asos',26,'Источник времени chrony и потеря синхронизации',
  Q(1,'client','Клиент выбрал учебный источник времени','chrony',source=TIME),
  Q(1,'client','Учебный источник отвечает NTP', 'ntp',host=TIME),
  M(1,'client','Зафиксировано смещение','Покажите величину смещения в данных chrony на клиенте.'),
  Q(2,'srv','Правила chrony различают разрешённый и посторонний адрес','ntp_access',client=I('allowed_ip','Адрес разрешённого клиента NTP'),other=I('other_ip','Учебный адрес за пределами разрешённой подсети')),
  M(2,'client','Ограничение сети и потеря источника','Покажите ограничение на сервере, состояние клиента и журнал при временной недоступности источника.'))
T('asos',27,'Периодический отчёт и восстановление веб-службы',
  F(1,'srv','Файл отчёта существует и обновлялся',I('status_report','Путь к отчёту о состоянии веб-службы')),
  Q(1,'srv','Найдено расписание отчёта','schedule',action='custom',when='any',timer=O('timer','Имя .timer, если используется systemd'),match=I('job','Имя файла задания или выполняемого сценария')),
  M(1,'srv','В отчёте есть отметки времени','Покажите два последовательных запуска или записи с отметками времени.'),
  W(2,'srv','После демонстрации веб-служба отвечает',WEB),
  M(2,'srv','Расписание восстанавливает службу и пишет журнал','Покажите остановку учебной службы и её автоматический запуск с отметкой в журнале.'))
T('asos',28,'GRE и IP-in-IP в PNetLab',
  Q(1,'rtr1','На первом узле есть поднятый GRE','tunnel',kind='gre'),
  Q(1,'rtr1','Тестовый трафик идёт через GRE','tunnel',kind='gre',dest=I('gre_test_ip','Адрес для связи через GRE')),
  Q(1,'rtr1','Тестовый GRE-адрес отвечает','ping',host=I('gre_test_ip','Адрес для связи через GRE')),
  Q(2,'rtr1','На узле есть IP-in-IP и маршрут через него','tunnel',kind='ipip',dest=I('ipip_test_ip','Адрес для связи через IP-in-IP')),
  M(2,'rtr1','Проверены оба туннеля и их различия','Покажите адреса и связь двух узлов, захват с обоими протоколами, MTU и обоснуйте выбор. Если заменили GRE на IP-in-IP, покажите прежний результат GRE отдельно.'))
T('asos',29,'Samba AD college.test, доменный вход и общий ресурс',
  Q(1,'srv','Создано доменное подразделение students','samba_ou'),
  Q(1,'srv','В первой учётной записи есть фамилия и группа','samba_user',user=I('account_one','Логин первой доменной записи'),marker=NAME,group_text='9САД-2.24'),
  Q(1,'srv','Создана отдельная вторая учётная запись','samba_user',user=I('account_two','Логин второй доменной записи')),
  Q(1,'srv','Логины различаются','distinct',first=I('account_one','Логин первой доменной записи'),second=I('account_two','Логин второй доменной записи')),
  Q(1,'srv','Создана группа lab_9sad224','domain_group',group='lab_9sad224',allow_empty=True),
  Q(1,'client','С клиента видны службы домена college.test','domain_dns',server=DNS,domain='college.test'),
  Q(2,'client','Учётная запись рабочая в клиентской системе','identity',user=I('domain_login','Имя входа доменного пользователя на Debian'),domain=True),
  M(2,'client','Вход и контролируемый доступ к Samba','Покажите доменный вход, успех участника lab_9sad224, отказ неучастнику и записи аутентификации.'))
T('asos',30,'Обновление пакетов через Ansible с проверкой сайта',
  W(1,'control','Сайт на втором узле отдаёт страницу с фамилией',WEB,marker=NAME),
  PK(1,'srv','Зафиксирована версия пакета веб-службы',I('web_package','Имя пакета веб-службы, например nginx')),
  Q(2,'srv','В журнале есть обновление пакетов','pkg_history',pkg=O('updated_package','Имя обновлённого пакета, Enter — любое обновление')),
  W(2,'control','После обновления страница с фамилией отвечает',WEB,marker=NAME),
  M(2,'control','Связь обновления с запуском Ansible и план возврата','Покажите результат обновления на целевом узле, записи менеджера пакетов и порядок восстановления предыдущего состояния.'))

# ПОКС
T('poks',1,'LibreOffice Writer на двух клиентах',
  PK(1,'pc1','Writer установлен','libreoffice-writer'),
  Q(1,'pc1','DOCX открывается через Writer по умолчанию','docx'),
  M(1,'pc1','Подготовленный DOCX открыт обычным пользователем','Попросите открыть учебный DOCX из файлового менеджера под обычной записью.'),
  PK(2,'pc2','Writer установлен на втором ПК','libreoffice-writer'),
  Q(2,'pc2','Та же ассоциация DOCX на втором ПК','docx'),
  M(2,'srv2','Установка на PC-2 выполнена Ansible','Покажите результат на втором ПК и запуск настройки из inventory.'))
T('poks',2,'Ansible и Fail2ban: три попытки, одна минута',
  B(1,'srv2','Установлен Ansible','ansible'),
  S(1,'srv1','Работает Fail2ban',F2B,('fail2ban-server',)),
  M(1,'srv2','Пакет развёрнут через playbook','Покажите успешный результат playbook для SRV-1.'),
  Q(2,'srv1','SSH jail: три попытки и 60 секунд','fail2ban',tries=3,seconds=60,jail=O('jail','Имя SSH jail, Enter — определить')),
  M(2,'pc1','Блокировка подтверждена с PC-1','Покажите результат блокировки проверочного адреса и запись о бане/снятии бана в журнале.'))
T('poks',3,'Установка и обновление Яндекс Браузера',
  PK(1,'pc1','Установлен пакет Яндекс Браузера','yandex-browser-stable|yandex-browser-beta|yandex-browser'),
  M(1,'pc1','Браузер установлен из подготовленного .deb и открыт','Покажите исходный учебный пакет и запущенный браузер.'),
  Q(2,'pc1','В dpkg видно обновление до более новой версии','pkg_history',pkg=I('browser_pkg','Имя пакета Яндекс Браузера','yandex-browser-stable')),
  M(2,'pc1','Профиль пользователя сохранился','Покажите сравнение двух версий и тот же профиль после обновления, например сохранённую закладку.'))
T('poks',4,'Nginx под профилем AppArmor',
  S(1,'srv1','Работает Nginx',NG,('nginx',)),
  Q(1,'srv1','Профиль Nginx загружен','apparmor',profile=I('profile_name','Имя профиля AppArmor','nginx')),
  Q(2,'srv1','Работающий Nginx под профилем enforce','apparmor',profile=I('profile_name','Имя профиля AppArmor','nginx'),enforce=True),
  W(2,'pc1','Страница сайта открывается с PC-1',WEB),
  M(2,'srv1','Правила ограничивают доступ к файлам','Покажите каталог сайта, список разрешённых путей и подтверждение отказа при обращении вне них.'))
T('poks',5,'Подключение xrdp из Remmina',
  PK(1,'pc1','Remmina и модуль RDP установлены','remmina','remmina-plugin-rdp'),
  C(1,'pc1','С PC-1 доступен порт xrdp',SRV1,RDP),
  M(1,'pc1','Remote Desktop открывается из Remmina','Покажите рабочий стол SRV-1 в реальном RDP-сеансе.'),
  Q(2,'pc1','Сохранён RDP-профиль для SRV-1','profile',application='remmina',path=O('profile','Файл профиля, Enter — искать в профиле пользователя'),host=SRV1,port=RDP),
  M(2,'pc1','Повторный вход обычного пользователя','Откройте сохранённый профиль и покажите повторный вход под обычной учётной записью.'))
T('poks',6,'dnsmasq через Ansible с ежедневным перезапуском',
  S(1,'srv1','Служба dnsmasq работает',('dnsmasq.service',),('dnsmasq',)),
  M(1,'srv2','Служба развёрнута Ansible','Покажите результат установки и запуска dnsmasq из playbook для SRV-1.'),
  Q(2,'srv1','Назначен ежедневный перезапуск в 08:00','schedule',action='dnsmasq',when='08:00',timer=O('timer','Имя .timer, если используется systemd')))
T('poks',7,'Синхронизация времени четырёх узлов',
  S(1,'srv1','На SRV-1 работает chrony',CH,('chronyd',)),
  Q(1,'pc1','PC-1 синхронизируется с SRV-1','chrony',source=SRV1),
  Q(2,'rtr1','RTR-1 синхронизируется с SRV-1','chrony',source=SRV1),
  Q(2,'rtr2','RTR-2 синхронизируется с SRV-1','chrony',source=SRV1))
T('poks',8,'Ansible: разные пользователи и Firefox ESR на двух ПК',
  Q(1,'pc1','Учётная запись PC-1 создана','identity',user=I('pc1_user','Учётная запись PC-1')),
  PK(1,'pc1','Firefox ESR установлен','firefox-esr'),
  M(1,'srv2','Есть результат применения playbook к PC-1','Покажите успешное выполнение на PC-1.'),
  Q(2,'pc2','Учётная запись PC-2 создана','identity',user=I('pc2_user','Учётная запись PC-2')),
  PK(2,'pc2','На PC-2 тоже установлен Firefox ESR','firefox-esr'),
  Q(2,'pc2','Учётные записи в заданиях двух ПК различаются','distinct',first=I('pc1_user','Учётная запись PC-1'),second=I('pc2_user','Учётная запись PC-2')),
  M(2,'srv2','Узлы получили разные параметры из playbook','Покажите inventory и применение разных значений на PC-1 и PC-2.'))
T('poks',9,'Перенос домашнего каталога через rsync',
  B(1,'pc2','Утилита rsync доступна','rsync'),
  F(1,'pc2','В целевом каталоге есть перенесённые данные',I('copied_home','Путь перенесённого домашнего каталога'),kind='dir'),
  M(1,'pc2','Подтверждён перенос с PC-1','Покажите исходные файлы и их копии с правами и владельцем на PC-2.'),
  Q(2,'pc2','Учётная запись имеет исходные UID и GID','identity',user=USER,uid=I('source_uid','UID пользователя на PC-1'),gid=I('source_gid','GID пользователя на PC-1')),
  Q(2,'pc2','Пользователь имеет доступ к файлу','access',path=I('copied_file','Путь к конкретному перенесённому файлу'),write=False),
  M(2,'pc2','Файл открывается от имени перенесённого пользователя','Войдите под этой записью и откройте контрольный файл.'))
T('poks',10,'Open vSwitch: VLAN 100, 200 и 999',
  Q(1,'rtr1','Open vSwitch содержит настроенные порты VLAN 100 и 200','ovs'),
  M(1,'rtr1','Порты соответствуют SRV-1 и PC-1','Покажите соответствие физических/виртуальных портов схеме и trunk к маршрутизатору.'),
  Q(2,'rtr1','В Open vSwitch виден VLAN управления 999','ovs',management=True),
  M(2,'rtr1','Связь в своих VLAN подтверждена','Покажите связь устройств в сегментах и работу адреса управления через VLAN 999.'))
T('poks',11,'FRR, OSPF и MD5 на двух маршрутизаторах',
  Q(1,'rtr1','RTR-1: соседство и маршруты OSPF','ospf',routes=True),
  Q(1,'rtr2','RTR-2: соседство и маршруты OSPF','ospf',routes=True),
  Q(1,'fw1','FW-1: соседство и маршруты OSPF','ospf',routes=True),
  Q(2,'rtr1','RTR-1 использует Message Digest на нужном канале','ospf',md5=True,interface=O('ospf_if','Интерфейс в сторону RTR-2')),
  Q(2,'rtr2','RTR-2 использует Message Digest на нужном канале','ospf',md5=True,interface=O('ospf_if','Интерфейс в сторону RTR-1')),
  M(2,'rtr1','Соседство между RTR-1 и RTR-2 стабильно с MD5','Покажите состояние Full на нужном интерфейсе. Сам ключ в отчёт заносить не нужно.'))
T('poks',12,'GRE и маршруты между SRV-1 и SRV-2',
  Q(1,'rtr1','GRE на RTR-1 имеет 10.255.0.1/30','tunnel',kind='gre',address='10.255.0.1',prefix=30),
  Q(1,'rtr2','GRE на RTR-2 имеет 10.255.0.2/30','tunnel',kind='gre',address='10.255.0.2',prefix=30),
  Q(2,'rtr1','К SRV-2 маршрут ведёт через GRE','tunnel',kind='gre',address='10.255.0.1',dest=SRV2),
  Q(2,'rtr2','К SRV-1 маршрут ведёт через GRE','tunnel',kind='gre',address='10.255.0.2',dest=SRV1),
  Q(2,'srv1','SRV-1 и SRV-2 обмениваются трафиком','ping',host=SRV2))
T('poks',13,'DHCP: резервация 10.20.20.5 и учебный DNS',
  Q(1,'rtr1','На RTR-1 действует DHCP-сервер с UDP/67','dhcp_server'),
  Q(1,'pc1','PC-1 получил динамический IPv4-адрес','dhcp',interface=IFACE),
  Q(2,'pc1','В аренде есть адрес 10.20.20.5/28 и DNS 10.20.10.10','dhcp',interface=IFACE,expected='10.20.20.5',dns='10.20.10.10',router='10.20.20.1',prefix=28),
  Q(2,'rtr1','На RTR-1 найдена действующая аренда 10.20.20.5 для PC-1','dhcp_server',ip='10.20.20.5',mac=CLIENT_MAC,leases=LEASES_FILE),
  M(2,'rtr1','Адрес закреплён за MAC PC-1','Покажите резервацию в конфигурации и повторную выдачу именно PC-1.'))
T('poks',14,'SSH для netuser на 2222, две попытки и баннер',
  C(1,'pc1','SSH отвечает на заданном порту 2222',SRV1,2222,ssh=True),
  Q(1,'srv1','Учётная запись netuser существует','identity',user='netuser'),
  Q(2,'srv1','Включены ограничение пользователя, две попытки и баннер','sshd',case='netuser',user='netuser',client_addr=CLIENT,local_port=2222),
  M(2,'pc1','Показан штатный вход и баннер','Покажите вход netuser и отказ иному пользователю. Проверка не вводит пароли и не перебирает входы.'))
T('poks',15,'xrdp с доступом только для PC-1',
  C(1,'pc1','Порт xrdp доступен с PC-1',SRV1,RDP),
  M(1,'pc1','Открывается рабочий стол SRV-1','Покажите живой графический сеанс.'),
  C(2,'limited','Подключение к RDP с другого узла не проходит',SRV1,RDP,blocked=True),
  M(2,'srv1','Правило допускает только PC-1','Покажите действующее правило по адресу PC-1 и отказ с другого учебного узла либо доказательство блокировки по правилу.'))
T('poks',16,'Установка, обновление и повторная установка приложений',
  PK(1,'pc1','Три пакета установлены',I('package1','Пакет первого приложения'),I('package2','Пакет второго приложения'),I('package3','Пакет третьего приложения')),
  Q(1,'pc1','Указаны три разных пакета','distinct',first=I('package1','Пакет первого приложения'),second=I('package2','Пакет второго приложения'),third=I('package3','Пакет третьего приложения')),
  Q(2,'pc1','Первое приложение обновлено','pkg_history',pkg=I('package1','Пакет первого приложения')),
  Q(2,'pc1','Второе приложение удалено и установлено снова','pkg_history',pkg=I('package2','Пакет второго приложения'),mode='reinstalled'),
  M(2,'pc1','Третье приложение запускается обычным пользователем','Покажите запуск третьего приложения и что остальные доступны из меню.'))
T('poks',17,'Установка Nginx через Ansible на PC-2',
  B(1,'srv2','Ansible доступен на SRV-2','ansible'),
  S(1,'pc2','На PC-2 работает Nginx',NG,('nginx',)),
  M(1,'srv2','Удалённая установка выполнена playbook','Покажите результат запуска playbook, нацеленного на PC-2.'),
  W(2,'pc1','С PC-1 открывается нужная страница PC-2',WEB,marker=MARK,custom=True))
T('poks',18,'FileZilla: SFTP на 2222 и сохранённый профиль',
  Q(1,'srv1','Учётная запись transferuser создана','identity',user='transferuser'),
  PK(1,'pc1','FileZilla установлена','filezilla'),
  C(1,'pc1','SRV-1 отвечает по SSH на 2222',SRV1,2222,ssh=True),
  M(1,'pc1','Установлено соединение SFTP через FileZilla','Покажите подключение как transferuser и домашний каталог на сервере.'),
  Q(2,'pc1','Загруженный обратно файл совпадает с исходным','filepair',first=I('upload_file','Исходный локальный тестовый файл'),second=I('download_file','Тот же файл, скачанный обратно в отдельное место')),
  Q(2,'pc1','В FileZilla есть профиль SFTP для transferuser','profile',application='filezilla',path=O('profile','Файл sitemanager.xml, Enter — найти автоматически'),host=SRV1,port=2222,user='transferuser'))
T('poks',19,'Учебный CA и HTTPS web.campus.test',
  S(1,'srv1','Работает Nginx',NG,('nginx',)),
  Q(1,'srv1','Сертификат web.campus.test проходит проверку по учебному CA','certificate',leaf=I('site_cert','Файл открытого сертификата сайта в PEM'),ca=I('issuer_cert','Открытый сертификат учебного CA в PEM'),name='web.campus.test',proof='Покажите сертификаты CA и сайта, издателя и имя web.campus.test в SAN. Закрытые ключи не нужны.'),
  W(2,'pc1','HTTPS сайта проходит проверку имени и доверия',I('https_url','HTTPS-адрес сайта','https://web.campus.test'),site='web.campus.test',https=True,ca=CA,address=O('web_address','IP учебного сайта, Enter — использовать DNS')),
  M(2,'pc1','Браузер открывает сайт без предупреждения','Покажите доверенный корневой CA и действующее соединение в браузере PC-1 без обхода предупреждения.'))
T('poks',20,'Импорт users.csv в CAMPUS.TEST',
  Q(1,'srv2','Логины из CSV входят в доменную группу staff','domain_group',group='staff',csv_path=I('users_csv','Путь к исходному users.csv'),column=O('csv_login_column','Колонка с логинами, Enter — определить')),
  Q(2,'pc1','NSS видит импортированного пользователя и staff','identity',user=I('domain_login','Имя доменного пользователя в NSS'),group=I('staff_nss','Имя группы staff в NSS','staff'),domain=True),
  Q(2,'pc1','Домашний каталог доступен в его сеансе','identity',user=I('domain_login','Имя доменного пользователя в NSS'),session=True,domain=True),
  M(2,'pc1','Пользователь входит в доменную сессию','Покажите вход одной из записей CSV в домен и открытие её домашнего каталога.'))
T('poks',21,'Два сайта через Nginx и Basic Authentication',
  S(1,'edge1','На EDGE-1 работает Nginx',NG,('nginx',)),
  W(1,'pc1','apps.campus.test отдаёт страницу SRV-2', 'http://apps.campus.test',address=O('edge_ip','IP EDGE-1, Enter — использовать DNS'),marker=I('apps_marker','Отличимый текст страницы SRV-2')),
  M(1,'edge1','Каждое имя ведёт к правильному серверу','Покажите связь web.campus.test с SRV-1 и apps.campus.test с SRV-2 и отличимые ответы двух серверов.'),
  W(2,'pc1','web.campus.test спрашивает логин через HTTP Basic','http://web.campus.test',address=O('edge_ip','IP EDGE-1, Enter — использовать DNS'),mode='basic_challenge'),
  M(2,'pc1','Работает вход под portaluser','Введите учебные данные по билету в браузере и покажите страницу SRV-1. Пароль в отчёт не записывайте.'))
T('poks',22,'Сетевая PDF-очередь CUPS по умолчанию',
  Q(1,'srv1','На сервере есть PDF-очередь','cups',queue=O('server_queue','Имя PDF-очереди на сервере'),virtual=True),
  Q(1,'pc1','Клиент видит сетевую очередь','cups',queue=QUEUE,remote=True),
  Q(2,'pc1','Очередь выбрана по умолчанию у пользователя','cups',queue=QUEUE,default=True,remote=True),
  F(2,'srv1','Найден PDF тестовой страницы',I('print_pdf','Путь к PDF, полученному печатью'),kind='pdf'),
  M(2,'pc1','PDF получен из очереди PC-1','Покажите тестовое задание и готовый PDF именно от этой печати. Если PDF хранится на клиенте, предъявите его там.'))
T('poks',23,'Compose: веб-приложение и MariaDB, порт 8080',
  Q(1,'srv2','В Compose работают приложение и MariaDB','compose',project=PROJECT,mode='pair',db_service=DBSERVICE,web_service=WEBSERVICE),
  W(2,'pc1','Приложение отвечает на порту 8080',I('web_url','URL приложения с портом :8080'),port=8080,custom=True),
  Q(2,'srv2','MariaDB хранит данные постоянно, веб-сервис публикует порт 8080','compose',project=PROJECT,mode='persist',port=8080,db_service=DBSERVICE,web_service=WEBSERVICE,db_dir=I('db_datadir','Путь каталога данных внутри контейнера','/var/lib/mysql')),
  M(2,'pc1','Тестовая запись переживает перезапуск','Внесите различимую запись в учебное приложение, перезапустите контейнеры сами и покажите ту же запись с PC-1.'))
T('poks',24,'Сетевой каталог NFS /srv/shared',
  Q(1,'srv1','Сервер экспортирует /srv/shared','export',path='/srv/shared'),
  Q(1,'pc1','Клиент использует данный экспорт','nfs',path=I('mount_dir','Точка монтирования NFS на PC-1')),
  Q(2,'pc1','Найдено автоматическое подключение NFS','nfs',path=I('mount_dir','Точка монтирования NFS на PC-1'),auto=True),
  Q(2,'pc1','Обычный пользователь может читать и писать внутри NFS','access',path=I('nfs_test_path','Тестовый файл или каталог внутри NFS'),write=True,nfs_mount=I('mount_dir','Точка монтирования NFS на PC-1')),
  M(2,'pc1','Файл реально прочитан и записан','Покажите запись в учебный файл и его чтение после автоподключения.'))
T('poks',25,'Обновление Debian и проверка Firefox ESR',
  PK(1,'pc1','Firefox ESR установлен после обновления','firefox-esr'),
  Q(1,'pc1','В истории Debian есть обновление пакетов','pkg_history'),
  M(1,'pc1','Firefox работает после обновления','Покажите Firefox ESR и доступ к внутреннему сайту после обновления.'),
  M(2,'pc1','Снимок PNetLab сделан до обновления','Покажите снимок с датой до обновления. Если приложение отказало, покажите восстановление. При штатном обновлении отменять его не требуется.'))
T('poks',26,'ClamAV, обновление сигнатур и карантин',
  B(1,'pc1','Команда ClamAV доступна','clamscan','clamdscan'),
  M(1,'pc1','Папка пользователя проверена','Покажите результат сканирования целевого каталога.'),
  Q(2,'pc1','В каталоге есть базы сигнатур','avbase',path=I('clam_db','Каталог баз ClamAV','/var/lib/clamav')),
  M(2,'pc1','Базы обновляются, карантин работает','Покажите действующий freshclam или задание обновления, каталог карантина и результат перемещения учебного тестового образца без удаления.'))
T('poks',27,'rsnapshot: /etc ежедневно, семь поколений',
  B(1,'srv1','rsnapshot доступен','rsnapshot'),
  Q(1,'srv1','Копия /etc находится в /var/backups/rsnapshot','rsnapshot',conf=I('rsnapshot_conf','Главный файл rsnapshot','/etc/rsnapshot.conf')),
  Q(2,'srv1','Настроено хранение семи поколений','rsnapshot',conf=I('rsnapshot_conf','Главный файл rsnapshot','/etc/rsnapshot.conf'),retention=True,level=I('snapshot_level','Имя уровня ежедневных копий','daily')),
  Q(2,'srv1','Расписание ежедневное','schedule',action='rsnapshot',level=I('snapshot_level','Имя уровня ежедневных копий','daily'),timer=O('timer','Имя .timer, если используется systemd')),
  Q(2,'srv1','Восстановленный файл совпадает с предыдущей копией','filepair',first=I('backup_file','Контрольный файл из предыдущего поколения'),second=I('restored','Файл, отдельно восстановленный из него')))
T('poks',28,'atop: 420 секунд; процессы Apache в htop',
  B(1,'srv1','atop доступен','atop'),
  Q(1,'srv1','Процесс записи atop настроен на 420 секунд','atop'),
  B(2,'srv1','htop установлен','htop'),
  S(2,'srv1','В системе есть процессы Apache',(),('apache2','httpd')),
  M(2,'srv1','Apache найден в htop','Покажите поиск или фильтр по процессам Apache в интерфейсе htop.'))
T('poks',29,'Веб-приложение на Apache, PHP и MariaDB',
  S(1,'srv1','Apache работает',AP,('apache2','httpd')),
  S(1,'srv1','MariaDB работает',('mariadb.service','mysql.service'),('mariadbd','mysqld')),
  W(1,'pc1','Открывается страница приложения',WEB,custom=True),
  Q(2,'srv1','В appdb есть импортированные таблицы','db',db='appdb',sock=DBSOCK,check='tables'),
  W(2,'pc1','На сайте видны данные подготовленного приложения',WEB,marker=I('app_record','Отличимый текст данных, которые выводятся из appdb')),
  M(2,'srv1','Схема соответствует database.sql','Покажите результат импорта и подключение приложения к appdb под отдельной записью.'))
T('poks',30,'Вход в CAMPUS.TEST и доверие к CA в Firefox ESR',
  PK(1,'pc1','Firefox ESR установлен','firefox-esr'),
  Q(1,'pc1','Доменный пользователь определяется через NSS','identity',user=I('domain_login','Имя доменной записи в NSS'),domain=True),
  M(1,'pc1','PC-1 вошёл в домен CAMPUS.TEST','Покажите активное присоединение к домену и вход под доменной записью.'),
  W(2,'pc1','Сайт доступен по TLS с правильным именем','https://web.campus.test',site='web.campus.test',https=True,ca=CA),
  M(2,'pc1','Корневой сертификат доверен Firefox ESR','Покажите https://web.campus.test в Firefox ESR без предупреждения и доверие к учебному CA.'))


THEORY = {'asos': {1: 'Объясните структуру каталога LDAP: DN, OU, записи пользователей и групп; для чего применяются '
             'ACL и репликация каталога.',
          2: 'Как Docker Compose описывает многосервисное приложение? Объясните назначение сети, '
             'именованного тома и проверки готовности сервиса.',
          3: 'Сравните SNMP, анализ потоков NetFlow/sFlow и захват пакетов. Для каких задач применяют каждый '
             'способ мониторинга сети?',
          4: 'Опишите основные компоненты CUPS и путь задания печати от клиентского приложения до очереди и '
             'устройства.',
          5: 'Что регистрируют журналы SSH и как Fail2ban использует повторяющиеся ошибки аутентификации для '
             'защиты сервера?',
          6: 'Объясните назначение пользовательских, групповых и служебных учётных записей Linux и принцип '
             'наименьших привилегий.',
          7: 'Объясните назначение inventory, playbook и модулей Ansible. Что означает идемпотентность при '
             'повторном запуске?',
          8: 'Раскройте порядок выдачи адреса DHCP-клиенту, понятия аренды, пула адресов и резервирования по '
             'MAC-адресу.',
          9: 'Объясните различие образа и контейнера Docker, назначение слоя образа, сети контейнеров и '
             'тома.',
          10: 'Сравните назначение NAP и IPsec. Объясните, как IPsec защищает трафик и чем отличаются '
              'транспортный и туннельный режимы.',
          11: 'Сравните NFS и Samba по протоколам, типичным клиентам и способу управления доступом к '
              'файловому ресурсу.',
          12: 'Опишите управление пакетами Debian: репозитории, зависимости и обновления безопасности. '
              'Почему перед обновлением сервера проверяют состояние служб?',
          13: 'Что такое дисковая квота? Объясните различие мягкого и жёсткого лимитов, а также '
              'пользовательской и групповой квоты.',
          14: 'Как веб-сервер обрабатывает HTTP-запрос и выбирает виртуальный хост? Назовите основные '
              'журналы Apache и их назначение.',
          15: 'Объясните назначение NTP и chrony, роль источника времени и влияние рассинхронизации часов на '
              'сетевые службы.',
          16: 'Раскройте модель AAA в RADIUS и опишите роли сервера, клиента RADIUS и источника учётных '
              'записей.',
          17: 'Объясните назначение TLS-сертификата, цепочки доверия и шифрования HTTPS. Чем обратный прокси '
              'отличается от прямого?',
          18: 'Сравните полную, инкрементальную и дифференциальную резервные копии по объёму, скорости '
              'создания и восстановлению.',
          19: 'Объясните назначение Pod, Deployment и Service в Kubernetes и связь реплик с доступностью '
              'приложения.',
          20: 'Опишите архитектуру Moodle и взаимодействие веб-сервера, PHP-кода и базы данных MariaDB при '
              'входе пользователя.',
          21: 'Сравните MariaDB и MySQL и объясните, как реляционная СУБД обеспечивает целостность данных и '
              'транзакции.',
          22: 'Объясните принцип работы stateful firewall и смысл политики «запрещено всё, что явно не '
              'разрешено».',
          23: 'Чем списки ACL отличаются от стандартных прав владельца, группы и остальных пользователей? '
              'Объясните наследование и маску ACL.',
          24: 'Какие показатели используют для мониторинга производительности сервера? Объясните смысл '
              'загрузки CPU, памяти, диска и load average.',
          25: 'Сравните GRE и IP-in-IP по инкапсуляции, поддержке типов трафика, накладным расходам и '
              'типичным ограничениям.',
          26: 'Объясните иерархию DNS, различие авторитетного и рекурсивного серверов и назначение записей '
              'A, CNAME, MX и PTR.',
          27: 'Сравните серверные дистрибутивы Debian и Ubuntu Server: как выбрать подходящий вариант с '
              'учётом стабильности, поддержки и назначения сервера?',
          28: 'Объясните понятия RPO и RTO, правило 3-2-1 и почему резервную копию необходимо проверять '
              'восстановлением.',
          29: 'Опишите роль контроллера домена Samba AD и взаимодействие DNS, Kerberos и LDAP при работе '
              'доменной учётной записи.',
          30: 'Сравните cron и systemd timers. Как устроены периодический запуск задачи, контроль её '
              'результата и журналирование?'},
 'poks': {1: 'Что предоставляет служба удалённых рабочих столов? Сравните удалённую сессию, удалённое '
             'управление отдельным компьютером и локальный вход.',
          2: 'Сравните удалённую командную сессию SSH и графический удалённый рабочий стол. Как ключевая '
             'аутентификация и ограничение прав снижают риск удалённого доступа?',
          3: 'Как клиент получает адрес по DHCP? Объясните назначение аренды, резервации, DNS-сервера и '
             'записи имени узла.',
          4: 'Какие проверки нужно выполнить после установки настольного приложения? Почему важно учитывать '
             'источник пакета, зависимости и учётную запись, под которой запускается программа?',
          5: 'Какие причины могут мешать приложению запускаться в Linux? Объясните, как различаются ошибки '
             'архитектуры, библиотек, прав доступа и пользовательского профиля.',
          6: 'Почему при переносе домашнего каталога важно учитывать UID, GID, права и дополнительные '
             'атрибуты? Чем перенос учётной записи отличается от переноса её файлов?',
          7: 'Что такое Inventory, playbook и идемпотентность в Ansible? Почему повторный запуск '
             'автоматизации не должен создавать новые дубликаты пользователей и настроек?',
          8: 'Чем RAID отличается от резервной копии? Сравните полное, инкрементное и дифференциальное '
             'копирование пользовательских данных.',
          9: 'Чем сетевой файловый ресурс отличается от домашнего каталога на клиенте? Для чего рабочему '
             'месту нужны CUPS и синхронизация времени?',
          10: 'Чем защита конечной точки отличается от фильтрации трафика на маршрутизаторе? Какие события '
              'должны попадать в журнал безопасности рабочей станции?',
          11: 'Объясните принцип наименьших привилегий. Сравните обычные права Linux, ACL и профили AppArmor '
              'или SELinux как средства ограничения доступа.',
          12: 'Как Ansible использует Inventory и удалённый доступ для настройки рабочего места? Что '
              'означает идемпотентная установка приложения?',
          13: 'Какие показатели помогают оценить состояние клиентского компьютера? Как связать высокую '
              'загрузку ресурса с конкретным приложением?',
          14: 'Чем Zero Touch Installation отличается от установки, требующей ручного ввода основных '
              'параметров? Какие данные должны быть подготовлены до запуска такой установки?',
          15: 'Какие проверки подтверждают готовность клиентского компьютера к работе в организации? Как '
              'связаны адресация, учётная запись, приложение, сертификат и инвентарная запись?',
          16: 'Опишите последовательность сетевой загрузки клиента. Для чего в PXE-среде нужны DHCP, TFTP и '
              'источник загрузочных файлов?',
          17: 'Объясните различие образа и контейнера. Для чего контейнерному приложению нужны сеть, '
              'постоянное хранилище и проверка готовности?',
          18: 'Зачем организации разделяют обновления на тестовую и рабочую группы? Что нужно проверить до '
              'установки обновления и как планируют возврат?',
          19: 'Объясните различия ISO-образа установочного носителя, образа виртуального диска и эталонного '
              'образа системы. Какие сведения важно зафиксировать при подготовке эталона?',
          20: 'Как связаны центр сертификации, сертификат веб-сервера и доверенное хранилище клиента? Какие '
              'причины могут вызвать предупреждение HTTPS?',
          21: 'Какие сведения входят в инвентарную запись компьютера? Объясните, зачем администратору '
              'получать данные о системе автоматически и сохранять их по каждому узлу.',
          22: 'Сравните прямое подключение к веб-сайту, прямой прокси и обратный прокси. Где пользователь '
              'вводит данные при веб-аутентификации?',
          23: 'Сравните статическую и динамическую маршрутизацию. Что такое соседство OSPF, метрика и '
              'сходимость маршрутов?',
          24: 'Объясните инкапсуляцию GRE и различие внешнего и внутреннего пакета. Обеспечивает ли GRE '
              'шифрование передаваемых данных?',
          25: 'Что называют виртуализацией пользовательского состояния? Чем централизованный домашний '
              'каталог отличается от переноса файлов вручную между компьютерами?',
          26: 'Какие этапы включает жизненный цикл приложения на рабочем месте? Что следует учитывать при '
              'установке, обновлении, удалении и возврате к предыдущей версии?',
          27: 'Для чего применяют виртуальные коммутаторы и VLAN? Чем разделение широковещательных доменов '
              'помогает управлять доступом между рабочими местами?',
          28: 'Чем импорт доменных пользователей отличается от создания локальных учётных записей? Какие '
              'службы и параметры клиента необходимы для доменного входа?',
          29: 'Опишите этапы жизненного цикла компьютера и сравните ручную установку, развертывание из '
              'образа, сетевую загрузку и автоматизированную настройку. Какие сведения нужно собрать до '
              'выбора метода?',
          30: 'Как шифрование LUKS защищает данные на выключенном устройстве? Чем ключ восстановления '
              'отличается от пароля входа пользователя?'}}


# Точка входа и отчёты
try:
    REPORT_TZ=ZoneInfo('Asia/Krasnoyarsk')
except ZoneInfoNotFoundError:
    REPORT_TZ=timezone.utc

SOURCE_INFO={'asos':'МДК 02.01, 9САД-2.24: редакция билетов с правками № 12, 15 и 18',
             'poks':'МДК 02.02, 9САД-1.24: редакция билетов после сверки с единым бланком'}


def now(): return datetime.now(REPORT_TZ)


def subject_type(s):
    aliases={'asos':'asos','асос':'asos','02.01':'asos','poks':'poks','покс':'poks','02.02':'poks'}
    try: return aliases[s.strip().casefold()]
    except KeyError as e: raise argparse.ArgumentTypeError('Введите asos / АСОС / 02.01 либо poks / ПОКС / 02.02') from e


def int_range(s):
    try: n=int(s)
    except ValueError as e: raise argparse.ArgumentTypeError('Введите номер от 1 до 30') from e
    if not 1<=n<=30: raise argparse.ArgumentTypeError('Введите номер от 1 до 30')
    return n


def params_in(check):
    for arg in check.args.values():
        if isinstance(arg,Param): yield arg
        if isinstance(arg,tuple): yield from (x for x in arg if isinstance(x,Param))


def row_id(check,idx): return check.stage+'.'+str(idx+1).zfill(2)


def get_theory(subject,n): return THEORY[subject][n]


def menu(prompt, options, parse=None):
    numbers={str(i):key for i,(key,_) in enumerate(options,1)}
    keys={key for key,_ in options}
    for i,(_,label) in enumerate(options,1): print(f'  {i}. {label}')
    while True:
        val=ask(prompt+' (Enter — выход): ')
        if not val: return None
        if val in numbers: return numbers[val]
        try: key=parse(val) if parse else val.casefold()
        except argparse.ArgumentTypeError: key=None
        if key in keys: return key
        print('Укажите номер из списка.')


def host_aliases(ctx):
    """Only explicit lab host names, never enumerate neighbors or try subnets."""
    records={}
    try: content=read_text('/etc/hosts',180000)
    except (OSError,Pending): return records
    for line in content.splitlines():
        bits=line.split('#',1)[0].split()
        if len(bits)<2: continue
        try: ip=addr(bits[0])
        except Pending: continue
        if not lab_ip(ip) or ipaddress.ip_address(ip).is_loopback: continue
        for item in bits[1:]:
            name=re.sub(r'[-_]','',item.split('.')[0].lower())
            records.setdefault(name,set()).add(ip)
    return records


def history_lines():
    """Only this account; bounded tails. The optional pipe also sees unflushed Bash history."""
    for name in ('.bash_history','.zsh_history'):
        path=Path.home()/name
        try:
            st=path.lstat()
            if (not stat.S_ISREG(st.st_mode) or st.st_uid!=os.geteuid()
                    or st.st_mtime<now().timestamp()-86400): continue
            with path.open('rb') as f:
                f.seek(max(0,st.st_size-96000))
                if f.tell(): f.readline(96000)
                yield from f.read(96000).decode('utf8','replace').splitlines()[-400:]
        except OSError: continue
    if os.environ.get('EXAM_BASH_PIPE')=='1':
        try:
            if stat.S_ISFIFO(os.fstat(3).st_mode):
                with os.fdopen(3,'rb') as pipe:
                    yield from pipe.read(96000).decode('utf8','replace').splitlines()[-400:]
        except OSError: pass


def history_hints(ctx):
    """Parse a few literal arguments, never keep shell lines, credentials or command output."""
    if 'hints' in ctx.cache: return ctx.cache['hints']
    hints={}
    def add(key,value):
        hints.setdefault(key,set()).add(value)
    def peer(raw):
        ip=remote_ip(ctx,raw)
        return ip if ip and any(ipaddress.ip_address(ip) in net for net in PRIVATE_NETS[:3]) else ''
    for raw in history_lines():
        if len(raw)>500: continue
        line=re.sub(r'^(?:: \d+:\d+;|\s*\d+\s+)?\s*(?:sudo\s+)?(?:/usr/(?:s?bin)/)?','',raw)
        if not re.fullmatch(r'[\w\s.@:/=,+-]+',line,re.ASCII): continue
        parts=line.split()
        if not parts: continue
        cmd,*args=parts
        try:
            if cmd in ('ssh','sftp','ssh-copy-id'):
                port=22
                while args and args[0].startswith('-'):
                    opt=args.pop(0)
                    if opt in ('-p','-P'): port=portnum(args.pop(0))
                    elif re.fullmatch(r'-[pP]\d+',opt): port=portnum(opt[2:])
                    elif opt in ('-i','-l'): args.pop(0)
                    elif not re.fullmatch(r'-[46vqT]+',opt): raise ValueError
                if len(args)==1 and (ip:=peer(args[0].split('@')[-1])):
                    add('ssh',(ip,port))
            elif cmd in ('curl','wget') and args and all(re.fullmatch(r'-[sSIfLq]+',x) for x in args[:-1]):
                u,h,p=parse_url(args[-1])
                if peer(h) and u.path in ('','/'):
                    add(u.scheme,u.scheme+'://'+hostport(h,p)+'/')
            elif cmd in ('dig','nslookup','host'):
                server=next((v[1:] for v in args if v.startswith('@')),'') if cmd=='dig' else (args[-1] if len(args)==2 else '')
                if peer(server): add('dns',peer(server))
            elif cmd in ('mysql','mariadb'):
                m=re.search(r'(?:^|\s)(?:-h\s*|--host=)([\d.]+)(?=\s|$)',line)
                port=re.search(r'(?:^|\s)(?:-P\s*|--port=)(\d+)(?=\s|$)',line)
                if m and peer(m[1]): add('sql',(peer(m[1]),portnum(port[1]) if port else 3306))
            elif cmd in ('useradd','adduser') and args and re.fullmatch(r'[a-z_][\w-]{0,31}',args[-1]):
                if all(opt in ('-m','--create-home','--disabled-password') for opt in args[:-1]):
                    add('user',args[-1])
            elif cmd in ('setquota','edquota','quota'):
                m=re.match(r'(?:setquota|edquota|quota)\s+-([ug])\s+([a-z_][\w-]{0,31})(?:\s|$)',line)
                if m: add('quota',(m[2],'user' if m[1]=='u' else 'group'))
            elif cmd in ('setfacl','getfacl','mkdir','chmod','chgrp','chown') and args:
                d=args[-1]
                if re.fullmatch(r'/(?:srv|home|opt|mnt|var/www)/[\w./-]+',d) and '..' not in d:
                    directory=Path(d).resolve()
                    if str(directory)==d.rstrip('/') and directory.is_dir():
                        add('acl' if cmd.endswith('facl') else 'dirs',str(directory))
            elif cmd in ('apt','apt-get') and 'install' in args:
                pkgs=tuple(approved_package(v) for v in args[args.index('install')+1:] if v not in ('-y','--yes'))
                if len(set(pkgs))==len(pkgs)==3: add('packages',pkgs)
            elif cmd=='ansible-playbook':
                m=re.fullmatch(r'ansible-playbook\s+-i\s+([\w./-]+)\s+([\w./-]+\.ya?ml)',line)
                if m and '..' not in line:
                    for base in (Path.cwd(),Path.home(),Path.home()/'ansible',Path('/etc/ansible')):
                        paths=[(base/v).resolve() for v in m.groups()]
                        if all(any(d.is_relative_to(r) for r in (Path.cwd(),Path.home(),Path('/etc/ansible'))) and d.is_file() for d in paths):
                            add('ansible',tuple(map(str,paths)))
        except (Pending,ValueError,IndexError,OSError,RuntimeError): continue
    ctx.cache['hints']={k:unique(v) for k,v in hints.items() if len(v)==1}
    return ctx.cache['hints']


def recent_local_user(ctx,node):
    events,_=recent_events(ctx,'accounts',programs=('useradd','adduser'),files=('/var/log/auth.log','/var/log/syslog'))
    names=set()
    for e in events:
        m=re.search(r'(?:^|useradd\[\d+\]:\s+)new user: name=([a-z_][\w-]{0,31}), UID=(\d+),',e.message)
        if m and 1000<=int(m[2])<65534: names.add(m[1])
    login=unique(names) if names else history_hints(ctx).get('user')
    if login:
        ctx.suggest(node+'_user',login,'журнал useradd' if names else 'подсказка из history')


def infer_parameters(ctx,keys,aliases):
    hints=history_hints(ctx)
    source='подсказка из history'
    if 'inventory' in keys and 'ansible' in hints and not ctx.get('inventory'):
        inv,play=hints['ansible']
        ctx.suggest('inventory',inv,source)
        ctx.suggest('playbook',play,source)
    if 'package1' in keys and 'packages' in hints:
        for i,pkg in enumerate(hints['packages'],1):
            ctx.suggest('package'+str(i),pkg,source)
    if 'quota_name' in keys:
        quota=hints.get('quota')
        if not quota:
            # One quota with both limits set; verify via quota / xfs_quota on the correct mount.
            limits=set()
            for flag,scope in [('-au','user'),('-ag','group')]:
                try: rows=output('repquota',flag,timeout=2).splitlines()
                except Pending: continue
                for line in rows:
                    m=re.match(r'^([a-z_][\w.-]{0,31})\s+[-+]{2}\s+\d+\s+(\d+)\s+(\d+)\b',line)
                    if m and 0<int(m[2])<int(m[3]): limits.add((m[1],scope))
            quota=unique(limits)
        if quota:
            ctx.suggest('quota_name',quota[0],source if 'quota' in hints else 'repquota')
            ctx.suggest('quota_type',quota[1],source if 'quota' in hints else 'repquota')
    if 'data_dir' in keys:
        directory=hints.get('acl') if ctx.ticket==('asos',5) else ''
        ctx.suggest('data_dir',directory or hints.get('dirs'),source)
        if not ctx.get('data_dir') and ctx.get('quota_type')=='user' and ctx.get('quota_name'):
            d=Path('/home')/ctx.get('quota_name')
            if d.parent==Path('/home') and not d.is_symlink() and d.is_dir():
                ctx.suggest('data_dir',d,'домашний каталог пользователя с квотой')
        if ctx.get('data_dir') and 'reader' in keys:
            try: acl=output('getfacl','-cp','--',ctx.get('data_dir'),timeout=2)
            except Pending: acl=''
            users=re.findall(r'(?m)^user:([\w.-]+):([rwx-]{3})(?:\s+#effective:([rwx-]{3}))?',acl)
            for key,perm in [('reader','r-'),('writer','rw')]:
                ctx.suggest(key,unique(u for u,p,e in users if (e or p).startswith(perm)),'getfacl: права на каталог')
    if 'db_host' in keys and 'sql' in hints:
        ip,p=hints['sql']
        if not aliases.get('db_host') or ip in aliases['db_host']:
            ctx.suggest('db_host',ip,source)
            if ip==ctx.get('db_host'): ctx.suggest('db_port',p,source)
    if 'dns' in keys and 'dns' in hints:
        ctx.suggest('dns',hints['dns'],source)
    if ('web_url' in keys or 'monitor_url' in keys) and ctx.ticket!=('asos',27):
        url=hints.get('http') or hints.get('https')
        if url and (ctx.ticket!=('poks',23) or parse_url(url)[2]==8080):
            ctx.suggest('monitor_url' if 'monitor_url' in keys else 'web_url',url,source)
        if 'https_url' in keys: ctx.suggest('https_url',hints.get('https'),source)


def ssh_targets(ctx):
    """Only literal addresses from simple client profiles. Never run ssh config/Match exec."""
    result=set()
    try: body=read_text(Path.home()/'.ssh/config',120000)
    except (OSError,Pending): return result
    for block in re.split(r'(?im)^(?=(?:[ \t]*)(?:Host|Match)[ \t=])',body):
        lines=[s.split('#',1)[0].strip() for s in block.strip().splitlines()]
        if not lines or not re.fullmatch(r'(?i)host[\s=]+[\w.-]+',lines[0]): continue
        fields={}
        for line in lines[1:]:
            m=re.fullmatch(r'([\w]+)[\s=]+([^ \t]+)',line)
            if m: fields.setdefault(m[1].lower(),m[2].strip('"'))
        if {'proxycommand','proxyjump','include'}&fields.keys(): continue
        peer=remote_ip(ctx,fields.get('hostname',''))
        if not peer: continue
        try: result.add((peer,portnum(fields.get('port','22'))))
        except Pending: continue
    return result


def recorded_ssh_host(ctx):
    # Only literal lab IPs. Hashed hostnames and key material are ignored.
    try: lines=read_text(Path.home()/'.ssh/known_hosts',100000,tail=True).splitlines()
    except (OSError,Pending): return None
    peers=set()
    for line in lines:
        parts=line.split()
        if len(parts)<3: continue
        m=re.fullmatch(r'(?:\[([\d.]+)\]:(\d{1,5})|([\d.]+))',parts[0])
        if m and (ip:=remote_ip(ctx,m[1] or m[3])) and not ip.startswith('169.254.'):
            try: peers.add((ip,portnum(m[2] or 22)))
            except Pending: continue
    return unique(peers)


def discover_ssh(ctx, key, aliases):
    incoming,outgoing,ports=ssh_connections(ctx)
    logins,_=ssh_logins(ctx)
    paired=[s for s in logins if s.accepted and any(s.peer==peer and s.port==src for _,_,peer,src in incoming)]
    active=unique(outgoing)
    known=ctx.get(key)
    if not known and active:
        ctx.suggest(key,active[0],'открытое исходящее соединение ssh')
    if not outgoing and not incoming and not any(s.accepted for s in logins) and not ctx.get(key) and ctx.ticket in (('asos',1),('asos',25)):
        profile=unique(ssh_targets(ctx))
        if profile and not aliases:
            ctx.suggest(key,profile[0],'единственный адрес в ~/.ssh/config')
            ctx.suggest('ssh_port',profile[1],'профиль клиента SSH')
    if active and ctx.get(key)==active[0]:
        ctx.suggest('ssh_port',active[1],'открытое соединение ssh')
    if not outgoing and not incoming and not any(s.accepted for s in logins):
        hinted=history_hints(ctx).get('ssh')
        if hinted and (not aliases or hinted[0] in aliases) and ctx.ticket in (
                ('asos',1),('asos',25),('asos',19),('poks',14),('poks',18)):
            if ctx.ticket not in (('poks',14),('poks',18)) or hinted[1]==2222:
                ctx.suggest(key,hinted[0],'подсказка из history')
                if ctx.get(key)==hinted[0]: ctx.suggest('ssh_port',hinted[1],'подсказка из history')
    if not outgoing and not incoming and not logins and not aliases and not ctx.get(key) and ctx.ticket in (('asos',1),('asos',25)):
        known_host=recorded_ssh_host(ctx)
        if known_host:
            ctx.suggest(key,known_host[0],'единственный адрес в known_hosts')
            ctx.suggest('ssh_port',known_host[1],'known_hosts')
    peer=unique(s.peer for s in paired) or unique(s.peer for s in logins if s.accepted)
    ctx.suggest('client_ip',peer,'адрес входа из журнала SSH')
    peer=ctx.get('client_ip')
    if peer:
        ctx.suggest('ssh_user',unique(s.user for s in logins if s.peer==peer and s.accepted and s.user!='root'),
                    'имя из журнала SSH')
    return incoming,outgoing,ports


def configured_resolver(ctx):
    for path in ('/run/systemd/resolve/resolv.conf','/etc/resolv.conf'):
        try: data=read_text(path,48000)
        except (OSError,Pending): continue
        ips={remote_ip(ctx,v) for v in re.findall(r'(?m)^[ \t]*nameserver\s+(\S+)',data)}-{''}
        if ips: return unique(ips),path
    return '',''


def nfs_share():
    data=as_json(output('findmnt','-l','--json','-t','nfs,nfs4','-o','TARGET,SOURCE',timeout=2))
    return unique(m['target'] for m in data.get('filesystems',[]) if m.get('source','').endswith(':/srv/shared'))


def local_role(ctx,checks,roles,aliases):
    # No guesses about admin/limited clients, PC numbers or routers based on success.
    candidates={}
    for name,ips in aliases.items():
        if ips & local_ips(ctx):
            role,_=detect_role(roles,name)
            if role in roles: candidates[role]='по своему адресу и имени в /etc/hosts'
    if len(candidates)==1: return next(iter(candidates.items()))
    if ctx.get('mount_dir') and 'pc1' in roles: candidates['pc1']='по монтированию /srv/shared'
    try: procs={name for name,_ in running_processes()}
    except OSError: procs=set()
    for c in checks:
        if c.role not in roles: continue
        names={
           'db':('mysqld','mariadbd'),'compose':('dockerd',),'dhcp_server':('dhcpd','dnsmasq','kea-dhcp4'),
           'fail2ban':('fail2ban-server',),'samba_ou':('samba',),'export':('nfsd','rpc.mountd'),
           'service':c.args.get('procs',()),'ipsec':('charon','charon-systemd')
        }.get(c.probe,())
        common=procs.intersection(names)
        if common: candidates[c.role]='по процессу '+sorted(common)[0]
    if len(candidates)==1: return next(iter(candidates.items()))
    return 'unknown',''


def discover_ansible(ctx):
    """Look in standard project locations without evaluating playbooks or inventories."""
    for directory in dict.fromkeys((Path.cwd(),Path.home()/'ansible',Path('/etc/ansible'),Path.home())):
        for key,names in (
            ('inventory',('inventory','inventory.ini','inventory.yaml','inventory.yml','hosts.ini','hosts')),
            ('playbook',('playbook.yml','playbook.yaml','site.yml','site.yaml')),
            ('ansible_log',('ansible.log','recap.txt','play-recap.log'))):
            if ctx.get(key): continue
            paths=[d for name in names if (d:=directory/name).is_file() or key=='inventory' and d.is_dir()]
            if len(paths)==1: ctx.suggest(key,paths[0],'файлы Ansible')
    if not ctx.get('ansible_log') and Path('/var/log/ansible.log').is_file():
        ctx.suggest('ansible_log','/var/log/ansible.log','журнал Ansible')
    if ctx.get('inventory'):
        try: lines=read_text(ctx.get('inventory'),180000).splitlines()
        except (Pending,OSError): return
        addresses=set()
        for line in lines:
            m=re.search(r'(?:^\s*|\bansible_host\s*[:=]\s*)([0-9.]+)(?:$|\s)',line.split('#',1)[0])
            if m and (ip:=remote_ip(ctx,m[1])): addresses.add(ip)
        ctx.suggest('server',unique(addresses),'единственный IP в inventory')


def additional_defaults(ctx,keys,node,aliases):
    # Only use endpoints explicitly recorded in local configuration or a live connection.
    clock='srv1' if ctx.ticket==('poks',7) else 'time_source'
    if clock in keys and not ctx.get(clock):
        try:
            rows=output('chronyc','-n','sources',timeout=2).splitlines()
            sources=[s[1] for line in rows if len(s:=line.split())>1 and s[0] in ('^*','=*') and remote_ip(ctx,s[1])]
            ctx.suggest(clock,unique(sources),'выбранный источник chrony')
        except Pending: pass
    if 'web_package' in keys:
        choices={p for p in ('nginx','apache2') if binary(p)}
        ctx.suggest('web_package',unique(choices),'установленный веб-сервер')
    if 'domain_login' in keys and os.getuid()!=0:
        try: ctx.suggest('domain_login',output('id','-un').strip(),'пользователь сессии')
        except Pending: pass
    if 'users_csv' in keys:
        ctx.suggest('users_csv',unique(str(p) for p in [Path.cwd()/'users.csv',Path.home()/'users.csv',
                     Path('/opt/users.csv'),Path('/srv/users.csv')] if p.is_file()),'файл импорта')
    if 'capture' in keys or 'print_pdf' in keys:
        home=Path.home()
        for key,pattern,roots in [('capture','*.pcap*',[home,home/'Downloads',Path.cwd()]),
                                  ('print_pdf','*.pdf',[home/'PDF',home/'Documents'])]:
            if key in keys:
                matches=[str(p) for d in roots for p in d.glob(pattern) if p.is_file() and not p.is_symlink()]
                ctx.suggest(key,unique(matches),'единственный подходящий файл')
    if ctx.ticket==('asos',27):
        endpoints={(ip,p) for name,proto,ip,p in listening(ctx)
                   if name in ('apache2','nginx','httpd') and proto=='tcp' and p in (80,8080)}
        endpoint=unique(endpoints)
        if endpoint:
            ip,p=endpoint
            ip={'0.0.0.0':'127.0.0.1','::':'::1'}.get(ip,ip)
            ctx.suggest('web_url','http://'+hostport(ip,p)+'/','локальный веб-сервер')
    if node in ('client','pc1','unknown') and 'web_url' in keys and not ctx.get('web_url'):
        names={('asos',14):('srv2','proxy'),('asos',17):('srv1',),('poks',23):('srv2',),
               ('poks',17):('pc2',)}.get(ctx.ticket,('web','srv1','server','srv'))
        ips={v for name in names for v in aliases.get(name,()) if remote_ip(ctx,v)}
        if unique(ips) and ctx.ticket not in (('asos',9),('asos',20)):
            port=8080 if ctx.ticket==('poks',23) else 80
            ctx.suggest('web_url','http://'+hostport(unique(ips),port)+'/','/etc/hosts, пробный URL')
    if ctx.ticket==('asos',14) and ctx.get('web_url').startswith('http://'):
        ctx.suggest('https_url','https://'+ctx.get('web_url')[7:],'адрес прокси')


def discover(ctx,checks,roles,node,role_info,explicit_role):
    aliases=host_aliases(ctx)
    keys={p.key for c in checks for p in params_in(c)}
    if 'mount_dir' in keys and not ctx.get('mount_dir'):
        try:
            ctx.suggest('mount_dir',nfs_share(),'findmnt: экспорт /srv/shared')
            ctx.suggest('nfs_test_path',ctx.get('mount_dir'),'корень ресурса NFS')
        except (OSError,Pending,KeyError,TypeError): pass
    if not explicit_role and node=='unknown':
        saved=saved_hostname()
        if saved:
            saved_role,_=detect_role(roles,saved)
            if saved_role!='unknown': node,role_info=saved_role,'по /etc/hostname'
    server_names={'server':('server','srv','srv1','server1'),'srv1':('srv1','server1'),
                  'srv2':('srv2','server2'),'db_host':('db','mariadb','srv1','server1')}
    targets={}
    for key,names in server_names.items():
        ips={v for name in names for v in aliases.get(name,()) if remote_ip(ctx,v)}
        targets[key]=ips
    if 'client_mac' in keys: dhcp_hints(ctx)
    if keys & {'server','srv1','dns','web_url','db_host','monitor_url','inventory','quota_name','package1','data_dir'}:
        infer_parameters(ctx,keys,targets)
    if 'dns' in keys and not ctx.get('dns'):
        ip,src=configured_resolver(ctx)
        ctx.suggest('dns',ip,src)
    if 'inventory' in keys: discover_ansible(ctx)
    is_ssh=any(c.probe in ('sshd','ssh_history') or c.probe=='tcp' and c.args.get('ssh') for c in checks)
    if is_ssh:
        key='server' if 'server' in keys else 'srv1'
        incoming,outgoing,ports=discover_ssh(ctx,key,targets[key])
        generic=ctx.ticket in (('asos',1),('asos',25))
        if not explicit_role and generic and 'server' not in ctx.values and {'client','srv'}<=set(roles):
            if (incoming or any(s.accepted for s in ssh_logins(ctx)[0])) and not outgoing:
                node,role_info='srv','по входящему сеансу или журналу SSH'
            elif outgoing and not incoming:
                node,role_info='client','по исходящему сеансу SSH'
        if not explicit_role and ctx.ticket in (('poks',14),('poks',18)) and node=='unknown':
            if 2222 in ports or any(x[1]==2222 for x in incoming):
                node,role_info='srv1','по слушающему sshd'
            elif ctx.get('srv1') or unique(targets['srv1']):
                node,role_info='pc1','по адресу SSH-сервера'
        if not explicit_role and generic and node=='unknown' and {'client','srv'}<=set(roles):
            target=ctx.get('server')
            approved=target and remote_ip(ctx,target)
            if (approved and ('server' in ctx.values or not incoming)) or (outgoing and not incoming):
                node,role_info='client','по адресу SSH-сервера или исходящему сеансу'
            elif incoming or ports or any(s.accepted for s in ssh_logins(ctx)[0]):
                node,role_info='srv','по входящему сеансу, журналу или слушающему sshd'
            elif unique(targets['server']):
                node,role_info='client','по записи сервера в /etc/hosts'
        if node in ('srv','srv1') or node=='unknown':
            ctx.suggest('ssh_port',unique(x[1] for x in incoming) or unique(ports),'сокеты sshd')
            if ports: ctx.notes.append('sshd слушает TCP: '+', '.join(map(str,sorted(ports)))+'.')
            ctx.notes.append(ssh_summary(ctx))
        elif node in ('client','pc1','control') and outgoing:
            ctx.notes.append('Открытых исходящих соединений ssh с учебными узлами: '+str(len(outgoing))+'.')
    for key,ips in targets.items():
        if key in keys: ctx.suggest(key,unique(ips),'/etc/hosts')
    if not explicit_role and node=='unknown' and ctx.ticket in (('poks',13),('asos',3)):
        if ctx.get('client_mac'):
            node,role_info=('rtr1' if 'rtr1' in roles else 'srv'),'по резервации или журналу выдачи DHCP'
        else:
            try: lease=probe_dhcp(ctx)
            except (Pending,OSError): lease=None
            if lease and lease.status=='ok':
                node,role_info=('pc1' if 'pc1' in roles else 'client'),'по динамической аренде'
    if not explicit_role and node=='unknown':
        node,role_info=local_role(ctx,checks,roles,aliases)
        if node=='unknown' and ctx.ticket in (('asos',2),('asos',3),('asos',15),('asos',18),('poks',4),('poks',23),('poks',29)):
            if (ctx.ticket==('asos',2) and ctx.get('dns') or ctx.get('web_url') or ctx.get('db_host')):
                node,role_info=('client' if 'client' in roles else 'pc1'),'по параметрам обращения к серверу'
    if node=='unknown' and not explicit_role:
        web_roles={c.role for c in checks if c.probe=='http'}
        if ctx.get('web_url') and len(web_roles)==1 and web_roles<=set(roles):
            node,role_info=unique(web_roles),'по обращению к веб-серверу'
        elif ctx.get('dns') and 'client' in roles and ctx.ticket in (('asos',6),('asos',29)):
            node,role_info='client','по настройкам DNS'
    if node=='client' and ctx.ticket==('asos',1) and not ctx.get('server'):
        ctx.suggest('server',ctx.get('server_ip'),'IP из схемы задания')
    if node in ('client','pc1','pc2','admin','limited','control') and 'web_url' in keys:
        choices={('poks',4):'srv1',('poks',17):'srv2_pc',('poks',23):'srv2',('poks',29):'srv1'}
        dest=choices.get(ctx.ticket,'server')
        if dest=='srv2_pc': ips={v for v in aliases.get('pc2',()) if remote_ip(ctx,v)}
        else: ips=targets[dest]
        host=ctx.get(dest) or unique(ips)
        if host and remote_ip(ctx,host) and ctx.ticket in set(choices)|{('asos',9),('asos',19),('asos',20)}:
            port=8080 if ctx.ticket==('poks',23) else 80
            ctx.suggest('web_url','http://'+hostport(host,port)+'/','адрес узла и порт задания')
    if ctx.ticket==('poks',8) and node in ('pc1','pc2'): recent_local_user(ctx,node)
    if ctx.ticket==('asos',2) and node=='srv' and 'dns' not in ctx.values:
        # Query this BIND server directly; client resolver behaviour stays a separate check.
        bound={ip for name,proto,ip,p in listening(ctx) if name=='named' and p==53 and proto=='udp' and lab_ip(ip)}
        if bound:
            ip=sorted(bound,key=lambda x:(':' in x,ipaddress.ip_address(x).is_loopback,x))[0]
            ctx.auto['dns']=(ip,'сокет BIND на сервере')
            ctx.cache['local_bind']=True
    try: additional_defaults(ctx,keys,node,aliases)
    except (OSError,ValueError,Pending): pass
    return node,role_info


def detect_role(roles,hostname):
    name=re.sub(r'[-_]','',hostname.split('.',1)[0].casefold())
    name=re.sub(r'^(srv|server|pc|client|router|rtr|edge|fw|workstation|ws)0+([1-9])$',r'\1\2',name)
    aliases={'server':'srv','server1':'srv1','server2':'srv2','pc':'client',
             'workstation':'client','ws':'client','workstation1':'pc1','workstation2':'pc2',
             'ws1':'pc1','ws2':'pc2','cli':'client','cli1':'pc1','cli2':'pc2',
             'client1':'pc1','client2':'pc2','router1':'rtr1','router2':'rtr2',
             'router3':'rtr3','firewall1':'fw1','ctrl':'control','controller':'control'}
    name=aliases.get(name,name)
    if name in roles: return name,'по имени ВМ'
    generic={'srv1':'srv','srv2':'srv','pc1':'client','pc2':'client'}.get(name)
    if generic in roles:
        # A numbered peer's name must not select the generic peer's role.
        groups={'srv':{'srv1','srv2'},'client':{'pc1','pc2'}}
        if not groups[generic].intersection(roles): return generic,'по имени ВМ'
    if len(roles)==1:
        return roles[0],'единственная роль в выбранных этапах'
    return 'unknown',''


def print_plan(subject,n):
    title,checks=PLANS[subject,n]
    print(f'{SUBJECTS[subject]}, билет № {n:02d}: {title}\n')
    print('Теория: '+get_theory(subject,n))
    ps={}
    for stage in ('1','2'):
        print(f'\nЭтап {stage}: '+('базовый' if stage=='1' else 'повышенный'))
        for idx,c in enumerate(checks):
            if c.stage!=stage: continue
            print(f'  {row_id(c,idx)} [{ROLES[c.role]}] {c.title}' + (' (показ студентом)' if c.probe in DEMO_PROBES else ''))
            if c.proof: print('       '+c.proof)
            for p in params_in(c): ps.setdefault(p.key,p)
    if ps:
        print('\nПараметры, если нужно указать их заранее:')
        for p in ps.values(): print(f'  --set {p.key}=…  {p.label}'+(f' (по умолчанию: {p.default})' if p.default else ''))


def report_counts(rows):
    total=sum(r['status']!='skipped' for r in rows)
    ok=sum(r['status'] in GOOD for r in rows)
    failed=sum(r['status'] in BAD for r in rows)
    return f'подтверждено {ok} из {total}, не прошли {failed}, не проверены {total-ok-failed}'


def make_report(subject,ticket,student,node,rows,theory=None):
    title,_=PLANS[subject,ticket]
    return {'version':VERSION,'time':now().isoformat(timespec='seconds'),'subject':subject,'ticket':ticket,
            'title':title,'source':SOURCE_INFO[subject], 'node':node,'student':student,
            'rows':rows,'theory':theory}


def report_text(doc):
    rows=doc['rows']; n=doc['ticket']
    node=doc['node']
    role=ROLES.get(node,'не определена' if node=='unknown' else node)
    if doc.get('role_info'): role+=' ('+doc['role_info']+')'
    head=['ОТЧЁТ О ПРОВЕРКЕ • '+VERSION,f'{SUBJECTS[doc["subject"]]}, билет № {n:02d}',doc['title'],
          'Время: '+doc['time']]
    if doc.get('hostname'): head+=['Имя ВМ: '+doc['hostname']]
    head+=['Роль: '+role]
    if node=='unknown':
        head.append('Автоматически определить роль не удалось. Наблюдения ниже не считаются ошибками студента.')
    for note in doc.get('observations',[]): head.append('  • '+clean(note,480))
    if doc.get('student'): head+=['Студент или номер работы: '+doc['student']]
    head+=['Основание: '+doc['source'], '', 'Теория: '+get_theory(doc['subject'],n)]
    if doc.get('theory'):
        x=doc['theory'];head+=['Запись преподавателя: '+LABELS[x['status']]+'. '+x['note']]
    head+=['','Практическая часть']
    for stage in ('1','2'):
        items=[r for r in rows if r['stage']==stage]
        name='базовый' if stage=='1' else 'усложнённый'
        state=report_counts(items) if any(r['status']!='skipped' for r in items) else 'не проверялся'
        head+=['',f'Этап {stage} ({name}): {state}.']
        for x in items:
            if x['status']=='skipped': continue
            label='СОПОСТАВЛЕНО' if x.get('compared') else LABELS[x['status']]
            origin=(' / '+x['origin']) if x.get('origin') else ''
            head.append(f'  {x["id"]} {label} [{ROLES[x["role"]]}{origin}]: {x["title"]}')
            head.append('     '+x['note'])
            if x['status'] not in GOOD:
                for cmd in x.get('commands',[]):
                    head.append('     $ '+cmd)
                if x.get('expected'): head.append('     Ожидается: '+x['expected'])
    available=[r for r in rows if r['status'] not in ('other','skipped')]
    if any(r['status']=='other' for r in rows):
        head+=['','На этой ВМ: '+(report_counts(available) if available else 'нет доступных проверок')+'.']
    head+=['','Итог: '+report_counts(rows)+'.',
           (f'Из подтверждённых: автоматически {sum(r["status"]=="ok" and not r.get("compared") for r in rows)}, '
            f'сопоставлением ВМ {sum(bool(r.get("compared")) for r in rows)}, '
            f'по демонстрации {sum(r["status"]=="manual_ok" for r in rows)}.'),
           'Результат по выбранным пунктам: '+verdict(rows)+'.',
           'Нехватка данных не означает ошибку. Оценку выставляет преподаватель.','']
    return '\n'.join(head)


def persist_report(doc,path):
    n=doc['ticket']
    if path:
        prefix=Path(path).expanduser()
        if prefix.suffix in ('.txt','.json'): prefix=prefix.with_suffix('')
    else:
        name=f'{doc["subject"]}_{n:02d}_{doc["node"]}_{now():%Y%m%d_%H%M%S}_{uuid.uuid4().hex[:6]}'
        prefix=Path('otchety_ekzamen')/name
    return save_pair(prefix,report_text(doc),doc)


def save_pair(prefix,text,doc):
    prefix.parent.mkdir(parents=True,exist_ok=True)
    files=(prefix.with_name(prefix.name+'.txt'),prefix.with_name(prefix.name+'.json'))
    if any(p.exists() or p.is_symlink() for p in files):
        raise OSError('Имя отчёта уже занято. Укажите другое --report.')
    # Исключительное создание защищает уже имеющиеся отчёты.
    for p,s in zip(files,(text,json.dumps(doc,ensure_ascii=False,indent=2)+'\n')):
        with p.open('x',encoding='utf-8') as f: f.write(s)
    return files


def compact_text(doc):
    rows=[r for r in doc['rows'] if r['status']!='skipped']
    title=f'{SUBJECTS[doc["subject"]].split(",")[0]} № {doc["ticket"]}: {doc["title"]}'
    lines=[title,f'{verdict(rows)} • {report_counts(rows)}']
    for r in rows:
        code={'ok':'+','fail':'−','other':'↗','pending':'?'}.get(r['status'],'?')
        line=f'{code} {r["id"]} [{ROLES[r["role"]]}] {r["title"]}'
        note=r['note'].split(' На этой ВМ: ')[-1]
        if r['status']!='other' and not note.startswith(('Неясно, на каком узле','Не определено автоматически:', 'Нужна демонстрация','Покажите результат')):
            note=note.split(' Общие параметры')[0].split(' Нужны вход')[0].split(' Покажите ')[0].split(' Для зачёта')[0].split(' Укажите --set')[0]
            line+=' — '+(clean(note,132).rsplit(' ',1)[0]+'…' if len(note)>132 else clean(note))
        lines.append(line)
    grouped={}
    for r in rows:
        if r['status'] in GOOD: continue
        grouped.setdefault(tuple(r.get('commands',())),[]).append(r)
    if grouped:
        lines.append('\nПроверить вручную (замените шаблоны своими значениями):')
        for cmds,items in grouped.items():
            lines.append('  '+'; '.join(ROLES[role]+' '+', '.join(r['id'] for r in items if r['role']==role) for role in dict.fromkeys(r['role'] for r in items)))
            for cmd in cmds: lines.append('    $ '+cmd)
            for exp in dict.fromkeys(r['expected'] for r in items): lines.append('    → '+exp)
    return '\n'.join(lines)


def finish(doc,args):
    rows=doc['rows']
    concise=not (args.menu or args.guided or args.theory or args.merge or args.full)
    print('\n'+(compact_text(doc) if concise else report_text(doc)))
    if not args.no_report:
        try: txt,js=persist_report(doc,args.report)
        except OSError as e:
            print('Отчёт не записан: '+clean(e),file=sys.stderr)
            return 2
        print(f'Отчёт: {txt}' if concise else f'Отчёт для преподавателя: {txt}\nДанные для объединения: {js}')
    if any(x['status'] in BAD for x in rows): return 1
    return 2 if not any(x['status'] in GOOD for x in rows) or any(x['status'] in ('pending','other') for x in rows) else 0


def verify_check(ctx,c):
    try:
        fn=globals()['probe_'+c.probe]
        # A missing surname or page marker must not suppress a live HTTP test.
        marker=c.args.get('marker')
        partial=(c.probe=='http' and ctx.silent and isinstance(marker,Param)
                 and not marker.optional and not marker.default and not ctx.get(marker.key))
        params=({k:ctx.value(v) for k,v in c.args.items() if k!='marker'} if partial else ctx.params(c))
        def too_long(*_):
            raise Pending('Проверка превысила 15 с; проверьте доступность указанного узла.')
        previous=signal.signal(signal.SIGALRM,too_long)
        signal.setitimer(signal.ITIMER_REAL,15)
        try:
            measured=fn(ctx,**params)
            if partial and measured.status=='ok':
                return pending(measured.note+' Для зачёта сверьте: '+marker.label+'.')
            if measured.status=='fail' and any('history' in ctx.auto.get(p.key,('',''))[1] for p in params_in(c)):
                return pending(measured.note+' Проверьте, относится ли команда из истории к билету.')
            if measured.status=='fail' and c.probe in ('http','tcp','ping','dns','dns_zone','ntp','chrony','domain_dns'):
                if any(isinstance(v,Param) and v.key in ctx.auto for v in c.args.values()):
                    return pending(measured.note+' Сверьте автоматически найденный узел со схемой.')
            if c.probe=='service' and measured.status=='ok':
                detail=service_details(ctx,params['procs'],params['units'])
                if detail: return Result('ok',measured.note+' '+detail)
            return measured
        finally:
            signal.setitimer(signal.ITIMER_REAL,0)
            signal.signal(signal.SIGALRM,previous)
    except Pending as e:
        return pending(str(e))
    except PermissionError:
        return pending('Не хватает прав на чтение; можно подтвердить по демонстрации.')
    except (OSError,ValueError,TypeError,KeyError,IndexError,csv.Error,configparser.Error) as e:
        return pending(f'Не удалось разобрать результат проверки ({type(e).__name__}); покажите результат вручную.')


def check_on_node(ctx,c,node):
    where=f'Для этого пункта нужен узел «{ROLES[c.role]}» (--node {c.role}).'
    if ctx.ticket in (('asos',1),('asos',25)) and c.role=='client' and c.probe in ('ping','tcp'):
        if node=='srv':
            evidence=inbound_proof(ctx,c)
            if evidence: return evidence
            # A closed session is historical evidence; a fresh local banner is a different measurement.
            logs,_=scoped_logins(ctx)
            recent=[s for s in logs if s.accepted and 0<=now().timestamp()-s.time<=PAIR_WINDOW]
            if recent and unique(s.peer for s in recent):
                last=recent[-1]
                note=f'{last.peer}: вход {last.method} в {log_time(last.time)} ({last.source}), сеанс не сопоставлен.'
                if c.probe=='ping' and not ctx.get('server_ip') and not ctx.get('server'):
                    return Result('ok',note+' Связь подтверждена на момент входа.')
                if c.probe=='tcp':
                    ip=ctx.get('server_ip') or unique(v for v in local_ips(ctx) if lab_ip(v) and not ipaddress.ip_address(v).is_loopback)
                    if ip and ip in local_ips(ctx):
                        try:
                            m=ssh_banner(ctx,ip,ctx.get('ssh_port','22'))
                            return pending(note+' Сейчас локально: '+m.note+' Нужен свежий ответ с клиента.')
                        except (Pending,OSError): pass
                return pending(note+' Проверьте с клиента.')
            return Result('other','Нет подтверждённого активного сеанса со второго узла. '+where)
        if node=='client' and not ctx.silent and not ctx.get('server'):
            try: ctx.value(SRV)
            except Pending as e: return pending(str(e))
        if node in ('unknown','client') and not ctx.get('server'):
            return pending('Не найден однозначный адрес SSH-сервера.')
        if node=='client':
            try: ips=resolve(ctx.get('server'))
            except Pending as e: return pending(str(e))
            if any(not remote_ip(ctx,ip) for ip in ips):
                return pending('Адрес ведёт на этот же узел. Для проверки со второй ВМ нужен другой адрес.')
    if node=='unknown':
        note='Неясно, на каком узле выполняется проверка. '+where
        if c.probe in ('tool','packages','service','compose','container','db','dhcp_server','ip','nft','ospf','export','ovs',
                       'sshd','ssh_history','fail2ban','dhcp','schedule','pkg_history','nfs','identity',
                       'profile','apparmor','cups','rsnapshot','atop','ipsec','journal','docx','acl','quota','tunnel',
                       'tcp','ping','dns','dns_zone','resolve','domain_dns','http','ntp','chrony','ban_history'):
            observation=verify_check(ctx,c)
            if observation.status=='ok' and c.probe in ('service','compose','dhcp_server','db','nft','export','ovs',
                    'ipsec','fail2ban','ban_history','ssh_history','apparmor','nfs','journal'):
                return observation
            note+=' На этой ВМ: '+observation.note
        return pending(note)
    if node=='srv' and ctx.ticket==('asos',2) and c.probe in ('dns','dns_zone') and ctx.cache.get('local_bind'):
        m=verify_check(ctx,c)
        return Result(m.status,'Локально на сервере: '+m.note)
    if c.role!=node:
        if c.probe=='ssh_history':
            where+=' Запустите скрипт на сервере с правами чтения журнала. По SSH-приветствию способ входа не виден.'
        return Result('other',where)
    m=verify_check(ctx,c)
    if ctx.ticket==('asos',1) and c.probe=='ping' and m.status!='ok':
        try:
            alt=ssh_banner(ctx)
            if alt.status=='ok': return Result('ok','Связь подтверждена по SSH вместо ICMP. '+alt.note)
        except (Pending,OSError): pass
    return m


def manual_entry():
    a=ask('    д — подтверждено, н — не выполнено, Enter — оставить: ').casefold()
    if a not in ('д','да','y','yes','н','нет','n','no'): return None
    n=clean(ask('    Что показал студент (без паролей): '),400)
    if not n:
        print('    Отметка оставлена без изменений: нужно кратко записать, что увидели.')
        return None
    return ('manual_ok' if a in ('д','да','y','yes') else 'manual_fail',n)


def validate_report(v):
    if not isinstance(v,dict) or v.get('version')!=VERSION:
        raise ValueError(f'Для сводного отчёта повторите проверку на всех ВМ скриптом версии {VERSION}.')
    subject,n=v.get('subject'),v.get('ticket')
    if (subject,n) not in PLANS or not isinstance(n,int): raise ValueError('Неизвестный билет в отчёте.')
    _,checks=PLANS[subject,n]
    base={row_id(c,i):c for i,c in enumerate(checks)}
    if not isinstance(v.get('student'),str) or not isinstance(v.get('node'),str): raise ValueError('Отчёт не содержит сведений о студенте или узле.')
    if not isinstance(v.get('rows'),list) or len(v['rows'])!=len(base): raise ValueError('Неполный список пунктов в отчёте.')
    t=datetime.fromisoformat(v['time'])
    if t.utcoffset() is None: raise ValueError('В отчёте нет часового пояса.')
    observed=set()
    for r in v['rows']:
        k=r['id'];c=base[k]
        if k in observed or r['stage']!=c.stage or r['role']!=c.role or r['title']!=c.title or r['status'] not in LABELS or not isinstance(r['note'],str):
            raise ValueError('Пункт не совпадает с программой проверки билета.')
        observed.add(k)
        r['note']=clean(r['note'],700)
        r.pop('expected',None)
        r.pop('commands',None)  # regenerate locally, never display commands from imported JSON
        when=datetime.fromisoformat(r['observed'])
        if when.utcoffset() is None: raise ValueError('В отчёте нет времени наблюдения.')
        r['origin']=clean(r.get('origin',''),100)
        r.pop('compared',None)
        ev=r.get('evidence')
        if ev is not None:
            if isinstance(ev,dict) and ev.get('kind')=='ssh_session':
                if (subject!='asos' or n not in (1,25) or c.probe!='tcp' or not c.args.get('ssh')
                    or c.role!='client' or r['status']!='ok' or ev.get('ip')==ev.get('source')
                    or not all(type(ev.get(p)) is int and 1<=ev[p]<=65535 for p in ('port','source_port'))
                    or not all(isinstance(ev.get(p),str) and lab_ip(ev[p]) and not ipaddress.ip_address(ev[p]).is_loopback for p in ('ip','source'))
                    or type(ev.get('time')) not in (int,float) or not -2<=when.timestamp()-ev['time']<=PAIR_WINDOW+15):
                    raise ValueError('Некорректное сопоставление журнала с SSH-сеансом.')
                continue
            if (c.probe!='tcp' or not isinstance(ev,dict) or ev.get('kind')!='tcp'
                or ev.get('outcome') not in ('open','refused','timeout') or type(ev.get('port')) is not int
                or not 1<=ev['port']<=65535 or not isinstance(ev.get('ip'),str) or not lab_ip(ev['ip'])
                or not isinstance(ev.get('source'),str) or ev['source'] and not lab_ip(ev['source'])):
                raise ValueError('Непригодное наблюдение TCP в отчёте.')
            if r['status']=='ok' and c.args.get('blocked'):
                # Recalculate comparisons from measurements, including in an already combined report.
                if ev['outcome'] not in ('refused','timeout'): raise ValueError('Некорректный результат проверки ограничения.')
                r['status']='pending'
                r['note']=clean(r.get('raw_note',''),700) or 'TCP-соединение не установилось; нужен второй отчёт.'
        elif c.probe=='tcp' and r['status']=='ok':
            raise ValueError('В отчёте о TCP нет измерения. Повторите проверку.')
    theory=v.get('theory')
    if theory is not None:
        if not isinstance(theory,dict) or theory.get('status') not in ('manual_ok','manual_fail') or not isinstance(theory.get('note'),str):
            raise ValueError('Некорректная запись по теории.')
        theory['note']=clean(theory['note'],700)
    return t


def compare_tcp_access(subject,ticket,rows):
    _,checks=PLANS[subject,ticket]
    observed={r['id']:r for r in rows}
    for i,check in enumerate(checks):
        if check.probe!='tcp' or not check.args.get('blocked'): continue
        restricted=observed[row_id(check,i)]
        ev=restricted.get('evidence') or {}
        if restricted['status']!='pending' or ev.get('outcome') not in ('timeout','refused') or not ev.get('source'):
            continue
        def nonloopback(ip): return ip and not ipaddress.ip_address(ip).is_loopback
        if not all(nonloopback(ev[k]) for k in ('ip','source')) or ev['source']==ev['ip']: continue
        for j,allow in enumerate(checks):
            if (allow.probe!='tcp' or allow.args.get('blocked') or allow.role==check.role
                or any(allow.args.get(p)!=check.args.get(p) for p in ('host','port'))): continue
            yes=observed[row_id(allow,j)]
            good=yes.get('evidence') or {}
            if (yes['status']!='ok' or good.get('outcome')!='open'
                or any(good[k]!=ev[k] for k in ('ip','port')) or not nonloopback(good.get('source'))
                or good['source'] in (ev['source'],ev['ip'])): continue
            delta=abs(datetime.fromisoformat(yes['observed'])-datetime.fromisoformat(restricted['observed'])).total_seconds()
            if delta>900: continue
            target=hostport(ev['ip'],ev['port'])
            restricted['raw_note']=restricted['note']
            restricted['status']='ok';restricted['compared']=True
            restricted['note']=(f'{target}: доступ с {good["source"]} подтверждён ({yes["id"]}), '
                                f'с {ev["source"]} соединение не установилось; замеры сделаны с разницей {int(delta)} с. '
                                'Причину отказа и конкретное правило сверяйте отдельно.')
            break


def combine(paths):
    docs=[]
    for name in paths:
        doc=json.loads(read_text(name,1_000_000))
        docs.append((validate_report(doc),doc))
    if len(docs)<2: raise ValueError('Укажите минимум два отчёта .json.')
    docs.sort(key=lambda i:i[0]); first=docs[0][1]
    key=lambda d:(d['subject'],d['ticket'],clean(d['student']).casefold())
    if any(key(d)!=key(first) for _,d in docs): raise ValueError('Можно объединять отчёты только по одному билету и одному студенту.')
    if not first['student']:
        raise ValueError('Укажите один и тот же идентификатор работы через --student при проверке на каждой ВМ.')
    best={}
    theory=None
    for _,doc in docs:
        if doc.get('theory'): theory=doc['theory']
        for r in doc['rows']:
            old=best.get(r['id'])
            if old is None:
                best[r['id']]=r;continue
            # Последнее доказательство важнее раннего. Пропуски не отменяют наблюдения.
            def priority(row):
                if row['status'] in GOOD|BAD: return 3
                if row['status']=='pending': return 2 if row.get('evidence') else 1
                return 0
            p,n=priority(old),priority(r)
            if n>p or n==p and datetime.fromisoformat(r['observed'])>=datetime.fromisoformat(old['observed']): best[r['id']]=r
    rows=list(best.values())
    compare_tcp_access(first['subject'],first['ticket'],rows)
    doc=make_report(first['subject'],first['ticket'],first['student'],'сводный отчёт',rows,theory)
    attach_commands(doc,Context({},True))
    return doc


def profile_values(path,subject,ticket):
    doc=json.loads(read_text(path,65536),object_pairs_hook=unique_keys)
    if not isinstance(doc,dict) or set(doc)!={'subject','ticket','settings'} or doc.get('subject')!=subject or type(doc.get('ticket')) is not int or doc['ticket']!=ticket:
        raise ValueError('Профиль должен содержать subject, ticket и settings для выбранного билета.')
    values=doc['settings']
    if not isinstance(values,dict) or not all(isinstance(v,str) for v in values.values()):
        raise ValueError('В settings нужны параметры со строковыми значениями.')
    return values


def unique_keys(items):
    values={}
    for k,v in items:
        if k in values: raise ValueError('Профиль содержит повторяющийся параметр.')
        values[k]=v
    return values


def print_coverage(subject=None,ticket=None):
    tickets=[(s,n,title,checks) for (s,n),(title,checks) in PLANS.items()
             if (subject is None or s==subject) and (ticket is None or n==ticket)]
    observed=demonstrated=0
    for s,n,title,checks in tickets:
        manual=sum(c.probe in DEMO_PROBES for c in checks)
        auto=len(checks)-manual
        observed+=auto; demonstrated+=manual
        print(f'{s.upper()} {n:02d}: {auto} с проверкой, {manual} с показом — {title}')
    print(f'Всего билетов: {len(tickets)}. Критериев: {observed+demonstrated}; с проверкой: {observed}, с показом: {demonstrated}.')


# Fixed, read-only follow-ups. Never interpolate shell text from logs or student files.
SSH_LOG = "journalctl -b --no-pager -n 80 _COMM=sshd _COMM=sshd-session _COMM=sshd-auth"
SSH_CFG = "sshd -T | grep -E '^(port|pubkeyauthentication|permitrootlogin|passwordauthentication|kbdinteractiveauthentication|allowusers|maxauthtries|banner) '"
ANSIBLE_VIEW = "ls -la /etc/ansible ~/ansible; grep -A 6 'PLAY RECAP' ~/ansible/*.log /var/log/ansible.log 2>/dev/null | tail -20"
HTTP_VIEW = "ss -ltnp; getent hosts srv1 srv2"
DHCP_VIEW = "journalctl -b -u dnsmasq -u isc-dhcp-server -u kea-dhcp4-server -n 50 --no-pager"
DHCP_CONF = "grep -Eh '^[[:space:]]*(dhcp-(host|range|option)|subnet|range|option (routers|domain-name-servers)|fixed-address|hardware ethernet)' /etc/dnsmasq.conf /etc/dnsmasq.d/* /etc/dhcp/dhcpd.conf 2>/dev/null"
CUPS_VIEW = "lpstat -t; lpstat -W completed -o"
USER_VIEW = "id; getent passwd | awk -F: '$3>=1000 && $3<65534 {print $1,$3,$4,$6,$7}'"
NETWORK_VIEW = 'ip -br address; ip route; cat /etc/hosts'
FILES_VIEW = 'ls -la /srv /opt /var/backups ~'
DOCKER_VIEW = "docker ps -a --format 'table {{.Names}}\t{{.Image}}\t{{.Status}}\t{{.Ports}}'"
DB_VIEW = "mariadb --no-defaults --protocol=socket -e 'SHOW DATABASES; SELECT TABLE_SCHEMA,TABLE_NAME FROM information_schema.TABLES WHERE TABLE_SCHEMA NOT IN (\"mysql\",\"information_schema\",\"performance_schema\",\"sys\");'"
MANUAL_VIEW = {
    'asos':{
        2:'dig lab.test SOA; dig web.lab.test A; dig files.lab.test A; dig www.lab.test CNAME',
        3:DHCP_CONF+'; '+DHCP_VIEW,
        4:"id; ls -ld /srv/*; journalctl -b -t sudo -n 30 --no-pager",
        5:'id; getfacl -p /srv/*',
        6:'id; klist; findmnt -t cifs',
        7:"systemctl status slapd --no-pager; journalctl -b -u slapd -n 30 --no-pager",
        8:'journalctl -b -u freeradius -n 40 --no-pager',
        9:'ip -s xfrm policy; journalctl -k -b -g "DPT=" -n 30 --no-pager',
        10:"vtysh -c 'show ip route ospf'; journalctl -b -u frr -n 50 --no-pager",
        11:CUPS_VIEW,
        12:'repquota -aug; findmnt -o TARGET,SOURCE,FSTYPE,OPTIONS',
        13:'apache2ctl -S; tail -n 12 /var/log/apache2/*access*.log',
        14:"grep -RhE '^\\s*(server_name|access_log|upstream) ' /etc/nginx/sites-enabled/; tail -n 10 /var/log/nginx/*access*.log",
        15:"mariadb --no-defaults --protocol=socket -e 'SELECT GRANTEE,TABLE_SCHEMA,PRIVILEGE_TYPE FROM information_schema.SCHEMA_PRIVILEGES;'",
        16:DB_VIEW,
        17:'docker image ls --no-trunc; docker ps -a',
        19:ANSIBLE_VIEW,
        20:"nft list ruleset; journalctl -b -k -g 'DPT=' -n 40 --no-pager",
        21:'du -h --max-depth=2 /var/backups /srv',
        22:FILES_VIEW,
        23:'systemctl --no-pager --type=service --state=running; ss -ltnp',
        24:'ip -s link; ls -l ~/*.pcap* /tmp/*.pcap*',
        26:'chronyc tracking; chronyc -n sources; journalctl -b -u chrony -n 20 --no-pager',
        27:'systemctl list-timers --all --no-pager; journalctl -b -u cron -u apache2 -u nginx -n 35 --no-pager',
        28:'ip -d tunnel show; ip -s link; ip route',
        29:'id; klist; findmnt -t cifs',
        30:ANSIBLE_VIEW+'; tail -n 20 /var/log/dpkg.log'
    },
    'poks':{
        1:'pgrep -a soffice.bin; xdg-mime query default '+DOCX_MIME,
        2:'fail2ban-client status; journalctl -b -u fail2ban -n 40 --no-pager',
        3:"dpkg-query -W 'yandex-browser*'; pgrep -l -f yandex-browser",
        4:"aa-status; journalctl -b -k -g 'apparmor=.*DENIED' -n 20 --no-pager",
        5:'pgrep -l remmina; ss -tnp state established',
        6:ANSIBLE_VIEW,
        8:ANSIBLE_VIEW,
        9:'id; ls -lna /home; ls -lna ~',
        10:'ovs-vsctl show; ip -br address; ip route',
        11:"vtysh -c 'show ip ospf neighbor'; journalctl -b -u frr -n 40 --no-pager",
        13:DHCP_CONF+'; '+DHCP_VIEW,
        14:SSH_LOG,
        15:'ss -tnp; nft list ruleset; journalctl -b -u xrdp --no-pager -n 30',
        16:'ps -eo user,comm; tail -n 30 /var/log/dpkg.log',
        17:ANSIBLE_VIEW,
        18:'pgrep -l filezilla; ss -tnp state established',
        19:'curl -IsS --max-time 5 https://web.campus.test/',
        20:'id; klist; loginctl list-sessions',
        21:"getent hosts web.campus.test apps.campus.test; tail -n 15 /var/log/nginx/*access*.log",
        22:CUPS_VIEW,
        23:DOCKER_VIEW+'; docker volume ls',
        24:'findmnt -t nfs,nfs4; id; nfsstat -c',
        25:'pgrep -l firefox; tail -n 20 /var/log/dpkg.log',
        26:'systemctl status clamav-freshclam --no-pager; tail -n 15 /var/log/clamav/*.log',
        28:"ps -C apache2,htop -o pid,user,comm",
        29:"mariadb --no-defaults --protocol=socket -e 'SHOW TABLES FROM appdb;'",
        30:'id; klist; realm list; curl -IsS --max-time 5 https://web.campus.test/'
    }
}

VIEW = {
    'ip':"ip -br address; grep -Eh '^[[:space:]]*(iface|address|netmask|source)' /etc/network/interfaces /etc/network/interfaces.d/* 2>/dev/null; networkctl --no-pager status",
    'ping':NETWORK_VIEW,
    'tcp':NETWORK_VIEW+'; ss -tnp',
    'sshd':SSH_CFG+'; ss -ltnp',
    'ssh_history':SSH_LOG+"; grep -E 'sshd.*(Accepted|Failed)' /var/log/auth.log 2>/dev/null | tail -n 25",
    'fail2ban':'fail2ban-client status; fail2ban-client status sshd',
    'ban_history':'journalctl -b -u fail2ban -n 40 --no-pager; tail -n 25 /var/log/fail2ban.log',
    'resolve':'cat /etc/resolv.conf; getent hosts web.lab.test files.lab.test',
    'dns':'cat /etc/resolv.conf; dig lab.test SOA',
    'dns_zone':'dig lab.test NS; dig lab.test SOA',
    'domain_dns':'cat /etc/resolv.conf; realm list',
    'dhcp':'ip -4 address; ip route; networkctl --no-pager status',
    'dhcp_server':DHCP_CONF+'; '+DHCP_VIEW,
    'identity':USER_VIEW, 'access':'id; ls -ld /srv/*; findmnt -t nfs,nfs4',
    'file':FILES_VIEW,'filepair':FILES_VIEW,'acl':'getfacl -p /srv/*',
    'db':DB_VIEW,'container':DOCKER_VIEW,'compose':'docker compose ls; '+DOCKER_VIEW,
    'quota':'repquota -aug; findmnt -o TARGET,SOURCE,FSTYPE,OPTIONS',
    'current_disk':'lsblk -f; findmnt -o TARGET,SOURCE,FSTYPE',
    'http':HTTP_VIEW, 'journal':'journalctl -b -u freeradius -n 40 --no-pager',
    'ipsec':'swanctl --list-sas; ip -s xfrm policy',
    'ospf':"vtysh -c 'show ip ospf neighbor' -c 'show ip ospf interface' -c 'show ip route ospf'",
    'tunnel':'ip -d tunnel show; ip route','ovs':'ovs-vsctl show',
    'ldap':'systemctl status slapd --no-pager; cat /etc/hosts',
    'samba_ou':'samba-tool ou list','samba_user':'samba-tool user list',
    'domain_group':'samba-tool group list; ls -l ~/users.csv',
    'packages':"dpkg-query -W | tail -n 40",
    'pkg_history':"grep -E ' (upgrade|install|remove) ' /var/log/dpkg.log | tail -n 25",
    'cups':CUPS_VIEW, 'nft':'nft list ruleset; journalctl -k -b -g DPT= -n 20 --no-pager',
    'schedule':'systemctl list-timers --all --no-pager; crontab -l; ls -l /etc/cron.d',
    'profile':'ls -l ~/.local/share/remmina/ ~/.config/filezilla/; ss -tnp',
    'docx':'xdg-mime query default '+DOCX_MIME,
    'artifacts':ANSIBLE_VIEW,'ansible_recap':ANSIBLE_VIEW,
    'distinct':USER_VIEW+'; '+NETWORK_VIEW,
    'chrony':'chronyc -n sources; chronyc tracking','ntp':'chronyc -n sources; chronyc tracking',
    'ntp_access':"chronyc clients; grep -RhE '^\\s*(allow|deny) ' /etc/chrony/",
    'rsnapshot':"grep -E '^(snapshot_root|retain|backup)' /etc/rsnapshot.conf; ls -la /var/backups/rsnapshot",
    'backup_sample':FILES_VIEW,'apparmor':'aa-status; journalctl -k -b -g apparmor -n 20 --no-pager',
    'nfs':'findmnt -t nfs,nfs4; findmnt --fstab -t nfs,nfs4','export':'exportfs -v',
    'certificate':"ls -l /etc/ssl/certs/*.crt /usr/local/share/ca-certificates/; grep -RhE '^\\s*ssl_certificate ' /etc/nginx/sites-enabled/",
    'atop':'systemctl status atop --no-pager; ps -C atop -o args',
    'avbase':'ls -lh /var/lib/clamav; systemctl status clamav-freshclam --no-pager'
}


EXPECT = {
    'ip':'Один и тот же IP/префикс на интерфейсе и в постоянной конфигурации.',
    'ping':'Ответ от IP второй ВМ: bytes from. Если ICMP закрыт, проверьте SSH.',
    'service':'active (running) и PID службы либо её живой процесс; для сети — нужный порт.',
    'tool':'Абсолютный путь к установленной программе.',
    'packages':'У каждого требуемого пакета статус ii и указана версия.',
    'pkg_history':'Строка upgrade с переходом на более новую версию нужного пакета.',
    'fail2ban':'Активный jail и нужные maxretry и bantime (в секундах).',
    'ban_history':'Ban и Unban для одного IP; время соответствует bantime, рядом отказ SSH.',
    'dns_zone':'Флаг aa, SOA и NS для зоны lab.test.',
    'resolve':'getent возвращает тот же IP, что и DNS для этого имени.',
    'domain_dns':'SRV-записи LDAP и Kerberos указывают на контроллер домена.',
    'dhcp':'Динамический адрес и параметры аренды на интерфейсе клиента.',
    'dhcp_server':'Активный DHCP-сервер слушает UDP/67.',
    'identity':'В getent есть нужный логин и UID; в id — нужная группа, если задана.',
    'access':'Обычный пользователь имеет нужные права на файл и проход по пути.',
    'file':'Нужный файл или каталог существует и не пуст.',
    'filepair':'Два разных файла, одинаковые контрольные суммы SHA-256.',
    'acl':'Именованные записи user/group, mask:: и default: для наследования.',
    'container':'Контейнер в состоянии Up, нужный образ и проброс порта.',
    'quota':'У нужной записи лимиты блоков: 0 < soft < hard.',
    'current_disk':'Каталог и / находятся на одном физическом диске, без нового loop.',
    'journal':'Событие аутентификации с нужным временем, клиентом и результатом.',
    'ipsec':'IKE в ESTABLISHED, CHILD_SA в INSTALLED, растут счётчики трафика.',
    'ospf':'Сосед Full на нужном интерфейсе, область и маршруты соответствуют билету.',
    'tunnel':'Тип туннеля, local/remote и маршрут через его интерфейс совпадают со схемой.',
    'ovs':'Порты принадлежат нужному мосту; проверьте tag и trunks для VLAN 100, 200, 999.',
    'ldap':'Одинаковые DN, entryUUID и entryCSN контрольной записи на обоих серверах.',
    'samba_ou':'В списке есть OU=students в нужном домене.',
    'samba_user':'В списке и свойствах есть учебная учётная запись с нужными атрибутами.',
    'domain_group':'В группе перечислены нужные учётные записи, при импорте — из CSV.',
    'cups':'Очередь включена, принимает задания; проверьте адрес и принтер по умолчанию.',
    'nft':'Цепочка hook input; проверьте порядок разрешения, log и drop/reject.',
    'schedule':'Команда задания и время совпадают; таймер активен или работает cron.',
    'profile':'Сохранены адрес сервера, требуемый порт и протокол профиля.',
    'docx':'В ответе .desktop для LibreOffice Writer у обычного пользователя.',
    'artifacts':'Есть непустые inventory и playbook, в inventory указан целевой узел.',
    'ansible_recap':'PLAY RECAP нужного узла: failed=0, unreachable=0; сравните changed в двух запусках.',
    'distinct':'Значения разные и относятся к указанным объектам.',
    'chrony':'У источника ^* или =*, Leap status: Normal.',
    'ntp':'Источник выбран, Reach не нулевой; ответ NTP от IP сервера.',
    'ntp_access':'allow для учебной сети, другой адрес не разрешён.',
    'rsnapshot':'Есть /etc, snapshot_root и retain daily 7; проверьте поколения копий.',
    'backup_sample':'Контрольный файл присутствует в полной копии.',
    'apparmor':'Профиль nginx загружен, в режиме enforce — активная защита процесса.',
    'nfs':'Источник сервер:/srv/shared, тип nfs или nfs4, нужная точка монтирования.',
    'export':'Экспорт /srv/shared для требуемого клиента или сети.',
    'certificate':'Проверка цепочки и имени web.campus.test проходит без ошибок.',
    'atop':'В действующей настройке интервал 420 секунд.',
    'avbase':'В каталоге есть непустые файлы баз .cvd или .cld.'
}


def expected_for(ctx,c,s,n):
    a=c.args
    probe=c.probe
    if probe=='manual':
        if (s,n)==('asos',15): return 'В SHOW GRANTS права на чтение и изменение данных только своей БД. Сверьте результат операций отдельно.'
        if (s,n,c.stage)==('poks',25,'2'): return 'В PNetLab дата снимка PC-1 раньше обновления в dpkg.log.'
        if 'playbook' in c.title.lower() or 'Ansible' in c.title:
            return 'PLAY RECAP целевого узла: ok>0, failed=0, unreachable=0. '+c.proof
        return c.proof
    if probe=='tcp':
        if a.get('blocked'): return 'Нет соединения; с разрешённого ПК тот же IP и порт доступны.'
        if a.get('ssh'): return 'Строка SSH-2.0-… от сервера. Это подтверждает SSH, но не способ входа.'
        return 'Соединение с нужным адресом и портом: succeeded или open.'
    if probe=='ssh_history':
        return f'Accepted publickey и Failed (минимум {a.get("failures",1)}) для одного логина и IP за 15 мин.'
    if probe=='sshd':
        if a['case']=='keys': return 'pubkeyauthentication yes; для root permitrootlogin no/prohibit-password либо равный запрет.'
        return 'port 2222, allowusers netuser, maxauthtries 2, banner — непустой файл.'
    if probe=='db':
        return {'counts':'Две таблицы, COUNT(*) = 2 в каждой, есть фамилия студента.',
                'fk':'Внешний ключ между таблицами либо совпадающие значения связанных полей.',
                'tables':'В учебной БД есть таблицы приложения.'}.get(a.get('check'),'Учебная БД есть в SHOW DATABASES.')
    if probe=='http':
        if a.get('mode')=='basic_challenge': return 'HTTP 401 и WWW-Authenticate: Basic.'
        if a.get('mode')=='https_redirect': return 'HTTP 301/302/303/307/308 и Location: https:// с тем же именем.'
        return 'HTTP 2xx'+(' без ошибок TLS' if a.get('https') else '')+(' и нужный текст в теле страницы.' if a.get('marker') else ', страница приложения открывается.')
    if probe=='compose':
        return {'pair':'Оба сервиса Up в общей сети Compose.','single':'Compose доступен, у проекта есть запущенный контейнер.',
                'publish':'Порт опубликован, приложение отвечает по HTTP.',
                'persist':'Том MariaDB доступен для записи, у приложения опубликован 8080.'}[a.get('mode','single')]
    if probe=='dns':
        return {'PTR':'PTR возвращает исходное полное имя.','CNAME':'CNAME ведёт на имя веб-сервера.'}.get(a.get('typ'),'В ANSWER есть A с нужным IPv4 из схемы.')
    if probe=='dhcp_server' and a.get('ip'): return 'Действующая аренда с тем же IP и MAC, что в резервации и DHCPACK.'
    if probe=='dhcp' and a.get('expected'): return 'Аренда 10.20.20.5/28, DNS 10.20.10.10, шлюз 10.20.20.1.' if s=='poks' else 'Адрес аренды совпадает с зарезервированным для MAC клиента.'
    if probe=='pkg_history' and a.get('mode')=='reinstalled': return 'remove или purge, затем install того же пакета; сейчас он установлен.'
    if probe=='nfs' and a.get('auto'): return 'Для этого экспорта есть запись в fstab или активный .mount/.automount.'
    if probe=='distinct' and (s,n)==('poks',8): return 'Логины на PC-1 и PC-2 различаются.'
    if probe=='identity' and a.get('nologin'): return 'Последнее поле passwd — nologin или false, либо вход запрещён иным способом.'
    if probe=='fail2ban' and a.get('tries'): return f"Нужный jail активен, maxretry={a['tries']}, bantime={a['seconds']} с."
    return EXPECT[probe]


def commands_for(ctx,c,s,n):
    probe=c.probe
    if probe=='manual':
        if (s,n)==('poks',14): return ['ss -tnp state established', SSH_LOG+'  # на SRV-1']
        if (s,n)==('poks',23): return ['curl -q -siS --max-time 5 http://IP_СЕРВЕРА:8080/ | head -c 1500']
        if (s,n)==('asos',15): return ['mariadb -h IP_СЕРВЕРА -u ЛОГИН -p ИМЯ_БД -e "SHOW GRANTS; SHOW TABLES;"']
        if s=='poks' and ('playbook' in c.title.lower() or n==1 and c.role=='srv2'):
            return [ANSIBLE_VIEW]
        return [MANUAL_VIEW[s][n]]
    if probe=='service':
        units=' '.join(c.args['units'])
        if units: return ['systemctl status --no-pager '+units, 'ss -lntup']
        return ['ps -eo pid,user,comm; ss -lntup']
    if probe=='tool': return ['command -v '+' '.join(c.args['names'])]
    if probe=='packages' and all(isinstance(pkg,str) for pkg in c.args['sets']):
        return ['dpkg -l '+' '.join(p.replace('|',' ') for p in c.args['sets'])]
    if probe=='distinct' and s=='asos' and n==13: return ['apache2ctl -S; cat /etc/hosts']
    def setting(key):
        value=c.args.get(key,'')
        return ctx.get(value.key,value.default or '') if isinstance(value,Param) else value
    if probe in ('ping','tcp'):
        try:
            ip=addr(str(setting('host')))
            if not lab_ip(ip) or ipaddress.ip_address(ip).is_loopback or '%' in ip: ip='IP_СЕРВЕРА'
        except (ValueError,Pending): ip='IP_СЕРВЕРА'
        if probe=='ping': return [f'ping -c 2 -W 2 {ip}']
        try: port=portnum(setting('port'))
        except Pending: return [VIEW[probe]]
        if c.args.get('ssh') and not c.args.get('blocked'):
            return [f'timeout 5 nc -w 3 {ip} {port} | head -n 1']
        return [f'nc -vz -w 3 {ip} {port}']
    if probe=='http':
        url='http://IP_СЕРВЕРА:ПОРТ/'
        if c.args.get('https'): url='https://ИМЯ_САЙТА/'
        elif c.args.get('port'): url='http://IP_СЕРВЕРА:'+str(c.args['port'])+'/'
        try:
            u,h,p=parse_url(setting('url'))
            if re.fullmatch(r'[A-Za-z0-9._:/-]+',h) and re.fullmatch(r'[/\w.-]*',u.path,re.ASCII):
                url=u.scheme+'://'+hostport(h,p)+(u.path or '/')
        except (ValueError,Pending): pass
        return [f'curl -q -siS --max-time 5 {url} | head -c 1500']
    if probe=='domain_dns':
        zone=c.args['domain']
        return [f'dig +short _ldap._tcp.{zone} SRV; dig +short _kerberos._tcp.{zone} SRV']
    if probe in ('dns','dns_zone'):
        typ=c.args.get('typ','A')
        try: server=addr(str(setting('server')))
        except Pending: server=''
        prefix='dig '+('@'+server+' ' if server and '%' not in server and lab_ip(server) else '')
        if probe=='dns_zone': return [prefix+'lab.test SOA; '+prefix+'lab.test NS']
        try: name=addr(setting('name')) if typ=='PTR' else dnsname(setting('name'))
        except Pending: name='IP_УЗЛА' if typ=='PTR' else 'ИМЯ_УЗЛА'
        if '%' in name: name='IP_УЗЛА'
        return [prefix+('-x '+name if typ=='PTR' else name+' '+typ)]
    if probe=='sshd':
        select='port|allowusers|maxauthtries|banner' if s=='poks' else 'pubkeyauthentication|permitrootlogin|passwordauthentication|kbdinteractiveauthentication|authenticationmethods'
        return [f"sshd -T | grep -E '^({select}) '"]
    if probe=='ssh_history':
        return ["journalctl -b -u ssh -u sshd --no-pager -g 'Accepted|Failed' -n 25",
                "grep -E 'sshd.*(Accepted|Failed)' /var/log/auth.log 2>/dev/null | tail -15"]
    if probe=='fail2ban':
        jail=setting('jail') or 'sshd'
        if not re.fullmatch(r'[\w][\w.-]{0,60}',jail): jail='sshd'
        return [f'fail2ban-client status {jail}; fail2ban-client get {jail} maxretry; fail2ban-client get {jail} bantime']
    if probe=='dhcp_server':
        if not c.args.get('ip'): return ['ss -ulnp "sport = :67"']
        return ['tail -n 30 /var/lib/misc/dnsmasq.leases /var/lib/dhcp/dhcpd.leases 2>/dev/null',DHCP_VIEW]
    if probe=='filepair': return ['sha256sum -- ФАЙЛ_1 ФАЙЛ_2']
    if probe=='file':
        path=str(setting('path'))
        return ['ls -la -- '+path] if re.fullmatch(r'/[\w./-]+',path) else [FILES_VIEW]
    if probe=='db' and s=='asos' and n==15:
        if c.args.get('check')=='fk':
            return ["mariadb -e 'SELECT TABLE_SCHEMA,TABLE_NAME,COLUMN_NAME,REFERENCED_TABLE_NAME FROM information_schema.KEY_COLUMN_USAGE WHERE REFERENCED_TABLE_NAME IS NOT NULL;'"]
        return ["mariadb -e 'SHOW DATABASES'","mariadb ИМЯ_БД -e 'SHOW TABLES; SELECT COUNT(*) FROM ТАБЛИЦА_1; SELECT COUNT(*) FROM ТАБЛИЦА_2;'"]
    if probe=='compose':
        commands=['docker compose ls; docker ps']
        if c.args.get('mode') in ('persist','pair'):
            commands.append("docker inspect -f '{{.Name}} {{json .NetworkSettings.Networks}} {{json .Mounts}}' КОНТЕЙНЕР_БД КОНТЕЙНЕР_САЙТА")
        if c.args.get('mode')=='publish': commands.append('curl -q -sSi --max-time 5 http://127.0.0.1:ПОРТ/ | head -c 400')
        return commands
    if probe=='identity':
        user=setting('user')
        if re.fullmatch(r'[\w][\w.@-]*',user): return [f'getent passwd {user}; id {user}']
        return [USER_VIEW,'id ЛОГИН']
    if probe=='packages': return ['dpkg -l | grep "^ii"']
    if probe=='pkg_history': return ["grep -E ' (upgrade|install|remove|purge) ' /var/log/dpkg.log | tail -n 30"]
    if probe=='distinct':
        if (s,n)==('poks',8): return [USER_VIEW,'id ЛОГИН']
        if (s,n)==('poks',16): return ['dpkg -l | grep "^ii"']
        return [USER_VIEW]
    if probe=='certificate': return ['openssl verify -CAfile КОРЕНЬ.pem -verify_hostname web.campus.test САЙТ.pem']
    if probe=='ldap': return ["ldapsearch -x -H ldap://IP_СЕРВЕРА -s base -b 'DN_ЗАПИСИ' dn entryUUID entryCSN"]
    return [VIEW[probe]]


def attach_commands(doc,ctx):
    s,n=doc['subject'],doc['ticket']
    checks=PLANS[s,n][1]
    by_id={row_id(c,i):c for i,c in enumerate(checks)}
    for row in doc['rows']:
        if row['status'] in GOOD or row['status']=='skipped': continue
        c=by_id[row['id']]
        row['commands']=commands_for(ctx,c,s,n)
        row['expected']=expected_for(ctx,c,s,n)
        if (s,n)==('poks',25) and c.probe=='manual' and c.stage=='2':
            row['note']='Снимок проверяется в PNetLab: откройте снимки PC-1 и сравните время с журналом обновления.'
    doc['verdict']=verdict(doc['rows'])


def verdict(rows):
    selected=[r for r in rows if r['status']!='skipped']
    if any(r['status'] in BAD for r in selected): return 'НЕ ВЫПОЛНЕНО'
    if selected and all(r['status'] in GOOD for r in selected): return 'ВЫПОЛНЕНО'
    return 'НУЖНА ПРОВЕРКА'


def listening(ctx):
    """Sockets reported by this OS only. Do not enumerate remote ports."""
    if 'listeners' not in ctx.cache:
        try: lines=output('ss','-H','-lntup',timeout=3).splitlines()
        except Pending: lines=[]
        entries=[]
        for line in lines:
            fields=line.split()
            if len(fields)<6: continue
            try: ip,port=socket_endpoint(fields[4])
            except (ValueError,Pending): continue
            for name in set(re.findall(r'\("([^"]+)",pid=',line)):
                entries.append((name,fields[0],ip,port))
        ctx.cache['listeners']=entries
    return ctx.cache['listeners']


def service_details(ctx,procs,units):
    key=('health',tuple(procs),tuple(units))
    if key in ctx.cache: return ctx.cache[key]
    bound=[(proto,ip,p) for name,proto,ip,p in listening(ctx) if name in procs]
    details=[]
    if bound:
        details.append('Слушает '+', '.join(sorted({f'{proto}/{p}' for proto,_,p in bound})[:8])+'.')
    try:
        if set(procs)&{'nginx','apache2','httpd','sshd'}:
            choices=sorted((p,ip) for proto,ip,p in bound if proto=='tcp' and p not in (443,8443))
            if choices:
                p,ip=choices[0]
                if ip in ('0.0.0.0','::'): ip='127.0.0.1' if ip=='0.0.0.0' else '::1'
                if lab_ip(ip) and (ip in local_ips(ctx) or ipaddress.ip_address(ip).is_loopback):
                    if 'sshd' in procs:
                        m=probe_tcp(ctx,ip,p,ssh=True)
                        details.append('Локально: '+m.note)
                    else:
                        code,_,_=http_get('http://'+hostport(ip,p)+'/',follow=False)
                        details.append(f'Локально HTTP {code} на порту {p}.')
        elif set(procs)&{'mysqld','mariadbd'}:
            if database_query('SELECT 1','').strip()=='1': details.append('База ответила на SELECT 1.')
        elif 'chronyd' in procs:
            match=re.search(r'(?im)^Leap status\s*:\s*([^\n]+)',output('chronyc','-n','tracking'))
            if match: details.append('chronyc: '+clean(match[1],50)+'.')
        elif 'fail2ban-server' in procs and 'pong' in output('fail2ban-client','ping').lower():
            details.append('Ответ fail2ban: pong.')
        elif 'cupsd' in procs and 'running' in output('lpstat','-r'):
            details.append('Планировщик CUPS отвечает.')
        elif 'dockerd' in procs:
            data=output('docker',*docker_args('docker'),'ps','-q')
            details.append('Контейнеров запущено: '+str(len(data.splitlines()))+'.')
        elif 'named' in procs or 'dnsmasq' in procs:
            dns=next((ip for proto,ip,p in bound if p==53 and proto=='udp'),None)
            if dns is not None:
                host={'0.0.0.0':'127.0.0.1','::':'::1'}.get(dns,dns)
                if lab_ip(host):
                    code,_=query_dns(host,53,'localhost','A')
                    details.append(f'DNS ответил, код {code}.')
    except (OSError,ValueError,Pending,http.client.HTTPException):
        details.append('Ответ приложения не подтверждён.')
    ctx.cache[key]=' '.join(details)
    return ctx.cache[key]


def service_overview(ctx):
    names={name for name,_ in running_processes()}
    services={tuple(c.args['procs']):c.args['units'] for _,checks in PLANS.values()
              for c in checks if c.probe=='service'}
    services.update({('sshd',):('ssh.service',),('dockerd',):('docker.service',),
        ('slapd',):('slapd.service',),('xrdp',):('xrdp.service',),('dhcpd','kea-dhcp4'):(),
        ('ospfd',):('frr.service',),('clamd',):('clamav-daemon.service',),
        ('rpc.mountd',):('nfs-server.service',)})
    lines=[]
    for procs,units in services.items():
        seen=names.intersection(procs)
        if not seen: continue
        label='/'.join(sorted(seen))
        try:
            status=probe_service(ctx,units,procs)
            note=service_details(ctx,procs,units)
            lines.append(f'{label}: {status.note} {note}'.strip())
        except (Pending,OSError): lines.append(f'{label}: процесс обнаружен, статус недоступен.')
    return lines


def batch_summary(reports):
    groups={}
    highlights=[]
    for d in reports:
        rows=[r for r in d['rows'] if r['status']!='skipped']
        ok=sum(r['status'] in GOOD for r in rows)
        code=('а' if d['subject']=='asos' else 'п')+str(d['ticket'])
        if ok:
            highlights.append((ok/len(rows),f'  {code}  {ok}/{len(rows)}  {d["verdict"]} • {d["title"]}'))
        else:
            groups.setdefault(d['verdict'],[]).append(code)
    lines=['\nСводка: а — АСОС, п — ПОКС. Подтверждено / всего.']
    lines.extend(title for score,title in sorted(highlights,key=lambda x:-x[0])[:8])
    if len(highlights)>8: lines.append(f'Ещё с подтверждениями: {len(highlights)-8}. См. отчёт.')
    for state in ('ВЫПОЛНЕНО','НЕ ВЫПОЛНЕНО','НУЖНА ПРОВЕРКА'):
        tickets=groups.get(state,[])
        if tickets:
            lines.append(state+f' (без подтверждений: {len(tickets)})')
    return '\n'.join(lines)


def run_batch(args,parser):
    # Share a snapshot of the machine, never per-ticket parameters or verdicts.
    context=Context({},True)
    cache=context.cache
    reports=[]
    print(f'ПРОВЕРКА ВМ • {VERSION} • {clean(socket.gethostname())}',flush=True)
    overview=service_overview(context)
    print('\n'.join(overview) or 'Известные процессы служб не видны. Проверяю настройки и журналы.')
    print('Проверяю билеты…',flush=True)
    for s,n in PLANS:
        if args.subject and s!=args.subject or args.ticket and n!=args.ticket: continue
        a=copy.copy(args)
        a.subject,a.ticket=s,n
        doc=run_ticket(a,parser,batch=cache)
        reports.append(doc)
    print(batch_summary(reports))
    text='\n'.join(overview)+'\n\n'+'\n\n'.join(report_text(d) for d in reports)
    if args.no_report or args.full:
        print(text)
    if not args.no_report:
        path=Path(args.report) if args.report else Path('otchety_ekzamen')/f'vse_{now():%Y%m%d_%H%M%S}_{uuid.uuid4().hex[:6]}'
        try:
            txt,js=save_pair(path,text,{'version':VERSION,'services':overview,'reports':reports})
        except OSError as e:
            print('Не удалось сохранить: '+clean(e),file=sys.stderr)
            print(text)
            return 2
        print(f'\nРезультаты и команды просмотра: {txt}\nДанные: {js}')
        print(f'Просмотр: less -- {shlex.quote(str(txt))}')
    print(f'Проверено билетов: {len(reports)}. Подробно: python3 exam а1 или python3 exam п8')
    # A multi-ticket inventory is not a student's failing grade.
    return 0


def cli():
    parser=argparse.ArgumentParser(description='Проверяет практические задания 60 экзаменационных билетов АСОС и ПОКС на учебных ВМ Debian 13.',
        formatter_class=argparse.RawDescriptionHelpFormatter,epilog='''
Выберите дисциплину и номер билета: python3 proverka_biletov.py
Все билеты без вопросов: python3 proverka_biletov.py --all
Один билет: python3 proverka_biletov.py asos 1
АСОС № 1 и № 25 с клиента: python3 proverka_biletov.py 192.168.1.1
Подробный отчёт: python3 proverka_biletov.py --full
Если нужно указать роль ВМ или параметры задания, добавьте --guided.
Запросы идут на указанные или определённые из настроек узлы учебной сети.
Скрипт не меняет службы,
не вводит пароли, не разрывает соединения, не запускает playbook и не
пересоздаёт контейнеры. Создаёт только файлы отчёта.

Примеры:
  python3 proverka_biletov.py --list --subject poks
  python3 proverka_biletov.py --subject asos --ticket 18 --show
  python3 proverka_biletov.py --subject asos --ticket 18 --node srv \\
    --student Иванов --set project=exam --set published_port=8080
  python3 proverka_biletov.py --subject asos --ticket 18 --node client \\
    --student Иванов --set web_url=http://192.168.10.5:8080 --set surname=Иванов
  python3 proverka_biletov.py --merge сервер.json клиент.json

Если нужный результат виден только на другой ВМ, запустите тот же файл там
или отметьте результат показа вручную. Для объединения используйте один и
тот же идентификатор студента. В отчёт вводите только наблюдаемые результаты.
Для локальных привилегированных настроек подходят права администратора ВМ;
проверки домашнего каталога, Writer и Remmina делайте под пользователем.
Код возврата: 0 — выбранные пункты подтверждены, 1 — есть несовпадение,
2 — нужны подтверждения или не удалось выполнить запрос.
''')
    parser.add_argument('target',nargs='?',help='IP учебного сервера для запуска с клиента, например 192.168.1.1')
    parser.add_argument('number',type=int_range,nargs='?',help='краткая форма: asos 1 или poks 14')
    parser.add_argument('--menu',action='store_true',help='выбрать предмет и номер в меню')
    parser.add_argument('--all',action='store_true',help='обзор всех билетов без ввода')
    parser.add_argument('--full',action='store_true',help='вывести подробный отчёт в консоль')
    parser.add_argument('--subject','--mdk',type=subject_type,help='asos / АСОС / 02.01 или poks / ПОКС / 02.02')
    parser.add_argument('--ticket',type=int_range,help='номер Word-билета от 1 до 30')
    parser.add_argument('--node',help='роль текущего узла; доступные роли показывает --show')
    parser.add_argument('--stage',choices=('1','2','all'),default='all',help='проверять этап 1, этап 2 или оба (all)')
    parser.add_argument('--set',dest='settings',metavar='ИМЯ=ЗНАЧЕНИЕ',action='append',default=[],help='задать параметр без повторного ввода; список в --show')
    parser.add_argument('--profile',metavar='JSON',help='подставить подготовленные параметры выбранного билета; --set имеет приоритет')
    parser.add_argument('--student',help='идентификатор студента для отчёта')
    parser.add_argument('--list',action='store_true',help='вывести названия билетов')
    parser.add_argument('--coverage',action='store_true',help='показать число критериев с проверкой и с демонстрацией по билетам')
    parser.add_argument('--show',action='store_true',help='показать теорию и критерии выбранного билета')
    parser.add_argument('--theory',action='store_true',help='добавить ручную отметку ответа на теорию')
    prompt_mode=parser.add_mutually_exclusive_group()
    prompt_mode.add_argument('--guided',action='store_true',help='уточнить роль ВМ и параметры задания, записать результаты демонстрации')
    prompt_mode.add_argument('--no-prompt',action='store_true',help='не задавать вопросов даже о предмете и номере билета')
    parser.add_argument('--report',metavar='ПУТЬ',help='сохранить TXT и JSON с этим базовым именем')
    parser.add_argument('--no-report',action='store_true',help='не писать отчёт на диск')
    parser.add_argument('--merge',nargs='+',metavar='JSON',help='объединить отчёты с разных узлов одного билета')
    parser.add_argument('--version',action='version',version='Проверка билетов '+VERSION)
    a=parser.parse_args()
    short=re.fullmatch(r'([aаpп])(\d{1,2})',(a.target or '').casefold())
    if short and not a.number:
        try: a.number=int_range(short[2])
        except argparse.ArgumentTypeError as e: parser.error(str(e))
        a.target='asos' if short[1] in 'aа' else 'poks'
    if a.number:
        if a.subject or a.ticket: parser.error('Укажите предмет и номер одним способом.')
        try: a.subject=subject_type(a.target)
        except argparse.ArgumentTypeError as e: parser.error(str(e))
        a.ticket,a.target=a.number,None
    if a.merge:
        try: merged=combine(a.merge)
        except (Pending,ValueError,OSError,TypeError,KeyError) as e:
            parser.error(clean(e))
        return finish(merged,a)
    if a.coverage:
        print_coverage(a.subject,a.ticket);return 0
    if a.list:
        for s in ((a.subject,) if a.subject else SUBJECTS):
            print(SUBJECTS[s])
            for n in range(1,31): print(f'  {n:02d}. {PLANS[s,n][0]}')
        return 0
    interactive=sys.stdin.isatty() and not a.no_prompt
    if a.all:
        if a.menu or a.target or a.node or a.settings or a.profile or a.show or a.guided or a.theory:
            parser.error('Не сочетайте --all с параметрами индивидуальной проверки.')
        return run_batch(a,parser)
    guided=a.guided and interactive
    if a.guided and not guided: parser.error('Режим --guided требует ввода в терминале.')
    if not a.subject:
        if not interactive:
            parser.print_help();return 0 if len(sys.argv)==1 else 2
        print('Проверка экзаменационных билетов Debian 13\n')
        a.subject=menu('Дисциплина',list(SUBJECTS.items()),subject_type)
        if not a.subject: return 0
    if not a.ticket:
        if not interactive: parser.error('Укажите --ticket 1…30.')
        while not a.ticket:
            x=ask('Номер билета (1–30; ? — список; Enter — выход): ')
            if not x: return 0
            if x=='?':
                for n in range(1,31): print(f'  {n:02d}. {PLANS[a.subject,n][0]}')
            else:
                try: a.ticket=int_range(x)
                except argparse.ArgumentTypeError: print('Нужен номер от 1 до 30.')
    return run_ticket(a,parser,interactive,guided)


def run_ticket(a,parser,interactive=False,guided=False,batch=None):
    title,checks=PLANS[a.subject,a.ticket]
    if a.show:
        print_plan(a.subject,a.ticket);return 0
    if sys.platform!='linux':
        parser.error('Запустите файл в терминале учебной ВМ Debian 13; с ПК можно открыть её консоль в PNetLab.')
    roles=list(dict.fromkeys(c.role for c in checks if a.stage in ('all',c.stage)))
    hostname=clean(socket.gethostname(),100)
    if a.node is not None:
        if a.node not in roles: parser.error('Для выбранных этапов доступны узлы: '+', '.join(roles)+'.')
        node,role_info=a.node,'указана через --node'
    else:
        node,role_info=detect_role(roles,hostname)
    student=clean(a.student or (ask('Студент или номер работы (Enter — без имени): ') if guided else ''),100)
    keys={p.key for c in checks for p in params_in(c)}
    try: values=profile_values(a.profile,a.subject,a.ticket) if a.profile else {}
    except (OSError,ValueError,TypeError,Pending) as e: parser.error(clean(e))
    for old in ('server_name','pc1_name','pc2_name'): values.pop(old,None)
    invalid=values.keys()-keys
    if invalid: parser.error('Неизвестный параметр в профиле. Посмотрите --show: '+clean(', '.join(sorted(invalid))))
    for s in a.settings:
        k,sep,v=s.partition('=')
        if sep and k in ('server_name','pc1_name','pc2_name'): continue
        if not sep or k not in keys: parser.error('Неизвестный параметр. Посмотрите --show: '+clean(k))
        values[k]=v
    if a.target:
        try: target=addr(a.target)
        except Pending as e: parser.error(str(e))
        if not lab_ip(target) or ipaddress.ip_address(target).is_loopback:
            parser.error('Укажите адрес другой ВМ в учебной сети.')
        targets=keys & {'server','srv1','srv2','db_host','dns','time_source'}
        if len(targets)!=1: parser.error('Нет единственного параметра сервера. Используйте --guided.')
        key=targets.pop()
        if values.get(key) and values[key]!=target: parser.error('Указаны разные адреса учебного сервера.')
        values[key]=target
        if a.node is None and (a.subject,a.ticket) in (('asos',1),('asos',25)):
            node,role_info='client','указан адрес проверяемого сервера'
    ctx=Context(values,not guided)
    ctx.ticket=(a.subject,a.ticket)
    if batch is None:
        print(f'\nПроверяю {SUBJECTS[a.subject]}, билет № {a.ticket:02d}: {title}.',flush=True)
    else:
        ctx.cache=batch
    try:
        node,role_info=discover(ctx,checks,roles,node,role_info,a.node is not None)
    except (OSError,ValueError,TypeError,KeyError,IndexError,Pending) as e:
        ctx.notes.append('Автопоиск ограничен: '+clean(e))
    if guided and a.node is None and len(roles)>1:
        print('\nНа каком узле сейчас открыт терминал?')
        node=menu('Узел',[(r,ROLES[r]+' ('+r+')'+(' — определён автоматически' if r==node else '')) for r in roles])
        if not node: return 0
        role_info='выбрана преподавателем'
    consumes_surname=any(p.key=='surname' for c in checks if a.stage in ('all',c.stage) and c.role==node for p in params_in(c))
    if not values.get('surname') and consumes_surname and student and not any(x.isdigit() for x in student):
        if guided:
            values['surname']=ask(f'Фамилия в данных работы [{student}]: ') or student
        elif len(student.split())==1:
            values['surname']=student
    rows=[]
    for stage in ('1','2'):
        selected=a.stage in ('all',stage)
        if selected and batch is None and (guided or a.full): print(f'  Проверяю этап {stage}…',flush=True)
        for idx,c in enumerate(checks):
            if c.stage!=stage: continue
            rid=row_id(c,idx)
            if guided and selected and c.role==node: print(f'  {rid} {c.title}')
            match=check_on_node(ctx,c,node) if selected else Result('skipped','Выбран другой этап.')
            if guided and selected and c.role==node:
                print('     '+LABELS[match.status]+': '+clean(match.note,550))
            note=match.note
            if c.proof and match.status not in ('ok','skipped'): note+=' '+c.proof
            row={'id':rid,'stage':stage,'role':c.role,'title':c.title,'status':match.status,
                 'note':clean(note,700),'observed':now().isoformat(timespec='seconds')}
            if selected and (c.role==node or node=='unknown' or match.status=='ok'): row['origin']=hostname
            if match.evidence: row['evidence']=match.evidence
            rows.append(row)
    theory=None
    if a.theory and interactive:
        print('\nОтвет на теорию: '+get_theory(a.subject,a.ticket))
        entry=manual_entry()
        if entry: theory={'status':entry[0],'note':entry[1]}
    remaining=[r for r in rows if r['status'] in ('pending','other','fail')]
    if remaining and guided:
        choice=ask('\nОтметить результаты демонстрации: 1 — на этом узле, 2 — на всех, Enter — сохранить отчёт: ')
        if choice in ('1','2'):
            by_id={row_id(c,i):c for i,c in enumerate(checks)}
            for r in remaining:
                if choice=='1' and r['role']!=node: continue
                c=by_id[r['id']]
                print(f'  {r["id"]} [{ROLES[c.role]}] {c.title}')
                print('    '+(c.proof or 'Покажите результат, описанный в пункте.'))
                m=manual_entry()
                if m:
                    r['note']=clean(m[1]+f' [До показа: {LABELS[r["status"]]}. {r["note"]}]',700)
                    r['status']=m[0];r['observed']=now().isoformat(timespec='seconds')
                    r.pop('evidence',None)
    doc=make_report(a.subject,a.ticket,student,node,rows,theory)
    try:
        collect_history(ctx,[c for c in checks if a.stage in ('all',c.stage)],node)
    except (OSError,ValueError,TypeError,KeyError,IndexError,Pending):
        ctx.notes.append('Часть дополнительных журналов прочитать не удалось.')
    params={p.key:p for c in checks for p in params_in(c)}
    for k,(v,source) in ctx.auto.items():
        if k in params and values.get(k)==v:
            ctx.notes.append(f'{params[k].label.split(", Enter")[0]}: {v} — {source}.')
    doc.update(hostname=hostname,role_info=role_info,observations=ctx.notes)
    attach_commands(doc,ctx)
    if batch is not None: return doc
    return finish(doc,a)


if __name__=='__main__':
    try:
        sys.exit(cli())
    except KeyboardInterrupt:
        print('\nПроверка прервана.',file=sys.stderr)
        sys.exit(130)
