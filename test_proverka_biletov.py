"""Regression cases for the exam checker; all actual network I/O uses loopback."""
import http.server
import inspect
import json
import re
import shlex
import shutil
import socket
import socketserver
import struct
import subprocess
import sys
import tempfile
import threading
import unittest
from contextlib import contextmanager
from datetime import datetime, timedelta, timezone
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

import proverka_biletov as exam


@contextmanager
def serve(server):
    thread=threading.Thread(target=server.serve_forever,args=(.01,),daemon=True)
    thread.start()
    try:
        yield server.server_address[1]
    finally:
        server.shutdown()
        thread.join(2)
        server.server_close()


def dns_wire(name):
    parts=[s.encode('ascii') for s in name.split('.')]
    return b''.join(bytes([len(s)])+s for s in parts)+b'\0'


class Zone(socketserver.BaseRequestHandler):
    def handle(self):
        packet,client=self.request
        name,end=exam.dns_decode(packet,12)
        kind,_=struct.unpack_from('!HH',packet,end)
        if name!='lab.test' or kind not in (2,6): return
        ns=dns_wire('ns.lab.test')
        value=ns if kind==2 else ns+dns_wire('hostmaster.lab.test')+struct.pack('!IIIII',2026121401,300,120,3600,60)
        flags=0x8400 if self.server.authority else 0x8000
        frame=packet[:2]+struct.pack('!HHHHH',flags,1,1,0,0)+packet[12:end+4]
        client.sendto(frame+b'\xc0\x0c'+struct.pack('!HHIH',kind,1,60,len(value))+value,self.client_address)


class SSHHello(socketserver.BaseRequestHandler):
    def handle(self):
        self.request.sendall(b'SSH-2.0-OpenSSH_test\r\n')


class Page(http.server.BaseHTTPRequestHandler):
    def log_message(self,*_): pass

    def do_GET(self):
        if self.path in ('/basic','/digest'):
            self.send_response(401)
            self.send_header('WWW-Authenticate','Basic realm="Class"' if self.path=='/basic' else 'Digest realm="Basic", nonce="test"')
            self.end_headers()
        else:
            self.send_response(200)
            self.send_header('Content-Type','text/html; charset=utf-8')
            self.end_headers()
            self.wfile.write('<title>Сайт</title><p>Иванов</p>'.encode())


class Measurements(unittest.TestCase):
    def setUp(self): self.ctx=exam.Context({},True)

    def test_plans_reference_defined_probes_and_both_stages(self):
        self.assertEqual(set(exam.PLANS),{(s,n) for s in exam.SUBJECTS for n in range(1,31)})
        for k,(_,checks) in exam.PLANS.items():
            theory=exam.get_theory(*k)
            self.assertTrue(theory.strip())
            self.assertEqual({c.stage for c in checks},{'1','2'})
            for c in checks:
                self.assertIn(c.role,exam.ROLES)
                inspect.signature(getattr(exam,'probe_'+c.probe)).bind(self.ctx,**c.args)

    def test_server_returns_authoritative_soa_and_ns(self):
        server=socketserver.UDPServer(('127.0.0.1',0),Zone)
        server.authority=True
        with serve(server) as port:
            m=exam.probe_dns_zone(self.ctx,'127.0.0.1','lab.test',port)
            self.assertEqual(m.status,'ok')
            self.assertIn('2026121401',m.note)
            server.authority=False
            with self.assertRaisesRegex(exam.Pending,'AA=0'):
                exam.probe_dns_zone(self.ctx,'127.0.0.1','lab.test',port)

    def test_service_needs_a_running_process(self):
        unit=('nginx.service',)
        p=SimpleNamespace(returncode=0,stdout='LoadState=loaded\nActiveState=active\nSubState=exited\nMainPID=0\n')
        with patch.object(exam,'binary',return_value='/usr/bin/systemctl'),patch.object(exam,'call',return_value=p),patch.object(exam,'running_processes',return_value=[]):
            self.assertEqual(exam.probe_service(self.ctx,unit,('nginx',)).status,'fail')
            p.stdout='LoadState=loaded\nActiveState=active\nSubState=running\nMainPID=2718\n'
            live=exam.probe_service(self.ctx,unit,('nginx',))
            self.assertEqual(live.status,'ok')
            self.assertIn('2718',live.note)

    def test_http_and_basic_challenge(self):
        with serve(http.server.ThreadingHTTPServer(('127.0.0.1',0),Page)) as port:
            u=f'http://127.0.0.1:{port}'
            self.assertEqual(exam.probe_http(self.ctx,u,marker='Иванов').status,'ok')
            self.assertEqual(exam.probe_http(self.ctx,u,marker='Петров').status,'fail')
            self.assertEqual(exam.probe_http(self.ctx,u+'/basic',mode='basic_challenge').status,'ok')
            self.assertEqual(exam.probe_http(self.ctx,u+'/digest',mode='basic_challenge').status,'fail')

    def test_tcp_access_and_failed_connect_are_different(self):
        with serve(socketserver.TCPServer(('127.0.0.1',0),SSHHello)) as port:
            ok=exam.probe_tcp(self.ctx,'127.0.0.1',port,ssh=True)
            self.assertEqual(ok.status,'ok')
            self.assertEqual(ok.evidence['outcome'],'open')
            self.assertEqual(exam.probe_tcp(self.ctx,'127.0.0.1',port,blocked=True).status,'fail')
        with socket.socket() as bound, patch.object(exam,'route_source',return_value='127.0.0.1'):
            bound.bind(('127.0.0.1',0))
            miss=exam.probe_tcp(self.ctx,'127.0.0.1',bound.getsockname()[1],blocked=True)
            self.assertEqual(miss.status,'pending')
            self.assertEqual(miss.evidence['outcome'],'refused')

    def test_compose_uses_actual_network_port_and_mount(self):
        db=[True,'sha256:a','repo/mariadb:lab',{},[{'Type':'volume','Destination':'/var/lib/mysql','RW':True}],
            'student-project','db',{'student_net':{}},'healthy']
        web=[True,'sha256:b','repo/portal:v2',{'80/tcp':[{'HostIp':'0.0.0.0','HostPort':'8080'}]},[],
             'student-project','site',{'student_net':{}},None]
        def docker(tool,*args,**_):
            if 'ps' in args: return '3'*64+'\n'+'7'*64+'\n'
            return '\n'.join('\t'.join(json.dumps(x) for x in d) for d in (db,web))
        with patch.object(exam,'output',side_effect=docker),patch.object(exam,'call',return_value=SimpleNamespace(returncode=0,stdout='Compose')):
            for spec,want in [(dict(mode='pair'),'ok'),(dict(mode='persist',port=8080),'ok'),
                              (dict(mode='persist',port=8007),'fail'),(dict(mode='publish'),'pending')]:
                self.assertEqual(exam.probe_compose(exam.Context({},True),**spec).status,want)
            web[7]={'unrelated_net':{}}
            self.assertEqual(exam.probe_compose(exam.Context({},True),mode='pair').status,'fail')
            web[7]=db[7]; db[8]='unhealthy'
            self.assertEqual(exam.probe_compose(exam.Context({},True),mode='pair').status,'fail')
            db[8]='healthy'; db[4][0]['RW']=False
            self.assertEqual(exam.probe_compose(exam.Context({},True),mode='persist',port=8080).status,'fail')

    def test_sql_counts_do_not_imply_surname(self):
        def query(sql,_):
            if 'COUNT(*) FROM information_schema.SCHEMATA' in sql: return '1\n'
            if 'FROM information_schema.TABLES' in sql: return 'archive\nstudents\n'
            if 'LIMIT 3' in sql: return '2\n'
            if 'COLUMN_NAME' in sql: return 'family_name\n'
            if 'SELECT EXISTS' in sql: return '1\n'
            raise AssertionError(sql)
        with patch.object(exam,'database_query',side_effect=query):
            no_name=exam.probe_db(self.ctx,'exam',check='counts')
            self.assertEqual(no_name.status,'pending')
            self.assertIn('students — 2',no_name.note)
            self.assertEqual(exam.probe_db(self.ctx,'exam',check='counts',marker='Иванов').status,'ok')
        with patch.object(exam,'database_query',side_effect=lambda sql,sock:'3\n' if 'LIMIT 3' in sql else query(sql,sock)):
            m=exam.probe_db(self.ctx,'exam',check='counts',marker='Иванов')
            self.assertEqual(m.status,'fail')
            self.assertIn('3 и более',m.note)

    def test_chrony_source_selection_and_tracking(self):
        samples='^* 10.20.10.10 2 6 377 12 -23us[-32us] +/- 10ms\n'
        for status,want in [('Normal','ok'),('Not synchronised','pending')]:
            def chrony(_, *args, **__):
                return samples if 'sources' in args else f'Leap status     : {status}\n'
            with patch.object(exam,'output',side_effect=chrony):
                m=exam.probe_chrony(self.ctx,'10.20.10.10')
                self.assertEqual(m.status,want)
                if want=='ok': self.assertIn('-23us',m.note)
                self.assertEqual(exam.probe_chrony(self.ctx,'10.20.10.11').status,'fail')

    def test_ospf_needs_configuration_on_same_link_as_full(self):
        out=['eth0 is up\n  Internet Address 10.7.0.1/24, Area 0.0.0.0\n  Message Digest authentication is enabled\n']
        def frr(_,__ ,cmd):
            if 'neighbor' in cmd: return '10.7.0.2 1 Full/DR 12m 38s 10.7.0.2 eth0:10.7.0.1 0 0 0\n'
            if 'interface' in cmd: return out[0]
            return 'O>* 10.8.0.0/24 [110/2] via 10.7.0.2, eth0\n'
        with patch.object(exam,'output',side_effect=frr):
            m=exam.probe_ospf(self.ctx,area0=True,md5=True,routes=True)
            self.assertEqual(m.status,'ok')
            self.assertIn('10.8.0.0/24',m.note)
            out[0]=out[0].replace('eth0','eth1')
            self.assertEqual(exam.probe_ospf(self.ctx,area0=True,md5=True).status,'pending')

    def test_nfs_access_requires_target_mount(self):
        with tempfile.TemporaryDirectory() as d:
            share=Path(d)/'share'; share.mkdir()
            work=share/'work'; work.touch()
            nfs={'target':str(share),'source':'10.7.0.2:/srv/shared','fstype':'nfs4','options':'rw'}
            def mount(path):
                p=Path(path)
                return p,nfs if p.is_relative_to(share) else {'target':'/','fstype':'ext4'}
            with patch.object(exam,'mount',side_effect=mount),patch.object(exam.os,'getuid',return_value=1000),patch.object(exam.os,'access',return_value=True):
                self.assertEqual(exam.probe_access(self.ctx,str(Path(d)/'elsewhere'),nfs_mount=str(share)).status,'fail')
                self.assertEqual(exam.probe_access(self.ctx,str(work),nfs_mount=str(share)).status,'ok')
                nfs['options']='ro'
                self.assertIn('только для чтения',exam.probe_access(self.ctx,str(work),nfs_mount=str(share)).note)

    def test_dhcp_server_matches_mac_and_address(self):
        with tempfile.TemporaryDirectory() as d:
            f=Path(d)/'dhcp.leases'
            f.write_text('0 52:54:00:12:34:56 10.20.20.5 pc1 *\n',encoding='utf-8')
            with patch.object(exam,'probe_service',return_value=exam.Result('ok','Работает dnsmasq.')),patch.object(exam,'output',return_value='UNCONN 0 0 0.0.0.0:67 0.0.0.0:*\n'):
                good=exam.probe_dhcp_server(self.ctx,'10.20.20.5','52:54:00:12:34:56',str(f))
                self.assertEqual(good.status,'ok')
                self.assertEqual(exam.probe_dhcp_server(self.ctx,'10.20.20.5','52:54:00:12:aa:56',str(f)).status,'pending')
                f.write_text('1 52:54:00:12:34:56 10.20.20.5 pc1 *\n',encoding='utf-8')
                self.assertEqual(exam.probe_dhcp_server(self.ctx,'10.20.20.5','52:54:00:12:34:56',str(f)).status,'pending')

    def test_ldap_compares_versions_not_only_dn(self):
        dn='uid=student,ou=students,dc=college,dc=test'
        data=f'dn: {dn}\nentryUUID: uid1\nentryCSN: 202612140200Z#000000#000#000000\n'
        with patch.object(exam,'output',side_effect=[data,data,data,data.replace('0200Z','0100Z')]):
            args=(self.ctx,'10.7.0.1','dc=college,dc=test')
            self.assertEqual(exam.probe_ldap(*args,replica='10.7.0.2',changed_dn=dn).status,'ok')
            self.assertEqual(exam.probe_ldap(*args,replica='10.7.0.2',changed_dn=dn).status,'fail')

    def test_static_address_requires_saved_configuration(self):
        links=[{'ifname':'eth0','addr_info':[{'scope':'global','local':'10.7.0.2','prefixlen':24,'valid_life_time':'forever'}]}]
        with patch.object(exam,'machine_addresses',return_value=links),patch.object(exam,'configured_static_address',side_effect=['','/etc/network/interfaces']):
            self.assertEqual(exam.probe_ip(self.ctx,'10.7.0.2',static=True).status,'pending')
            self.assertEqual(exam.probe_ip(self.ctx,'10.7.0.2',static=True).status,'ok')

    def test_saved_ansible_recap_is_evidence_for_demonstration(self):
        with tempfile.TemporaryDirectory() as d:
            f=Path(d)/'recap.txt'
            f.write_text('PLAY RECAP ************************\nlab1 : ok=2 changed=0 unreachable=0 failed=0 skipped=1\n',encoding='utf-8')
            m=exam.probe_ansible_recap(self.ctx,str(f),target='lab1')
            self.assertEqual(m.status,'pending')
            self.assertIn('changed=0',m.note)


class Reports(unittest.TestCase):
    def test_merge_requires_two_roles_same_target_and_recent_measurements(self):
        stamp=datetime.now(timezone.utc)
        _,checks=exam.PLANS['asos',20]
        def doc(role, host, ip, moment, kind, student='work-20-a'):
            rows=[]
            for i,c in enumerate(checks):
                state='other'
                row={'id':exam.row_id(c,i),'stage':c.stage,'role':c.role,'title':c.title,'note':'test',
                     'observed':moment.isoformat(),'origin':role}
                if c.role==role and c.probe=='tcp':
                    state='ok' if kind=='open' else 'pending'
                    row['evidence']={'kind':'tcp','outcome':kind,'ip':host,'port':22,'source':ip}
                row['status']=state
                rows.append(row)
            return exam.make_report('asos',20,student,role,rows)
        a=doc('admin','10.20.0.1','10.20.0.2',stamp,'open')
        with tempfile.TemporaryDirectory() as d:
            f,g,h=[Path(d)/(x+'.json') for x in ('a','b','combined')]
            def save(path,data): path.write_text(json.dumps(data),encoding='utf-8')
            save(f,a)
            for target,source,delta,expected in [('10.20.0.1','10.20.0.3',6,'ok'),
                                               ('10.20.0.9','10.20.0.3',6,'pending'),
                                               ('10.20.0.1','10.20.0.2',6,'pending'),
                                               ('10.20.0.1','10.20.0.3',901,'pending')]:
                b=doc('limited',target,source,stamp+timedelta(seconds=delta),'timeout')
                save(g,b)
                merged=exam.combine([f,g])
                row=next(x for x in merged['rows'] if x['role']=='limited' and x.get('evidence'))
                self.assertEqual(row['status'],expected)
                self.assertEqual(bool(row.get('compared')),expected=='ok')
                save(h,merged)
                self.assertEqual(next(x for x in exam.combine([f,h])['rows'] if x['id']==row['id'])['status'],expected)
            save(g,doc('limited','10.20.0.1','10.20.0.3',stamp,'timeout',student='different'))
            with self.assertRaises(ValueError): exam.combine([f,g])
            a['student']=''
            save(f,a)
            save(g,doc('limited','10.20.0.1','10.20.0.3',stamp,'timeout',student=''))
            with self.assertRaises(ValueError): exam.combine([f,g])

    def test_profile_is_scoped_to_ticket(self):
        with tempfile.TemporaryDirectory() as d:
            p=Path(d)/'profile.json'
            p.write_text('{"subject":"asos","ticket":18,"settings":{"project":"test"}}',encoding='utf-8')
            self.assertEqual(exam.profile_values(p,'asos',18),{'project':'test'})
            with self.assertRaises(ValueError): exam.profile_values(p,'poks',18)
            p.write_text('{"subject":"asos","ticket":18,"settings":{"project":"test","project":"other"}}',encoding='utf-8')
            with self.assertRaises(ValueError): exam.profile_values(p,'asos',18)

    @unittest.skipUnless(shutil.which('script'),'util-linux script is needed for a real terminal')
    def test_quick_terminal_asks_subject_then_ticket_only(self):
        p=Path(exam.__file__).resolve()
        cmd=shlex.join([sys.executable,str(p),'--no-report'])
        for values,name in [('АСОС\n12\n','АСОС'),('2\n1\n','ПОКС')]:
            result=subprocess.run(['script','-qec',cmd,'/dev/null'],input=values,
                                  capture_output=True,text=True,timeout=12)
            text=result.stdout
            self.assertIn(result.returncode,(0,1,2),result.stderr+text)
            self.assertLess(text.index('Предмет (Enter'),text.index('Номер билета (1–30'))
            self.assertLess(text.index('Номер билета (1–30'),text.index('ОТЧЁТ О ПРОВЕРКЕ'))
            self.assertIn(name+', МДК',text)
            self.assertIn('Итог: подтверждено',text)
            self.assertEqual(text.count('Enter — выход'),2)
            self.assertNotIn('Traceback',text)


if __name__=='__main__':
    unittest.main()
