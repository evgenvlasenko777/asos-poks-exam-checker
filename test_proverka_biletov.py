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
        with patch.object(exam,'output',side_effect=docker),patch.object(exam,'call',return_value=SimpleNamespace(returncode=0,stdout='Compose')), \
             patch.object(exam,'http_get',side_effect=ConnectionRefusedError):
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



class EvidenceTests(unittest.TestCase):
    def setUp(self):
        self.ctx=exam.Context({},True)
        self.ctx.ticket=('asos',1)
        self.ctx.cache['local_ips']={'192.168.1.1'}
        self.checks=exam.PLANS['asos',1][1]
        self.stamp=exam.now().timestamp()-1
        self.peer='192.168.1.2'

    def events(self,*messages):
        self.ctx.cache.pop('ssh_logins',None)
        self.ctx.cache['events','ssh']=([exam.Event(self.stamp-d,src,msg) for d,src,msg in messages],['journalctl'])

    def login(self,method='password',peer=None,user='student',port=45217,accepted=True):
        return f'{"Accepted" if accepted else "Failed"} {method} for {user} from {peer or self.peer} port {port} ssh2'

    def active(self):
        self.ctx.cache['ssh_sockets']=([('192.168.1.1',22,self.peer,45217)],[],{22})

    def test_running_session_password_confirms_access_not_key(self):
        self.active()
        self.events((5,'journalctl',self.login()))
        with patch.object(exam,'host_aliases',return_value={}),patch.object(exam,'saved_hostname',return_value='debian'):
            role,_=exam.discover(self.ctx,self.checks,['srv','client'],'unknown','',False)
        self.assertEqual(role,'srv')
        self.assertEqual(self.ctx.get('client_ip'),self.peer)
        self.assertEqual(self.ctx.get('ssh_user'),'student')
        self.assertEqual(exam.check_on_node(self.ctx,self.checks[1],role).status,'ok')
        tcp=exam.check_on_node(self.ctx,self.checks[2],role)
        self.assertEqual(tcp.status,'ok')
        self.assertEqual(tcp.evidence['kind'],'ssh_session')
        self.assertIn('password',tcp.note)
        history=exam.check_on_node(self.ctx,self.checks[4],role)
        self.assertEqual(history.status,'pending')
        self.assertIn('по паролю: 1',history.note)

    def test_only_live_connection_with_matching_peer_and_source_port(self):
        self.active()
        for change,age in [({'peer':'192.168.1.5'},1),({'port':45555},1),({},1200),
                           ({'peer':'127.0.0.1'},1),({'peer':'192.168.1.1'},1),({'accepted':False},1)]:
            self.events((age,'journalctl',self.login(**change)))
            self.assertIsNone(exam.inbound_proof(self.ctx,self.checks[2]))
        self.events((1,'journalctl',self.login()))
        self.ctx.values['ssh_port']='2222'
        self.assertIsNone(exam.inbound_proof(self.ctx,self.checks[2]))

    def test_same_user_and_client_refusal_required_no_duplicate_forwarded_log(self):
        key=self.login('publickey')+': ED25519 SHA256:must_not_be_in_report'
        for change,age in [({'user':'another'},5),({'peer':'192.168.1.4'},5),({},1300)]:
            self.events((age,'journalctl',self.login(accepted=False,**change)),(0,'journalctl',key))
            self.assertEqual(exam.probe_ssh_history(self.ctx).status,'pending')
        refused=self.login(accepted=False)
        self.events((20,'journalctl',refused),(20,'auth.log','srv1 sshd-session[505]: '+refused),
                    (0,'auth.log','srv1 sshd[908]: '+key))
        m=exam.probe_ssh_history(self.ctx)
        self.assertEqual(m.status,'ok')
        self.assertNotIn('must_not_be_in_report',m.note)
        self.assertEqual(exam.probe_ssh_history(self.ctx,2).status,'pending')

    def test_journal_filters_spoofed_stale_and_future_records(self):
        def row(delta,exe):
            return json.dumps({'MESSAGE':self.login('publickey'),'_EXE':exe,
                               '__REALTIME_TIMESTAMP':str(int((self.stamp+delta)*1e6))})
        exe='/usr/lib/openssh/sshd-session'
        body='\n'.join([row(0,'/usr/bin/logger'),row(-60,exe),row(100,exe),row(-9999,exe),'not json'])
        with patch.object(exam,'call',return_value=SimpleNamespace(stdout=body,returncode=0)) as run, \
             patch.object(exam,'recent_since',return_value=self.stamp-7200):
            events,_=exam.recent_events(self.ctx,'ssh',programs=('sshd','sshd-session'))
            self.assertIn('-b',run.call_args.args)
            self.assertEqual(len(events),1)
            self.assertAlmostEqual(events[0].time,self.stamp-60,places=4)

    def test_client_debian_active_ssh_no_set_and_closed_icmp(self):
        self.events()
        self.ctx.cache['local_ips']={'192.168.1.2'}
        ss='0 0 192.168.1.2:42128 192.168.1.1:2222 users:(("ssh",pid=834,fd=3))'
        with patch.object(exam,'output',side_effect=[ss,'']),patch.object(exam,'saved_hostname',return_value='debian'), \
             patch.object(exam,'host_aliases',return_value={}):
            node,_=exam.discover(self.ctx,self.checks,['srv','client'],'unknown','',False)
        self.assertEqual(node,'client')
        self.assertEqual(self.ctx.get('server'),'192.168.1.1')
        self.assertEqual(self.ctx.get('ssh_port'),'2222')
        with patch.object(exam,'call',return_value=SimpleNamespace(returncode=1)), \
             patch.object(exam,'tcp_measurement',return_value=exam.Result('ok','Работает SSH')) as measurement:
            self.assertEqual(exam.check_on_node(self.ctx,self.checks[1],node).status,'ok')
            self.assertEqual(exam.check_on_node(self.ctx,self.checks[2],node).status,'ok')
            self.assertEqual(measurement.call_count,1)
        self.ctx.values['server']='192.168.1.2'
        self.assertEqual(exam.check_on_node(self.ctx,self.checks[2],node).status,'pending')

    def test_real_file_fallback_modern_and_legacy_dates(self):
        stamp=datetime.now(timezone.utc).replace(microsecond=0)
        with tempfile.TemporaryDirectory() as d:
            f=Path(d)/'auth.log'
            f.write_text(stamp.isoformat()+' srv sshd-session[76]: '+self.login()+'\n'+
                         (stamp-timedelta(days=1)).isoformat()+' srv sshd[876]: '+self.login('publickey')+'\n')
            with patch.object(exam,'call',side_effect=exam.Pending('no journal')), \
                 patch.object(exam,'recent_since',return_value=stamp.timestamp()-7200):
                exam.recent_events(self.ctx,'ssh',programs=('sshd',),files=(str(f),))
                logs,sources=exam.ssh_logins(self.ctx)
            self.assertEqual(sources,['auth.log'])
            self.assertEqual([x.method for x in logs],['password'])
        event=exam.file_event('Dec 31 23:59:59 srv sshd[35]: '+self.login(),'auth.log',datetime(2027,1,1).timestamp())
        self.assertEqual(datetime.fromtimestamp(event.time).year,2026)


    @unittest.skipUnless(exam.binary('sshd') and shutil.which('ssh-keygen'),'OpenSSH server tools required')
    def test_real_openssh_include_and_match_separate_student_root(self):
        # sshd -T only; no listener, no access to the machine's private host keys.
        self.events()
        self.active()
        with tempfile.TemporaryDirectory() as td:
            d=Path(td)
            subprocess.run(['ssh-keygen','-q','-t','ed25519','-N','','-f',str(d/'host')],check=True)
            (d/'config').write_text(f'Include {d}/rules\n')
            original=exam.output
            def configured(tool,*args,**kw):
                return original(tool,*args,'-f',str(d/'config'),'-h',str(d/'host'),**kw)
            with patch.object(exam,'output',side_effect=configured):
                for allowed in ('yes','no'):
                    (d/'rules').write_text('Port 2250\nPermitRootLogin yes\nPubkeyAuthentication no\n'
                                          f'Match User student Address {self.peer}\n PubkeyAuthentication {allowed}\n'
                                          'Match User root\n PermitRootLogin no\n')
                    m=exam.probe_sshd(self.ctx,'keys','student',self.peer,2250)
                    self.assertEqual(m.status,'ok' if allowed=='yes' else 'fail',m.note)
                    self.assertIn('PermitRootLogin=no',m.note)

    def test_different_saved_ip_methods_and_prefix_mismatch(self):
        for stanza,expected in [('iface ens18 inet static\n address 192.168.1.1/24',True),
                               ('iface ens18 inet static\n address 192.168.1.1\n netmask 255.255.255.0',True),
                               ('iface ens18 inet manual\n post-up ip addr add 192.168.1.1/24 dev ens18',True),
                               ('iface ens18 inet static\n address 192.168.1.1/28',False),
                               ('iface ens17 inet static\n address 192.168.1.1/24',False)]:
            with patch.object(exam,'ifupdown_files',return_value=[('/etc/network/interfaces.d/lab',stanza)]), \
                 patch.object(exam,'binary',return_value=None):
                self.assertEqual(bool(exam.configured_static_address('ens18','192.168.1.1',24)),expected,stanza)

    def test_ban_requires_matching_ssh_fail_and_duration(self):
        start=exam.Event(self.stamp-60,'fail2ban.log','[sshd] Ban '+self.peer)
        end=exam.Event(self.stamp,'fail2ban.log','[sshd] Unban '+self.peer)
        self.ctx.cache['events','ban']=([start,end],[])
        self.events((61,'journalctl',self.login(accepted=False)))
        with patch.object(exam,'output',side_effect=['60','300','60']):
            self.assertEqual(exam.probe_ban_history(self.ctx).status,'ok')
            self.assertEqual(exam.probe_ban_history(self.ctx).status,'pending')
            self.events((61,'journalctl',self.login(accepted=False,peer='192.168.1.5')))
            self.assertEqual(exam.probe_ban_history(self.ctx).status,'pending')


    def test_dns_reverse_uses_unique_address_without_grading_its_own_answer(self):
        self.ctx.ticket=('asos',2)
        self.ctx.values['dns']='10.0.0.53'
        checks=exam.PLANS['asos',2][1]
        host='web.lab.test'
        ip='10.1.2.3'
        reverse='3.2.1.10.in-addr.arpa'
        with patch.object(exam,'query_dns',side_effect=[(0,[(host,1,ip)]),(0,[(reverse,12,host)])]) as query:
            self.assertEqual(exam.verify_check(self.ctx,checks[2]).status,'pending')
            self.assertEqual(exam.verify_check(self.ctx,checks[5]).status,'ok')
            self.assertEqual(query.call_args.args[2],reverse)

    def test_unusual_timer_name_and_reset_calendar(self):
        def command(bin_name,cmd,*args,**kwargs):
            return {'list-units':'lab.timer loaded active waiting\n',
                    'cat':'OnCalendar=*-*-* 08:00:00\nUnit=lab.service\n',
                    'show':'/usr/bin/systemctl restart dnsmasq.service'}[cmd]
        with patch.object(exam,'binary',side_effect=lambda name: name=='systemctl'), \
             patch.object(exam,'active_unit',return_value=True),patch.object(exam,'output',side_effect=command), \
             patch.object(exam,'read_text',return_value=''):
            m=exam.probe_schedule(self.ctx,'dnsmasq','08:00')
            self.assertEqual(m.status,'ok',m.note)
            self.assertIn('lab.timer',m.note)
            with patch.object(exam,'output',return_value='OnCalendar=08:00\nOnCalendar=\nOnCalendar=09:00\n'):
                self.assertEqual(exam.timer_check('lab.timer','08:00','dnsmasq').status,'pending')

    def test_server_report_with_explicit_login_and_session_can_be_merged(self):
        self.active()
        self.events((2,'journalctl',self.login()))
        rows=[]
        for i,c in enumerate(self.checks):
            m=exam.check_on_node(self.ctx,c,'srv') if c.role=='client' else exam.pending('нет данных')
            row={'id':exam.row_id(c,i),'stage':c.stage,'role':c.role,'title':c.title,'observed':exam.now().isoformat(),
                 'status':m.status,'note':m.note}
            if m.evidence: row['evidence']=m.evidence
            rows.append(row)
        doc=exam.make_report('asos',1,'work-1','srv',rows)
        exam.validate_report(doc)
        rows[2]['evidence']['source']='192.168.1.1'
        with self.assertRaises(ValueError): exam.validate_report(doc)


    def test_history_selects_target_but_requires_live_ssh(self):
        self.events()
        self.ctx.cache['ssh_sockets']=([],[],set())
        commands=['  22  sudo ssh -p 2222 user@192.168.1.2','ssh 192.168.1.1','ssh 8.8.8.8',
                  'ssh 192.168.1.5; echo bad','curl -u user:SECRET http://192.168.1.4/',
                  'ssh -oProxyCommand=foo 192.168.1.6','curl http://192.168.1.8:8080/']
        with patch.object(exam,'history_lines',return_value=commands),patch.object(exam,'ssh_targets',return_value=set()), \
             patch.object(exam,'host_aliases',return_value={}),patch.object(exam,'saved_hostname',return_value='debian'):
            node,_=exam.discover(self.ctx,self.checks,['srv','client'],'unknown','',False)
        self.assertEqual(node,'client')
        self.assertEqual(self.ctx.get('server'),self.peer)
        self.assertEqual(self.ctx.get('ssh_port'),'2222')
        self.assertEqual(self.ctx.cache['hints']['http'],'http://192.168.1.8:8080/')
        self.assertNotIn('SECRET',repr(self.ctx.cache))
        with patch.object(exam,'tcp_measurement',return_value=exam.Result('fail','нет ответа')) as probe:
            self.assertEqual(exam.check_on_node(self.ctx,self.checks[2],node).status,'pending')
            probe.assert_called_once_with(self.ctx,self.peer,'2222',True,False)

    def test_conflicting_targets_do_not_pick_one_or_execute_history(self):
        lines=['ssh student@10.0.0.1','ssh 10.0.0.2','curl http://10.0.0.3/remove',
               'curl https://user:secret@10.0.0.9','curl http://10.0.0.3/?password=abc',
               'ssh $(touch /tmp/fake)','reboot','ssh 127.0.0.1']
        with patch.object(exam,'history_lines',return_value=lines),patch.object(exam,'call',side_effect=AssertionError):
            self.assertEqual(exam.history_hints(self.ctx),{})

    def test_closed_session_separates_old_success_from_current_remote_access(self):
        self.ctx.cache['ssh_sockets']=([],[],{22})
        self.events((6,'journalctl',self.login()))
        with patch.object(exam,'ssh_banner',return_value=exam.Result('ok','ответ SSH')):
            self.assertIn('момент входа',exam.check_on_node(self.ctx,self.checks[1],'srv').note)
            self.assertEqual(exam.check_on_node(self.ctx,self.checks[2],'srv').status,'pending')
        self.events((1800,'journalctl',self.login()))
        self.assertEqual(exam.check_on_node(self.ctx,self.checks[1],'srv').status,'other')

    def test_dhcp_ack_needs_a_matching_active_lease(self):
        self.ctx.ticket=('poks',13)
        ip='10.20.20.5'
        mac='52:54:00:12:34:56'
        event=exam.Event(self.stamp,'journalctl',f'DHCPACK(ens18) {ip} {mac} pc1')
        self.ctx.cache['events','dhcp']=([event],['journalctl'])
        with patch.object(exam,'read_text',side_effect=exam.Pending('нет')):
            exam.dhcp_hints(self.ctx)
        self.assertEqual(self.ctx.get('client_mac'),mac)
        with tempfile.TemporaryDirectory() as d,patch.object(exam,'output',return_value='UDP/67'), \
             patch.object(exam,'probe_service',return_value=exam.Result('ok','dnsmasq')):
            path=Path(d)/'lease'
            for expires,status in [(1,'pending'),(0,'ok')]:
                path.write_text(f'{expires} {mac} {ip} pc1 *\n')
                self.assertEqual(exam.probe_dhcp_server(self.ctx,ip,self.ctx.get('client_mac'),str(path)).status,status)

    def test_bind_local_query_not_client_resolver(self):
        self.ctx.ticket=('asos',2)
        self.ctx.cache['listeners']=[('named','udp','192.168.1.1',53)]
        checks=exam.PLANS[self.ctx.ticket][1]
        with patch.object(exam,'history_lines',return_value=[]),patch.object(exam,'configured_resolver',return_value=('10.0.0.1','resolver')):
            exam.discover(self.ctx,checks,['srv','client'],'srv','',True)
        with patch.object(exam,'query_dns',return_value=(0,[('www.lab.test',5,'web.lab.test')])) as query:
            self.assertEqual(exam.check_on_node(self.ctx,checks[7],'srv').status,'ok')
            self.assertEqual(query.call_args.args[0],'192.168.1.1')
            self.assertEqual(exam.check_on_node(self.ctx,checks[4],'srv').status,'other')

    def test_poks_useradd_must_be_verified_in_nss(self):
        self.ctx.ticket=('poks',8)
        event=exam.Event(self.stamp,'journalctl','new user: name=testusr, UID=1022, GID=1022, home=/home/testusr')
        self.ctx.cache['events','accounts']=([event],['journalctl'])
        exam.recent_local_user(self.ctx,'pc1')
        self.assertEqual(self.ctx.get('pc1_user'),'testusr')
        self.assertFalse(self.ctx.get('pc2_user'))
        with patch.object(exam,'call',return_value=SimpleNamespace(stdout='testusr:x:1022:1022::/home/testusr:/bin/bash',returncode=0)) as run:
            self.assertEqual(exam.check_on_node(self.ctx,exam.PLANS['poks',8][1][0],'pc1').status,'ok')
            run.assert_called_once_with('getent','passwd','testusr')

    @unittest.skipUnless(shutil.which('bash'),'Bash needed')
    def test_bash_reads_unflushed_history_without_copying_it_to_reports(self):
        launcher=Path(exam.__file__).with_name('start')
        with tempfile.TemporaryDirectory() as d:
            base=Path(d)/'check'
            cmd='set -o history\nhistory -s "sudo apt install -y pkgtestone pkgtesttwo pkgtestthree"\nhistory -s "echo SECRET"\nsource "$1" p16 --report "$2"'
            r=subprocess.run(['bash','--noprofile','--norc','-c',cmd,'bash',str(launcher),str(base)],
                             stdin=subprocess.DEVNULL,text=True,capture_output=True,timeout=12,cwd=d)
            report=base.with_suffix('.json').read_text()
            self.assertIn('pkgtestthree',report)
            self.assertIn('history',report)
            self.assertNotIn('sudo apt',report)
            self.assertNotIn('SECRET',report+r.stdout+r.stderr)


class Automatic(unittest.TestCase):
    def test_batch_has_all_tickets_and_no_input(self):
        import contextlib,io
        with tempfile.TemporaryDirectory() as td, patch.object(sys,'argv',['exam','--all','--report',td+'/all']), \
             patch('builtins.input',side_effect=AssertionError),patch.object(exam,'call',side_effect=exam.Pending('нет доступа')), \
             patch.object(exam,'resolve',side_effect=exam.Pending('ВМ без сети')), \
             patch.object(exam.socket,'getaddrinfo',side_effect=OSError), \
             patch.object(exam,'running_processes',return_value=[]),contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(exam.cli(),0)
            docs=json.loads((Path(td)/'all.json').read_text())['reports']
            self.assertEqual({(d['subject'],d['ticket']) for d in docs},set(exam.PLANS))
            for d in docs:
                for r in d['rows']:
                    if r['status'] not in exam.GOOD:
                        self.assertTrue(r['commands'] and r['expected'].strip())

    def test_partial_web_check_must_fetch_page_before_asking_for_marker(self):
        ctx=exam.Context({},True)
        with serve(http.server.ThreadingHTTPServer(('127.0.0.1',0),Page)) as port:
            ctx.values['web_url']=f'http://127.0.0.1:{port}/'
            check=exam.PLANS['asos',18][1][-1]
            got=exam.verify_check(ctx,check)
            self.assertEqual(got.status,'pending')
            self.assertIn('HTTP 200',got.note)
            ctx.values['surname']='Иванов'
            self.assertEqual(exam.verify_check(ctx,check).status,'ok')

    def test_nonstandard_name_does_not_block_service(self):
        ctx=exam.Context({},True)
        ctx.ticket=('poks',4)
        with patch.object(exam,'binary',return_value=None), \
             patch.object(exam,'running_processes',return_value=[('nginx',['nginx'])]):
            ctx.cache['listeners']=[]
            self.assertEqual(exam.check_on_node(ctx,exam.PLANS[ctx.ticket][1][0],'unknown').status,'ok')

    def test_short_launch_without_prompts(self):
        for key,label in [('а1','АСОС № 1:'),('p8','ПОКС № 8:')]:
            r=subprocess.run([sys.executable,str(Path(exam.__file__).parent),key,'--no-report'],
                             stdin=subprocess.DEVNULL,text=True,capture_output=True,timeout=25)
            self.assertIn(label,r.stdout,r.stderr)
            self.assertNotIn('Enter — выход',r.stdout)

    def test_commands_for_every_criterion_and_hostname_scope(self):
        names=set()
        for (s,n),(_,checks) in exam.PLANS.items():
            for c in checks:
                if c.probe=='hostname' or any(p.key in ('server_name','pc1_name','pc2_name') for p in exam.params_in(c)): names.add((s,n))
                cmds=exam.commands_for(exam.Context({},True),c,s,n)
                self.assertTrue(cmds and all(cmd.strip() for cmd in cmds),(s,n,c.title))
        self.assertFalse(names)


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
        cmd=shlex.join([sys.executable,str(p.parent),'--no-report'])
        for values,name in [('АСОС\n12\n','АСОС'),('2\n1\n','ПОКС')]:
            result=subprocess.run(['script','-qec',cmd,'/dev/null'],input=values,
                                  capture_output=True,text=True,timeout=12)
            text=result.stdout
            self.assertIn(result.returncode,(0,1,2),result.stderr+text)
            self.assertLess(text.index('Дисциплина (Enter'),text.index('Номер билета (1–30'))
            self.assertLess(text.index('Номер билета (1–30'),text.index('Проверяю '+name))
            self.assertIn('• подтверждено',text)
            self.assertNotIn('На каком узле сейчас',text)
            self.assertNotIn('Студент или номер работы (Enter',text)
            self.assertEqual(text.count('Enter — выход'),2)
            self.assertNotIn('Traceback',text)


if __name__=='__main__':
    unittest.main()
