#!/usr/bin/env python3
"""Replay every exact source module, with a pinned Lean 4 and Mathlib.
No compiled project objects are distributed or trusted. Receipts bind a module
to its source, transitive dependency object hashes, compiler version and pin.
"""
import argparse, concurrent.futures as cf, hashlib, json, os, re, subprocess, sys
from pathlib import Path
from collections import defaultdict,deque
P=Path(__file__).resolve().parent
def sha(f): return hashlib.sha256(f.read_bytes()).hexdigest()
def run(cmd,cwd): return subprocess.check_output(cmd,cwd=cwd,text=True).strip()
def rel(m,suffix):return Path(*m.split('.')).with_suffix(suffix)
arg=argparse.ArgumentParser()
arg.add_argument('--jobs',type=int,default=2)
arg.add_argument('--build-dir',type=Path,default=P/'replay-build')
arg.add_argument('--vendor-project',type=Path,default=P,help='Optional independently pinned local Mathlib package cache')
arg.add_argument('--lean',type=Path,help='Optional exact pinned Lean executable; default from lake env')
arg.add_argument('--fresh',action='store_true',help='Recheck every module, overwriting only generated replay artifacts')
a=arg.parse_args();assert a.jobs>0
V=a.vendor_project.resolve();B=a.build_dir.resolve()
manifest=json.loads((P/'source-manifest.json').read_text())
modules=manifest['modules']; final=manifest['final_module']
assert final in modules and manifest['final_theorems']
lean=str(a.lean.resolve()) if a.lean else run(['lake','env','which','lean'],V)
ver=run([lean,'--version'],V);assert '4.22.0' in ver and 'ba2cbbf09d4978f416e0ebd1fceeebc2c4138c05' in ver,ver
locked=json.loads((P/'lake-manifest.json').read_text())['packages']
actual=json.loads((V/'lake-manifest.json').read_text())['packages']
assert {(x['name'],x['rev']) for x in locked}=={(x['name'],x['rev']) for x in actual}
rev=manifest['mathlib_revision'];assert next(x['rev'] for x in locked if x['name']=='mathlib')==rev
vendor=[]
for package in locked:
 directory=(V/'.lake/packages'/package['name']).resolve()
 assert directory.is_relative_to((V/'.lake/packages').resolve()),directory
 assert run(['git','-C',str(directory),'rev-parse','HEAD'],V)==package['rev'],package['name']
 assert not run(['git','-C',str(directory),'status','--porcelain','--untracked-files=no'],V),package['name']
 d=directory/'.lake/build/lib/lean'
 if d.exists():vendor.append(str(d))
env={k:v for k,v in os.environ.items() if k not in ('LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','LEAN_SYSROOT_OVERRIDE')}
out=B/'obj';logs=B/'logs';logs.mkdir(parents=True,exist_ok=True)
env['LEAN_PATH']=os.pathsep.join([str(out),*vendor])
allow={'propext','Classical.choice','Quot.sound'}
def valid_log(text):
 return not re.search(r'error:|sorryAx|ofReduceBool|declaration uses .sorry.',text) and all(set(re.split(r',\s*',z.strip()))<=allow for z in re.findall(r'depends on axioms: \[([^\]]+)\]',text))
for m,rec in modules.items():
 f=P/rec['path'];assert sha(f)==rec['sha256'],f
 def deps(): return [v for line in f.read_text().splitlines() if line.startswith('import ') for v in line.split()[1:] if v in modules]
 assert deps()==rec['imports'],f
hashes={}
def compile_one(m):
 p=modules[m];f=P/p['path'];ob=out/rel(m,'.olean');ob.parent.mkdir(parents=True,exist_ok=True)
 log=logs/(m+'.log');receipt=logs/(m+'.sha')
 key=p['sha256']+''.join(hashes[d] for d in p['imports'])+rev+ver
 if not a.fresh and all(p.is_file() for p in (receipt,ob,log)):
  v=sha(ob);t=log.read_text()
  if receipt.read_text()==key+v+sha(log) and valid_log(t):return 'REUSED '+m,v
 root=P if m.startswith('MathProofs.') else f.parent
 with log.open('w') as stream:
  r=subprocess.run([lean,'-j1','--root='+str(root),'-o',str(ob),str(f)],cwd=P,env=env,stdout=stream,stderr=stream)
 t=log.read_text()
 if r.returncode or not valid_log(t) or not ob.exists():raise RuntimeError(m+' FAILED:\n'+t[-2000:])
 v=sha(ob);receipt.write_text(key+v+sha(log));return 'CHECKED '+m,v
# Kahn scheduler: prepare the direct import count and reverse adjacency once.
need={m:len(d['imports']) for m,d in modules.items()};revdeps=defaultdict(list)
for m,d in modules.items():
 for v in d['imports']:revdeps[v].append(m)
ready=deque(m for m,d in need.items() if not d)
done=set();running={}
with cf.ThreadPoolExecutor(a.jobs) as ex:
 while len(done)<len(modules):
  while ready and len(running)<a.jobs:
   m=ready.popleft();running[ex.submit(compile_one,m)]=m
  assert running,'dependency cycle or missing source'
  fs,_=cf.wait(running,return_when=cf.FIRST_COMPLETED)
  for f in fs:
   m=running.pop(f);message,v=f.result();hashes[m]=v;done.add(m)
   for dep in revdeps[m]:
    need[dep]-=1
    if need[dep]==0:ready.append(dep)
   print(len(done),len(modules),message,flush=True)
t=(logs/(final+'.log')).read_text()
for theorem in manifest['final_theorems']:
 assert re.search(r"'"+re.escape(theorem)+r"' (?:does not depend on any axioms|depends on axioms: \[[^\]]+\])",t),theorem
entry=P/'MathProofs.lean';assert entry.read_text()=='import '+final+'\n'
with (logs/'entrypoint.log').open('w') as stream:
 r=subprocess.run([lean,'-j1','--root='+str(P),str(entry)],cwd=P,env=env,stdout=stream,stderr=stream)
assert r.returncode==0 and valid_log((logs/'entrypoint.log').read_text())
print('EXACT ROOT AND ALL FINAL STATEMENTS VERIFIED',len(done),'source modules')
