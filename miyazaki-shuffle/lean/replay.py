"""Run under lake env python replay.py. Uses the working directory of this script."""
import os, sys, subprocess, json, re, hashlib, argparse, shutil
from pathlib import Path
root=Path(__file__).resolve().parent
ap=argparse.ArgumentParser()
ap.add_argument('--oai',type=Path,help="Path to openai/math/lean containing OAI")
ap.add_argument('--built',type=Path,help="Existing OAI build root containing OAI/NumberTheory/Beal/Main.olean")
ap.add_argument('--resume',action='store_true',help='Reuse artifacts created by this exact script in the same unchanged checkout')
args=ap.parse_args()
if args.oai and args.built:ap.error('Provide only one OAI path')
lean=shutil.which('lean')
if not lean:sys.exit('Lean is not on PATH')
v=subprocess.check_output([lean,'--version'],cwd=root,text=True)
if '4.34.1' not in v:sys.exit(v)
print(v,flush=True)
info=json.loads((root/'source-hashes.json').read_text())
dst=root/'.replay'
dst.mkdir(exist_ok=True)
paths=[dst]
if args.built:
 if not (args.built/'OAI/NumberTheory/Beal/Main.olean').is_file():sys.exit('No Beal Main.olean')
 paths.append(args.built.resolve())
paths += [Path(x).resolve() for x in os.getenv('LEAN_PATH','').split(os.pathsep) if x]
env=dict(os.environ,LEAN_PATH=os.pathsep.join(str(x) for x in paths))
seen=set()
def compile_module(k):
 if k in seen:return
 seen.add(k)
 oa=k.startswith('OAI.')
 if oa and args.built:return
 src=args.oai.resolve() if oa else root
 rel=Path(*k.split('.'))
 f=src/rel.with_suffix('.lean')
 obj=dst/rel.with_suffix('.olean')
 data=f.read_bytes()
 if oa:
  def git_hash(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
  if info['gitBlobs'][k] not in [git_hash(data),git_hash(data.replace(b'\r\n',b'\n'))]:sys.exit('Wrong source '+k)
 for dep in re.findall(r'(?m)^\s*(?:public )?(?:meta )?import (?:all )?([A-Za-z_0-9.]+)',data.decode('utf8')):
  if dep.startswith('OAI.') or (root/Path(*dep.split('.')).with_suffix('.lean')).exists():compile_module(dep)
 if args.resume and obj.is_file() and k not in ('Slots','BealLink','Result'):return
 obj.parent.mkdir(parents=True,exist_ok=True)
 print('checking',k,flush=True)
 subprocess.run([lean,'-j2','-DautoImplicit=false','-o',str(obj),str(f.relative_to(src))],cwd=src,env=env,check=True)
compile_module('Result' if args.oai or args.built else 'Slots')
print('Finished',len(seen),'visited modules')
