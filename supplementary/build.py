from pathlib import Path
import sys,os,subprocess,hashlib,re
os.chdir(Path(__file__).resolve().parent.parent / 'Proof')
home=Path(os.environ['LOCALAPPDATA'])/'WilsonLean419'
ml=home/'mathlib'
lean=home/'lean-4.19.0-windows/bin/lean.exe'
os.environ['LEAN_PATH']=os.pathsep.join(str(d) for d in [Path.cwd(),ml/'.lake/build/lib/lean',*[p/'.lake/build/lib/lean' for p in (ml/'.lake/packages').iterdir()]])
sys.stdout.reconfigure(encoding='utf8')
built=set()
def build(name):
    if name in built:return
    src=Path(name+'.lean')
    code=src.read_text(encoding='utf8')
    deps=re.findall(r'^import (Randic\w+)',code,re.M)
    for d in deps:build(d)
    inputs=[src,*[Path(d+'.olean') for d in deps],*[Path(f) for f in re.findall('include_str "([^"]+)"',code)]]
    obj=Path(name+'.olean')
    if not obj.exists() or any(f.stat().st_mtime>obj.stat().st_mtime for f in inputs) or name in sys.argv:
        print('Building',name,flush=True)
        p=subprocess.run([lean,'-DwarningAsError=true','-o',obj,'./'+src.name],stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        Path(name+'.log').write_bytes(p.stdout)
        print(p.stdout.decode('utf8'),flush=True)
        if p.returncode or b'sorryAx' in p.stdout:sys.exit(1)
    built.add(name)
for name in sys.argv[1:]:build(name)

