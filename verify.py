"""Rebuild the original tests and the distinct-word and binary supplements in isolated directories."""
import os,sys,tempfile,subprocess,shutil
from pathlib import Path
root=Path(__file__).resolve().parent
lean=shutil.which(sys.argv[1] if len(sys.argv)>1 else 'lean')
if not lean:
    raise SystemExit('Pass the path to Lean 4.21.0')
lean=str(Path(lean).resolve())
subprocess.run([sys.executable,'-B','review.py','--lean',lean],cwd=root/'artifact',check=True)
with tempfile.TemporaryDirectory() as temp:
    dest=Path(temp)
    env=dict(os.environ,LEAN_PATH=temp)
    for group,modules in [('artifact','Blocks Markers Slots Choices Reduction Input'),('supplement','Exact'),('supplement/binary','Binary Phase Inspect')]:
        for module in modules.split():
            print('Checking',module,flush=True)
            subprocess.run([lean,'-j1','-DwarningAsError=true','-o',str(dest/(module+'.olean')),module+'.lean'],cwd=root/group,env=env,check=True)
print('Rebuild complete')

