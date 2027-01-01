"""Run the complete suite. Only the Python 3.10+ standard library is needed."""
from pathlib import Path
import sys,subprocess
root=Path(__file__).resolve().parent
if not __debug__ or sys.version_info < (3,10):raise SystemExit('Use Python 3.10+ without -O.')
tests=('four','four_replay','templates','six_exact','short_proof','stability','whole_ball',
       'modulus','growth_four','growth_six','family_verify','family_rank','family_mst','notation',
       'strip_formula','strips','chains','negative_six','negative_extra')
for name in tests:
    print('--',name,flush=True)
    subprocess.run([sys.executable,'-E','-s','-S','-B',str(root/(name+'.py'))],
                   check=True,cwd=root)
print("All checks passed.")
