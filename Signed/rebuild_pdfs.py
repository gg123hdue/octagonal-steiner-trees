"""Recompile the signed preprints in temporary folders with the reference TeX settings."""
from pathlib import Path
import hashlib,os,shutil,subprocess,tempfile
root=Path(__file__).resolve().parent
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def run():
    env=dict(os.environ,SOURCE_DATE_EPOCH='1798675200',FORCE_SOURCE_DATE='1')
    for sub,entry,name in [('01-Chains/tex','paper','01-Octagonal-Chains.pdf'),('02-Ratio','main','02-Octagonal-Ratio.pdf')]:
        folder=root/'Sources'/sub
        original=root/name
        with tempfile.TemporaryDirectory()as td:
            d=Path(td)
            for p in folder.iterdir():
                if p.is_file()and p.suffix in ('.tex','.sty','.cls','.png','.bib','.tikz','.jpg','.pdf')and p.name!=name[3:]:
                    shutil.copyfile(p,d/p.name)
            for _ in range(3):
                args=['pdflatex','-no-shell-escape','-interaction=nonstopmode','-halt-on-error','-file-line-error',entry+'.tex']
                r=subprocess.run(args,env=env,cwd=d,capture_output=True)
                if r.returncode:
                    print(r.stdout.decode('utf8','replace')[-1300:])
                    r.check_returncode()
            log=(d/(entry+'.log')).read_bytes()
            if b'undefined references' in log or b'LaTeX Warning' in log or b'Overfull' in log:raise RuntimeError('Inspect the final log for '+name)
            result=d/(entry+'.pdf')
            if sha(result)!=sha(original):
                print('Locally compiled SHA-256',sha(result))
                raise RuntimeError(name+' differs from the reference PDF. Check TeX Live and package versions.')
            print('Matched',name,sha(result),flush=True)
if __name__=='__main__':run()
