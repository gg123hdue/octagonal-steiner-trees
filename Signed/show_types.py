"""Print target types with Lean in an existing build of the main proof."""
from pathlib import Path
import argparse,hashlib,os,subprocess,sys
base=Path(__file__).resolve().parent
sys.dont_write_bytecode=True
sys.path.insert(0,str(base/'Lean'))
import verify

def display(args):
    build=args.out.resolve()
    spec,src,_=verify.audit()
    for key,p in src.items():
        if p.read_bytes()!=(build/p.name).read_bytes() or not (build/(key+'.olean')).is_file():
            raise ValueError('Missing or different build input '+p.name)
    env=verify.settings(args,build)
    names=spec['targets']
    text='import Aggregate\nset_option pp.maxSteps 1000000\nset_option pp.deepTerms true\n'
    text+=''.join('#check '+n+'\n'for n in names)
    proc=subprocess.run([args.lean,'-j','1','-s','65536','--stdin'],cwd=build,env=env,
        input=text.encode('utf8'),stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    result=proc.stdout.decode('utf-8').replace('\r\n','\n')
    if proc.returncode:
        print(result[:1500])
        proc.check_returncode()
    heads=[s.split()[0].split('.{')[0] for s in result.splitlines() if s and not s[0].isspace()]
    if heads!=names:raise ValueError('Different order or unexpected diagnostics')
    return result

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out',required=True,type=Path,help='The existing build directory')
    p.add_argument('--mathlib',required=True,type=Path)
    p.add_argument('--packages',type=Path)
    p.add_argument('--lean',default=os.environ.get('LEAN_CLI','lean'))
    p.add_argument('--save',type=Path,help='Write a new file instead of comparing with the archived display')
    args=p.parse_args()
    s=display(args)
    if args.save:
        with args.save.open('xb')as f:f.write(s.encode('utf8'))
    elif s!=(base/'Kernel'/'lean-types.txt').read_text(encoding='utf8'):
        raise ValueError('The local display differs from the reference')
    print('PASS Lean target types',hashlib.sha256(s.encode('utf8')).hexdigest())
if __name__=='__main__':main()
