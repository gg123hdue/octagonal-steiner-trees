"""Check the signed Paper 02 kernel export. Python 3.11+."""
from pathlib import Path
import argparse,hashlib,json,lzma,re,shutil,subprocess,sys,tempfile
HERE=Path(__file__).resolve().parent
K=HERE/'Kernel'
SRC=HERE/'Lean'
AXIOMS={'propext','Quot.sound','Classical.choice'}

def digest(path):
    with path.open('rb')as f:
        return hashlib.file_digest(f,'sha256').hexdigest()

def require(condition,label):
    if not condition:raise ValueError(label)

def read(path):
    return path.read_text(encoding='utf-8')

def headings(text,kind):
    return [line.split()[1].split('.{')[0].rstrip(':')
            for line in text.splitlines() if line.startswith(kind+' ')]

def statements(text,names):
    require(headings(text,'theorem')==names,'The ordered theorem names have changed')
    a=headings(text,'axiom')
    require(set(a)==AXIOMS and len(a)==3,'Unexpected printed axioms')

def inspect_export(p,targets):
    # This scans the name table and distinguishes theorem records from references.
    # Proof typing is a separate step performed by nanoda_bin.
    expected=set(targets)
    found={}
    names={0:''}
    ax=[]
    with p.open('rb')as f:
        meta=json.loads(next(f))['meta']
        require(meta['lean']['version']=='4.37.1','Lean release')
        require(meta['format']['version']=='3.1.0','Export format')
        for line in f:
            if line.startswith(b'{"in":'):
                t=json.loads(line)
                a=t.get('str')or t['num']
                prefix=names[a['pre']]
                atom=a['str'] if 'str'in a else str(a['i'])
                names[t['in']]=(prefix+'.'if prefix else '')+atom
            elif line.startswith(b'{"thm":'):
                rec=json.loads(line)['thm']
                name=names[rec['name']]
                if name in expected:
                    require(name not in found and 'value'in rec and 'type'in rec,name)
                    found[name]=rec['name']
            elif line.startswith(b'{"axiom":'):
                rec=json.loads(line)['axiom']
                ax.append(names[rec['name']])
    require(set(found)==expected,'Missing theorem records '+str(sorted(expected-set(found))[:5]))
    require(set(ax)==AXIOMS and len(ax)==3,'Unexpected export axioms '+repr(ax))
    print('PASS',len(found),'theorem records and three permitted axioms',flush=True)
    return meta,found

def declaration_count(text):
    values=re.findall(r'Checked ([0-9]+) declarations with no errors',text)
    require(len(values)==1,'Missing or ambiguous nanoda_bin result')
    return int(values[0])

def validate_sources():
    report=json.loads(read(K/'report.json'))
    spec=json.loads(read(SRC/'proofs.json'))
    targets=spec['targets']
    require(len(targets)==len(set(targets))==627,'Expected 627 different names')
    require(len(spec['groups'])==1431,'Unexpected module count')
    require(digest(SRC/'SHA256SUMS')==report['source_manifest_sha256'],'Source manifest')
    require(digest(SRC/'proofs.json')==report['spec_sha256'],'Specification')
    require(digest(K/'statements.txt')==report['statements_sha256'],'Statement file')
    require(digest(K/'axioms.txt')==report['axiom_lists_sha256'],'Axiom lists')
    statements(read(K/'statements.txt'),targets)
    a=read(K/'axioms.txt')
    for name in targets:
        matches=re.findall(r"'"+re.escape(name)+r"' depends on axioms:\s*\[([^\]]*)\]",a)
        require(len(matches)==1 and {x.strip()for x in matches[0].split(',')}<=AXIOMS,'Axiom list '+name)
    expected=re.findall(r'^#print axioms\s+(\S+)',read(SRC/'Proofs'/'Aggregate.lean'),re.M)
    require(expected==targets,'Aggregate theorem order')
    subprocess.run([sys.executable,'-B','-E','-S','-s',str(SRC/'verify.py'),'--hash-only'],check=True)
    return report,targets

def expand(folder,report):
    q=K/'proof.ndjson.xz'
    require(digest(q)==report['compressed_sha256'],'Compressed archive')
    path=folder/'proof.ndjson'
    with lzma.open(q,'rb')as z,path.open('xb')as o:
        shutil.copyfileobj(z,o,1<<20)
    require(path.stat().st_size==report['export_bytes'] and digest(path)==report['export_sha256'],'Export hash or size')
    return path

def replay(exe,folder,path,targets,report,jobs):
    program=shutil.which(exe)
    if not program:raise FileNotFoundError('Supply the Lean 4.37.1 nanoda_bin executable with --nanoda')
    program=str(Path(program).resolve())
    result=folder/'statements.txt'
    result.touch()
    cfg={'export_file_path':path.name,'pp_output_path':result.name,
         'pp_declars':targets,'num_threads':jobs,'nat_extension':True,
         'string_extension':True,'stack_size_bytes':67108864,
         'print_success_message':True,'permitted_axioms':sorted(AXIOMS),
         'unpermitted_axiom_hard_error':True}
    (folder/'check.json').write_text(json.dumps(cfg),encoding='ascii')
    run=subprocess.run([program,'check.json'],cwd=folder,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    log=run.stdout.decode('utf-8','replace')
    print(log.strip(),flush=True)
    run.check_returncode()
    require(declaration_count(log)==report['declarations'],'Unexpected declaration count')
    statements(read(result),targets)
    require(read(result)==read(K/'statements.txt'),'Printed statements differ from the checked version')
    print('PASS independent kernel and all',len(targets),'printed statements')

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--inspect-only',action='store_true',help='stop before invoking the external kernel')
    parser.add_argument('--nanoda',default='nanoda_bin')
    parser.add_argument('--jobs',type=int,default=3)
    options=parser.parse_args()
    if options.jobs<1:parser.error('--jobs must be positive')
    report,targets=validate_sources()
    with tempfile.TemporaryDirectory()as wd:
        folder=Path(wd)
        path=expand(folder,report)
        meta,_=inspect_export(path,targets)
        require(meta==report['export_metadata'],'Export metadata')
        if options.inspect_only:
            print('File and declaration checks complete. No kernel was run.')
        else:replay(options.nanoda,folder,path,targets,report,options.jobs)

if __name__=='__main__':main()
