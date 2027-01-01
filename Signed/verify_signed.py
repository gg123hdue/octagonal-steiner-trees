"""Integrity checks and a short replay for the signed preprints. Python 3.11+."""
from pathlib import Path,PurePosixPath
import argparse,hashlib,json,subprocess,sys,zipfile
ROOT=Path(__file__).resolve().parent

def sha(p):
    with p.open('rb')as f:
        return hashlib.file_digest(f,'sha256').hexdigest()

def check(condition,message):
    if not condition:raise ValueError(message)

def listing(root):
    result={}
    for row in (root/'SHA256SUMS').read_text(encoding='utf-8-sig').splitlines():
        digest,n=row.split('  ',1)
        u=PurePosixPath(n)
        p=(root/u).resolve()
        check(root.resolve()in p.parents and n!='SHA256SUMS'and n not in result and
              '\\'not in n and ':'not in n and '..'not in u.parts and not u.is_absolute()and
              u.as_posix()==n and sha(p)==digest,'File mismatch '+n)
        result[n]=digest
    check(result,'Empty manifest')
    return result

def archive_check(folder,archive):
    expected=listing(folder)
    expected['SHA256SUMS']=sha(folder/'SHA256SUMS')
    with zipfile.ZipFile(archive)as z:
        check(sorted(z.namelist())==sorted(expected),'Archive file list '+archive.name)
        for k,h in expected.items():
            check(hashlib.sha256(z.read(k)).hexdigest()==h,'Archive content '+k)
    print('PASS',archive.name,len(expected),'files')

def integrity():
    files=listing(ROOT)
    print('PASS signed manifest',len(files),'files')
    for directory,name in [('Sources/01-Chains','Sources/01-Chains.zip'),
                           ('Sources/02-Ratio','Sources/02-Ratio.zip'),
                           ('Lean','Lean-Octagonal-Ratio.zip'),
                           ('Lean-Unit-Diagrams','Lean-Unit-Diagrams.zip')]:
        archive_check(ROOT/directory,ROOT/name)
    for folder,file in [('01-Chains','01-Octagonal-Chains.pdf'),('02-Ratio','02-Octagonal-Ratio.pdf')]:
        check(sha(ROOT/file)==sha(ROOT/'Sources'/folder/file[3:]),file)
    summary=json.loads((ROOT/'Kernel/report.json').read_text(encoding='utf8'))
    for p,k in [('02-Octagonal-Ratio.pdf','paper_pdf_sha256'),('Lean/SHA256SUMS','source_manifest_sha256'),
                ('Lean/proofs.json','spec_sha256'),('Kernel/statements.txt','statements_sha256'),
                ('Kernel/axioms.txt','axiom_lists_sha256'),('Kernel/proof.ndjson.xz','compressed_sha256')]:
        check(sha(ROOT/p)==summary[k],p)
    check(sha(ROOT/'Kernel/lean-types.txt')==summary['lean_types_sha256'],'Lean type display')
    a=json.loads((ROOT/'Evidence/first-checks.json').read_text(encoding='utf8'))
    b=json.loads((ROOT/'Evidence/second-checks.json').read_text(encoding='utf8'))
    check(a['source_manifest_sha256']==sha(ROOT/'Sources/01-Chains/SHA256SUMS'),'First input set')
    check(b['inputs']['SHA256SUMS']==sha(ROOT/'Sources/02-Ratio/SHA256SUMS'),'Second input set')
    check(len(a['checks'])==5 and b['passed']==b['total']==len(b['checks'])==32,'Recorded checks')
    check(all(x['exit_code']==0 for x in a['checks']+b['checks']),'Recorded exit codes')
    unit=json.loads((ROOT/'Evidence/unit/report.json').read_text(encoding='utf8'))
    check(unit['manifest_sha256']==sha(ROOT/'Lean-Unit-Diagrams/SHA256SUMS'),'Unit diagram inputs')
    check(unit['statements_sha256']==sha(ROOT/'Evidence/unit/statements.txt'),'Diagram statements')
    check(unit['nanoda_exit']==unit['leanexport_exit']==0 and len(unit['targets'])==27,'Unit diagram report')
    print('PASS article PDFs, source and evidence links')

def sample():
    for d,cmds in [('01-Chains',['validate_files.py','checks/reproduce.py','checks/independent_four.py',
                                  'checks/table_order.py','checks/reflection.py']),
                   ('02-Ratio/single',['check_one.py','check_profile.py','check_corners.py'])]:
        for cmd in cmds:
            print('Running',d,cmd,flush=True)
            subprocess.run([sys.executable,'-B','-E','-S','-s','-X','utf8',cmd],cwd=ROOT/'Sources'/d,check=True)
    original=ROOT.parent/'Lean/Lean-Unit-Diagrams.zip'
    if original.is_file():
        with zipfile.ZipFile(original)as z:
            names=[n for n in z.namelist() if n.endswith('.lean')]
            check(len(names)==286,'Shared module count')
            for n in names:
                check('/'not in n and '\\'not in n and z.read(n)==(ROOT/'Lean-Unit-Diagrams/Proofs'/n).read_bytes()==(ROOT/'Lean/Proofs'/n).read_bytes(),n)
        subprocess.run([sys.executable,'-B','-E','-S','-s','row_bridge.py','.',str(original)],cwd=ROOT/'Sources/02-Ratio',check=True)
    else:print('Optional comparison with the earlier diagram archive skipped')
    print('PASS exact sample')

if __name__=='__main__':
    if sys.version_info<(3,11)or not __debug__:raise SystemExit('Use Python 3.11+ with assertions enabled')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--sample',action='store_true')
    args=p.parse_args()
    integrity()
    if args.sample:sample()
