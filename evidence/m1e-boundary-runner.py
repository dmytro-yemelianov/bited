from pathlib import Path
import hashlib, json, subprocess, sys
from datetime import datetime, timezone
root=Path.cwd(); sys.path.insert(0,str(root/'tools'))
import verify
from mutations import snapshot, extraction_boundary_mutations
work=root/'.work/m1e-boundary-mutations'; work.mkdir(parents=True)
dest=work/'tree'; dest.mkdir(); snapshot(root,dest)
logs=work/'logs'; logs.mkdir(); records=[]
before=verify.input_hashes()
def command(name,args,expected,marker=None):
    if any(r['name']==name for r in records): raise RuntimeError('duplicate '+name)
    result=subprocess.run(args,cwd=dest,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    text=result.stdout; (logs/(name+'.log')).write_text(text)
    if (result.returncode==0)!=expected: raise RuntimeError(f'{name}: unexpected exit {result.returncode}; see {logs}')
    if marker is not None:
        markers=(marker,) if isinstance(marker,str) else marker
        if not any(m in text for m in markers): raise RuntimeError(name+': missing marker')
    records.append(dict(name=name,command=args,exit_code=result.returncode,expected_success=expected,log_sha256=hashlib.sha256(text.encode()).hexdigest()))
    (work/'steps.json').write_text(json.dumps(records,indent=2)+'\n')
    print(name+': passed',flush=True)
    return text
extraction_boundary_mutations(dest,command)
command('semantic-control',['lake','build','VerifiedDiff.Refinement.Normalization','VerifiedDiff.Refinement.Diff','VerifiedDiff.Refinement.Finalize'],True)
for name,path,old,new,mod,test in [
 ('shared-kind','crates/vdiff-contracts/src/span.rs','Kind::Keep => matches!(b, Kind::Keep),','Kind::Keep => matches!(b, Kind::Keep | Kind::Delete),','Normalization','crates/vdiff-check/tests/normalize.rs'),
 ('engine-tie','crates/vdiff-engine/src/dp.rs','    if table[below + j] <= table[row + j + 1] {','    if table[below + j] < table[row + j + 1] {','Diff','crates/vdiff-engine/tests/dp.rs'),
 ('encoder-payload','crates/vdiff-check/src/encoding.rs','provider.digest(&out[144..sizes.total])','provider.digest(&out[143..sizes.total])','Finalize','crates/vdiff-check/tests/encoding.rs'),
]:
    f=dest/path; original=f.read_text()
    if original.count(old)!=1: raise RuntimeError(name+' anchor')
    f.write_text(original.replace(old,new))
    command(name+'-extract',['python3','tools/verify.py','extract'],True)
    failure=command(name+'-proof',['lake','build','VerifiedDiff.Refinement.'+mod],False,'error: formal/VerifiedDiff/Refinement/'+mod+'.lean:')
    if not any(m in failure for m in ('unsolved goals','omega could not prove','scalar_tac failed')):
        raise RuntimeError(name+' did not reject semantically')
    command(name+'-tests',['python3','tools/verify.py','test'],False,'panicked at '+test)
    f.write_text(original)
command('restore-extract',['python3','tools/verify.py','extract'],True)
command('restore-proof',['lake','build'],True)
command('restore-tests',['python3','tools/verify.py','test'],True)
if before!=verify.input_hashes(): raise RuntimeError('source inputs changed during probe')
report={'milestone':'M1e','slice':'engine/checker extraction boundary','milestone_closed':False,'generated_utc':datetime.now(timezone.utc).isoformat(),'inputs_sha256':before,'steps':records,'pending_obligations':verify.PENDING_OBLIGATIONS}
(work/'result.json').write_text(json.dumps(report,indent=2)+'\n')
print('all '+str(len(records))+' steps passed',flush=True)
