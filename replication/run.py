"""Offline, fail-closed evidence replay. No repository-history assumptions."""
import os,sys,json,shutil,subprocess,hashlib,re
from pathlib import Path
if not __debug__ or sys.flags.optimize: raise SystemExit("assertions are required")
root=Path(__file__).resolve().parents[1]
ver=root/'verification'
out=root/'build'
out.mkdir(exist_ok=True)
jobs=json.loads((root/'replication/jobs.json').read_text())
def tool(name):
    env=os.getenv(name.upper())
    choices=[env] if env else [shutil.which(name),Path.home()/'.local/bin'/name]
    if name=='lean' and not env:
        choices.insert(0,Path.home()/'.elan/toolchains/leanprover--lean4---v4.37.0-rc2/bin/lean')
    for path in choices:
        if path and os.access(path,os.X_OK):return str(Path(path).absolute())
    raise SystemExit(f"Missing {name}. See the replication instructions in README.md")
def setup():
    assert sys.version_info >= (3,11)
    for name,v in [('lean','4.37.0-rc2'),('tectonic','0.17.0')]:
        text=subprocess.check_output([tool(name),'--version'],text=True)
        if v not in text:raise SystemExit(f'{name} requires {v}, got {text}')
        print(text.splitlines()[0])
def audit_lean(path,output):
    """Audit #print axioms for every theorem in our single-namespace sources."""
    source=path.read_text()
    (namespace,)=re.findall(r'^namespace (\S+)$',source,re.M)
    expected={namespace+'.'+name for name in re.findall(r'^theorem (\w+)',source,re.M)}
    assert expected and expected==set(re.findall(r'^#print axioms (\S+)$',source,re.M)),path
    seen=set()
    reports=[]
    for line in output.decode().splitlines():
        match=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",line)
        assert match,(path,line)
        name,deps=match.groups()
        assert name not in seen,(path,name)
        seen.add(name)
        reports.append((name,deps or 'none'))
        if deps:
            assert set(deps.split(', ')) <= {'propext','Classical.choice','Quot.sound'},(path,name,deps)
    assert seen==expected,(path,seen^expected)
    return reports

def individual_report(f):
    return 'results/'+Path(f).stem+f.split('/')[0][-2:]+'.txt'

def grouped_reports(selected):
    """Keep the joint reference outputs and the order of their inputs together."""
    for spec in ['17/domain/bounds+identities','17/annual/bounds+checks','17/spread/spread','17/floor/check','17/stability/bounds','18/stability/check']:
        d,names=('verification'+spec).rsplit('/',1)
        keys=[d+'/'+n+'.py' for n in names.split('+')]
        if all(k in selected for k in keys):
            yield d+'/results.txt', keys

def paper_jobs(claims):
    """All checks for the selected claims, including paired reference outputs."""
    checks={p for v in claims.values() for p in v['checks']}
    for _,keys in grouped_reports(jobs):
        if checks.intersection(keys):
            checks.update(keys)
    assert checks <= jobs.keys()
    return checks

def selected_jobs(only):
    if only is None:
        return set(jobs)
    selected={p for p,group in jobs.items() if group==only}
    prefix={'forecast':'F','budget':'B'}.get(only)
    if prefix:
        claims=json.loads((root/'audit/claims.json').read_bytes())
        selected.update(paper_jobs({k:v for k,v in claims.items() if k.startswith(prefix)}))
    return selected

def verify(only=None):
    records={}
    axioms=['source\tdeclaration\tdependencies\n']
    summary=out/'axioms.tsv'
    if only is None and summary.exists(): summary.unlink()
    selected=selected_jobs(only)
    for f in jobs:
        if f not in selected:continue
        cmd=[sys.executable,'-IB',f] if f.endswith('.py') else [tool('lean'),'-j1','-DwarningAsError=true',f]
        if f.startswith("checks/"):
            cmd=[sys.executable,"-IB","-c","import runpy,sys;sys.path.insert(0,'checks');runpy.run_path(sys.argv.pop(1),run_name='__main__')",f]
        if f.endswith("mixed/read.py"):cmd.append("check")
        print(f,flush=True)
        run=subprocess.run(cmd,cwd=ver,capture_output=True)
        if run.returncode:
            print(run.stdout.decode()[-1100:],run.stderr.decode()[-2500:])
            raise SystemExit(f'Failed: {f}')
        records[f]=run.stdout
        log=out/(f.replace('/','_')+'.log')
        log.write_bytes(run.stdout+run.stderr)
        if f.endswith('.lean'):
            if run.stderr or b'sorry' in run.stdout:raise SystemExit(f)
            for theorem,dependencies in audit_lean(ver/f,run.stdout):
                axioms.append(f'{f}\t{theorem}\t{dependencies}\n')
        report=ver/individual_report(f)
        if report.is_file() and report.read_bytes()!=run.stdout:raise SystemExit(f'output mismatch in {f}')
    for report,keys in grouped_reports(records):
        exp=(ver/report).read_bytes()
        if b''.join(records[k] for k in keys)!=exp:raise SystemExit(f'output mismatch in {report}')
    if not records:raise SystemExit('empty selection')
    if only is None: summary.write_text(''.join(axioms))
    print('Replayed',len(records),'jobs including',sum(n.endswith('.lean') for n in records),'Lean files.')
def paper(name='main'):
    directory=root/'manuscript'
    if name not in ('main','forecast','budget'):
        subprocess.run([sys.executable,'-IB',str(root/'replication/editions.py'),name],check=True)
        directory=out
    typeset(directory,name)
    if name=='states':
        typeset(out,'Figure_1')

def typeset(directory,name):
    # Give the PDF producer a stable timestamp even in a plain source archive.
    env=dict(os.environ, TZ='UTC')
    env.setdefault('SOURCE_DATE_EPOCH','1798761600')
    subprocess.run([tool('tectonic'),'--only-cached','--untrusted','-o',str(out),name+'.tex'],
                   cwd=directory,env=env,check=True)
    pdf=(out/(name+'.pdf')).read_bytes()
    assert pdf.startswith(b'%PDF') and len(pdf)>10000 and b'%%EOF' in pdf[-1024:]
if __name__=='__main__':
    mode=sys.argv[1]
    if mode=='verify':verify(*sys.argv[2:])
    elif mode=='setup':setup()
    elif mode=='paper':paper(*sys.argv[2:])
    else:raise SystemExit(mode)
