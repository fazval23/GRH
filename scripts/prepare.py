"""Materialize the pinned auxiliary files, never Main, Criterion or the final theorem."""
from pathlib import Path
import sys, hashlib, tarfile, subprocess, io, gzip

PIN='72fead102f663d5c7a407964a13dc0cf9d977207'
ROOT=Path(__file__).resolve().parent.parent
BUILD=ROOT/'.build'
BUILD.mkdir(exist_ok=True)
folder=BUILD/'grh'
tarball=BUILD/'source.tar.gz'
if len(sys.argv)>1:
    tarball=Path(sys.argv[1]).resolve()
elif not tarball.exists():
    subprocess.run(['curl','--retry','3','-fsSL',f'https://codeload.github.com/lsernau/grh-lean/tar.gz/{PIN}','-o',str(tarball)],check=True)
archive=tarfile.open(fileobj=io.BytesIO(gzip.decompress(tarball.read_bytes())),mode='r:')
def upstream(path):
    return archive.extractfile(f'grh-lean-{PIN}/grh/{path}').read()
def sha(data):return hashlib.sha256(data).hexdigest()
def put(rel,data):
    f=folder/rel
    if not f.exists() or f.read_bytes()!=data:
        f.parent.mkdir(exist_ok=True,parents=True)
        f.write_bytes(data)
for config_name, digest in {
    'lake-manifest.json':'1390a02c1729c30db51ee0b19ea7199a129ed899ac571a48956da719573590ae',
    'lean-toolchain':'ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c',
    'lakefile.toml':'f36c58efd8ff5e936868990c4ce23598d84dd3c2acf0cd1c64423fcd888c6010',
}.items():
    if sha(upstream(config_name))!=digest:
        raise ValueError('Configuration changed: '+config_name)
bound=upstream('src/New/Reduction/OneSidedBound.lean')
if sha(bound)!='125f8fca0ff5e6e10da9a61c4ce0ad00b8ab42d7ebbafb9853ab4e6c22ba1004':
    raise ValueError('OneSidedBound.lean does not match the audited revision')
initial=bound.decode().split('/-- **Main theorem**')[0]
initial=initial.replace('import New.Reduction.Zeros.Criterion\n','').replace('import Statements\n','')
assert 'theorem eventually_primeRemainder_le_rpow' in initial and 'theorem grh' not in initial
initial='-- Modified for NEXUS-Z I. Only the arithmetic bound and its prerequisites. Apache-2.0.\n'+initial+'\nend New\n'
source={'NexusZ.Input':initial.encode()}
for f in (ROOT/'NexusZ').glob('*.lean'):
    source['NexusZ.'+f.stem]=f.read_bytes()
excluded={'Main','New.Main','New.Reduction.OneSidedBound','New.Reduction.Zeros.Criterion','Challenge'}
def visit(n,seen):
    if n in excluded: raise ValueError('forbidden dependency '+n)
    if n in seen or n.startswith(('Mathlib','Lean')):return
    seen.add(n)
    path='src/'+n.replace('.','/')+'.lean'
    if n not in source:source[n]=upstream(path)
    data=source[n]
    for line in data.decode().splitlines():
        if line.startswith('import '):
            for dep in line.split('--')[0].split()[1:]:visit(dep,seen)
    put(path,data)
sets={}
for mode,roots in [('conditional',['NexusZ.Conditional','NexusZ.WindowBound']),('full',['NexusZ.Full','NexusZ.WindowBound'])]:
    seen=set()
    for n in roots:visit(n,seen)
    sets[mode]=seen
for name in ('LICENSE','NOTICE','ATTRIBUTION.md','lean-toolchain','lake-manifest.json'):
    put(name,upstream(name))
config=upstream('lakefile.toml').decode().split('[[lean_lib]]')[0]
config=config.replace('["Lib", "New", "Main"]','["NexusZ.Conditional", "NexusZ.WindowBound"]')
for name in ['Lib','New','Statements','NexusZ']:
    config+='\n[[lean_lib]]\nname = "'+name+'"\n'
put('lakefile.toml',config.encode())
for p in (folder/'src').rglob('*.lean'):
    if '.'.join(p.relative_to(folder/'src').with_suffix('').parts) not in source:
        raise ValueError(f'Unexpected stale input: {p}')
lock=''.join(sha(source[n])+'  '+n+'\n' for n in sorted(source) if not n.startswith('NexusZ.') or n=='NexusZ.Input')
expected=(ROOT/'Audit'/'sources.sha256')
if expected.exists() and lock!=expected.read_text():
    raise ValueError('Upstream source manifest changed')
if not expected.exists():raise ValueError('Missing source manifest')
print('Pinned revision',PIN)
for m,s in sets.items():
    print(m,len(s),'modules outside Mathlib, including local modules')
print('Excluded modules:',', '.join(sorted(excluded)))
print('Generated input:',sha(initial.encode()))
