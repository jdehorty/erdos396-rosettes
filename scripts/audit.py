"""Offline integrity and size checks. This does not run Lean."""
import csv
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import tomllib

root = Path(__file__).resolve().parents[1]
proof = root / 'proof'
def require(test, hint):
    if not test:
        raise ValueError(str(hint))

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

for folder in [proof, *sorted((root / 'independent').iterdir())]:
    if not folder.is_dir():
        continue
    manifest = folder / 'SHA256SUMS'
    entries = manifest.read_text().splitlines()
    for entry in entries:
        sha, name = entry.split(None, 1)
        path = (folder / name).resolve()
        require(path.is_relative_to(folder) and digest(path) == sha, name)
    print(folder.name, len(entries), 'verified hashes')
    config = tomllib.loads((folder/'lakefile.toml').read_text())
    require((folder/'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.35.0', folder)
    require(any(x.get('name')=='mathlib' and x.get('rev')=='56a005855ea17e0b0958f73ec801ae140b0a1679' for x in config['require']), folder)
    if folder != proof:
        sources = list(folder.glob('*.lean'))
        names = {p.stem for p in sources}
        for path in sources:
            for mod in re.findall(r'^import\s+(\S+)', path.read_text(), re.M):
                require(mod in names or mod == 'Mathlib', (path,mod))

paths = {}
stats = Counter()
def sources(folder):
    for directory, children, files in os.walk(folder):
        children[:] = [child for child in children if child != '.lake']
        for name in files:
            if name.endswith('.lean'):
                yield Path(directory) / name

for path in sources(proof):
    rel=path.relative_to(proof)
    parts=rel.parts
    start={'GRH':2,'Progressions':1}.get(parts[0],0)
    mod='.'.join(parts[start:])[:-5]
    require(mod not in paths, mod)
    paths[mod]=path
    data=path.read_bytes()
    stats[parts[0], 'lines'] += len(data.splitlines())
    stats[parts[0], 'bytes'] += len(data)
    stats[parts[0], 'modules'] += 1

with (proof/'H1-Modules.tsv').open() as f:
    rows=list(csv.DictReader(f,delimiter='\t'))
for row in rows:
    path=paths[row['module']]
    require(path.stat().st_size==int(row['bytes']) and digest(path)==row['sha256'],path)
require(set(paths)=={row['module'] for row in rows}|{'Rosette396','RosetteExcess'},'Unexpected module set')
require(len(rows)==4043 and len(paths)==4045,'Incomplete module closure')
print('Proof tree: modules, physical lines, bytes')
for name in sorted({k for k,_ in stats}):
    print(name, *(stats[name,k] for k in ('modules','lines','bytes')))
print('Total', *(sum(v for (_,key),v in stats.items() if key==k) for k in ('modules','lines','bytes')))
for name in ['application','']:
    log = proof/'checks'/('replay'+('-'+name if name else '')+'.log')
    require('REPLAY_OK' in log.read_text(),log)
for page in [root/'README.md', *sorted((root/'docs').glob('*.md'))]:
    if not page.exists(): continue
    body = page.read_text()
    targets = re.findall(r'\]\(([^)]+)\)', body)
    targets += re.findall(r'(?:src|href)="([^"]+)"', body)
    for target in targets:
        if '://' in target or target.startswith('#'): continue
        base, _, loc=target.partition('#')
        path=page.parent/base
        require(path.is_file() or (base.endswith("/") and path.is_dir()),path)
        if loc.startswith('L') and loc[1:].isdigit():
            require(int(loc[1:])<=len(path.read_bytes().splitlines()),target)

# The combined project reuses the exact same package revisions as the archive.
require((root/'lean-toolchain').read_bytes() == (proof/'lean-toolchain').read_bytes(), 'toolchain')
archived = json.loads((proof/'lake-manifest.json').read_text())
archived['name'] = 'beyond_erdos396'
for dependency in archived['packages']:
    if dependency['type'] == 'path':
        dependency['dir'] = 'proof/' + dependency['dir']
require(archived == json.loads((root/'lake-manifest.json').read_text()), 'root dependency lock')
root_config = tomllib.loads((root/'lakefile.toml').read_text())
require(root_config['defaultTargets'] == ['BeyondErdos396'], 'root target')
print('Combined target and dependency lock verified')
