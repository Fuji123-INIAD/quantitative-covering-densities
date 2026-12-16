"""Check the TeX build and the 28 links to the recorded Lean outputs."""
from pathlib import Path
import re
import sys

def require(ok, message):
    if not ok:
        raise SystemExit(message)

root = Path(__file__).resolve().parent
lean = root.parent / 'lean'
build = Path(sys.argv[1])
log = (build / 'main.log').read_text()
require(not re.search(r'undefined|multiply defined|Missing character:|Overfull|Rerun to get|^!', log, re.I|re.M), 'inspect TeX log')
aux = (build / 'main.aux').read_text()
cites = {key for group in re.findall(r'\\citation\{([^}]+)\}', aux) for key in group.split(',')}
bib = re.findall(r'^@\w+\{([^,]+),', (root / 'references.bib').read_text(), re.M)
items = re.findall(r'\\bibitem\{([^}]+)\}', (build / 'main.bbl').read_text())
require(len(bib)==len(items)==len(cites)==29 and set(bib)==set(items)==cites,'bibliography mismatch')
labels = dict(re.findall(r'\\newlabel\{([^}]+)\}\{\{([^}]+)\}', aux))
types = (lean / 'verification/statements.txt').read_text()
axioms = (lean / 'verification/axioms.txt').read_text()
mapped = re.findall(r'^\| (\w\.\d) \| `([^`]+)` \| [^|]+ \| (.+) \|$', (lean / 'INDEX.md').read_text(), re.M)
require(len(mapped)==len({n for n,_,_ in mapped})==28,'invalid result index')
names = set()
for number,label,entry in mapped:
    require(labels.get(label)==number, f'check {number} {label}')
    roots = re.findall(r'`(\w+)`',entry)
    require(roots, f'empty group {label}')
    for name in roots:
        require(re.search(r'^CoveringTheory\.' + name + r'\b',types,re.M) and
                f"'CoveringTheory.{name}' " in axioms, f'check {name}')
        names.add(name)
print(f'PASS 29 citations, 28 numbered groups, {len(names)} distinct entry points')
