#!/bin/sh
# Run from the paper directory. All scripts are local and deterministic.
set -eu
for case_name in six seven eight nine line_errors camera_errors
do
    python3 -B "certificates/$case_name.py" > "certificates/$case_name.log"
    tail -n 1 "certificates/$case_name.log" | grep -qx PASS
    printf '%s PASS\n' "$case_name"
done
mkdir -p build
tectonic --keep-logs --keep-intermediates --outdir build main.tex
pdfinfo build/main.pdf | grep -E '^(Pages|Title):'
pdftotext -layout build/main.pdf build/main.txt
python3 -B - <<'PY'
import re
from pathlib import Path
read = lambda f: (Path(f) if f=='main.tex' else Path('build',f)).read_text()
tex, aux, bbl = map(read, ('main.tex','main.aux','main.bbl'))
keys = lambda rx,t: re.findall(rx+r'\{([^}]+)\}',t)
refs = set(keys(r'\\(?:eq)?ref',tex))
labels = keys(r'\\label',tex)
cites = {k.strip() for group in keys(r'\\cite(?:\[[^]]+\])?',tex) for k in group.split(',')}
assert len(labels)==len(set(labels))
assert refs <= set(labels) <= set(keys(r'\\newlabel',aux))
assert cites == set(keys(r'\\bibitem',bbl)) == set(keys(r'\\bibcite',aux))
pdf = read('main.txt')
assert '??' not in pdf and '[?]' not in pdf and 'References' in pdf
assert not re.search(r'Warning:|Warning--|Overfull|Underfull|Missing character:|^!',read('main.log')+read('main.blg'),re.M)
print(len(labels),'labels,',len(refs),'referenced keys,',len(cites),'references. PASS')
PY
cp build/main.pdf main.pdf
