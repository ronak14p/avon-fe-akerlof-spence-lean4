"""Check declaration coverage and generate portable proof and assumption records."""
import csv
import hashlib
import re
import subprocess
import sys
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions are required")

files = sorted(Path("Papers").glob("*/*.lean"))
decls = {}
contracts = {}
for file in files:
    src = file.read_text()
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|opaque)\b',src)
    for kind,name in re.findall(r'^(structure|def|theorem) (\w+)',src,re.M):
        key = f'Papers.{file.parent.name}.{name}'
        assert key not in decls
        decls[key] = kind
        start = re.search(rf'^{kind} {name}\b',src,re.M).start()
        block = re.split(r'\n(?=\n|def |theorem |structure |open Classical)',src[start:],maxsplit=1)[0]
        if kind == "theorem":
            block = re.split(r' :=(?= by\b|$|\n| [A-Za-z(])',block,maxsplit=1,flags=re.M)[0] if ':= by' not in block else block.split(':= by',1)[0]
        contracts[key] = ' '.join(block.split())
names = [n for n,k in decls.items() if k == 'theorem']
rows = list(csv.DictReader(Path('assumptions.tsv').open(),delimiter='\t'))
assert [(r['declaration'],r['kind']) for r in rows] == list(decls.items())
for row in rows:
    assert row['lean_source'] == contracts[row['declaration']], row['declaration']
titles = {
    'A1':'Prices and fixed points', 'A2':'Dynamics and attainment',
    'A3':'Surplus and sharpness', 'S1':'Competitive signaling', 'S2':'Refinement and welfare'
}
notes = {
'A1':r'\textbf{Market fields.} $n$ is natural. The functions $m,r,v$ are real sequences. The fields \code{positive}, \code{reserve} and \code{value} impose positive mass and weak monotonicity of both schedules. Only indices $1$ through $n$ trade. Arbitrary admissible data extend to the left and right by repetition.',
'A2':r'\textbf{Timing.} A round updates the whole prefix at once. A path counts edges, so a path of zero edges still has one vertex. All vertices strictly exceed $g$. The depth counts strict changes and excludes the final confirmation of stability.',
'A3':r'\textbf{Accounting.} Population weights need not sum to one. Welfare is aggregate transferable surplus. A full-information planner can choose each trade independently. The negative part allows seller costs above buyer values. No subsidy or inventory cost appears in the budget.',
'S1':r'\textbf{Market fields.} \code{gap}, \code{low}, \code{high}, \code{prior} and \code{interior} encode $D>0$, $b<a$, $b>0$, $p>0$ and $p<1$. PBE fields \code{left} and \code{right} impose feasibility, \code{feasible} bounds wages, \code{pooled} and \code{reveals} impose Bayes pricing, and \code{optL} and \code{optH} quantify over all feasible deviations.',
'S2':r'\textbf{Domains.} Algebraic identities apply to real arguments as indicated. Their equilibrium uses require feasible signals and competitive support. The center can lie on path when the margin vanishes. Strict gain and strict exclusion are both essential.'
}
if sys.argv[1:] == ['generate']:
    for file,cmd in [('Audit','#print axioms'),('Statements','#check')]:
        Path(file+'.lean').write_text('import Papers\n\n'+''.join(f'{cmd} {n}\n' for n in names))
    out = []
    for tag,title in titles.items():
        out += [r'\newpage',r'\section*{Assumption record $\cdot$ '+title+'}',notes[tag],
                r'\par\medskip\small\renewcommand{\arraystretch}{1.22}',
                r'\begin{tabular}{@{}L{.253\linewidth}L{.258\linewidth}L{.411\linewidth}@{}}',
                r'\toprule \textbf{Basis and Lean name} & \textbf{Inputs or conditions} & \textbf{Content} \\ \midrule']
        for r in rows:
            if r['table'] != tag:
                continue
            name = r['declaration'].split('.')[-1]
            assert all(r.values()) and r['basis'] in 'ASCRMT'
            out += [r'\textcolor{teal}{\textbf{'+r['basis']+r'}}\,\code{'+name+'} & '+
                    r['condition']+' & '+r['meaning']+r' \\']
        out += [r'\bottomrule\end{tabular}\par\normalsize\medskip',
                r'\keynote{'+('Akerlof1970' if tag.startswith('A') else 'Spence1973')+'}']
    Path('tables.tex').write_text('\n'.join(out)+'\n')
    for ns in ('Akerlof1970','Spence1973'):
        dest = Path('ledger/paper-reference')
        dest.mkdir(parents=True,exist_ok=True)
        md = [f'# Assumption record for Papers.{ns}','','This is a model adaptation. Source pages motivate the economic assumptions. '
              'The local results are derived in the accompanying article. See its assumption tables for the field definitions. '
              'Theorem signatures are in [statements.txt](../../statements.txt).','',
              '| Source or basis | Lean declaration | Conditions | Interpretation |','|---|---|---|---|']
        for r in rows:
            name = r['declaration']
            if name.split('.')[1] == ns:
                md.append(f"| {r['source']} | `{name}` | {r['condition']} | {r['meaning']} |")
        (dest/(ns+'.md')).write_text('\n'.join(md)+'\n')
    print(f"Ledger covers {len(decls)} declarations including {len(names)} theorems")
    sys.exit(0)

expected = [f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in names]
assert Path('axioms.txt').read_text().splitlines() == expected
assert re.findall(r'^(Papers\.\w+\.\w+) ',Path('statements.txt').read_text(),re.M) == names
pdf = subprocess.check_output(['pdftotext','-layout','main.pdf','-']).decode()
info = subprocess.check_output(['pdfinfo','main.pdf']).decode()
pages = int(re.search(r'Pages:\s+(\d+)',info)[1])
assert 10 <= pages <= 16
assert all(len(p.strip()) > 600 for p in pdf.split('\f')[:pages])
private = re.compile(r'/(?:home|mnt|Users)/|[A-Za-z]:\\\\|\bd-?0\d{3}\b|\b\w+_\d{4}\b',re.I)
for item in [pdf,info,Path('README.md').read_text(),Path('main.tex').read_text()]:
    assert not private.search(item), private.search(item)
def walk(root):
    for f in root.iterdir():
        if f.name in ('.lake','SHA256SUMS.txt'):
            continue
        if f.is_dir():
            yield from walk(f)
        else:
            yield f
manifest = ''.join(f'{hashlib.sha256(f.read_bytes()).hexdigest()}  {f}\n' for f in sorted(walk(Path('.'))))
if sys.argv[1:] == ['seal']:
    Path('SHA256SUMS.txt').write_text(manifest)
else:
    assert manifest == Path('SHA256SUMS.txt').read_text(), 'File set or contents changed'
print(f'PASS | {len(names)} theorem audits | {pages} pages | {len(manifest.splitlines())} files')
