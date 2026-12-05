"""Write checked catalogue equations as postfix instructions for the group scan."""
from pathlib import Path
import json
import runpy
import sys

parse = runpy.run_path(str(Path(__file__).resolve().parents[1] / 'bonus.py'))['parse_law']
rows = json.loads(Path(sys.argv[1]).read_text())
selected = [r for r in rows if r['class']=='unknown-candidate' or r['id']==42323216]
for row in selected:
    tree=parse(row['law'])
    variables=sorted(set(''.join(c for c in row['law'] if c in 'xyzwuv')))
    ordered=['x']+[x for x in variables if x!='x']

    def postfix(term):
        if isinstance(term,str):
            return [ordered.index(term)]
        return postfix(term[0])+postfix(term[1])+[-1]

    program=postfix(tree)
    print(row['id'],len(ordered),len(program),*program)
