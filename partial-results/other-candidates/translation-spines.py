"""Find translation factors in each finite identity and which parameters range freely."""
from pathlib import Path
import json
import runpy
import sys

parse = runpy.run_path(str(Path(__file__).resolve().parents[1] / 'bonus.py'))['parse_law']


def letters(t):
    return {t} if isinstance(t, str) else letters(t[0]) | letters(t[1])


def render(t):
    return t if isinstance(t,str) else '('+render(t[0])+'◇'+render(t[1])+')'


def factors(t):
    result=[]
    while not isinstance(t,str):
        a,b=t
        if 'x' not in letters(a):
            result.append(('row',a))
            t=b
        elif 'x' not in letters(b):
            result.append(('column',b))
            t=a
        else:
            break
    return result,t


def onto(t, universal):
    if isinstance(t,str):
        return True
    a,b=t
    if letters(a)&letters(b):
        return False
    return (('row' in universal and onto(b,universal)) or
            ('column' in universal and onto(a,universal)))


print('equation\ttranslation_factors_outer_to_inner\tinner_map\tuniversal_bijections')
for case in json.loads(Path(sys.argv[1]).read_text()):
    if case['class']!='unknown-candidate' or case['id']==48217520:
        continue
    fs,core=factors(parse(case['law']))
    universal=set()
    while True:
        enlarged=universal|{side for side,value in fs if onto(value,universal)}
        if enlarged==universal:break
        universal=enlarged
    print(case['id'],', '.join(side+' '+render(value) for side,value in fs),
          render(core),','.join(sorted(universal)) or 'none',sep='\t')
