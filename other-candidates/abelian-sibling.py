"""Exhaustive search in elementary abelian groups, by rational canonical forms.

other-candidates/README.md sketches why the three first-order coefficients then
cover all abelian p-groups with the same bound on order (not formalized).
"""
from itertools import product
from pathlib import Path
import json
import runpy
import sys

bonus = runpy.run_path(str(Path(__file__).resolve().parent / 'bonus.py'))
parse = bonus['parse_law']
p, n = 0, 0


def mat(function):
    return tuple(tuple(function(i, j) % p for j in range(n)) for i in range(n))


def add(x, y):
    return mat(lambda i, j: x[i][j] + y[i][j])


def sub(x, y):
    return mat(lambda i, j: x[i][j] - y[i][j])


def mul(x, y):
    return mat(lambda i, j: sum(a*b for a, b in zip(x[i], (row[j] for row in y))))


def rref(rows, cols):
    rows = [list(row) for row in rows]
    pivots = []
    position = 0
    for j in range(cols):
        i = next((i for i in range(position, len(rows)) if rows[i][j]), None)
        if i is None:
            continue
        rows[i], rows[position] = rows[position], rows[i]
        row = rows[position]
        inv = pow(row[j], -1, p)
        row[:] = [x*inv % p for x in row]
        for i, other in enumerate(rows):
            if i != position and other[j]:
                c = other[j]
                other[:] = [(a-c*b) % p for a, b in zip(other, row)]
        pivots.append(j)
        position += 1
        if position == len(rows):
            break
    return rows, pivots


def divides(left, right):
    rest = list(right)
    for shift in range(len(right)-len(left), -1, -1):
        leading = rest[shift+len(left)-1]
        for i, c in enumerate(left):
            rest[shift+i] = (rest[shift+i]-leading*c) % p
    return not any(rest)


def forms():
    """Enumerate monic invariant factors of total degree n with nonzero constant."""
    polynomials = {d: [(*cs, 1) for cs in product(range(p), repeat=d) if cs[0]]
                   for d in range(1, n+1)}

    def sequence(left, previous):
        if left == 0:
            yield ()
        for d in range(len(previous)-1, left+1):
            for f in polynomials[d]:
                if divides(previous, f):
                    yield from ((f, *tail) for tail in sequence(left-d, f))

    for d in range(1, n+1):
        for f in polynomials[d]:
            for tail in sequence(n-d, f):
                blocks = (f, *tail)
                result = [[0]*n for _ in range(n)]
                offset = 0
                for factor in blocks:
                    order = len(factor)-1
                    for j in range(order-1):
                        result[offset+j+1][offset+j] = 1
                    for i, coeff in enumerate(factor[:-1]):
                        result[offset+i][offset+order-1] = -coeff % p
                    offset += order
                yield tuple(map(tuple, result))


def choices(f, eye):
    f2 = mul(f, f)
    f3 = mul(f2, f)
    f4 = mul(f2, f2)
    lhs = add(f4, f3)
    # Necessary linear identity after substituting g² = f g f².
    equations = []
    for a, b in product(range(n), repeat=2):
        equations.append([(lhs[a][i]*f2[j][b] - f4[a][i]*int(j==b)) % p
                          for i, j in product(range(n), repeat=2)] + [eye[a][b]])
    rows, pivots = rref(equations, n*n)
    if any(row[-1] for row in rows[len(pivots):]):
        return
    free = sorted(set(range(n*n))-set(pivots))
    for values in product(range(p), repeat=len(free)):
        answer = [0]*(n*n)
        for j, v in zip(free, values):
            answer[j] = v
        for row, i in zip(rows, pivots):
            answer[i] = (row[-1] - sum(row[j]*v for j,v in zip(free,values))) % p
        yield mat(lambda i,j: answer[i*n+j])


def law_coefficients(tree, f, g, eye, zero):
    if isinstance(tree, str):
        return tuple(eye if tree == a else zero for a in 'xyz')
    a, b = [law_coefficients(part, f, g, eye, zero) for part in tree]
    return tuple(sub(mul(f,u),mul(g,v)) for u,v in zip(a,b))


def check_target(p0, n0, tree, out):
    global p,n
    p,n=p0,n0
    eye=mat(lambda i,j: int(i==j))
    zero=mat(lambda i,j: 0)
    count=reps=accepted=0
    for f in forms():
        reps+=1
        for g in choices(f,eye):
            count+=1
            if law_coefficients(tree,f,g,eye,zero)!=(eye,zero,zero):
                continue
            if len(rref(g,n)[1])!=n:
                continue
            accepted+=1
            if f!=eye or g!=eye:
                out.write_text(json.dumps({'prime':p,'dimension':n,'a':f,'b':g}))
                raise SystemExit(
                    f'Nonidentity coefficient solution at {p}^{n}: {out}. '
                    'Check the constant and the full operation table before claiming a witness.'
                )
    assert accepted==1,(p,n,reps,accepted)
    print(f'{p}^{n}={p**n}\t{reps} forms\t{count} linear solutions\t{accepted} accepted', flush=True)


def main():
    data=json.loads(Path(sys.argv[1]).read_text())
    out=Path(sys.argv[2])
    law=next(row['law'] for row in data if row['id']==48217671)
    tree=parse(law)
    tested=0
    for p0 in range(2,65):
        if any(p0%d==0 for d in range(2,int(p0**0.5)+1)):
            continue
        n0=1
        while p0**n0<=64:
            check_target(p0,n0,tree,out)
            tested+=1
            n0+=1
    print(f'Complete: {tested} nontrivial elementary abelian groups and the trivial group.')
    print('Every accepted pair is the identity pair. The constant term cannot weaken the variable coefficients.')


if __name__=='__main__':
    main()
