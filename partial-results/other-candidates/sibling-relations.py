"""Derive the relations used to reduce and interpret the sibling search."""
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[3]
helpers = runpy.run_path(str(root/'practice/science/mathematics/infinite-case/check_finite_expansions.py'))
word, mul, inv, aut, counts = (helpers[k] for k in ('word','multiply','inverse','automorphism','central_counts'))
p = Path(__file__).resolve().parents[1]
poly = runpy.run_path(str(p/'check-abelian-note.py'))
atom, identity, zero = [poly[k] for k in ('atom','ONE','ZERO')]


def sibling(op, x, y, z):
    c = op(op(x,x),x)
    return op(y,op(op(c,op(op(z,y),y)),op(y,z)))


x,y,z,k,a,b=map(word,'xyz k a b'.replace(' ',''))


def twisted(u,v):
    return mul(aut('f',u),inv(aut('g',v)),k)


cube = twisted(twisted(x,x),x)
m = mul(aut('gg',k), inv(aut('gf',k)))
expanded = sibling(twisted,x,y,z)
grouped = mul(
    aut('f',y), inv(aut('g',k)), aut('ggf',y), inv(aut('ggg',z)),
    m, aut('gfgff',z), inv(aut('gfgfg',y)), aut('gfgf',k),
    inv(aut('gfgg',y)), aut('gfg',k), inv(aut('gff',cube)), k)
assert expanded == grouped
print('Noncommutative sibling expansion: OK')
print('Third input: g^3 = Ad(M) gfgf^2, M=g²(k)g(f(k))⁻¹.')
print('Outer quotient: b² = a b a².')
c1,c2,c3=inv(aut('g',k)),m,aut('gfgf',k)
f,h,l,r=[aut(w,y) for w in ('f','ggf','gfgg','gfgfg')]
conj=lambda c,x: mul(c,x,inv(c))
lhs=mul(f,conj(c1,h))
rhs=mul(conj(mul(c1,c2,c3),l),conj(mul(c1,c2),r))
original=mul(f,c1,h,c2,inv(r),c3,inv(l))
assert mul(lhs,inv(rhs))==mul(original,inv(mul(c1,c2,c3)))
print('Second input: product of two automorphism values equals another such product after conjugation: OK')

f,g,x,y,z,k=[atom(c) for c in 'fgxyzk']
X=-g*f**4 + g*f**3*g + g*f**2*g - identity
Y=f+g**2*f-g*f*g*f*g-g*f*g**2
Z=g*f*g*f**2-g**3
full=sibling(lambda u,v:f*u-g*v+k,x,y,z)-x
variables=type(full)({w:c for w,c in full.items() if not w.endswith('k')})
assert variables==X*x+Y*y+Z*z
print('Abelian coefficients X, Y, Z from the exact sibling law: OK')
linear=lambda e: type(e)({w:c for w,c in e.items() if len(w)<=1})
substitute=lambda poly,f,g: sum((sum_product(word,f,g)*type(poly)({'':c}) for word,c in poly.items()), start=zero)


def sum_product(word, f, g):
    output=identity
    for ch in word:
        output*=f if ch=='f' else g
    return output


u,v=atom('u'),atom('v')
assert tuple(linear(substitute(c,identity+u,identity+v)) for c in (X,Y,Z))==(
    u + v+v+v, -u-v-v-v-v, u+u+u-v)
print('Abelian p-adic lift coefficients: N+3M, -N-4M, 3N-M. The first two force N=M=0.')

x,y,z,k=map(word,'xyzk')


def central(u,v):
    a, af, ab = u
    b, bf, bb = v
    return (mul(a,inv(b),k),mul(af,inv(bf),a),mul(ab,inv(bb),inv(b)))


base,f,g=sibling(central,(x,(),()),(y,(),()),(z,(),()))
assert base==x
assert counts(f)=={'x':1,'y':-1,'z':3,'k':-3}
assert counts(g)=={'x':3,'y':-4,'z':-1,'k':2}
print('Central lift coefficients: α+3β, -α-4β, 3α-β. Constant -3α(k)+2β(k).')
print('For twists trivial on the center and quotient, varying x and y forces β=α=0.')

# Compare the first-input specialization with x=1. The residual from cubing
# factors into a two-product identity of automorphism values.
x,k=map(word,'xk')
c=aut('f',k)
A2=aut('ff',x)
AB=aut('fg',x)
B=aut('g',x)
Ek=word('E(k)')
Ex=word('E(x)')
square_shift=mul(A2,inv(AB),c,inv(B),inv(c))
shift_rhs=conj(Ek,inv(Ex))
new_left=mul(conj(Ek,Ex),A2)
new_right=mul(conj(c,B),AB)
assert mul(new_left,inv(new_right))==mul(inv(shift_rhs),square_shift)
print('First input: after E=(gf²)⁻¹, Ad(E(k))E(x)·f²(x)=Ad(f(k))g(x)·(fg)(x): OK')

# The group-law variable equations imply the linear system used by the search.
f,g=map(atom,'fg')
X_inner=-f**4+f**3*g+f**2*g
z_reduced=f*g*f**2-g**2
linear_system=(f**4+f**3)*g*f**2-f**4*g-identity
assert linear_system==X_inner*g-identity+(f**3+f**2)*z_reduced
print('Linear search filter: (f^4+f^3) g f² − f^4 g = 1 after the z and x equations.')
