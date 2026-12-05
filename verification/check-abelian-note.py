"""Exact integer checks for the expansions and elimination in the proof note."""
from fractions import Fraction
from pathlib import Path
import runpy

# The expansion checker sits next to this file and reads the frozen target from ../lean/.
word = runpy.run_path(str(Path(__file__).resolve().parent / 'check_finite_expansions.py'))
word['main']()


class Poly(dict):
    """Finite integer linear combinations of noncommutative words."""

    def __add__(self, other):
        result = Poly(self)
        for word, c in other.items():
            result[word] = result.get(word, 0) + c
            if result[word] == 0:
                del result[word]
        return result

    def __neg__(self):
        return Poly({word: -c for word, c in self.items()})

    def __sub__(self, other):
        return self + -other

    def __mul__(self, other):
        result = Poly()
        for u, a in self.items():
            for v, b in other.items():
                result += Poly({u + v: a * b})
        return result

    def __pow__(self, n):
        result = ONE
        for _ in range(n):
            result *= self
        return result


ONE = Poly({'': 1})
ZERO = Poly()


def atom(a):
    return Poly({a: 1})


def equal(label, lhs, rhs, reduce=lambda x: x):
    difference = reduce(lhs - rhs)
    assert not difference, (label, difference)
    print(label + ': OK')


f, g, s, t, a, b = map(atom, 'fgstab')
x, y, z, k = map(atom, 'xyzk')
star = lambda u, v: f*u - g*v + k
full = word['candidate_rhs'](star, x, y, z)
X0 = -g*f**4 + g*f**3*g + g*f**2*g
Y0 = f + g*f*g*f**2 - g*f*g**2 - g**3
Z0 = g**2*f - g*f*g*f*g
K = -g*f**3 - g*f**2 + g*f*g*f + g*f*g - g*f + g**2 - g + ONE
equal('AbelianEndomorphisms.expanded (including constant)', full, X0*x + Y0*y + Z0*z + K*k)
equal('z equation factors on the left by g', Z0, g*(g*f - (f*g)**2))


def ore(poly, degree_one=False):
    """Normalize t s = s² t and f = s t⁻¹, optionally modulo (s−1)²."""
    result = Poly()
    weights = {'f': (1, -1), 'g': (0, 1), 's': (1, 0), 't': (0, 1)}
    for letters, coefficient in poly.items():
        power, tpower = Fraction(0), 0
        for c in letters:
            e, b = weights[c]
            power += Fraction(2)**tpower * e
            tpower += b
        if degree_one:
            result += Poly({(0, tpower): coefficient})
            if power:
                result += Poly({(1, tpower): coefficient * power})
        else:
            result += Poly({(power, tpower): coefficient})
    return result


for name, left, right in (
    ('gf', g*f, s**2), ('move', t*s, s**2*t),
    ('g2s', g**2*s, s**4*g**2), ('g2f', g**2*f, s**4*g),
    ('g3f', g**3*f, s**8*g**2), ('g3f2', g**3*f**2, s**12*g),
    ('g3f3', g**3*f**3, s**14),
    ('yLeft', g*f*g*f**2*g, s**5),
    ('yRight', g*f*g*g*g, s**2*g**3),
    ('xFirst', g**3*f**4*g, s**15),
    ('xSecond', g**3*f**3*g*g, s**14*g**2),
    ('xThird', g**3*f**2*g*g, s**12*g**3),
):
    equal(name, left, right, ore)

Y = t**4 + s**2*t**3 - s - s**5
X = (s**12-ONE)*t**3 + s**14*t**2 - s**15
equal('Y normalization', Y0*g, -Y, ore)
equal('X normalization', g**2*(X0-ONE)*g, X, ore)
equal('aMove', t**4*s, s**16*t**4, ore)
equal('bMove', s**2*t**3*s, s**8*(s**2*t**3), ore)
p, q = s**16-s, s**8-s
first = p*a + q*b
next_ = p*s**16*a + q*s**8*b
equal('eliminate_sum a', next_-s**8*first, p*(s**16-s**8)*a)
equal('eliminate_sum b', next_-s**16*first, q*(s**8-s**16)*b)
r = s**8-ONE
equal('factor8', s**16-s**8, r*s**8)
equal('factor15', p, (s**15-ONE)*s)
equal('factor7', q, (s**7-ONE)*s)
equal('qSquare factor', s**14-ONE, (s**7+ONE)*(s**7-ONE))
equal('delta certificate', (s**15-ONE)*r, (s*(s**7+ONE)*(s**7-ONE)+(s-ONE))*r)
d = s-ONE
geom = sum((s**n for n in range(8)), start=ZERO)
equal('factor at 8', r, geom*d)
equal('highSquare reduction', r*r, geom*(d*r))
equal('skew transport', t**3*d*d, r*r*t**3, ore)
equal('dRight from square-zero', d*s-d, d*d)
trunc = lambda p: ore(p, degree_one=True)
equal('dT2', d*X, d*(t**2-ONE), trunc)
equal('dT3 and dT4 reduction of dY',
      d*Y - (d*t-d), d*(t**2-ONE)*(t**2+t+ONE), trunc)
equal('Td', t*d, (ONE+ONE)*d*t, trunc)
equal('right X before d*t=d',
      X*d, (ONE+ONE+ONE+ONE)*d*t**2-d, trunc)
equal('right Y before d*t=d',
      Y*d, Poly({'s':16,'':-16})*t**4 + Poly({'s':8,'':-8})*t**3 - (ONE+ONE)*d,
      trunc)
assert 16+8-2 - 7*(4-1) == 1
print('integer cancellation (right Y − 7 × right X): OK')
def s_one(p):
    result = ZERO
    for letters, c in p.items():
        result += Poly({letters.replace('s', ''): c})
    return result


equal('X at s=1', s_one(X), t**2-ONE)
equal('Y at s=1 modulo t²=1', s_one(Y),
      t-ONE+(t**2-ONE)*(t**2+t+ONE))
