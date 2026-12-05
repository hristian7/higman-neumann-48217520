#!/usr/bin/env python3
"""Check the group-word expansions and central coefficients in the finite proof."""

from collections import Counter
from pathlib import Path


def candidate_rhs(op, x, y, z):
    cube = op(op(x, x), x)
    p = op(op(y, z), y)
    q = op(z, y)
    return op(y, op(op(cube, p), q))


def word(symbol):
    return ((symbol, 1),)


def inverse(value):
    return tuple((symbol, -sign) for symbol, sign in reversed(value))


def multiply(*values):
    result = []
    for value in values:
        for symbol, sign in value:
            if result and result[-1] == (symbol, -sign):
                result.pop()
            else:
                result.append((symbol, sign))
    return tuple(result)


def automorphism(prefix, value):
    return tuple((prefix + symbol, sign) for symbol, sign in value)


def central_counts(value):
    counts = Counter()
    for symbol, sign in value:
        counts[symbol] += sign
    return {symbol: count for symbol, count in counts.items() if count}


def main():
    # The same expression is evaluated in each check, against the frozen target.
    def render(left, right):
        def group(value):
            return f'({value})' if ' ' in value else value
        return f'op {group(left)} {group(right)}'

    target = (Path(__file__).resolve().parent.parent / 'lean' / 'HigmanNeumann48217520' / 'Target.lean').read_text(encoding='utf-8')
    rendered = candidate_rhs(render, 'x', 'y', 'z')
    assert f'∀ x y z, x = {rendered}\n' in target

    x, y, z, d, u, v, w = (word(symbol) for symbol in 'xyzduvw')

    def twisted(left, right):
        return multiply(automorphism('F', left), inverse(automorphism('B', right)), d)

    cube = twisted(twisted(x, x), x)
    m = multiply(
        inverse(automorphism('BBB', y)), automorphism('BB', d),
        inverse(automorphism('BF', d)), automorphism('BFBFF', y),
    )
    n = multiply(automorphism('BFBF', d), inverse(automorphism('BFBB', y)), automorphism('BFB', d))
    grouped = multiply(
        automorphism('F', y), inverse(automorphism('B', d)), automorphism('BBF', z),
        m, inverse(automorphism('BFBFB', z)), n, inverse(automorphism('BFF', cube)), d,
    )
    result = candidate_rhs(twisted, x, y, z)
    assert result == grouped
    for variable, expected in (
        ('x', {'BFFFFx': -1, 'BFFFBx': 1, 'BFFBx': 1}),
        ('y', {'Fy': 1, 'BFBFFy': 1, 'BFBBy': -1, 'BBBy': -1}),
        ('z', {'BBFz': 1, 'BFBFBz': -1}),
    ):
        assert central_counts(token for token in result if token[0].endswith(variable)) == expected

    def inner(left, right):
        return multiply(u, left, v, inverse(right), w)

    cube = inner(inner(x, x), x)
    k = multiply(v, inverse(y), w, inverse(v), inverse(w), u, u, y, v)
    grouped = multiply(
        u, y, v, inverse(w), u, z, k, inverse(z), w, v, inverse(y), w,
        inverse(v), inverse(cube), inverse(u), inverse(u), w,
    )
    assert candidate_rhs(inner, x, y, z) == grouped

    def central(left, right):
        a, af, ab = left
        b, bf, bb = right
        return (
            multiply(a, inverse(b), d),
            multiply(af, inverse(bf), a),
            multiply(ab, inverse(bb), inverse(b)),
        )

    base, f, b = candidate_rhs(central, (x, (), ()), (y, (), ()), (z, (), ()))
    assert base == x
    assert central_counts(f) == {'x': 1, 'y': 3, 'z': -1, 'd': -3}
    assert central_counts(b) == {'x': 3, 'y': -4, 'z': -1, 'd': 2}
    print('Frozen statement, two free group expansions, and abelian and central coefficients passed.')


if __name__ == '__main__':
    main()
