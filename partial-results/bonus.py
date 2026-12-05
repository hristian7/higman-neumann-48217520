"""Screen the remaining candidates for the exact first step of the finite proof."""
import argparse
import json
import re
from pathlib import Path


def parse_law(law):
    lhs, rhs = law.split(' = ')
    if lhs != 'x':
        raise ValueError(f'Unexpected left side: {lhs}')
    tokens = iter(re.findall(r'[a-z◇()]', rhs))
    token = next(tokens)

    def term():
        nonlocal token
        if token == '(':
            token = next(tokens)
            result = expr()
            if token != ')':
                raise ValueError(law)
        else:
            result = token
        token = next(tokens, None)
        return result

    def expr():
        nonlocal token
        result = term()
        while token == '◇':
            token = next(tokens)
            result = (result, term())
        return result

    result = expr()
    if token is not None:
        raise ValueError(law)
    return result


def compress_cube(tree):
    if tree == (('x', 'x'), 'x'):
        return 'C'
    if isinstance(tree, tuple):
        return tuple(compress_cube(child) for child in tree)
    return tree


def occurrences(tree, atom):
    if isinstance(tree, tuple):
        return sum(occurrences(child, atom) for child in tree)
    return int(tree == atom)


def pipeline_step(tree):
    tree = compress_cube(tree)
    if occurrences(tree, 'x') or occurrences(tree, 'C') != 1:
        return 'stopped: separate the x input as a single cube'
    if not isinstance(tree, tuple) or tree[0] != 'y':
        return 'stopped: outer left translation'
    first, _ = tree[1]
    if not isinstance(first, tuple) or first[0] != 'C':
        return 'stopped: two right translations after the cube'
    return 'matched cube / right translations / outer row'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('catalogue', type=Path)
    args = parser.parse_args()
    for entry in json.loads(args.catalogue.read_text()):
        if entry['class'] == 'unknown-candidate' and entry['id'] != 48217520:
            print(f"{entry['id']}\t{pipeline_step(parse_law(entry['law']))}")


if __name__ == '__main__':
    main()
