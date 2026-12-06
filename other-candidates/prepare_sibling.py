"""Generate sibling-law trials by substituting the two changed translations."""
from pathlib import Path
import sys

sources, output = map(Path, sys.argv[1:])
output.mkdir(parents=True, exist_ok=True)


def replace_once(text, old, new):
    assert text.count(old) == 1, old
    return text.replace(old, new)


isotope = (sources / 'IsotopeFunctions.lean').read_text()
isotope = replace_once(isotope, 'namespace OpenHN', 'import SiblingRows\n\nnamespace OpenHN.Bonus')
isotope = replace_once(isotope, 'end OpenHN', 'end OpenHN.Bonus')
isotope = replace_once(isotope, '(h : candidate op)', '(h : sibling op)')
isotope = replace_once(isotope, '(columns y).2 a\n    change op z y = a', '(rows y).2 a\n    change op y z = a')
isotope = replace_once(isotope, 'let b\' := op (op y z) y', 'let b\' := op (op z y) y')
isotope = replace_once(isotope, 'auditProof OpenHN.candidate_group_isotope_functions',
                       'auditProof OpenHN.Bonus.candidate_group_isotope_functions')
(output / 'SiblingIsotope.lean').write_text(isotope)

group = (sources / 'GroupForm.lean').read_text()
group = replace_once(group, 'namespace OpenHN', 'import SiblingRows\n\nnamespace OpenHN.Bonus')
group = replace_once(group, 'end OpenHN', 'end OpenHN.Bonus')
group = replace_once(group, '(h : candidate op)', '(h : sibling op)')
group = replace_once(group, 'op (op y z) y', 'op (op z y) y')
group = replace_once(group, 'let q (y z : G) := op z y', 'let q (y z : G) := op y z')
group = replace_once(group, '(rightOnto a).comp (candidate_left_surjective h a)',
                     '(rightOnto a).comp (rightOnto a)')
(output / 'SiblingGroupForm.lean').write_text(group)
