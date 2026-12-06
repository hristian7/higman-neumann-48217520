# Does the theorem state the right thing?

A machine-checked proof is only as good as its statement. This page checks that the Lean theorem says exactly "on every finite magma, E48217520 implies E42323216", in ETP's own terms, at the pinned commit `02b063b`.

## The statement as ETP defines it

ETP declares each law with its `equation` command, which defines `EquationN G` for a type `G` with `[Magma G]` as the law universally quantified over all its variables. With the patch applied, `Equations/Basic.lean` has (the first line is ETP's own; the patch adds the second):

```lean
equation 42323216 :=  x = y ◇ ((((y ◇ y) ◇ x) ◇ z) ◇ (((y ◇ y) ◇ y) ◇ z))   -- ETP's existing Higman–Neumann law
equation 48217520 := x = y ◇ ((((x ◇ x) ◇ x) ◇ ((y ◇ z) ◇ y)) ◇ (z ◇ y))    -- the one line this patch adds
```

The main theorem uses these definitions directly:

```lean
theorem Finite.Equation48217520_implies_Equation42323216
    (G : Type*) [Magma G] [Finite G] (h : Equation48217520 G) : Equation42323216 G
```

## Checks

| Question | Answer |
| --- | --- |
| Is the reference law ETP's own? | Yes. `equation 42323216` is ETP's existing definition, documented there as the Higman–Neumann axiom. The patch does not change it. |
| Is the added law the right one? | Yes. In the added line, the law after `:=` is character-identical to the `law` field for id 48217520 in ETP's [`data/Higman-Neumann.json`](https://github.com/teorth/equational_theories/blob/02b063b67143a897f070803482691c820770501d/data/Higman-Neumann.json). |
| Do the numbers match the laws? | Yes. ETP's `scripts/find_equation_id.py` maps the first law to 42323216 and the second to 48217520. The script needs `sympy`, which could not be installed on the Windows machine used for that step, so its three imported functions (`binomial`, `catalan`, `bell`) were replaced by standard formulas, checked on small values. [Output](logs/equation-id-both-laws.txt) |
| Is the theorem in ETP's usual form? | Yes. It matches existing ETP finite theorems such as `Finite.Equation3342_implies_Equation3522 (G : Type*) [Magma G] [Finite G]`, and carries the `@[equational_result]` attribute. |
| What else does the patch change in ETP? | A doc comment above the added equation, and one import line in `equational_theories.lean`. The other 18 files are new. |

The proof files themselves use internal names, `OpenHN.candidate` and `OpenHN.reference`. The root file proves `candidate_iff` and `reference_iff`, which identify them with `Equation48217520` and `Equation42323216` by definitional equality (`Iff.rfl`, no axioms).

## Size of the proof

| Measure | Value |
| --- | --- |
| Written proof | About 3,200 words, with a Lean name for every step ([PROOF.md](../PROOF.md)) |
| Lean source | 18 files and 2,088 lines, containing 105 theorems and 41 definitions (33 `def`, 3 `abbrev`, 4 `instance`, 1 `structure`) |
| Declarations re-checked by Lean4Lean | 520, including compiler-generated helpers and the edited equation file |

No mathematician has reviewed the proof independently yet.
