# Equation 48217520 implies the Higman–Neumann law on finite magmas

This repository contains a Lean 4 proof of a small open case from the [Equational Theories Project](https://github.com/teorth/equational_theories) (ETP). It proves that one of the 13 unresolved "Higman–Neumann candidate" laws characterizes group division on **finite** magmas. The case of infinite magmas remains open.

## Background

A **magma** is a set with one binary operation `◇`. The ETP, led by Terence Tao, mapped which equational laws imply which. Section 10 of its paper ([arXiv:2512.07087](https://arxiv.org/abs/2512.07087)) studies **Higman–Neumann laws**: single laws whose models are exactly the groups with right division `x ◇ y = x y⁻¹`. ETP numbers every law by a fixed enumeration (its `scripts/find_equation_id.py` converts between laws and numbers). The reference law is Higman and Neumann's 1952 axiom, ETP Equation 42323216:

```
x = y ◇ ((((y ◇ y) ◇ x) ◇ z) ◇ (((y ◇ y) ◇ y) ◇ z))      (E42323216)
```

The project searched all laws of order at most 8 (the order is the number of `◇` operations in the law) and sorted the survivors in a [data file](https://github.com/teorth/equational_theories/blob/02b063b67143a897f070803482691c820770501d/data/Higman-Neumann.json). 179 are equivalent to E42323216, and 21 are equivalent to it on finite magmas. 13 are `unknown-candidate`: as the paper puts it, there is "neither a counterexample nor a proof even for finite magmas". This repository settles the finite case of one of those 13:

```
x = y ◇ ((((x ◇ x) ◇ x) ◇ ((y ◇ z) ◇ y)) ◇ (z ◇ y))      (E48217520)
```

## Result

> **Theorem.** On every finite magma, E48217520 implies E42323216. The implication also holds on every magma, finite or not, whose left and right translations are all bijective. Conversely, E42323216 implies E48217520 on every magma.

So E48217520 characterizes group division among finite magmas. In the data file's terms, it would move from `unknown-candidate` to `finite-equivalent`. The proof shows more: a finite model of E48217520 is a group with the operation `x ◇ y = x y⁻¹ k` for a fixed element `k`, which is right division for the shifted product `x ∘ y = x k⁻¹ y`.

In Lean, using ETP's own `Magma` class and `equation` definitions:

```lean
theorem HigmanNeumann48217520.Finite.Equation48217520_implies_Equation42323216
    (G : Type*) [Magma G] [Finite G] (h : Equation48217520 G) : Equation42323216 G

theorem HigmanNeumann48217520.Equation48217520_implies_Equation42323216_of_bijective
    (G : Type*) [Magma G] (h : Equation48217520 G)
    (rows : ∀ a : G, Function.Bijective (a ◇ ·))
    (columns : ∀ a : G, Function.Bijective (· ◇ a)) : Equation42323216 G

theorem HigmanNeumann48217520.Equation42323216_implies_Equation48217520
    (G : Type*) [Magma G] (h : Equation42323216 G) : Equation48217520 G
```

The first two are in [`HigmanNeumann48217520.lean`](lean/HigmanNeumann48217520.lean), and the first carries ETP's `@[equational_result]` attribute. The third is in [`Reverse.lean`](lean/HigmanNeumann48217520/Reverse.lean). The first two use only Lean's standard axioms `propext`, `Classical.choice` and `Quot.sound`. The third uses none.

## How the proof works

1. In a finite model, every left and right translation is a bijection. This is the only place finiteness is used.
2. With bijective translations, the operation comes from a group: `x ◇ y = f(x) g(y)` for some group structure and bijections `f, g`.
3. The law forces the normal form `x ◇ y = A(x) B(y)⁻¹ k`, with `A, B` automorphisms.
4. We show `A = B` (in fact both are the identity) by passing to central quotients. This uses a relation computation in the outer automorphism group, a computation for inner automorphisms, the abelian case, and a lift through the center. Then every square `x ◇ x` equals `k`, and constant squares give the Higman–Neumann law.

The full argument is in [**NOTE.md**](NOTE.md), with the Lean declaration for every step.

## What a reviewer needs to trust

- **The statement.** E42323216 is ETP's existing definition. For E48217520, the patch adds one equation line, with a doc comment, to ETP's `Equations/Basic.lean`, and the law in it is copied character for character from ETP's data file. ETP's own numbering script maps both laws to their numbers. It was run with stand-ins for three `sympy` functions, which could not be installed. The files that state the result are short: [`Target.lean`](lean/HigmanNeumann48217520/Target.lean) (13 lines) and the root file [`HigmanNeumann48217520.lean`](lean/HigmanNeumann48217520.lean) (33 lines). [Statement check](verification/STATEMENT-CHECK.md)
- **Lean's kernel and the three standard axioms.** No `sorry`, no new axioms, and no options that skip checking. Two independent kernels accept the new declarations: Lean's own `leanchecker` and [Lean4Lean](https://github.com/digama0/lean4lean). Both re-check the declarations of the 18 new files and the edited equation file; Mathlib and the rest of ETP are taken as already checked.

Everything else, including the 18 new Lean files, is checked by the kernel. [Verification record](verification/README.md)

## Check it yourself

This has been tested on Linux, including WSL2 on Windows. You need git, curl, python3, ripgrep, `sha256sum` and [elan](https://github.com/leanprover/elan). Memory matters for the kernel re-check: it was killed with 12 GB of memory plus 3 GB of swap and passed with 12 GB plus 24 GB of swap. Then run:

```sh
bash check.sh              # build, strict compile, kernel re-check, axiom audit
bash check.sh --lean4lean  # also the independent Lean4Lean kernel
bash check.sh --full       # also build the whole ETP library with the patch
```

`check.sh` fetches ETP at commit `02b063b`, applies [`patches/lean.diff`](patches/lean.diff), downloads the Mathlib cache and runs the checks. The patch touches two of ETP's files: `Equations/Basic.lean` gains one equation line with a doc comment, and `equational_theories.lean` gains one import. It also adds 18 new files under `ManuallyProved/`. A browsable copy of the new files is in [`lean/`](lean/), and `check.sh` confirms that the copy matches the patch.

## Repository map

| Path | Contents |
| --- | --- |
| [`NOTE.md`](NOTE.md) | The proof, written for mathematicians. |
| [`lean/`](lean/) | The Lean source. A reading guide is at the end of NOTE.md. |
| [`patches/`](patches/) | The Lean patch for ETP, suggested updates to ETP's data file and paper section, and a small patch to Lean4Lean that adds an `--exact` option (check only the named modules) and frees memory between batches. |
| [`verification/`](verification/) | What was checked, on which machines, with the logs. |
| [`PROVENANCE.md`](PROVENANCE.md) | How the proof was produced, including the use of AI. |
| [`partial-results/other-candidates/`](partial-results/other-candidates/) | Searches and partial progress on the other 12 candidates. **No further proofs.** |

## Use of AI

The proof was found and formalized by AI agents (OpenAI Codex), directed by the repository owner. Anthropic's Claude reviewed the Lean code, re-ran the checks on a second machine and wrote the documentation, including NOTE.md. The correctness claim rests on Lean's kernel and an independent checker, not on the agents. No mathematician has reviewed the proof yet. [PROVENANCE.md](PROVENANCE.md) gives the details.

## About the author

**Hristian Ignev** (Христиан Игнев). _A short introduction, in the author's own words, will follow._

To cite this repository, use GitHub's "Cite this repository" button or [CITATION.cff](CITATION.cff).

## License

Apache 2.0, the same as ETP. See [LICENSE](LICENSE).
