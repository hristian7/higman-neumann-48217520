# Equation 48217520 implies the Higman–Neumann law on finite magmas

This repository contains a Lean 4 proof of a small open case from the [Equational Theories Project](https://github.com/teorth/equational_theories) (ETP). It proves that one of the 13 unresolved "Higman–Neumann candidate" laws characterizes group division on **finite** magmas. For infinite magmas the implication has been reported to fail ([see below](#infinite-magmas)), so the finite theorem would settle this law's place in the classification.

The proof was found and formalized by AI agents and checked by Lean's kernel; no mathematician has reviewed it yet. See [Use of AI](#use-of-ai).

## Background

A **magma** is a set with one binary operation `◇`. The ETP, led by Terence Tao, mapped which equational laws imply which. Section 10 of its paper ([arXiv:2512.07087](https://arxiv.org/abs/2512.07087)) studies **Higman–Neumann laws**: single laws whose models are exactly the groups with right division `x ◇ y = x y⁻¹`. ETP numbers every law by a fixed enumeration (its `scripts/find_equation_id.py` converts between laws and numbers). The reference law is Higman and Neumann's 1952 axiom, ETP Equation 42323216:

```
x = y ◇ ((((y ◇ y) ◇ x) ◇ z) ◇ (((y ◇ y) ◇ y) ◇ z))      (E42323216)
```

The project searched all laws of order at most 8 (the order is the number of `◇` operations in the law) for single laws of this kind. Filters and countermodel searches ruled out all but 213 laws, each of order 8, and a [data file](https://github.com/teorth/equational_theories/blob/02b063b67143a897f070803482691c820770501d/data/Higman-Neumann.json) records the status of these 213. Automated provers showed that 179 are equivalent to E42323216 and 21 are equivalent to it on finite magmas. 13 are `unknown-candidate`: as the paper puts it, there is "neither a counterexample nor a proof even for finite magmas". This repository settles the finite case of one of those 13:

```
x = y ◇ ((((x ◇ x) ◇ x) ◇ ((y ◇ z) ◇ y)) ◇ (z ◇ y))      (E48217520)
```

## Result

> **Theorem.** On every finite magma, E48217520 implies E42323216. The implication also holds on every magma, finite or not, whose left and right translations are all bijective. Conversely, E42323216 implies E48217520 on every magma.

So E48217520 characterizes group division among finite magmas. In the data file's terms, it would move from `unknown-candidate` to `finite-equivalent`.

### Infinite magmas

In the Lean Zulip chat (channel #Equational, thread "Infinite counterexamples", 10 October 2026), Douglas McNeil reported that E48217520 and its sibling E48217671 have infinite models that do not satisfy E42323216. We have not checked these models, and the Lean proofs posted in that thread cover other laws, not E48217520. If the report is confirmed, E48217520 is equivalent to E42323216 on finite magmas but not on all magmas. The finite theorem here is then the complete answer for this law, and `finite-equivalent` is its final class. Any such model must have a left translation that is not one-to-one or a cube map `x ↦ (x ◇ x) ◇ x` that is not onto, because every other model has bijective translations, and then the theorem's second statement (bijective translations) applies (see the remark after Lemma 1 in [PROOF.md](PROOF.md)).

### The Lean statements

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

The full argument is in [**PROOF.md**](PROOF.md), with the Lean declaration for every step.

## What a reviewer needs to trust

- **The statement.** E42323216 is ETP's existing definition. For E48217520, the patch adds one equation line, with a doc comment, to ETP's `Equations/Basic.lean`, and the law in it is copied character for character from ETP's data file. ETP's own numbering script maps both laws to their numbers. The script needs `sympy`, which could not be installed on the Windows machine used for that step, so its three imported functions (`binomial`, `catalan`, `bell`) were replaced by standard formulas, checked on small values. The files that state the result are short: [`Target.lean`](lean/HigmanNeumann48217520/Target.lean) (13 lines) and the root file [`HigmanNeumann48217520.lean`](lean/HigmanNeumann48217520.lean) (33 lines). `Target.lean` also defines `OpenHN.Goal`, the same implication on all magmas, which was the original open question; it is not proved here, and McNeil's reported infinite models ([above](#infinite-magmas)) would make it false. [Statement check](verification/STATEMENT-CHECK.md)
- **Lean's kernel and the three standard axioms.** No `sorry`, no new axioms, and no options that skip checking. Two kernel checks accept the new declarations: Lean's own kernel, re-run on the compiled files by `leanchecker`, and [Lean4Lean](https://github.com/digama0/lean4lean), an independent implementation of the kernel. Both re-check the declarations of the 18 new files and the edited equation file; Mathlib and the rest of ETP are taken as already checked.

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
| [`PROOF.md`](PROOF.md) | The proof, written for mathematicians. |
| [`lean/`](lean/) | The Lean source. A reading guide is at the end of PROOF.md. |
| [`patches/`](patches/) | The Lean patch for ETP; a suggested one-line update to ETP's data file that changes the class of 48217520 (a suggestion only: ETP's maintainers decide what is recorded); and a small patch to Lean4Lean that adds an `--exact` option (check only the named modules) and slightly rewrites the loop that frees memory regions. |
| [`check.sh`](check.sh) | Fetches ETP at the pinned commit, applies the patch and runs the checks ([Check it yourself](#check-it-yourself)). |
| [`scripts/`](scripts/) | Helper scripts that `check.sh` calls, including the batched Lean4Lean run. |
| [`verification/`](verification/) | What was checked, on a cloud machine and on the author's laptop, with the logs. |
| [`PROVENANCE.md`](PROVENANCE.md) | How the proof was produced, including the use of AI. Historical files it cites are in [`provenance/`](provenance/). |
| [`other-candidates/`](other-candidates/) | Searches and partial progress on the other 12 candidates. **No further proofs.** |
| [`CITATION.cff`](CITATION.cff) | How to cite this repository. |

## Use of AI

The proof was found and formalized by AI agents (OpenAI Codex), directed by the author. Anthropic's Claude reviewed the Lean code, re-ran the checks on the author's laptop and wrote the documentation, including PROOF.md. The correctness claim rests on Lean's kernel and an independent checker, not on the agents. No mathematician has reviewed the proof yet. [PROVENANCE.md](PROVENANCE.md) gives the details.

## About the author

**Hristian Ignev.** I work in product management and am not a professional mathematician. This result came out of a personal project to develop methods for solving maths problems with AI agents and checking their work in Lean. This open case was one of my test problems, and when the agents found a proof, I had it independently checked in Lean and documented so that mathematicians can verify it. Corrections and questions are welcome as GitHub issues on this repository.

To cite this repository, use GitHub's "Cite this repository" button or [CITATION.cff](CITATION.cff).

## License

Apache 2.0, the same as ETP. See [LICENSE](LICENSE).
