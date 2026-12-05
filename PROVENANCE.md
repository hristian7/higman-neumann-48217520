# How this result was produced

This page records who did what, which tools were used, and what was and was not checked. The aim is to show the process, not only to disclose that AI was involved.

## People and tools

| Who or what | Role |
| --- | --- |
| Repository owner (human) | Chose the problem, ran the AI sessions, set the pass criteria, ordered the independent checks, and decides what is published. |
| OpenAI Codex (AI agents in the cloud) | Searched for the proof, wrote the Lean code, recovered lost files, rebuilt missing modules, adapted the proof to ETP's project, and ran the cloud builds. |
| Anthropic Claude (Claude Code) | Checked the public status and literature, reviewed the Lean code, re-ran every check on the owner's laptop, checked the statement against ETP's definitions, and wrote the documentation, including [NOTE.md](NOTE.md). |
| Lean's kernel, `leanchecker`, Lean4Lean | Checked every proof step. The correctness claim rests on these checkers, not on the AI agents. |

No mathematician has reviewed the proof independently yet.

## Timeline

The cloud logs carry no timestamps, so these dates come from the sessions' records and commit history. The laptop logs are timestamped.

| Date (2026) | Event |
| --- | --- |
| Late November | A Codex session found a proof for all finite magmas and checked it in Lean with Mathlib. Part of its checker output survives: `OpenHN.reference_of_finite` used only the standard axioms ([excerpt](provenance/historical-checker-stdout-tail.1.txt)). The session's working memory was then automatically condensed, and most of its source files were not kept. |
| 25 Nov | The agents wrote down the argument from what survived, and checked its early steps and the abelian case in Lean. |
| 2 Dec | A saved terminal transcript from one of the session's helper agents contained the original top-level Lean file, [historical-AllFinite.lean](provenance/historical-AllFinite.lean). Its missing dependencies were rebuilt around it. Eight modules are new: `IsotopeFunctions`, `Isotope`, `Twisted`, `CenterDefs`, `GroupForm`, `OuterGroup`, `InnerGroup`, `CenterLift`. The rest had already been checked: `Target`, `AuditPolicy`, the basic algebra (`Algebra`, `InfiniteElementary`), the finite bijections (`FiniteRows`), and the abelian case (`AbelianElimination`, `AbelianEndomorphisms`), which was extended so it no longer needs finiteness. The original file then compiled unchanged with Lean 4.33.1 and Mathlib commit `0df444a3` (`v4.33.1`), and Lean4Lean checked 309 declarations. [Rebuild log](provenance/rebuild-v4.33.1-full-replay.txt) · [Lake manifest](provenance/rebuild-v4.33.1-lake-manifest.json) |
| 2–3 Dec | The proof was adapted to ETP at commit `02b063b` (Lean 4.29.1, Mathlib commit `5e932f97`, ETP's pinned `v4.29.1`). The only change to `AllFinite.lean` was its two import lines. The converse was added, with no axioms. The full ETP library built with the patch on the cloud machine. |
| 4–5 Dec | Claude re-ran every check on a second machine, the owner's laptop, and all passed: strict compile, kernel re-check, axiom audit, Lean4Lean on 520 declarations, and the full ETP build of 4,794 jobs. The statement was checked against ETP's definitions, data and numbering script. [Verification record](verification/README.md) |
| 5 Dec | Separate Claude agents, with no access to the writing session, reviewed the documentation against the Lean code and the logs. They found errors in the exposition and in some counts, which were fixed. None affected the mathematics. |

The lost-and-rebuilt history above has no bearing on correctness: the kernel checks the files as they are now, against ETP's own statement.

## What the AI did not decide

- **What counts as correct.** The pass criteria were fixed in advance: the target statement left unchanged, kernel checks, only the standard axioms, and no `sorry`, `axiom` or check-skipping options.
- **The definitions of the two laws.** The reference law is ETP's own existing definition. The added candidate law is copied character for character from ETP's data file.

## Public status before this work

ETP's data file listed 48217520 as `unknown-candidate` on 9 November 2026, and it still does at the pinned commit. The ETP paper (arXiv:2512.07087, §10) reports 13 candidates with "neither a counterexample nor a proof even for finite magmas"; the data file names them. A search on 2 December 2026 found no prior solution. It covered the project repository, its Zulip chat archive, arXiv, papers citing the ETP paper, and releases from AI labs. Unpublished work cannot be ruled out. [Data at 9 Nov](https://github.com/teorth/equational_theories/blob/8b87204d5b201e1cf6c69b8dcabb0558109bee00/data/Higman-Neumann.json) · [Paper](https://arxiv.org/abs/2512.07087)
