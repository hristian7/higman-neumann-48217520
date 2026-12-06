# How this result was produced

This page records who did what, which tools were used, and what was and was not checked. The aim is to show the process, not only to disclose that AI was involved.

## People and tools

| Who or what | Role |
| --- | --- |
| The author (human) | Chose the problem, ran the AI sessions, set the pass criteria, ordered the independent checks, and decides what is published. |
| OpenAI Codex (AI agents in the cloud) | Searched for the proof, wrote the Lean code, recovered lost files, rebuilt missing modules, adapted the proof to ETP's project, and ran the cloud builds. |
| Anthropic Claude (Claude Code) | Checked the public status and literature, reviewed the Lean code, re-ran every check on the author's laptop, checked the statement against ETP's definitions, and wrote the documentation, including [PROOF.md](PROOF.md). |
| Lean's kernel, `leanchecker`, Lean4Lean | Checked every proof step. The correctness claim rests on these checkers, not on the AI agents. |

No mathematician has reviewed the proof independently yet.

## Timeline

The cloud logs carry no timestamps. The dates of the cloud work come from the author's private working repository: its commit history and the file dates it recorded from the cloud workspace. They cannot be checked from this repository, whose history starts on 5 December. The laptop logs are timestamped.

| Date (2026) | Event |
| --- | --- |
| 22–25 Nov | A Codex session found a proof for all finite magmas and checked it in Lean with Mathlib. Part of its checker output survives: `OpenHN.reference_of_finite` used only the standard axioms (excerpts [1](provenance/historical-checker-stdout-tail.1.txt), [2](provenance/historical-checker-stdout-tail.2.txt), [3](provenance/historical-checker-stdout-tail.3.txt)). That run, started with an `--infinite` option ([command](provenance/historical-checker-invocation.txt), [module list](provenance/historical-replay-module-order.partial.txt)), also checked reductions for the infinite case; judging by their names, they move a countermodel to one on the natural numbers (`exists_nat_countermodel`, `goal_of_nat`) and give the goal when finite images separate points (`reference_of_finite_separation`). These are reductions, not a countermodel, and they are not part of this repository's result. Most of the session's source files were not saved, and its detailed record of the work was lost, so only a summary and a few outputs remained. |
| 25 Nov | The agents rewrote the argument from that summary and the surviving outputs, and checked its early steps and the abelian case in Lean. |
| 2 Dec | The original top-level Lean file, [historical-AllFinite.lean](provenance/historical-AllFinite.lean), was found complete in the saved output of another agent from the November session, which had printed the file. Its missing dependencies were rebuilt around it. Eight modules are new: `IsotopeFunctions`, `Isotope`, `Twisted`, `CenterDefs`, `GroupForm`, `OuterGroup`, `InnerGroup`, `CenterLift`. The rest had already been checked: `Target`, `AuditPolicy`, the basic algebra (`Algebra`, `InfiniteElementary`), the finite bijections (`FiniteRows`), and the abelian case (`AbelianElimination`, `AbelianEndomorphisms`), which was extended so it no longer needs finiteness. The original file then compiled unchanged with Lean 4.33.1 and Mathlib commit `0df444a3` (`v4.33.1`), and Lean4Lean checked 309 declarations. That count covers only the 16 proof modules of this rebuild, before the port to ETP and before `Reverse` was written. The later counts on Lean 4.29.1, 519 on the cloud machine and 520 on the laptop, also include ETP's edited equation file, the root file and, for 520, `Reverse`; on 4.29.1 the same 16 modules come to 299. [Rebuild log](provenance/rebuild-v4.33.1-full-replay.txt) · [Lake manifest](provenance/rebuild-v4.33.1-lake-manifest.json) |
| 2–3 Dec | The proof was adapted to ETP at commit `02b063b` (Lean 4.29.1, Mathlib commit `5e932f97`, ETP's pinned `v4.29.1`). The only change to `AllFinite.lean` was its two import lines. The converse was added, with no axioms. The full ETP library built with the patch on the cloud machine. |
| 4–5 Dec | Claude re-ran every check on a second machine, the author's laptop, and all passed: strict compile, kernel re-check, axiom audit, Lean4Lean on 520 declarations, and the full ETP build of 4,794 jobs. The statement was checked against ETP's definitions, data and numbering script. [Verification record](verification/README.md) |
| 5 Dec | Separate Claude agents, which had not seen the conversations in which the documentation was written, reviewed the documentation against the Lean code and the logs. They found errors in the exposition and in some counts, which were fixed. None affected the mathematics. |

The lost-and-rebuilt history above has no bearing on correctness: the kernel checks the files as they are now, against ETP's own statement.

## What the AI did not decide

- **What counts as correct.** The pass criteria were fixed in advance: the target statement left unchanged, kernel checks, only the standard axioms, and no `sorry`, `axiom` or check-skipping options.
- **The definitions of the two laws.** The reference law is ETP's own existing definition. The added candidate law is copied character for character from ETP's data file.

## Public status before this work

ETP's data file listed 48217520 as `unknown-candidate` on 9 November 2026, and it still does at the pinned commit. The ETP paper (arXiv:2512.07087, §10) reports 13 candidates with "neither a counterexample nor a proof even for finite magmas"; the data file names them. A search on 2 December 2026 found no prior solution. It covered the project repository, its Zulip chat archive, arXiv, papers citing the ETP paper, and releases from AI labs. Unpublished work cannot be ruled out. The search missed one relevant report. On 10 October 2026, in the Lean Zulip thread "Infinite counterexamples" (channel #Equational), Douglas McNeil listed 48217520 and 48217671 among laws with infinite models that do not satisfy E42323216. The public Zulip archive that the search used had stopped updating in February 2026, so we learned of the post only on 5 December 2026, after the proof was finished. It concerns infinite magmas and does not overlap with the finite theorem. On 6 December 2026 ETP's `main` branch still had the same data file as the pinned commit. [Data at 9 Nov](https://github.com/teorth/equational_theories/blob/8b87204d5b201e1cf6c69b8dcabb0558109bee00/data/Higman-Neumann.json) · [Paper](https://arxiv.org/abs/2512.07087)
