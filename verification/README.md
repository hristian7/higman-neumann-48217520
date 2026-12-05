# Verification record

This page lists what was checked, how, and where the logs are. Every check used ETP at commit `02b063b` (Lean 4.29.1, Mathlib commit `5e932f97`, which is ETP's pinned `v4.29.1`) with this repository's [Lean patch](../patches/lean.diff). [`check.sh`](../check.sh) re-runs the Lean checks.

## What each check establishes

| Check | What it means |
| --- | --- |
| Patch applies | The patch applies cleanly to ETP at the pinned commit, and the suggested data and paper patches apply too. |
| Strict compile | Every new file compiles with warnings treated as errors. |
| Source scan | No proof file, and no line the patch adds to ETP's own files, contains `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque` or `set_option`. |
| `leanchecker` | Lean's kernel re-checks the compiled declarations of the new files and the edited equation file, independently of the elaborator that produced them. Imported Mathlib and ETP declarations are taken as already checked. |
| Axiom audit | `#print axioms` on the three main theorems and the two bridge theorems (`candidate_iff`, `reference_iff`, which identify the internal Lean names with ETP's equations). The finite and bijective theorems use only `propext`, `Classical.choice` and `Quot.sound`. The converse and the bridges use no axioms. |
| Lean4Lean | A second, independent implementation of Lean's kernel ([digama0/lean4lean](https://github.com/digama0/lean4lean)) re-checks the same declarations. It runs with a small [patch](../patches/lean4lean-cleanup.diff) that adds the `--exact` option and frees memory between batches. |
| Full ETP build | ETP's entire library still builds with the patch, so the added equation breaks nothing. |
| Equation numbering | ETP's own `scripts/find_equation_id.py` maps both laws to their numbers. It was run on Windows Python with stand-ins for three `sympy` functions. |
| Abelian algebra | The polynomial identities in NOTE.md §4c, checked exactly by [check-abelian-note.py](check-abelian-note.py). |

## Results on two machines

**Machine A** is the cloud Linux machine used by the AI agents (OpenAI Codex), on 2–3 December 2026. Its logs carry no timestamps, so these dates come from the session's commit history. **Machine B** is the repository owner's laptop, running Ubuntu under WSL2, on 4–5 December 2026.

| Check | Machine A | Machine B |
| --- | --- | --- |
| Patch applies | [passed](logs/codex-cloud/patch-check.txt) on an earlier version of the patch, before `Reverse.lean` was added | [passed](logs/laptop-2026-12-04/1-download-and-compile.txt) on the current patch |
| Strict compile, source scan, `leanchecker`, axiom audit | [passed](logs/codex-cloud/replay-with-reverse.txt) | [passed](logs/laptop-2026-12-04/2-strict-replay-kernel-axioms.txt) |
| Lean4Lean | [519 declarations](logs/codex-cloud/lean4lean-replay.txt) on the earlier patch, plus `Reverse` in a [separate run](logs/codex-cloud/lean4lean-reverse.txt) (that log is a bare count) | [520 declarations](logs/laptop-2026-12-04/3-lean4lean.txt), `Reverse` included |
| Full ETP build | [4,794 jobs](logs/codex-cloud/lake-integrated-full.txt) | [4,794 jobs](logs/laptop-2026-12-04/4-full-etp-build.txt), about 9 minutes |
| Equation numbering | [48217520](logs/codex-cloud/equation-id.txt) | [both laws](logs/equation-id-both-laws.txt) |
| Abelian algebra | [passed](logs/codex-cloud/abelian-note-check.txt) | [same output](logs/abelian-note-check-public.txt) from this repository's script |

On Machine B, this repository's own `bash check.sh --lean4lean` also passed twice on 5 December, from a fresh copy of the repository's files (Lean, the Mathlib cache and earlier build outputs were already on the machine): once as first published ([log](logs/laptop-2026-12-05-check-sh.txt)), and again after the scripts were hardened following a fact-check ([log](logs/laptop-2026-12-05-check-sh-rerun.txt), 17:54–18:01 UTC).

## Notes

- **Memory.** Machine B's first kernel re-check was killed by Linux's out-of-memory handler at about 11 GB resident, with 12 GB of memory and 3 GB of swap. That is why [log 1](logs/laptop-2026-12-04/1-download-and-compile.txt) ends after the strict compiles. The [kernel message](logs/laptop-2026-12-04/kernel-oom.txt) was transcribed from the session, because the system journal did not survive the restart. With swap raised to 24 GB, the complete rerun passed ([log 2](logs/laptop-2026-12-04/2-strict-replay-kernel-axioms.txt)). This was a resource limit, not a proof failure.
- **Privacy edits.** In Machine B's logs, the home-folder username was replaced with `user` and the machine model was generalized. Nothing else was changed. Machine details are in [environment.txt](logs/laptop-2026-12-04/environment.txt).
- **The statement itself** is checked separately: [STATEMENT-CHECK.md](STATEMENT-CHECK.md).
