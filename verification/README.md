# Verification record

This page lists what was checked, how, and where the logs are. Every check used ETP at commit `02b063b` (Lean 4.29.1, Mathlib commit `5e932f97`, which is ETP's pinned `v4.29.1`) with this repository's [Lean patch](../patches/lean.diff). [`check.sh`](../check.sh) re-runs the Lean checks.

## What each check establishes

| Check | What it means |
| --- | --- |
| Patch applies | The patch applies cleanly to ETP at the pinned commit, and the suggested data and paper patches apply too (see [Notes](#notes)). |
| Strict compile | Every new file compiles with warnings treated as errors. |
| Source scan | No proof file, and no line the patch adds to ETP's own files, contains `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque` or `set_option`. |
| `leanchecker` | Lean's kernel re-checks the compiled declarations of the new files and the edited equation file, independently of the elaborator that produced them. Imported Mathlib and ETP declarations are taken as already checked. |
| Axiom audit | `#print axioms` on the three main theorems and the two bridge theorems (`candidate_iff`, `reference_iff`, which identify the internal Lean names with ETP's equations). The finite and bijective theorems use only `propext`, `Classical.choice` and `Quot.sound`. The converse and the bridges use no axioms. |
| Lean4Lean | A second, independent implementation of Lean's kernel ([digama0/lean4lean](https://github.com/digama0/lean4lean)) re-checks the same declarations. It runs with a small [patch](../patches/lean4lean-cleanup.diff) that adds the `--exact` option and frees memory between batches. |
| Full ETP build | ETP's entire library still builds with the patch, so the added equation breaks nothing. |
| Equation numbering | ETP's own `scripts/find_equation_id.py` maps both laws to their numbers. It was run on Windows Python with stand-ins for three `sympy` functions. |
| Abelian algebra | The polynomial identities in NOTE.md §4c, checked exactly by [check-abelian-note.py](check-abelian-note.py). |

## Results on two machines

**The cloud machine** is the Linux machine used by the AI agents (OpenAI Codex), on 2–3 December 2026. Its logs are in [`logs/codex-cloud/`](logs/codex-cloud/). They carry no timestamps, so these dates come from the commit history of the author's private working repository; they cannot be checked from this repository, whose history starts on 5 December. **The laptop** is the repository owner's laptop, running Ubuntu under WSL2, on 4–5 December 2026. Its logs are in [`logs/laptop-2026-12-04/`](logs/laptop-2026-12-04/), the files named `logs/laptop-2026-12-05-*`, and the other files directly in `logs/`.

Branch names in the logs, such as `submission/etp-48217520`, refer to the author's private working repository. Some logs also show working paths from the machine they ran on, or older names from before files were renamed for this repository (for example, `bonus/` is now [`other-candidates/`](../other-candidates/)).

| Check | Cloud machine | Laptop |
| --- | --- | --- |
| Patch applies | [passed](logs/codex-cloud/patch-check.txt) on an earlier version of the Lean patch, before `Reverse.lean` was added | [passed](logs/laptop-2026-12-04/1-download-and-compile.txt) on the current Lean patch |
| Strict compile, source scan, `leanchecker`, axiom audit | [passed](logs/codex-cloud/replay-with-reverse.txt) | [passed](logs/laptop-2026-12-04/2-strict-replay-kernel-axioms.txt) |
| Lean4Lean | [519 declarations](logs/codex-cloud/lean4lean-replay.txt) on the earlier Lean patch, plus `Reverse` in a [separate run](logs/codex-cloud/lean4lean-reverse.txt) (that log is a bare count) | [520 declarations](logs/laptop-2026-12-04/3-lean4lean.txt), `Reverse` included |
| Full ETP build | [4,794 jobs](logs/codex-cloud/lake-integrated-full.txt) | [4,794 jobs](logs/laptop-2026-12-04/4-full-etp-build.txt), about 9 minutes |
| Equation numbering | [48217520](logs/codex-cloud/equation-id.txt) | [both laws](logs/equation-id-both-laws.txt) |
| Abelian algebra | [passed](logs/codex-cloud/abelian-note-check.txt) | [same output](logs/abelian-note-check-public.txt) from this repository's script |

On the laptop, this repository's own `bash check.sh --lean4lean` also passed twice on 5 December, from a fresh copy of the repository's files (Lean, the Mathlib cache and earlier build outputs were already on the machine). The first run used the scripts as first published ([log](logs/laptop-2026-12-05-check-sh.txt)). The second ran after a review led to small changes in [`check.sh`](../check.sh) and [`scripts/replay.sh`](../scripts/replay.sh): for example, the source scan now fails if it finds no added lines in ETP's files, and the Lean4Lean checkout is reset on every run ([log](logs/laptop-2026-12-05-check-sh-rerun.txt), 17:54–18:01 UTC).

## Notes

- **Data and paper patches.** [`higman-data.diff`](../patches/higman-data.diff) changes the class of 48217520 in ETP's data file from `unknown-candidate` to `finite-equivalent`. [`higman-paper.diff`](../patches/higman-paper.diff) changes only the counts, 21 → 22 finite-equivalent laws and 13 → 12 candidates, in `data/Higman-Neumann.md` and `paper/higman.tex`. Both are suggestions only; ETP's maintainers decide any wording. On 6 December both passed `git apply --check` against fresh copies of the three files at the pinned commit, and a word-by-word comparison confirmed that nothing else changes ([log](logs/patch-check-2026-12-06.txt)). The earlier logs that mention these patches, including the cloud machine's [paper patch check](logs/codex-cloud/paper-patch-check.txt) and [patch check](logs/codex-cloud/patch-check.txt), the laptop logs of 4–5 December and [`other-candidates/logs/bonus-final-checks.txt`](../other-candidates/logs/bonus-final-checks.txt), checked an earlier, longer version of the paper patch, which also changed some of the authors' wording and added sentences.
- **Memory.** The laptop's first kernel re-check was killed by Linux's out-of-memory handler at about 11 GB resident, with 12 GB of memory and 3 GB of swap. That is why [log 1](logs/laptop-2026-12-04/1-download-and-compile.txt) ends after the strict compiles. The [kernel message](logs/laptop-2026-12-04/kernel-oom.txt) was transcribed from the session, because the system journal did not survive the restart. With swap raised to 24 GB, the complete rerun passed ([log 2](logs/laptop-2026-12-04/2-strict-replay-kernel-axioms.txt)). This was a resource limit, not a proof failure.
- **Privacy edits.** In the laptop's logs, the home-folder username was replaced with `user` and the machine model was generalized. Nothing else was changed. Machine details are in [environment.txt](logs/laptop-2026-12-04/environment.txt).
- **The statement itself** is checked separately: [STATEMENT-CHECK.md](STATEMENT-CHECK.md).
