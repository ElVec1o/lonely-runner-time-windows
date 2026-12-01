# Eight added speeds, but not nine: a time window for lonely runners

Author: Vico Bonfioli. Version 1.0.1, 2026-12-01 (both papers are dated 1 December 2026). Not refereed.
Repository: github.com/ElVec1o/lonely-runner-time-windows. DOI: 10.5281/zenodo.24721141 (all versions); 10.5281/zenodo.24721483 (v1.0.1); 10.5281/zenodo.24721142 (v1.0.0, which predates the printing of the DOI in the papers).

## Status in one paragraph

The proofs were developed in incremental builds. All 6109 modules of the Lean tree in `lean/` have since been compiled
from a fresh copy of the project sources on the same Mac, using already built Mathlib packages (cloned local copies).
Mathlib was not built from scratch, compiled Mathlib files were trusted, and no other person or machine has built the
package. The acceptance checks that followed passed (axiom audit with only `propext`, `Classical.choice`,
`Quot.sound`; checksums; seven negative controls failing as intended). The kernel replay tool `leanchecker`, part of
Lean and not a separate checker, was run on 30 of the 6109 modules only (all exit code 0); no full replay was run, and
the tool was not tested on a corrupted input. Details: `VERIFICATION.md`.
All reviews were AI passes. No human has checked the proofs, and nothing has been refereed. All proofs, programs, Lean
code, reviews and text were produced by AI systems (Anthropic's Claude models) at the direction of the author, from
whom the questions and research directions came and who takes responsibility for the contents.

## Abstract

Write ||x|| for the distance from x to the nearest integer, and put N = m+k+1 for positive integers m, k; when k
distinct speeds above m join the speeds 1..m, N-1 = m+k is the number of moving runners. At every time t in the window
[1/N, (N-1)/(mN)], each speed v <= m satisfies ||vt|| >= 1/N. Given any k further positive integer speeds, is
||wt|| >= 1/N for each of them at some time of the window? For k <= 6, yes for every m >= k (not new for k <= 2). For
k = 7, 8, yes for all large m, with no explicit bound (for k = 7 also when 8 <= m <= 40). For each k >= 9, no for
infinitely many m; for k >= 35, no for every m >= max(k+1, 730-k). A failure concerns only this window; it is no
counterexample to the Lonely Runner Conjecture. For any fixed k and large m the resulting cases of the conjecture are,
by our reading, claimed in an unrefereed draft; what we put forward is the window statement. Other cases overlap
further claims. The statements are formalised in Lean 4. No human has checked the proofs and nothing is refereed; AI
systems produced the proofs and text (limits below and in `VERIFICATION.md`).

## The idea, in words

Failure for many speeds: after rescaling time by N, the top 36 speeds block the window, one speed too many. Delete a
few, and plug their holes with one speed fewer, each new speed a product of two linear functions of N divided by a
small integer. One plug can serve two holes, so a tree of holes saves one speed; refining N modulo small primes, some
tree works in every residue class.

Success for eight speeds: a failing set can be normalized so that the unfamiliar speeds are quadratics in N fixed by
two holes and a few small integers. Along an infinite sequence of failures these integers either stabilize or the
speed becomes negligible. The limit is a finite covering problem; its solutions are listed by a complete search, and
each listed family is refuted by an explicit good time. Compactness makes the threshold non-effective.

## Main results

Notation. ||x|| is the distance to the nearest integer; ML(V) = max_t min_{v in V} ||vt||; N = m+k+1; a speed v is
good at t if ||vt|| >= 1/N; the window is I_k(m) = [1/N, (N-1)/(mN)]. J(k,m): for all positive integers w_1..w_k some
t in I_k(m) makes all w_i good. J(k): J(k,m) for every m >= k.

Label used below: **VERIFIED (Lean; rebuilt from a fresh copy on the same machine, prebuilt Mathlib)**, written **V**
for short. It means exactly that: the module declaring the statement was compiled, and so checked by Lean's kernel, in
the rebuild described above, with no `sorry`; the axiom printouts of the audit modules list only `propext`,
`Classical.choice`, `Quot.sound`. The limits above and in `VERIFICATION.md` apply.

The statements below are numbered as in the short version, `paper/paper_short.pdf` (the main paper). The numbers in the
full version, `paper/paper.pdf`, are given in the table "Formalization status" and in the section "Numbering in the
short version" of the full version. Both versions print the main Lean statements verbatim.

**Main theorem (short version, Theorem 1).** N = m+k+1.

* (a) If k <= 6, J(k,m) holds for every m >= k. [V; not new for k <= 2]
* (b) J(7,m) holds for 8 <= m <= 40. [V]
* (c) There is m_0 such that J(8,m) and J(7,m) hold for every m >= m_0; the proof gives no value of m_0. [V]
* (d) For k >= 9 and l >= 0 with N = 315l+64 >= 2k+2, m = N-k-1, there are k distinct integers above m whose bad
  intervals cover the window. So for every k >= 9, J(k,m) is false for infinitely many m. [V]
* (e) For k >= 35 and m >= max(k+1, 730-k) there are k distinct integers above m that cover the window; so J(35,m) is
  false for every m >= 695, and for k >= 365, J(k,m) is false for every m >= k+1. [V]

**Corollary 2 (short version).** There are K_+ = 8 and K_- with 9 <= K_- <= 35 such that J(k,m) holds for all large m exactly when
k <= K_+, and fails for all large m exactly when k >= K_-. [V; K_- is not known]

**The nine speeds (short version, Proposition 3).** For N = 315l+64 and m = N-10 the speeds N-1, N-3, N-5, N-6, N-7,
N-8, (N-4)(N-9)/5, (N-2)(N-8)/7, N(N-10)/9 are distinct, exceed m and cover the window. [V] The conjecture holds for
[m] with these speeds for every l >= 0 [V]; for the padded sets with k >= 10 this follows because they are the same
sets (a set identity, by hand).

**Consequences for the conjecture.** A true J(k,m) gives ML([m] u {w_1..w_k}) >= 1/(m+k+1). Not all of these cases are
presented as new: for three speeds (distinct speeds >= m+4, m >= 4) the conclusion has been claimed before by our
reading of an unrefereed draft; part of the four-speed consequence has been claimed before; for k <= 8 and large m it
is not presented as new; other unrefereed claims cover further cases. See the section on prior work in the paper. For
six speeds the consequence is not a separate Lean declaration.

**Results at other times (short version, appendix).** Theorem 4: if phi(q) >= 9k-1 for every q in (m, m+k], then
ML([m] u W) >= 1/(|[m] u W|+1) for every set W of at most k positive integers. [V] Corollary 5: the hypothesis holds
for m >= 2(9k-2)^2, and for k = 1, 2, 3 for m >= 18, 60, 90. [V; see the Lean table] Corollary 6: the conjecture holds
for [m] u W if 9|W|(floor(log_2 m)+2) <= m. [V] Corollary 7: it holds if k' = |W \ [m]| <= 5 and k' <= m. [V]
Corollary 8: |W| <= 5, using cited cases of the conjecture as hypotheses. [V, conditional] Corollaries 7 and 8 are not
claimed new in every range.

J(1) and J(2) are also proved in Lean and are not claimed new. No claim of priority is made here.

### Not proved (open)

Whether J(7,m) holds for every m >= 7 and J(8,m) for every m >= 8 is open. J(7,7) is undecided; for k = 7 no
particular m >= 41 is decided; for k = 8 no particular range is claimed. The value of K_- is not known, and for
9 <= k <= 34 it is not known whether J(k,m) fails for all large m. Searches reported as computed in the paper are
HEURISTIC evidence only.

### Withdrawals and retractions

Version 1.0.0 was the first version of this repository. Version 1.0.1 corrects a credit in the short paper: the three-speed example (4, 6, 10) showing the limit of a prescribed-interval method is due to the note of 1337isnot1337 (the full paper already said so). No mathematical claim has been withdrawn. The author's
retraction registry (not part of the repository) was read on 30 November 2026 and had no entry about the results above.
In earlier drafts, before version 1.0.0, a proposition and a density theorem were removed.

## The companion document

`paper/J8.pdf` is a written, computer-assisted proof of Theorem A of the full version (short version: Theorem 1(c), k = 8) that predates the Lean proof. The Lean proof
follows its structure and differs in places; the listed differences were noted by the AI run that wrote the Lean
files, and no review has compared the two. Lean does not check the text of the companion. Its programs are in
`code/j8/`.

## File map

| path | contents |
|---|---|
| README.md | this file |
| LICENSE | CC-BY-4.0 |
| CITATION.cff | citation data (version 1.0.1) |
| .gitignore | ignores build output |
| VERIFICATION.md | current verification state (rebuild, acceptance checks, replay spot check), then a condensed record of earlier reviews and builds |
| paper/ | paper_short.tex, paper_short.pdf (short version, the main paper); paper.tex, paper.pdf (full version); J8.tex, J8.pdf (companion) |
| lean/ | Lean project: LRSpectrumFull/ (6116 files: the import closure of the 18 audit modules, 6109 files, and 7 negative controls that are meant to fail), lakefile.toml, lean-toolchain, lake-manifest.json, SHIPLIST.txt (list of the Lean files), BUILD_ORDER.txt (the 6109 modules in dependency order), NEGATIVE_CONTROLS.txt, SHA256SUMS |
| code/build_lean.sh | builds the Lean modules one at a time; runs the negative controls |
| code/reproduce.sh | one entry point for the computed (non-Lean) items |
| code/readme_check.sh | checks this README and the papers against the tree |
| code/checks.rs, ref.rs, check_allm.rs, check_figure.rs, check_example.rs, m0_35.rs | check programs cited by the papers |
| code/search/ | search programs behind computed statements, with saved outputs |
| code/gen/ | generators of the J45, J56, J6 and AllM data modules; cert_k35.txt (input data) |
| code/j7/ | generator of the J7 modules |
| code/j8_lean/ | generators of the J8 data modules |
| code/j8/ | programs and data of the companion's earlier computer-assisted proof |

Paths such as `AllM/Cert000` or `J7/Kernel` in the papers are relative to `lean/LRSpectrumFull/`. Root module names
carry the prefix `LRSpectrumFull.`. The companion's file names are relative to `code/j8/`. There is no root file
`LRSpectrumFull.lean`: the package does not import all audit modules into one environment.

## Reproduction: computed items (no Lean)

Needs `rustc` (runs recorded with rustc 1.96.0). Single-file programs, no external crates.

    sh code/reproduce.sh            # check programs, certificate checkers, generator comparison
    sh code/reproduce.sh search     # shorter search programs
    sh code/reproduce.sh long       # long searches

Output goes to `_out/` (or to a folder given as second argument). Each automatic check prints FAIL on a mismatch,
and the last line says whether all automatic checks passed. For some searches the script asks you to compare with
`code/search/expected/`.

Run of 30 November 2026 on this tree (one machine, 300 MB memory ceiling): the default mode took about two minutes
(generators about 95 s, first certificate checker about 10 s); all 6003 generated Lean files that are shipped
(J45 39, J56 895, J6 2513 + 1149, J7 1016, AllM 46, J8 345) were reproduced byte for byte; `search` took about two
minutes. The certificate checkers accept 42489 certificates each. `long` was not run on this tree; recorded times of
earlier runs: window_search about 10 to 17 minutes, cover_patterns about 5 minutes; no time is recorded for
bounded_cover_j6. The enumeration programs of the companion are not run by this script (see `code/j8/README.md`).
That generated files are reproduced shows where they came from and says nothing about correctness.

## Reproduction: Lean

Toolchain: `leanprover/lean4:v4.30.0` (`lean/lean-toolchain`). Mathlib commit
`c5ea00351c28e24afc9f0f84379aa41082b1188f` (`lean/lake-manifest.json`). Mathlib is not included.

**Warning: do not run a plain `lake build`.** The default target is the whole library, and Lake then compiles many
modules in parallel. That needs far more memory than a 24 GB machine has.

First obtain the compiled Mathlib packages for the pinned commit. The usual way is `lake exe cache get` inside
`lean/`; that step was not tried on this package (the rebuild used cloned local copies of already built packages).
Then, from the top folder of the package:

    sh code/build_lean.sh          # one `lake build <module>` per line of lean/BUILD_ORDER.txt, stops at a failure
    sh code/build_lean.sh neg      # afterwards: the negative controls, each of which must FAIL to build

A single module with its imports can be built with `lake build <module>`, but Lake may then compile several imports
at once; following `lean/BUILD_ORDER.txt` avoids that. `build_lean.sh` sets no memory limit. It is not the scheduler
used for our rebuild, which is private; the script's loop has been exercised only with a stand-in for `lake`, not in a
real build. The seven negative controls (`J7/NegWrongLevel` and the modules in `J8/Neg/`) form the library
`NegativeControls`, which is not a default target. The script only reports that they fail; read the logs in `_out/` to
see that each error is in the control's own file and is the intended one.

The audit modules that print axiom lists should show only `propext`, `Classical.choice`, `Quot.sound`. The papers list
18 audit modules (`AllM.Controls` among them prints nothing); the acceptance audit also read the printouts of two
further modules that contain `#print axioms` (`NearestInteger`, `J8/Run/Table`), 19 printing modules in all.

Time, memory and disk as observed in our rebuild (10 cores, 24 GB; several modules at a time): the log runs from
30 November 23:31 to 1 December 08:40, including two changes of scheduler. This is not a timing of
`build_lean.sh`, and we give none; expect many hours. Largest sampled peak of one module: 6452 MB (sampling can miss
short peaks). Compiled project files: about 0.86 GB; Mathlib and other packages: about 7.4 GB (apparent size). Free
disk space logged during the run was between 24 and 29 GB.

## Formalization status

State "V" is the label defined above. Declaration names are given without
the prefix `LRSpectrumFull.`, which they all carry except the `J8.` declarations: those are in the top-level namespace
`J8` (for example `J8.J8_main`), although their modules are `LRSpectrumFull.J8.*`. The full declaration table is in the section "The Lean development" of the paper.

| short version / full version | declarations | state |
|---|---|---|
| Thm 1(a) / J(1), J(2) section; Thms 3, 4, 5 | J12.JStatement_one, JStatement_two, J3.J3, J45.J4, J56.J5, J6.J6 | V |
| three speeds, consequence for ML / Thm 3 | J3.ML_speeds | V |
| Thm 1(b) / unnumbered theorem on J(7,m) | J7.jat7_x_range | V |
| Thm 1(c) / Theorem A | J8.J8_main | V (J(7,m) for large m: an instance of PX.thresholds_sets) |
| Cor 2 / Corollary 6 | PX.two_thresholds_eight, PX.thresholds_sets | V |
| Thm 1(d) / Theorem 2 | J9.J_fails_infinitely_often, J9.not_JStatement (explicit values of N: J9.J_fails_at; this one is absent from the saved statement printout) | V |
| Prop 3 / section on nine speeds | (J9.cover_fam, J9.Wfam_card, J9.Wfam_gt: absent from the saved statement printout, compared from source) | V |
| conjecture for the nine-speed sets (both) | (PX.lrc_Wfam_all: absent from the saved statement printout, compared from source) | V; the step to k >= 10 is a set identity by hand |
| Thm 1(e) / Theorem 1 | AllM.J_fails_all_large_m, AllM.J35_fails, AllM.J_fails_every_m | V |
| Thm 4 / Theorem 7 | ThmK.lrc_union2 | V |
| Cor 5 / Corollary 8 | ThmK.totient_large2, phi1, phi2, phi3, K1b_lrc_union | V |
| Cor 6 / Corollary 9 | ThmKLog.lrc_union_log | V |
| Cor 7 / Corollary 10 | ThmKLog.lrc_union_outside, lrc_union_five_all | V |
| Cor 8 / Corollary 11 | PX.cor_allm_four, PX.cor_allm (cited cases as hypotheses) | V, conditional |
| companion text | none (Theorem 1(c) is checked by a route that differs in places) | not formalized |

## Data provenance

* `code/j8/data/`: lists and certificates written by the programs of `code/j8/src/` (see `code/j8/README.md`);
  `SigmaA.txt` and `certA.txt` are also inputs of the J8 generators. The Lean kernel checks the generated modules.
* `code/gen/cert_k35.txt`: the 445 covers for 35 speeds, input of `code/gen/allm.rs`. The search that produced it
  is not part of this package. The Lean kernel checks the certificate modules made from it.
* `code/gen/j6_split_spec.txt`: the list of ranges given to `code/gen/j6_split.rs`.
* `code/search/expected/`: saved outputs of earlier runs of the search programs.

## License

CC-BY-4.0 (see `LICENSE`). Mathlib (Apache-2.0) is a dependency and is not included.
