# Verification record

## Current state (1 December 2026)

Version 1.0.1 (2026-12-01; changes from 1.0.0: DOI printed, one credit corrected in the short paper; no Lean file changed, and the build facts below refer to the same Lean tree), repository github.com/ElVec1o/lonely-runner-time-windows. Nothing has been refereed, no human has checked the proofs, and all reviews were AI
passes.

**Rebuild from a fresh copy.** All 6109 modules of the Lean tree in `lean/` (the files of `lean/BUILD_ORDER.txt`) were
compiled from a fresh copy of the project sources on the same Mac as the development (10 cores, 24 GB), using already
built Mathlib packages (cloned local copies). Mathlib was not built from scratch, its compiled files were trusted, and
no other person or machine has built the package.

* How: one `lake build <module>` call per module in each lane, mostly two to six lanes at a time, by a private
  scheduler that is not part of the package; some modules were built alone. The run was interrupted to switch
  schedulers and resumed, keeping the finished files. The very first attempt stopped at once with "unknown target",
  because of the module lists (globs) in `lakefile.toml`; these were corrected and the run restarted from no built
  project module. No module failed in that run.
* Time and memory, from its log: first line 30 November 23:31, last line 1 December 08:40. This span includes the
  switches and used several lanes; it is not the time of a build one module at a time. The largest sampled peak of one
  module was 6452 MB (`J3/Fin03`); sampling can miss short peaks. Free disk space logged during the run was 24 to
  29 GB. Afterwards the project's own build folder (`.lake/build`) measured about 0.86 GB and the cloned package
  folder about 7.4 GB (apparent size).
* Before the build, the packaged generators reproduced 6003 generated Lean files byte for byte.
* The library in `lakefile.toml` is `LRSpectrumFull`, with all 6109 modules listed; the seven negative controls are in
  a second library, `NegativeControls`, which is not a default target. There is no root file.

**Acceptance checks** (a script, run after the build; its statement printout still had to be read by eye). The first run
reported a failure only because the script derived its list of audit modules from the rewritten `lakefile.toml` (a bug
in the script). After the list was made explicit, a full rerun ended with exit code 0:

* axiom audit: 19 modules, 163 `#print axioms` printouts from their own files, none with an axiom other than
  `propext`, `Classical.choice`, `Quot.sound`;
* the checksums of the copied sources passed, and every module had a compiled file newer than the setup;
* the seven negative controls failed in the intended way;
* a text scan for shortcut words (`sorry`, `native_decide`, `axiom` and others) found two lines, both documentation
  comments saying that there is no `sorry`.

An AI pass then compared the statements in the three papers marked as verified in Lean with the saved Lean printout of
the main statements and, for the statements not in that printout, with the signatures in the sources (not printed by
Lean). It found no paper statement claiming more than the Lean statement it names. It did not read proofs.

**Kernel replay, spot check only.** `leanchecker` was run on 30 of the 6109 modules, one at a time; all ended with
exit code 0. It was decided not to run a full replay. `leanchecker` is Lean's own tool, not a separate checker, and it
was not tested on a corrupted input.

**Text revision (1 December 2026, after the rebuild).** The three papers were rewritten for readability (new title,
one main theorem in the short version, reordered sections, laboratory-log text moved here). No Lean file changed and
Lean was not run. The rewrite is the work of an AI pass and has had no separate review. One mathematical remark is new
in the papers: the conjecture for the padded nine-speed sets with k >= 10 follows from `PX.lrc_Wfam_all` because the
set [m] with the padded speeds equals the nine-speed set; that set identity is by hand, not in Lean. The new figure of
the nine-speed cover at m = 54 was drawn from endpoints checked by a small exact-integer program that is not part of
the package; the cover itself is `J9.cover_fam`.

**Second text revision (1 December 2026).** An AI pass edited the three papers after referee-style comments: abstracts,
layout, a numbered corollary on the two thresholds in the short version (so its later statement numbers moved by one),
a shortened prior-work section there, an appendix in both versions quoting seven Lean declarations verbatim (compared
by script with the files in `lean/`), a numbering table in the full version, further known failures of J(35,m) below
695 (instances of statements already in the papers), and the wording on AI use. No Lean file changed and Lean was not
run. These edits have had no separate review. Two items on preprints.org, 202611.1765 and 202611.1941, could not be
read in the literature refresh.

**Other standing limits.** The companion document and the Lean proof have had no full comparison; m0 is not
effective for k = 7, 8.

---

## Earlier record, condensed (before the rebuild from a fresh copy)

**Historical.** This section condenses the record kept up to 30 November 2026, before the rebuild. Where it speaks of
incremental builds or of checks not yet run, it describes that time; "Current state" above holds today. (Longer passages
removed from earlier versions of the papers are no longer reproduced.) All reviews below were AI passes. None was a
line-by-line review of the whole Lean development. Nothing was refereed and no human checked or blind-read anything.

**Builds at that time.** The modules were built incrementally, reusing existing build files; there was then no build from
a fresh copy and no kernel replay, and compiled Mathlib files were trusted. Text scans found no `sorry`, `native_decide`
or `axiom` declaration (the word `sorry` only in comments) in: `AllM/Core`, `Cert*`, `All`, `Main`, `Controls`; the 3743
library files in the import closure of `J6.J6` (built 29 November; `sorry` in two comments); the 1083 modules in the
import closure of `J7.jat7_x_range` (two comments; built 30 November); the 5070 library modules (368 in `J8`) in the
import closure of `J8.AxiomsFinal` (built 30 November; two comments).

**Saved axiom audits** (only `propext`, `Classical.choice`, `Quot.sound` for what they list):

* `AllM/Axioms`: leaf_sound, tree_sound, good35, cover35, cover_allm, J_fails_all_large_m, J_fails_max, J35_fails,
  J_fails_every_m. `AllM/EarlyAxioms`: cover_block, block_union_bad, block_good_at_end, early_sharp.
* `J3/Axioms`, `J12/Axioms`, `ThmK/Axioms2`, `J45/AxiomsLarge`, `J56/Axioms5Hand`, `J56/Axioms5`, `J9/Axioms`,
  `J9/FamAxioms` (nine speeds and infinitely many m; 21 declarations).
* `J6/Axioms6`: J6_le_60, part2_61_140, part3_61_65, one_big6, three_big6, two_big6, J6_of_twoBig, J6.
* `J7/AxiomsFinal`: J7.jat7_x_range. Build logs of `ThmKLog/Basic` and `ThmKLog/SmallK`: their listed declarations.
* Saved log of `PX/Axioms`: the new theorems. `J8/AxiomsFinal`: J8.certSA, J8.sevenSB, J8.J8_no_cover, J8.J8_main,
  PX.two_thresholds_eight, PX.thresholds_sets.

**Toolchain and audit modules.** `leanprover/lean4:v4.30.0`, Mathlib `c5ea00351c28e24afc9f0f84379aa41082b1188f`. The 18
audit modules (prefix `LRSpectrumFull.`): AllM.Axioms, AllM.EarlyAxioms, AllM.Controls, J3.Axioms, J12.Axioms,
J45.AxiomsLarge, J56.Axioms5Hand, J56.Axioms5, J6.Axioms6, ThmK.Axioms2, J9.Axioms, J9.FamAxioms, ThmKLog.Basic,
ThmKLog.SmallK, PX.Axioms, PX.Six, J7.AxiomsFinal, J8.AxiomsFinal. All but AllM.Controls (negative controls) print
axioms.

**Reviews, by result.**

* Failure for all large m (modules `AllM`). A review pass with its own verifier, which had not produced the
  certificate, checked it before formalization. `AllM/Main` was compared with the theorem while the text was written; a
  later pass, which had written neither, compared `AllM/Main`, `AllM/Early` and the `PX` modules with the text; it did
  not run Lean and did not review the proofs. A further pass read the text section and redid the worked design by hand;
  it did not run Lean. The certificate and statements were checked; no review of the Lean proofs is reported.
* Failure for infinitely many m (nine speeds): statements in Lean; the hand chain had no separate human-style review.
* Three speeds and many speeds: statements compared in separate passes (first version of the many-speeds modules, and a
  final review ending "sound with edits"); the written proofs were checked by passes that had not written them. A later
  pass compared the many-speeds text and its corollaries with the `ThmK` and `ThmKLog` statements; no Lean run, not a
  line-by-line review of the proofs. For the logarithmic and "at most five" corollaries the statements were compared;
  the proofs had no separate adversarial review.
* J(1), J(2), the facts on late good times and the `PX` modules older than `PX/Eight`: statements compared by AI
  passes; proofs without separate adversarial review.
* J(4), J(5): final statements compared in a separate pass. The paper's section on them is an outline written from the
  Lean proofs; a later pass re-derived its inequalities and case arguments, did not compare it line by line with Lean,
  and did not recheck by hand the finite facts quoted from Lean.
* J(6). A later review, which had written neither the Lean files nor the text, compared the statement and definitions,
  searched the import closure for devices that bypass the kernel, and searched exhaustively, in exact arithmetic outside
  Lean, for counterexamples with speeds at most 150 (6 <= m <= 12), 130 (13 <= m <= 19) and 120 (20 <= m <= 30),
  finding none; it compared the paper's section with Lean statements and parts of the proofs. It did not run Lean or read
  every proof line by line. That section is a summary written from the Lean sources, not a hand proof.
* J(7,m), 8 <= m <= 40. A first pass, which had written neither the `J7` modules nor their generator (it added the
  theorem to the text), compared the statement and `J9.JAt` with J(7,m); read `J7/Kernel`, `J7/Sound`, `J7/Allx`,
  `J56/Reduce` and the main definitions; checked the form of the generated files by text matching; and searched for ways
  around the kernel (the only options set are maxRecDepth and autoImplicit false). A second review, which had also not
  written the text, repeated the comparison and reading, checked saved build and audit logs and searched for bypass
  devices. Its exact search outside Lean found no seven speeds above m shutting the window with speeds at most 3m+40
  (8 <= m <= 40) or at most 150 (8 <= m <= 10); with N = 15 at m = 8 it finds 9..15. No defect found; neither ran Lean;
  the earlier lemmas used were not re-read line by line; edits asked for were not re-reviewed. Earlier Rust
  computations of the range are not used. m = 7 is undecided (one such program was stopped by its time limit with no
  failing set found, which proves nothing).
* Eight speeds for large m and the two thresholds. A review, which had written neither the modules nor the text, ended
  "sound with caveats"; its report is saved only as a transcription made by another AI run. It found that the statements
  of J8.J8_main, PX.two_thresholds_eight and PX.thresholds_sets match the paper and found no way around the kernel. The
  content hashes of all 5070 modules (sources and compiled files) matched the build records; a no-rebuild check reported
  the targets up to date; saved logs show six negative controls failing as intended (not recompiled by it). Its exact
  searches outside Lean (not proofs): 1..m good on the window for m <= 60, k <= 9; nine speeds shut it at m = 54 and
  259; with new speeds in (m,B], B >= 3m+30, in the small ranges tried no k <= 7 speeds shut it, nor 8 for m <= 14; a
  control with a changed condition found covers. Caveats then: incremental build, no kernel replay, Mathlib files
  trusted, no dedicated negative control for the step joining the split searches, proofs not reviewed line by line or
  compared with the companion. The paper text on this theorem postdates the review; a later review of that text asked
  for edits, not re-reviewed.

**Lean proof versus companion** (noted by the AI pass that wrote the Lean files; no review has compared the two; the
list may be incomplete): certificates for N >= 2520 (companion 2535); the seven-speed lemma for N >= 127 (companion 27);
one assumption on residues (the exclusion of size at most 6 assumes the mask condition); Lean proves completeness for a
search variant taking the quadratic speeds in a fixed order, while the companion proves it for another branching and
only sketches that variant; some constants; Lean uses one of the two inclusions of part (ii) of the local lemma. A
comparison outside Lean, by the program that wrote the Lean files, matched the Lean list of 455 families one to one with
the earlier list.

**Earlier computer-assisted proof of the eight-speed theorem** (the Lean theorem depends on none of it): hand lemmas,
three search codes (two programs from one specification and a third, only partly independent, from another) with equal
lists, and two certificate checkers. AI reviews found, among other things, one false statement in the normal form, since
corrected. In a first reader test of an earlier outline the theorem could not be stated from the outline alone
(missing definitions; partial failure). After edits and a later rewrite, one later AI reading, once, passed with four
gaps, filled afterwards. An earlier fresh review had said that a reader test and a compression pass were still owed.

**Searches and small checks** (computed, not Lean).

* Cover patterns (`code/search/cover_patterns.rs`; not independently reviewed, not refereed): a restricted family for
  large N (first-order speeds zN - beta, z <= 4, in an irredundant chain; speeds (N^2 + lambda N + kappa)/s with
  s = D/n, n <= 6, s >= 1/2, and speeds covering one touching point, to cover touching points; strict overlap to leading
  order). No pattern for k = 7, 8; for k = 9 runs find patterns giving exact covers at particular values. It leaves out
  other forms of speeds, small N and some patterns that only touch to leading order. Superseded for large m, k = 7, 8,
  by the theorem. No range of m comparable to that for J(7,m) is reported for k = 8.
* The worked 35-speed design: an exact sweep (`code/check_allm.rs`) at N = 339, 409, 479, 829, 7339 confirms the cover;
  deleting any one of its three plug families, or using only the pivots P_0..P_34 at N = 339, leaves an uncovered point.
  The Lean module `AllM/Controls` accepts the longest design and rejects six damaged copies, and the tree checker rejects
  two trees with an uncovered residue class; this shows that the checkers can reject, nothing more. The numbers 731 and
  35 are where the list of designs stops, not claimed optima; the search, as run, did not close all residue classes for
  k = 34 or 33, which is not evidence either way.
* The worked eight-speed example: `code/check_example.rs` compares the certificate with the formula and checks the eight
  speeds for 20000 values of N (no separate review); the Lean proof uses certificates only for N >= 2520.
  `code/check_figure.rs` checked figure numbers at N = 98, 434, 4214.

**Generators and earlier timings.** Reruns on 30 November reproduced byte for byte the 1016 generated `J7` files
(`code/j7/gen7.rs`) and the generated `J8` files: 295 in `J8/Run`, 49 in `J8/CertData`, and `J8/CertAll`
(`code/j8_lean/`). The generators are not trusted. In resumed incremental sessions on the same machine (10 cores, 24 GB),
logged module times for the 1016 `J7` modules, one at a time, add up to about 9.7 hours (9.5 for data modules; sampled
peak at most about 3.8 GB). For `J8`, built one at a time: about 57 minutes for search and list modules (sampled peak at
most about 2.9 GB in the final tables; an earlier form of one table module needed about 10 GB and was replaced) and about
23 minutes for certificate data modules (peak about 2.5 GB; approximate, as that log has interruptions and a few
unreliable lines); other `J8` modules are not in these sums.

**Review of the text at that time.** The short version was condensed from the full one by an AI pass; the reviews above
were made on the full text or earlier drafts, and new connective text had no separate review. A later AI comparison of
the two checked selected proofs by hand; it did not run Lean or check the certificate designs or the literature; its
edits were not re-reviewed, nor were those asked for by the later review of the eight-speed text and by the second
J(7,m) review. Other changes of 30 November (prior work, title, passages on large m, the status text) had at most
partial AI readings, some none; the reorganization of that day (outline, figure, moved passages) had none. The value of
ML quoted from Liu's survey is not formalized; it was compared with the author's copy.

**Not in Lean** (list as recorded then): the companion as a text; the cited results assumed in the conditional
corollary; the paper's table of thresholds beyond k <= 3; the value of ML quoted from the survey; deductions from
others' work (prior-work section); the extension to k' = 6 after the "at most five" corollary; the consequence for ML of
the six-speed theorem as a separate declaration; the computations and searches reported as computed.
