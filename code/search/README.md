# Search programs behind computed (non-Lean) statements

None of these outputs is a proof. Single Rust files, no external crates. Run from this directory.

    mkdir -p bin
    for f in triple_search six_checker_mirror window_search cover_patterns; do
      rustc -O -C overflow-checks=on $f.rs -o bin/$f
    done
    rustc -O -C overflow-checks=on ../ref.rs -o bin/ref

## Three speeds, m <= 25 (Section "The range m <= 25")
    bin/triple_search dec 3 25 4 1 1                         # args: dec MLO MHI SHIFT SN SD, level 1/(m+SHIFT)
    for m in 3 4 5 8; do bin/triple_search box $m 4 150 1 1; done   # box M SHIFT B SN SD
Expected: `fails=0 families=0` on all 23 values of m; on each box `triples=573800`, `brute_fail(all>m)=0`,
`brute_fail(some<=m)=0`.
The negative control quoted in the paper (level 1/(m+3) on [1/(m+4), (m+3)/(m(m+4))]) is `variant0` of
`J3ctl` in `bin/ref`: a failing triple for each m = 4..12 (`expected/ref_control.txt`).
(`triple_search dec 4 12 3 1 1` is a different control: it also moves the interval.)

## Six speeds, control of the first checker
    bin/six_checker_mirror 6 6 40 20000 100000 - 1    # K MLO MHI BUDGET PERMOD OUTDIR [SHIFT]; "-" = count only
    bin/six_checker_mirror 6 6 40 20000 100000 -      # unshifted
Expected: shifted, `failed_m=34` (m = 7..40; m = 6 returns true); unshifted, `failed_m=0`.
This program mirrors the Lean module J56/Check. It is not the second checker (J6/Mix).

## Seven speeds, 14 <= m <= 40, with window_search (Open problems)
    bin/window_search 7 14 40 I0 0 4000000000          # K MLO MHI I0 SHIFT CAP ; about 10 to 17 minutes
Expected: 27 lines with `fails=0 pointfails=0 status=RESOLVED-TRUE` (`expected/window_k7_m14_40.txt`,
saved output of the original run; timings vary). CAP bounds the last-level checks; reaching it prints UNRESOLVED.

## J(7,m) for 8 <= m <= 40 (earlier computations; the statement is now the Lean theorem J7.jat7_x_range, which does not use these programs)
Compile also window_prune_a.rs and window_prune_b.rs, as above. Each of these runs fits in 300 MB.

    bin/six_checker_mirror 7 8 40 20000 100000 -         # all of 8..40; K MLO MHI BUDGET PERMOD OUTDIR [SHIFT]
    bin/window_search 7 14 40 I0 0 4000000000            # second program for 14..40 (command also given above)
    bin/window_prune_a 7 8 13 0 wit2LSPBZ                # K MLO MHI SHIFT MODE
    bin/window_prune_b 7 8 13 0 none sharp               # K MLO MHI SHIFT BUG sharp

Expected: `ok=true` for every m (`expected/j7_mirror_m8_40.txt`); 27 RESOLVED-TRUE lines
(`expected/window_k7_m14_40.txt`); 6 RESOLVED-TRUE lines from each of the last two (`expected/j7_pruned_m8_13.txt`).
The last two and the mirror take a few minutes or less in all; window_search takes about 10 to 17 minutes.

Controls (`expected/j7_controls.txt`):

    bin/window_prune_a 7 9 13 1 wit2LSPBZ                # RESOLVED-FALSE for every m
    bin/window_prune_b 7 9 13 1 none sharp               # RESOLVED-FALSE for every m
    bin/six_checker_mirror 7 9 40 20000 100000 - 1       # ok=false for every m (saved as two runs, 9..13 and 14..40)
    bin/window_search 7 14 14 I0 1 4000000000            # RESOLVED-FALSE
    bin/window_prune_a 6 6 6 0 wit2LSPBZ                 # RESOLVED-TRUE (same for window_prune_b 6 6 6 0 none sharp)
    bin/window_prune_a 6 7 12 1 wit2LSPBZ                # RESOLVED-FALSE for every m (same for window_prune_b)

No shifted-level control was run at m = 8 for seven speeds. m = 7 is undecided: window_prune_a, in a
development copy, was stopped by its time limit twice (the second time resumed part way); no verdict.

What each program is: six_checker_mirror.rs copies the rules of the Lean checker J56/Check (the Lean soundness
theorem does not cover the Rust code). window_search.rs uses only the length bound and connectedness.
window_prune_a.rs and window_prune_b.rs add pruning by total measure, which has no Lean proof; they are two codes
(a: rationals, measure decisions in floating point; b: integers) for one list of rules, with the second written by
the same AI session as the first, and one rule was corrected in both together. The packaged copies of these two
differ from the development copies in comments, and in window_prune_a also by the removal of debugging options
(resume, prescribed first speeds, progress output). For K = 7 and 8 <= m <= 13 the packaged copies reproduced the
development copies' `units=` counts. A development-copy control not repeated here: with the first six speeds fixed
to 56,57,58,59,61,63, a failing set of nine speeds is found at m = 54.

## Cover patterns (Open problems)
    SMIN=1/2 bin/cover_patterns 7 4 6 strict inst 200 300 5     # K ZMAX NMAX mode inst N0 NSPAN MAXSOL
    SMIN=1/2 bin/cover_patterns 8 4 6 strict inst 200 300 5     # about 3 minutes
    CFGONLY=13,14 SMIN=1/2 bin/cover_patterns 9 1 6 strict inst 200 400 3     # about 2 minutes
Expected: k = 7: `configs=1524 ... model_solutions=0`; k = 8: `configs=6402 ... model_solutions=0`.
k = 9 (two of the 16 configurations with first-order speeds N - beta): `model_solutions=6`, `exact_hits=68`,
with `HIT N=...` lines (exact covers, exact arithmetic; the first printed is N = 225).
Without CFGONLY, this version of the program spends more than 4 minutes already in the first configuration
(its dominance reduction is skipped above 3000 candidates); that full run was not completed with this version.
Besides the two forms of speeds named in the paper, a pattern may use a "plug": one speed covering one
touching point entirely, instantiated as a multiple of qN - p. The first-order speeds form an irredundant
chain. The `nodes=` counter may differ between program versions.

Memory use of all runs is small (well under 300 MB).

## bounded_cover_j6.rs (bounded-speed counterexample search for six speeds, with controls)
Compile: rustc -O -C overflow-checks=on bounded_cover_j6.rs
Arguments: k m_lo m_hi nk speed_bound level_num level_den end_mode, as in the lines below (read the source header).
Runs reported in the paper: `6 6 12 7 150 1 1 0`, `6 13 19 7 130 1 1 0`, `6 20 30 7 120 1 1 0`.
Controls (a cover must be found): `7 7 16 7 150 1 1 0`, `6 6 16 7 150 1 1 1`, `6 6 16 7 150 8 7 0`.
Saved output: expected/bounded_cover_j6.out. It was produced by the review pass; not rerun for this package.

## ../check_allm.rs
Run with the path to LRSpectrumFull/AllM/Cert000.lean as the only argument.
