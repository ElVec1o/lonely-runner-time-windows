#!/bin/bash
# One entry point for the computed (non-Lean) items that the papers cite. No Lean is run here.
# usage: sh code/reproduce.sh [cheap|regen|certs|search|long|all] [WORKDIR]
#   cheap   check programs: checks, ref, check_allm, check_figure, check_example, m0_35        (default: cheap+certs+regen)
#   certs   the two certificate checkers of the companion document (code/j8/)
#   regen   reruns the generators and compares their output byte for byte with lean/
#   search  the search programs of code/search/ except the long ones
#   long    window_search (about 10 to 17 minutes), cover_patterns (about 5 minutes), bounded_cover_j6
# Needs rustc (the recorded runs used rustc 1.96.0). All programs are single files with no external crates.
# Memory: the recorded runs fit under a 300 MB ceiling; cap memory yourself. None of these outputs is a proof.
# Not rerun by this script: the enumeration programs of code/j8/ (see code/j8/README.md).
set -u
CODE=$(cd "$(dirname "$0")" && pwd); ROOT=$(dirname "$CODE"); LEAN=$ROOT/lean/LRSpectrumFull
MODE=${1:-default}; W=${2:-$ROOT/_out}
mkdir -p "$W/bin" "$W/log" || exit 1
W=$(cd "$W" && pwd)
FAIL=0
bad(){ echo "FAIL: $*"; FAIL=1; }
build(){ rustc -O -C overflow-checks=on --edition 2021 --crate-name "$1" -o "$W/bin/$1" "$2" 2>"$W/log/rustc_$1.txt" || { bad "rustc $2 (see $W/log/rustc_$1.txt)"; return 1; }; }
# run NAME cmd...  : output in log/NAME.out
run(){ local n=$1; shift; local s=$(date +%s); "$@" >"$W/log/$n.out" 2>&1 || bad "$n exited with an error"; echo "$n: done in $(( $(date +%s)-s )) s"; }
# need NAME TEXT : the output must contain TEXT
need(){ grep -qF -- "$2" "$W/log/$1.out" || bad "$1: expected text not found: $2"; }

cheap(){
  build checks "$CODE/checks.rs" && { run checks "$W/bin/checks"; need checks "ALL CHECKS PASSED"; }
  build refp "$CODE/ref.rs" && { run ref "$W/bin/refp"; for t in "chain bad=0" "cfg fails=0" "free side fails=0 unlisted shapes=0" "G pair fails=0" "J4 free side fails=0"; do need ref "$t"; done; }
  build check_allm "$CODE/check_allm.rs" && { run check_allm "$W/bin/check_allm" "$LEAN/AllM/Cert000.lean"; need check_allm "covered=true"; grep -q "covered=false" "$W/log/check_allm.out" && bad "check_allm: covered=false"; }
  build check_figure "$CODE/check_figure.rs" && { run check_figure "$W/bin/check_figure"; need check_figure "ALL PASS"; }
  build check_example "$CODE/check_example.rs" && { run check_example "$W/bin/check_example" "$CODE/j8/data/certA.txt" "$LEAN/J8/CertData/C000.lean"; need check_example "ALL CHECKS PASSED"; }
  build m0_35 "$CODE/m0_35.rs" && { run m0_35 "$W/bin/m0_35"; need m0_35 "m0(35) = 1260"; }
}

certs(){
  local J=$CODE/j8
  build certcheck_first "$J/src/certcheck_first.rs" && { run certcheck_first "$W/bin/certcheck_first" "$J/data/SigmaA.txt" "$J/data/certA.txt" neg; need certcheck_first "accepted=42489 rejected=0"; need certcheck_first "pairs_without_certificate=0"; [ "$(grep -c "rejected 42489/42489" "$W/log/certcheck_first.out")" = 5 ] || bad "certcheck_first: the five negative controls"; }
  build certcheck_third "$J/src/certcheck_third.rs" && { run certcheck_third "$W/bin/certcheck_third" "$J/data/SigmaA.txt" "$J/data/certA.txt" "$J/data/enum_hj_k88c.txt"; need certcheck_third "accepted=42489"; need certcheck_third "rejected=0 missing=0"; need certcheck_third "both=455 onlySigmaA=0 onlyRv=0"; }
}

# compare OUTDIR SUB LABEL : every shipped file of lean/LRSpectrumFull/SUB that OUTDIR also contains
compare(){
  local same=0 diff_=0 f b g
  while read -r f; do b=${f#LRSpectrumFull/}; case $b in "$2"/*) ;; *) continue;; esac
    g=$1/${b#"$2"/}; [ -f "$g" ] || continue
    if cmp -s "$g" "$LEAN/$b"; then same=$((same+1)); else diff_=$((diff_+1)); echo "DIFF $b"; fi
  done < "$ROOT/lean/SHIPLIST.txt"
  echo "RESULT $3: identical=$same different=$diff_"
  [ "$diff_" = 0 ] && [ "$same" -gt 0 ] || bad "regeneration $3"
}

regen(){
  local G=$W/regen_$$; mkdir -p "$G/J45" "$G/J56" "$G/J6a" "$G/J6b" "$G/J7" "$G/AllM" "$G/J8/CertData" "$G/J8aux"
  build j45 "$CODE/gen/j45.rs" && build j5 "$CODE/gen/j5.rs" && build j6a "$CODE/gen/j6_full.rs" && build j6b "$CODE/gen/j6_split.rs" && build gen7 "$CODE/j7/gen7.rs" && build allm "$CODE/gen/allm.rs" && build gen2 "$CODE/j8_lean/gen2.rs" && build gencert "$CODE/j8_lean/gencert.rs" || return
  run gen_j45 "$W/bin/j45" 4 4 28 30000 150000 "$G/J45";   compare "$G/J45" J45 J45
  run gen_j56 "$W/bin/j5" 5 5 103 30000 65000 "$G/J56";    compare "$G/J56" J56 J56
  run gen_j6a "$W/bin/j6a" 6 6 60 30000 65000 "$G/J6a";    compare "$G/J6a" J6 J6-first
  run gen_j6b "$W/bin/j6b" "$(tr -d '\n ' < "$CODE/gen/j6_split_spec.txt")" 30000 65000 "$G/J6b"; compare "$G/J6b" J6 J6-split
  run gen_j7 "$W/bin/gen7" 8 40 20000 400000 "$G/J7" 0 x;  compare "$G/J7" J7 J7
  run gen_allm "$W/bin/allm" "$CODE/gen/cert_k35.txt" "$G/AllM"; compare "$G/AllM" AllM AllM
  run gen_j8 "$W/bin/gen2" full "$G/J8" "$CODE/j8/data/SigmaA.txt" "$G/J8aux/buildlist.txt"
  run gen_j8cert "$W/bin/gencert" "$LEAN/J8/Run/Sigma.lean" "$CODE/j8/data/SigmaA.txt" "$CODE/j8/data/certA.txt" "$G/J8" 1000 "$G/J8aux"
  compare "$G/J8" J8 J8
  rm -rf "$G"
}

search(){
  local S=$CODE/search p
  for p in triple_search six_checker_mirror window_prune_a window_prune_b; do build $p "$S/$p.rs" || return; done
  run triple_dec "$W/bin/triple_search" dec 3 25 4 1 1; need triple_dec "fails=0"
  for m in 3 4 5 8; do run triple_box_$m "$W/bin/triple_search" box $m 4 150 1 1; need triple_box_$m "triples=573800"; done
  run six_mirror "$W/bin/six_checker_mirror" 6 6 40 20000 100000 -;            need six_mirror "failed_m=0"
  run six_mirror_shifted "$W/bin/six_checker_mirror" 6 6 40 20000 100000 - 1;  need six_mirror_shifted "failed_m=34"
  run j7_mirror "$W/bin/six_checker_mirror" 7 8 40 20000 100000 -
  run j7_pruned_a "$W/bin/window_prune_a" 7 8 13 0 wit2LSPBZ
  run j7_pruned_b "$W/bin/window_prune_b" 7 8 13 0 none sharp
  echo "compare j7_mirror and j7_pruned_* with code/search/expected/ (timings vary)"
}

long(){
  local S=$CODE/search
  build window_search "$S/window_search.rs" && { run window_k7 "$W/bin/window_search" 7 14 40 I0 0 4000000000; need window_k7 "RESOLVED-TRUE"; }
  build cover_patterns "$S/cover_patterns.rs" && {
    run patterns_k7 env SMIN=1/2 "$W/bin/cover_patterns" 7 4 6 strict inst 200 300 5; need patterns_k7 "model_solutions=0"
    run patterns_k8 env SMIN=1/2 "$W/bin/cover_patterns" 8 4 6 strict inst 200 300 5; need patterns_k8 "model_solutions=0"
    run patterns_k9 env CFGONLY=13,14 SMIN=1/2 "$W/bin/cover_patterns" 9 1 6 strict inst 200 400 3; need patterns_k9 "model_solutions=6"; }
  build bounded_cover_j6 "$S/bounded_cover_j6.rs" && {
    for a in "6 6 12 7 150 1 1 0" "6 13 19 7 130 1 1 0" "6 20 30 7 120 1 1 0" "7 7 16 7 150 1 1 0" "6 6 16 7 150 1 1 1" "6 6 16 7 150 8 7 0"; do
      run "bounded_$(echo $a | tr ' ' _)" "$W/bin/bounded_cover_j6" $a; done
    echo "compare bounded_* with code/search/expected/bounded_cover_j6.out"; }
}

case $MODE in
  default) cheap; certs; regen ;;
  cheap) cheap ;; certs) certs ;; regen) regen ;; search) search ;; long) long ;;
  all) cheap; certs; regen; search; long ;;
  *) echo "usage: sh code/reproduce.sh [cheap|certs|regen|search|long|all] [WORKDIR]"; exit 2 ;;
esac
[ $FAIL = 0 ] && echo "REPRODUCE $MODE: all automatic checks passed" || echo "REPRODUCE $MODE: FAILURES (see above and $W/log)"
exit $FAIL
