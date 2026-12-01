#!/bin/sh
# Build the Lean modules one at a time, in dependency order, and optionally run the negative controls.
# usage (from the top folder of the package):  sh code/build_lean.sh          build the modules of lean/BUILD_ORDER.txt
#                                              sh code/build_lean.sh neg      run the negative controls (after a build)
# One `lake build <module>` call per module: when the order file is followed, all imports are already built, so each
# call compiles one module. It stops at the first failure and can be restarted; Lake skips what is up to date.
# Do NOT run a plain `lake build`: Lake then compiles many modules in parallel and needs far more memory than a 24 GB
# machine has. This script sets no memory limit and does not watch memory. It is not the (private) scheduler used for
# the rebuild reported in VERIFICATION.md.
cd "$(dirname "$0")/../lean" || exit 2
case "${1:-build}" in
build)
  n=0; total=$(grep -c . BUILD_ORDER.txt)
  while read -r m; do
    [ -n "$m" ] || continue
    n=$((n+1)); echo "[$n/$total] $m"
    lake build "$m" </dev/null || { echo "build_lean: FAILED at $m"; exit 1; }
  done < BUILD_ORDER.txt
  echo "build_lean: all $n modules built" ;;
neg)
  bad=0; n=0
  mkdir -p ../_out
  while read -r m; do
    [ -n "$m" ] || continue
    n=$((n+1)); log=../_out/neg_$m.log
    if lake build "$m" </dev/null >"$log" 2>&1; then echo "UNEXPECTED SUCCESS: $m"; bad=1
    else echo "failed as expected: $m (read $log to see that the errors are in this file)"; fi
  done < NEGATIVE_CONTROLS.txt
  [ $bad = 0 ] && [ $n -gt 0 ] && echo "build_lean: all $n negative controls failed to build" || { echo "build_lean: negative controls NOT as expected"; exit 1; } ;;
*) echo "usage: sh code/build_lean.sh [build|neg]"; exit 2 ;;
esac
