#!/bin/bash
# Staleness checks: README.md and the paper sources against this tree. Needs pdftotext. usage: bash code/readme_check.sh
cd "$(dirname "$0")/.." || exit 2
fail=0; bad(){ echo "FAIL: $*"; fail=1; }
txt=$(pdftotext -layout paper/paper.pdf - 2>/dev/null && pdftotext -layout paper/paper_short.pdf - 2>/dev/null) || { echo "FAIL: pdftotext"; exit 2; }
# 1. theorem and corollary numbers named in README occur in the paper
for t in $(grep -oE '(Theorem|Corollary|Conjecture) ([0-9]+|A)\b' README.md | tr ' ' '_' | sort -u); do
  echo "$txt" | grep -qw -- "${t//_/ }" || bad "README names ${t//_/ }, not found in paper.pdf or paper_short.pdf"; done
# 2. version line
for f in paper/paper.tex paper/paper_short.tex; do grep -qF '\date{1 December 2026}' $f || bad "version line in $f"; done
grep -q 'Version 1\.0\.0, 2026-12-01' README.md || bad "version line in README"
# 3. top-level entries appear in the file map
for e in $(ls -A | grep -vxE '\.git|_out'); do grep -qF -- "$e" README.md || bad "top-level $e not in README"; done
# 4. paths: every path in \texttt{...} of the papers, and every code/ lean/ paper/ path in README and VERIFICATION.md
exists(){ local p=${1%/}; local r
  for r in . lean/LRSpectrumFull code/j8 code/j8/src code/j8/data; do [ -e "$r/$p" ] && return 0; [ -e "$r/$p.lean" ] && return 0; done; return 1; }
n=0
for p in $( { cat paper/*.tex | grep -oE '\\texttt\{[^}]*\}' | sed 's/\\texttt{//; s/}$//; s/\\_/_/g' | grep -E '^(code|release|data|src|spec|lean|paper|J[0-9]+|AllM|PX|ThmK|ThmKLog)/|\.(rs|lean|sh|py)$|\.md$|^(SigmaA|SigmaB)\.txt$';
             grep -ohE '\b(code|lean|paper|release)/[A-Za-z0-9_./-]*' README.md VERIFICATION.md; } | sed 's/[.]$//' | sort -u); do
  case $p in four-replacements/*|equality/*) continue;; esac   # paths inside a cited external repository
  n=$((n+1)); exists "$p" && continue
  # bare program names in the companion's table are relative to code/j8/src
  ls code/j8/src/*"$p" >/dev/null 2>&1 && continue
  bad "cited path missing: $p"; done
echo "paths checked: $n"
# 5. declarations of the README status table occur in lean/
for d in $(sed -n '/^## Formalization status/,/^## Data provenance/p' README.md | grep -oE '(AllM|J[0-9]+|PX|ThmK|ThmKLog)\.[A-Za-z0-9_]+(, [a-z][A-Za-z0-9_]+)*' | tr -d ' ' ); do
  ns=${d%%.*}; for x in $(echo ${d#*.} | tr ',' ' '); do
    grep -rqE "(theorem|lemma|def) +([A-Za-z0-9_.]*\.)?$x\b" lean/LRSpectrumFull/$ns || bad "declaration $ns.$x not found"; done; done
# 6. ship list equals the Lean files present, and checksums
a=$(sort lean/SHIPLIST.txt | shasum); b=$(cd lean && find LRSpectrumFull -type f | sort | shasum); [ "$a" = "$b" ] || bad "lean/SHIPLIST.txt differs from the files in lean/"
(cd lean && shasum -a 256 -c SHA256SUMS >/dev/null 2>&1) || bad "lean/SHA256SUMS"
(cd code/j8 && shasum -a 256 -c SHA256SUMS >/dev/null 2>&1) || bad "code/j8/SHA256SUMS"
[ $fail = 0 ] && echo "readme_check: PASS" || echo "readme_check: FAIL"
exit $fail
