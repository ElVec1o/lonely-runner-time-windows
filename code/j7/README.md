# gen7.rs: the program that wrote the generated J(7) Lean modules

gen7.rs mirrors the checker of LRSpectrumFull/J7/Kernel.lean in Rust and writes the data and assembly modules.
It is NOT trusted and no theorem depends on its correctness: the generated Lean files are what the kernel checks,
and the Lean proofs of LRSpectrumFull/J7/Sound apply to them. (Single file, no external crates.)
Written by AI sessions (Claude models). No human review.

## Generation command used
    rustc -O -C overflow-checks=on --crate-name gen7 -o gen7 gen7.rs
    ./gen7 8 40 20000 400000 OUTDIR 0 x
Arguments: MLO=8 MHI=40 BUDGET=20000 PERMOD=400000 (both in checker operations), output directory (must exist),
SHIFT=0 (the correct level), TAG=x. Environment variable ASMMAX unset (default 500 theorems per assembly part).
It writes 1016 files: 895 modules Dx*, 87 modules Ax*p*, 33 modules Mx*, and Allx.lean. The files Kernel,
Sound, AxiomsFinal and NegWrongLevel in LRSpectrumFull/J7 are not written by the program.

## How to check the shipped files
Run it into a new empty directory and compare each file byte for byte with the file of the same name in
LRSpectrumFull/J7 (for example with cmp). On 30 November 2026 a fresh build of this source, run that way under a
300 MB memory ceiling in a few seconds, gave 1016 files, all identical to the files in the development tree.
That comparison checks provenance only; it says nothing about correctness. No Lean build was run for it.
