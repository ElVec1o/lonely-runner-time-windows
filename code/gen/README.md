# Generators of the J(4), J(5), J(6) and many-speeds Lean data modules (untrusted)

These programs wrote generated Lean files under `../../lean/LRSpectrumFull/`. Nothing they print is trusted: the
Lean kernel checks the generated files. They are needed only to see where those files came from. Single Rust files,
no external crates. Written by AI systems (Claude models). No human review.

| file | writes | arguments used |
|---|---|---|
| j45.rs | data modules in J45/ | `4 4 28 30000 150000 OUTDIR` |
| j5.rs | data modules in J56/ | `5 5 103 30000 65000 OUTDIR` |
| j6_full.rs | data modules J6/FinJ6x* (writes 7009; the first 2513 are shipped) | `6 6 60 30000 65000 OUTDIR` |
| j6_split.rs | the split checks and FinSplit6 in J6/ | `"$(cat j6_split_spec.txt)" 30000 65000 OUTDIR` |
| allm.rs | certificate modules in AllM/, from cert_k35.txt | `cert_k35.txt OUTDIR` |

The budget values 30000/65000 for j6_split.rs were not found written down; they reproduce the shipped files.
`cert_k35.txt` (the covers for 35 speeds) is input data: the search that produced it is not part of this package.
The Lean kernel checks the certificate modules made from it. The J(7,m) generator is in `../j7/`, the J(8,m)
generators are in `../j8_lean/`. Comment lines inside the sources use short working labels; they have no meaning
outside the sources.

`sh ../reproduce.sh regen` runs every generator into a new folder and compares each produced file that is shipped,
byte for byte, with the file in `lean/`. That comparison checks provenance only, not correctness.
