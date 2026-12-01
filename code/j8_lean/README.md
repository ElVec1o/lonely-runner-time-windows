# Generators of the J(8) Lean modules (untrusted)

These programs wrote the generated Lean files of the J(8,m) formalization. Nothing they print is trusted: the Lean
kernel checks the generated files (searches and certificates are proved by `decide +kernel`, with soundness theorems
in `J8/`). They are needed only to see where the generated files came from, not for correctness.

- gen2.rs: writes `J8/Run/` (295 files: searches, lists, tables), reading the list of 455 eight-speed families.
- gencert.rs: writes `J8/CertData/` (49 files) and `J8/CertAll.lean` from `J8/Run/Sigma.lean` and the certificate file.
- sevenz.rs: prints the floor polynomials of the seven-speed lemma, which were copied into `J8/Seven.lean`.

Build and run, from this folder (LEAN = the folder `../../lean/LRSpectrumFull`):

    mkdir -p bin out/J8/CertData
    for p in gen2 gencert sevenz; do rustc -O -C overflow-checks=on --crate-name $p -o bin/$p $p.rs; done
    bin/gen2 full out/J8 ../j8/data/SigmaA.txt out/buildlist.txt
    bin/gencert $LEAN/J8/Run/Sigma.lean ../j8/data/SigmaA.txt ../j8/data/certA.txt out/J8 1000 out

Rerun of 30 November 2026 (gen2 and gencert, development copies of the sources, which differ from the packaged ones
only in comment text; the packaged copies are checked by `../reproduce.sh`; inputs from `../j8/data/`; memory ceiling 300 MB, each about a second): the 295
files of `J8/Run/`, the 49 files of `J8/CertData/` and `J8/CertAll.lean` were identical byte for byte to those of the
development tree. sevenz.rs was not rerun. All programs were written by AI sessions (Claude models).
