# Proof replay

The export includes the transitive dependencies of 14 named theorems, including all three original cyclic equivariance conclusions, the module and function counts, and the direct normal-subgroup result. It is a targeted replay. Unused declarations of the underlying libraries are outside its scope.

| Item | Recorded value |
|---|---|
| Lean | 4.37.1, 6be762c4573d467cf3159beda61a8e74cc269a36 |
| Reader edition | 9f957acd79ca2a736ae2d26ee9d75ca6bb8dcd44 |
| Tau Ceti | 8da081f38942c3b2b4930ac863f772106d6ef9d8 |
| Added modules | 27, built serially from source with warnings rejected |
| Export bytes | 1,290,671,014 |
| SHA-256 | 66fe1ab8c26c5330ab49b524bae9c5c3d11c99c6aebf208045b69ab1022d6891 |
| Axioms | propext, Classical.choice, Quot.sound |
| Negative control | Nanoda configured to disallow propext must reject that axiom |
| Positive controls | Nanoda with those three axioms permitted, then leanchecker --from-export |

The [log](verification.txt) includes the intended rejection followed by the positive checks. The SHA-256 identifies this run. A rebuilt stream can differ in declaration order. Use [verify.sh](verify.sh) with the [README](README.md) to rerun from sources.

The [statement transcript](statement.txt) was compared against an import from the clean build. It records the actual proposition and definitions independently of the mathematical description in the README. The checker's acceptance establishes proof validity for the formal statement. Human review of the translation to the paper remains useful.
