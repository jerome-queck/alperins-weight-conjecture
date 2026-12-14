# Checking the proof

The Lean formalization is complete. [Audit.lean](Audit.lean) states the global and blockwise equalities for modular weights and ordinary characters. The commands below reproduce the checks.

Install [Elan](https://github.com/leanprover/elan). In this directory, run the commands below. Lake reads the Lean version from [lean-toolchain](lean-toolchain) and the dependency revisions from [lake-manifest.json](lake-manifest.json).

```sh
ulimit -s 64000
lake exe cache get
lake build AWC
lake env lean --trust=0 Audit.lean
lake env lean --trust=0 Counting.lean
lake env lean --trust=0 BlockCounts.lean
lake env lean --trust=0 CharacterSums.lean
```

[Audit.lean](Audit.lean) checks explicit global and blockwise statements and prints the axiom dependencies of thirty-one declarations. [Counting.lean](Counting.lean) derives the generating-tuple theorem directly from the comparison of covers and the rigid family. It adds two axiom reports. The final example in Audit.lean writes out the ordinary weight condition as equality on every central input.

[BlockCounts.lean](BlockCounts.lean) adds five reports on radical support, finiteness, positivity and a common reduction for complex characters. [CharacterSums.lean](CharacterSums.lean) adds three reports on the integrality of the normalized sum, the criterion using a single simple module and the resulting count. Expect 41 reports in total. Each report should list only `propext`, `Classical.choice` and `Quot.sound`.

To replay the imported environment in a fresh Lean kernel, run the following command. This includes the imported parts of Mathlib and TauCeti.

```sh
lake env leanchecker --fresh -v AWC
```

The replay checks the entire imported environment and can take hours and tens of gigabytes of memory. For the exported theorems alone, see the smaller kernel replay below. Use a shell that permits a sufficiently large stack. The stack limit above is in KiB in Bash.

## Independent proof checker

With Python 3.9 or newer and the pinned Lean toolchain, run

```sh
python3 -B check.py
```

[check.py](check.py) builds the library, runs the reader audit, then uses `leanexport` to export the thirty-one named results with their dependencies. It checks the list of theorem bodies and axioms and calls the Nanoda checker distributed with Lean. The first run must reject the same export with permission for `propext` removed. The second must accept it with the three axioms above. The ten declarations in Counting.lean, BlockCounts.lean and CharacterSums.lean are checked separately in Lean.

Allow several gigabytes of free space. To keep the export, pass `--keep /path/to/new-directory` with a new directory outside the checkout. The checker reads the exported terms. Checking that their statements express the intended mathematics still requires reading the definitions.

The retained export also supports replay in Lean’s kernel starting from an empty environment.

```sh
python3 -B check.py --keep ../../proof-export
lake env leanchecker --from-export ../../proof-export/proof.jsonl
```

Choose a fresh output path for each run. This replay checks the dependency closure of the exported statements. The `--fresh` command above also checks unrelated declarations in imported modules.

## Blockwise proof

1. [Statement](Block/Statement.lean) specifies the block, the count and the two tests for membership. [Theorem](Block/Theorem.lean) proves the equality and existence of a bijection.
2. [Weights](Block/Weights.lean) relates the quotient of pairs to a sum over subgroup representatives. [Induction](Block/Induction.lean) reduces the theorem to weighted divisibility.
3. [Uniform](Block/Uniform.lean) compares a weighted tuple count to a rank by lifting coefficients to Witt vectors. [Criterion](Block/Criterion.lean) uses subgroup cancellation to extract the integer identity.
4. [Orientation](Block/Orientation.lean) synchronizes local generators. [Formula](Block/Formula.lean) evaluates the weighted sum over maps of covers.
5. [Divisor](Block/Divisor.lean) and [Divisibility](Block/Divisibility.lean) establish the required divisibility separately for each image with trivial normal $p$-core.

## Global proof

1. [Definitions](AWC/Definitions.lean) defines simple classes, projectivity and the normalizer quotient.
2. [Weight pairs](AWC/WeightPairs.lean) defines simultaneous conjugation. [Weight orbits](AWC/WeightOrbits.lean) compares the quotient with a sum over representatives.
3. [Divisibility](AWC/Divisibility.lean) reduces the problem to a count of generating tuples.
4. [Rigid families](AWC/RigidFamily.lean) and [arithmetic counting](AWC/RigidCount.lean) give divisibility for covers of marked elliptic curves.
5. [Sphere comparison](AWC/SphereComparison.lean), [inertia generators](AWC/SphereGenerators.lean) and [filling punctures](AWC/FillingTheorem.lean) identify the count with the required tuple count.
6. [Theorem](AWC/Theorem.lean) and [Pair theorem](AWC/PairTheorem.lean) close the argument.

## Ordinary characters

[ReductionPlace](Block/ReductionPlace.lean) supplies a reduction of the algebraic integers. [Separation](Block/Separation.lean) proves that every modular central character comes from an ordinary one. [Residue](Block/Residue.lean) evaluates this character on class sums. [Defect](Block/Defect.lean) and [Correspondence](Block/Correspondence.lean) give a bijection from projective simples to ordinary defect-zero characters preserving the central character. The argument uses the global defect-zero count below.

[Assignment](Block/Assignment.lean) compares the two tests after inflation. [BrauerInduction](Block/BrauerInduction.lean) identifies the test with equality of central characters. [Partition](Block/Partition.lean) proves existence and uniqueness of the block. Read [OrdinaryTheorem](Block/OrdinaryTheorem.lean) for the complex formulation and [InductionTheorem](Block/InductionTheorem.lean) for the full central-character test. Fix one reduction throughout. Changing the reduction may permute the ordinary character labels.

[DefectCount](AWC/DefectCount.lean) proves that the number of projective simple classes in characteristic $p$ equals the number of ordinary irreducible classes whose index $|G|/\chi(1)$ is prime to $p$. The proof factors the characteristic polynomial of the commutator sum on the cocenter over the integers. [OrdinaryCharacters](AWC/OrdinaryCharacters.lean) realizes those classes as character functions. [OrdinaryTheorem](AWC/OrdinaryTheorem.lean) proves the result for complex characters and for arbitrary algebraically closed fields of characteristic zero.

## Dependencies

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4) and [TauCeti](https://github.com/TauCetiProject/TauCeti). Five files with names beginning with `Tau` backport analytic results from [TauCeti revision 162adb1d](https://github.com/TauCetiProject/TauCeti/tree/162adb1dfdebaed6337a61c45134f1dd1ea2e0c2). Each identifies the source and changes. The [Apache 2.0 license](licenses/TauCeti-LICENSE) covers those excerpts.

[TauRestriction](AWC/TauRestriction.lean) and [TauCochains](AWC/TauCochains.lean) adapt the pinned [TauCeti revision d91980bd](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0) under the same license. For open sets $V \subseteq U$, the restriction of volume to $V$ is dominated by its restriction to $U$. This yields a contraction on square-integrable classes and preserves the holomorphic representative on $V$. The proof uses this construction on each pair of charts.

These operations live in `AWC.Bergman` and `AWC.ChartBergman`. To use the original TauCeti operations alongside them, import `TauCeti.Analysis.Complex.RiemannSurface.Cohomology.BergmanCochains` directly.
