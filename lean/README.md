# Checking the proof

Install [Elan](https://github.com/leanprover/elan). In this directory, run the commands below. Lake reads the Lean version from [lean-toolchain](lean-toolchain) and the dependency revisions from [lake-manifest.json](lake-manifest.json).

```sh
ulimit -s 64000
lake exe cache get
lake build AWC
lake env lean --trust=0 Audit.lean
lake env lean --trust=0 Counting.lean
```

[Audit.lean](Audit.lean) checks the type of the main theorem against an explicit statement. It prints the axiom dependencies of thirteen declarations. [Counting.lean](Counting.lean) derives the generating-tuple theorem directly from the comparison of covers and the rigid family. It adds two axiom reports. Each report should list only `propext`, `Classical.choice` and `Quot.sound`.

To replay the imported environment in a fresh Lean kernel, run the following command. This includes the imported parts of Mathlib and TauCeti.

```sh
lake env leanchecker --fresh -v AWC
```

The replay checks the entire imported environment and can take hours. Use a shell that permits a sufficiently large stack. The stack limit above is in KiB in Bash.

## Independent proof checker

With Python 3.9 or newer and the pinned Lean toolchain, run

```sh
python3 -B check.py
```

[check.py](check.py) builds the library, runs the reader audit, then uses `leanexport` to export the thirteen named results with their dependencies. It checks the list of theorem bodies and axioms and calls the Nanoda checker distributed with Lean. The first run must reject the same export with permission for `propext` removed. The second must accept it with the three axioms above. The two additional declarations from Counting.lean are checked separately in Lean.

Allow several gigabytes of free space. To keep the export, pass `--keep /path/to/new-directory` with a new directory outside the checkout. The checker reads the exported terms. Checking that their statements express the intended mathematics still requires reading the definitions.

## Where to start

1. [Definitions](AWC/Definitions.lean) defines simple classes, projectivity and the normalizer quotient.
2. [Weight pairs](AWC/WeightPairs.lean) defines simultaneous conjugation. [Weight orbits](AWC/WeightOrbits.lean) compares the quotient with a sum over representatives.
3. [Divisibility](AWC/Divisibility.lean) reduces the problem to a count of generating tuples.
4. [Rigid families](AWC/RigidFamily.lean) and [arithmetic counting](AWC/RigidCount.lean) give divisibility for covers of marked elliptic curves.
5. [Sphere comparison](AWC/SphereComparison.lean), [inertia generators](AWC/SphereGenerators.lean) and [filling punctures](AWC/FillingTheorem.lean) identify the count with the required tuple count.
6. [Theorem](AWC/Theorem.lean) and [Pair theorem](AWC/PairTheorem.lean) close the argument.

## Ordinary characters

[DefectCount](AWC/DefectCount.lean) proves that the number of projective simple classes in characteristic $p$ equals the number of ordinary irreducible classes whose index $|G|/\chi(1)$ is prime to $p$. The proof factors the characteristic polynomial of the commutator sum on the cocenter over the integers. [OrdinaryCharacters](AWC/OrdinaryCharacters.lean) realizes those classes as character functions. [OrdinaryTheorem](AWC/OrdinaryTheorem.lean) proves the result for complex characters and for arbitrary algebraically closed fields of characteristic zero.

## Dependencies

The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4) and [TauCeti](https://github.com/TauCetiProject/TauCeti). Five files with names beginning with `Tau` backport analytic results from [TauCeti revision 162adb1d](https://github.com/TauCetiProject/TauCeti/tree/162adb1dfdebaed6337a61c45134f1dd1ea2e0c2). Each identifies the source and changes. The [Apache 2.0 license](licenses/TauCeti-LICENSE) covers those excerpts.
