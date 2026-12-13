# Checking the proof

Install [Elan](https://github.com/leanprover/elan). In this directory, run the commands below. Lake reads the Lean version from [lean-toolchain](lean-toolchain) and the dependency revisions from [lake-manifest.json](lake-manifest.json).

```sh
lake exe cache get
lake build AWC
lake env lean --trust=0 Audit.lean
```

[Audit.lean](Audit.lean) checks the type of the main theorem against an explicit statement. It prints the axiom dependencies of thirteen declarations. Each should list only `propext`, `Classical.choice` and `Quot.sound`.

To replay the imported environment in a fresh Lean kernel, run the following command. This includes the imported parts of Mathlib and TauCeti.

```sh
lake env leanchecker --fresh -v AWC
```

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
