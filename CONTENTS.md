# Manuscript map

The [blockwise statement](lean/Block/Statement.lean), [proof](lean/Block/Theorem.lean) and [module guide](lean/README.md#blockwise-proof) were added after these manuscripts. The [ordinary blockwise count](lean/Block/OrdinaryTheorem.lean) uses [Brauer induction](lean/Block/BrauerInduction.lean). Work on verification and exposition continues.

## [The numerical Alperin weight conjecture in Lean](alperins-weight-conjecture.pdf)

[TeX source](alperins-weight-conjecture.tex) · [Statement audit](lean/Audit.lean)

| Section | Argument | Lean entry points |
| --- | --- | --- |
| 1 | Weights and simultaneous conjugation | [Definitions](lean/AWC/Definitions.lean), [WeightPairs](lean/AWC/WeightPairs.lean), [WeightOrbits](lean/AWC/WeightOrbits.lean) |
| 2 | Passing to quotients and inverting on subgroups | [Reduction](lean/AWC/Reduction.lean), [Inversion](lean/AWC/Inversion.lean) |
| 3 | Simple traces and the projection detecting projectivity | [Brauer](lean/AWC/Brauer.lean), [Detector](lean/AWC/Detector.lean), [Cocenter](lean/AWC/Cocenter.lean) |
| 4 | Integral congruence and generating tuples | [Lift](lean/AWC/Lift.lean), [Tuples](lean/AWC/Tuples.lean), [Divisibility](lean/AWC/Divisibility.lean) |
| 5 | Applying the geometric divisibility theorem | [CoverComparison](lean/AWC/CoverComparison.lean), [Theorem](lean/AWC/Theorem.lean), [PairTheorem](lean/AWC/PairTheorem.lean) |
| 6 | Complex characters of defect zero | [DefectCount](lean/AWC/DefectCount.lean), [OrdinaryCharacters](lean/AWC/OrdinaryCharacters.lean), [OrdinaryTheorem](lean/AWC/OrdinaryTheorem.lean) |
| 7 | Statements and reproducibility | [Audit](lean/Audit.lean), [Verification](lean/README.md) |

## [Generating tuples and marked elliptic curves in Lean](preprints/generating-tuples/generating-tuples.pdf)

[TeX source](preprints/generating-tuples/generating-tuples.tex) · [Standalone theorem](lean/Counting.lean)

| Sections | Argument | Lean entry points |
| --- | --- | --- |
| 1–2 | Stabilizers and descent of the geometric quotient | [SmallStabilizer](lean/AWC/SmallStabilizer.lean), [RigidCount](lean/AWC/RigidCount.lean) |
| 3 | Inertia generators and existence of sphere covers | [SphereGenerators](lean/AWC/SphereGenerators.lean), [FillingTheorem](lean/AWC/FillingTheorem.lean) |
| 4–5 | Counting on two sheets and changing the field of constants | [FlipCoefficient](lean/AWC/FlipCoefficient.lean), [SphereComparison](lean/AWC/SphereComparison.lean), [ComplexComparison](lean/AWC/ComplexComparison.lean) |
| 6 | Torsion, marks and periods | [LiftTorsion](lean/AWC/LiftTorsion.lean), [PlacePeriods](lean/AWC/PlacePeriods.lean), [MarkObstruction](lean/AWC/MarkObstruction.lean) |
| 7 | Specialization and the period divisor | [FaithfulResidue](lean/AWC/FaithfulResidue.lean), [MovingConstants](lean/AWC/MovingConstants.lean) |
| 8 | The inseparable genus bound | [InseparableGenus](lean/AWC/InseparableGenus.lean), [MixedHurwitz](lean/AWC/MixedHurwitz.lean) |
| 9–10 | Connectedness, ramification and conclusion | [GeometricConnected](lean/AWC/GeometricConnected.lean), [ExcludeCover](lean/AWC/ExcludeCover.lean), [RigidFamily](lean/AWC/RigidFamily.lean) |

## Building the papers

Use a TeX Live installation with `latexmk`, pdfLaTeX and the New PX fonts. From the repository root, run

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error alperins-weight-conjecture.tex
(cd preprints/generating-tuples && latexmk -pdf -interaction=nonstopmode -halt-on-error generating-tuples.tex)
```

Both sources include their bibliographies. Each paper links its Lean sources at [revision 03a10fb](https://github.com/jerome-queck/alperins-weight-conjecture/tree/03a10fb399590588c4b25221ffd9769128defbb9/lean). The papers cross-reference one another at their current public URLs.
