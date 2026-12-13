# Manuscript map

[Check the proof](lean/README.md) · [Read the statements](lean/Audit.lean) · [Research record](reasoning_traces/README.md)

## [The blockwise Alperin weight conjecture in Lean](alperins-weight-conjecture.pdf)

[TeX source](alperins-weight-conjecture.tex) · [Modular theorem](lean/Block/Theorem.lean) · [Ordinary theorem](lean/Block/InductionTheorem.lean)

| Section | Argument | Lean entry points |
| --- | --- | --- |
| 1 | Modular and ordinary statements | [Statement](lean/Block/Statement.lean), [OrdinaryTheorem](lean/Block/OrdinaryTheorem.lean) |
| 2 | Coefficient restriction and normal subgroups | [Projection](lean/Block/Projection.lean), [Reduction](lean/AWC/Reduction.lean) |
| 3 | Transfer and the projectivity test | [Brauer](lean/AWC/Brauer.lean), [Detector](lean/AWC/Detector.lean), [Root](lean/Block/Root.lean) |
| 4 | Decomposition by sections and the uniform rank | [Sections](lean/Block/Sections.lean), [Rank](lean/Block/Rank.lean), [Uniform](lean/Block/Uniform.lean) |
| 5 | Cancellation on chains and the weight sum | [Chain](lean/Block/Chain.lean), [Vanishing](lean/Block/Vanishing.lean), [Weights](lean/Block/Weights.lean) |
| 6 | Weighted count and trace congruence | [Divisibility](lean/Block/Divisibility.lean), [TraceLift](lean/Block/TraceLift.lean), [Uniform](lean/Block/Uniform.lean) |
| 7 | Induction and the modular count | [Criterion](lean/Block/Criterion.lean), [Induction](lean/Block/Induction.lean), [Theorem](lean/Block/Theorem.lean) |
| 8 | Defect zero and Brauer induction | [DefectCount](lean/AWC/DefectCount.lean), [Correspondence](lean/Block/Correspondence.lean), [BrauerInduction](lean/Block/BrauerInduction.lean), [Partition](lean/Block/Partition.lean) |
| 9 | Worked example and formal statements | [Statement audit](lean/Audit.lean), [Block counts](lean/BlockCounts.lean), [Character sums](lean/CharacterSums.lean), [Proof guide](lean/README.md) |

The first companion proves the geometric inputs. The second applies them to Theorem 6.1 of the main paper.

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

## [Weighted counts on marked elliptic covers](preprints/weighted-covers/weighted-covers.pdf)

[TeX source](preprints/weighted-covers/weighted-covers.tex) · [Weighted divisibility theorem](lean/Block/Divisibility.lean)

| Sections | Argument | Lean entry points |
| --- | --- | --- |
| 1–2 | Moments and the two-sheeted count | [Moment](lean/Block/Moment.lean), [Record](lean/Block/Record.lean), [Saturation](lean/Block/Saturation.lean) |
| 3 | Common normalization of inertia generators | [Orientation](lean/Block/Orientation.lean), [Torus](lean/Block/Torus.lean) |
| 4 | Compatible choices and passage to the field of definition | [Powers](lean/Block/Powers.lean), [Formula](lean/Block/Formula.lean), [Elliptic](lean/Block/Elliptic.lean) |
| 5–6 | Orbit sizes for each image and the Lean statement | [Divisor](lean/Block/Divisor.lean), [Family](lean/Block/Family.lean), [ImageMass](lean/Block/ImageMass.lean), [Criterion](lean/Block/Criterion.lean) |

## Building the papers

Use TeX Live with `latexmk`, pdfLaTeX, AMS-LaTeX, Latin Modern, microtype, mathtools, mathrsfs, booktabs, enumitem, needspace, geometry, hyperref and bookmark. From the repository root, run

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error alperins-weight-conjecture.tex
(cd preprints/generating-tuples && latexmk -pdf -interaction=nonstopmode -halt-on-error generating-tuples.tex)
(cd preprints/weighted-covers && latexmk -pdf -interaction=nonstopmode -halt-on-error weighted-covers.tex)
```

Each source includes its bibliography. The papers link their proof modules at [revision 4d7b8aa](https://github.com/jerome-queck/alperins-weight-conjecture/tree/4d7b8aa13f034973253d42368c015ec117dd351a/lean) and one another at the current public URLs. Their layout follows the [December release](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/history.md) of openai/math, including its [AMS article style](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Schanuels-conjecture-December-11-2026/build/main.tex).
