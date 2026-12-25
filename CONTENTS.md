# Guide to the proofs

For the cyclic extension, start with the [statement and proof map](mrr73/README.md), [normal subgroup theorem](mrr73/MRRDefect.lean#L138) and [inductive BAW roadmap](ROADMAP.md).

[Main paper](alperins-weight-conjecture.pdf) · [Main TeX source](alperins-weight-conjecture.tex) · [Run Lean](lean/README.md) · [Sources and credits](reasoning_traces/)

## The blockwise Alperin weight conjecture in Lean

For a short first reading, start with the two blocks of $S_3$ in §9. Then compare the [specification](lean/Challenge.lean) with the [definitions](lean/AWC/CharacterStatement.lean). Every reduction in the theorem is fixed before the group and block are chosen.

| Section | Question | Lean files |
| --- | --- | --- |
| 1–2 | Which weights belong to a block? | [Membership](lean/Block/Statement.lean), [Brauer map](lean/Block/Projection.lean) |
| 3–4 | Which ranks detect projective simples? | [Transfer](lean/AWC/TransferScalar.lean), [cocenter](lean/AWC/Cocenter.lean), [sections](lean/Block/Rank.lean) |
| 5 | Which terms cancel on subgroup chains? | [Cancellation](lean/Block/Cancellation.lean), [weight sum](lean/Block/MassChain.lean) |
| 6 | How do tuple counts control traces? | [Exact images](lean/Block/WeightedTuples.lean), [multisets](lean/Block/TupleOrbits.lean), [trace congruence](lean/Block/Uniform.lean) |
| 6–7 | Why does the uniform count alone suffice? | [Conditional reduction](lean/Block/TupleReduction.lean), [induction](lean/Block/Induction.lean) |
| 7 | Where is the hypothesis proved? | [Weighted divisibility](lean/Block/Divisibility.lean), [unconditional count](lean/Block/Theorem.lean) |
| 7.1 | When do the block and its Brauer correspondent have equal counts? | [Normalizer bounds](lean/Block/Defect.lean), [unique correspondent](lean/BlockCounts.lean) |
| 8 | How do ordinary weights and Brauer characters enter? | [Defect zero](lean/Block/Correspondence.lean), [normalizer block](lean/Block/NormalizerBlock.lean), [Brauer values](lean/Block/BrauerFunctions.lean) |
| 9 | How are the two counts checked? | [Class sums](lean/CharacterSums.lean), [comparison](lean/CompareOpenAI.lean), [GAP examples](examples.g) |

The [optional comparison](lean/README.md#compare-with-openais-definitions) uses the counts in OpenAI’s definition file. This edition covers the numerical equality, the tuple theorem and the normalizer bounds. OpenAI’s principal-block bounds and later applications are outside its scope.

## Geometric companions

**[Generating tuples and marked elliptic curves](preprints/generating-tuples/)** proves divisibility for nonidentity elements of $p$-power order.

| Sections | Argument | Lean files |
| --- | --- | --- |
| 1–2 | Descend a small orbit | [Stabilizer](lean/AWC/SmallStabilizer.lean), [rigid count](lean/AWC/RigidCount.lean) |
| 3 | Complete a cover of the punctured sphere | [Filling](lean/AWC/FillingTheorem.lean), [prescribed pole](lean/AWC/PrescribedPole.lean) |
| 4–5 | Count on two sheets and descend to the original field | [Assignments](lean/AWC/SheetBounds.lean), [comparison](lean/AWC/ComplexComparison.lean) |
| 6–7 | Compare degrees after specialization | [Degree](lean/AWC/DegreeComparison.lean), [periods](lean/AWC/PlaceCycles.lean) |
| 8–9 | Bound the number of omitted labels and exclude short periods | [Inseparable degree](lean/AWC/MarkedMap.lean), [genus](lean/AWC/InseparableGenus.lean), [obstruction](lean/AWC/MarkObstruction.lean) |
| 10 | Combine the two inputs | [Uniform bound](lean/AWC/RigidFamily.lean), [count](lean/Counting.lean) |

**[Weighted counts on marked elliptic covers](preprints/weighted-covers/)** allows arbitrary $p$-singular elements, including those of mixed order. Sections 2–4 [orient the inertia generators](lean/Block/Orientation.lean) and [compare weights](lean/Block/Formula.lean). Sections 5–6 [count exact images](lean/Block/Images.lean) and [extract coefficients](lean/Block/TupleOrbits.lean).

## Building the papers

With TeX Live, `latexmk` and pdfLaTeX installed, run at the repository root

```sh
export TZ=UTC SOURCE_DATE_EPOCH=1797724800 FORCE_SOURCE_DATE=1
for paper in alperins-weight-conjecture.tex preprints/*/*.tex
do
  latexmk -norc -cd -pdf -interaction=nonstopmode -halt-on-error "$paper" || exit 1
done
```

Each source includes its bibliography. PDF bytes can vary across TeX installations. Links to Lean files target [this edition](https://github.com/jerome-queck/alperins-weight-conjecture/tree/v2026.12.20/lean). The layout draws on the [AMS article style in OpenAI’s December release](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Schanuels-conjecture-December-11-2026/build/main.tex).
