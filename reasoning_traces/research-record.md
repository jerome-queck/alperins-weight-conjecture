# From weights to generating tuples

## What the proof establishes

The Lean formalization of the global and blockwise counts is complete. For every finite group and every prime, the [pair theorem](../lean/AWC/PairTheorem.lean) counts weights up to simultaneous conjugation. The [ordinary theorem](../lean/AWC/OrdinaryTheorem.lean) gives the version with complex characters. The initial proof counts all blocks together. [The extension](../lean/Block/Theorem.lean) tracks block membership for simple modules and modular weights. The [ordinary comparison](../lean/Block/Correspondence.lean) matches defect-zero characters and projective simples by their reduced central characters. The [ordinary blockwise theorem](../lean/Block/InductionTheorem.lean) counts the resulting weights by Brauer induction.

## Mathematical choices

**Counting pairs.** Fixing a representative for the subgroup turns the orbit count into a sum, because its stabilizer acts on the quotient by inner automorphisms. The formalization defines both sides and proves an [equivalence](../lean/AWC/WeightOrbits.lean). Finiteness matters because Lean's `Nat.card` is zero on infinite types.

**Detecting projectivity.** Work on the cocenter, the group algebra modulo the span of additive commutators. Conjugacy classes form its basis. A [projection](../lean/AWC/Cocenter.lean) constructed from the sum of all nonidentity $p$-elements has rank equal to the number of conjugacy classes minus the number of projective simple classes. Passing to the integral matrix gives congruences modulo arbitrarily high powers of $p$.

**Imposing generation.** A diagonal entry counts words up to a centralizer factor. Counting the two handle elements supplies that factor. Möbius inversion on actual subgroups removes tuples generating a proper subgroup. For a group with trivial normal $p$-core, [this calculation](../lean/AWC/Divisibility.lean) relates a fixed integer obstruction to the number of generating tuples.

**Proving divisibility.** A double cover of the sphere permits a calculation on two sheets. A finite Galois extension realizes the tuple count, and symmetries of a marked elliptic curve control its orbits. An orbit of too small a size would imply incompatible ramification on the characteristic-zero and characteristic-$p$ fibers. The [companion](../preprints/generating-tuples/generating-tuples.pdf) gives the construction, the genus bound and the contradiction. The [standalone theorem](../lean/Counting.lean) exposes the result without a weight hypothesis.

**Ordinary characters.** An [integral commutator matrix](../lean/AWC/DefectCount.lean) has a characteristic polynomial that can be studied both over the complex numbers and in characteristic $p$. The nonzero roots after reduction count the characters of defect zero and the projective simple classes with multiplicity.

**Distinguishing blocks.** The [subgroup cancellation](../lean/Block/Vanishing.lean) works with the coefficient restriction of a central idempotent. The [uniform rank](../lean/Block/Uniform.lean) controls a single lift for all normalizers. A change of cyclic generator can change the value of a class function, so a weighted count requires compatible choices of local monodromy. The [weighted companion](../preprints/weighted-covers/weighted-covers.pdf) proves that these choices are consistent under the lifted symmetries.

## Milestones

Times are UTC. Source times record when a file was written in the original development, rounded to minutes. They are approximate milestones. Git revisions record the corresponding public releases.

| Date and time | Milestone | Public artifact |
| --- | --- | --- |
| 12 Dec 2026 08:53 | Initial proof request | [Prompt](model-roles.md) |
| 12 Dec 09:17 | Modules, projectivity and weights | [Definitions](../lean/AWC/Definitions.lean) |
| 12 Dec 09:48 | Reduction to generating tuples | [Divisibility](../lean/AWC/Divisibility.lean) |
| 12 Dec 15:25 | Inseparable genus estimate | [InseparableGenus](../lean/AWC/InseparableGenus.lean) |
| 12 Dec 17:58 | Rigid family of marked curves | [RigidFamily](../lean/AWC/RigidFamily.lean) |
| 13 Dec 10:54 | Comparison with sphere covers | [SphereComparison](../lean/AWC/SphereComparison.lean) |
| 13 Dec 11:32 | Inertia generators | [SphereGenerators](../lean/AWC/SphereGenerators.lean) |
| 13 Dec 12:09 | Completed the cover construction and numerical theorem | [FillingTheorem](../lean/AWC/FillingTheorem.lean), [Theorem](../lean/AWC/Theorem.lean) |
| 13 Dec 12:14 | Simultaneous conjugacy of pairs | [PairTheorem](../lean/AWC/PairTheorem.lean) |
| 13 Dec 12:38 | First public numerical proof | [577f6c3](https://github.com/jerome-queck/alperins-weight-conjecture/tree/577f6c3d329b6340d13f926085720b71bf0adce5) |
| 13 Dec 12:46 | Ordinary character formulation | [b9a82a5](https://github.com/jerome-queck/alperins-weight-conjecture/tree/b9a82a5495940a11c0b23fd5e7fef0f7a814da00) |
| 13 Dec 13:44 | Standalone count and Nanoda replay script | [03a10fb](https://github.com/jerome-queck/alperins-weight-conjecture/tree/03a10fb399590588c4b25221ffd9769128defbb9) |
| 13 Dec 15:24 | Weighted divisibility criterion proved | [Divisibility](../lean/Block/Divisibility.lean) |
| 13 Dec 15:29 | Modular blockwise statement and first axiom audit | [Theorem](../lean/Block/Theorem.lean) |
| 13 Dec 15:36 | Rebuilt all new modules under Lake and audited nineteen declarations | [Audit](../lean/Audit.lean) |
| 13 Dec 15:40 | First public modular blockwise count | [5777c6e](https://github.com/jerome-queck/alperins-weight-conjecture/commit/5777c6e4b5c19ca7263097fc85b57dd129e18f56) |
| 13 Dec 15:49 | Ordinary blockwise proof and axiom audit | [OrdinaryTheorem](../lean/Block/OrdinaryTheorem.lean) |
| 13 Dec 15:53 | Central-character comparison and uniqueness | [InductionTheorem](../lean/Block/InductionTheorem.lean), [Partition](../lean/Block/Partition.lean) |
| 13 Dec 15:58 | Nanoda rejected the restricted axiom set, then accepted the 31-theorem export | [Checker](../lean/check.py) |
| 13 Dec 15:59 | Public ordinary blockwise theorem | [d667c42](https://github.com/jerome-queck/alperins-weight-conjecture/tree/d667c4207f3ef11d9c655c9a9425aa5f4cd53e34) |
| 13 Dec 16:17 | Expanded the ordinary statement on the whole center | [Reader audit](../lean/Audit.lean) |
| 13 Dec 16:38 | Revised the geometric calculation and weighted comparison after review | [Papers and proof modules](../CONTENTS.md) |
| 13 Dec 17:25 | Isolated the restriction maps from upstream definitions and checked their equality | [Restriction](../lean/AWC/TauRestriction.lean) and [cochains](../lean/AWC/TauCochains.lean) |
| 13 Dec 17:30 | Rechecked the 31 exported declarations after changing the analytic dependency | [Proof sources](https://github.com/jerome-queck/alperins-weight-conjecture/tree/4d7b8aa13f034973253d42368c015ec117dd351a/lean) |
| 13 Dec 18:53 | Clean build and 41 axiom reports. Nanoda accepted the 31 exported theorems and their dependencies. | [bf31c19](https://github.com/jerome-queck/alperins-weight-conjecture/tree/bf31c196ad2f95fbc72e11436ffb99b8a9233dd0) |
| 13 Dec 18:55 | Lean replayed the same export from an empty environment | [Replay instructions](../lean/README.md) |

## Checks that affected the exposition

In the $S_3$ example at $p=2$, direct enumeration gave 108, 972 and 8748 solutions for lengths 2, 4 and 6, respectively. Of these, 96, 960 and 8736 generated the group. For lengths 1, 3 and 5 there were no solutions. This checks the sign, the centralizer multiplicity and subtraction of three subgroups of order two in §5.1 of the [earlier global paper](https://github.com/jerome-queck/alperins-weight-conjecture/blob/f97b1c33bced66e9bd62c3dc742b6563cf400842/alperins-weight-conjecture.pdf). The present main paper computes the assignment of these weights to the two blocks in §9.1.

Two points in the companion required corrections during review. In §3 the intersection of the two slit domains must lie in a horizontal band so that only the outer strips reach infinity. In §8.4 the separability of the exact constants follows by showing that the minimal polynomial of a constant stays irreducible over the lower function field. The corresponding Lean arguments are [SlitDomain](../lean/AWC/SlitDomain.lean), [OuterStrips](../lean/AWC/OuterStrips.lean) and [ScaleHurwitz](../lean/AWC/ScaleHurwitz.lean).

During the extension, a build that reused compiled files concealed a missing Lake root. Removing the cached blockwise modules exposed the error. The [Lake configuration](../lean/lakefile.toml) now declares both roots. [OrbitVanishing](../lean/AWC/OrbitVanishing.lean) isolates the two elementary lemmas needed by the Brauer projection.

The first global comparison gave equal numbers of defect-zero characters and projective simples. An arbitrary bijection between those sets gives no information about blocks. The [separation argument](../lean/Block/Separation.lean) first constructs lifts with matching central characters. [Transfer and the commutator sum](../lean/Block/Defect.lean) show that the resulting map on projective simples is injective and lands in the defect-zero set. Equality of the total counts then gives surjectivity.

The proof of the [weighted criterion](../lean/Block/Divisibility.lean) uses one power of $p$ for all subgroups simultaneously. It suffices to obtain arbitrarily high exponents. The stronger assertion for all sufficiently high exponents in the earlier preprint gives a separate proof in the main paper.

Replaying a proof of restriction on spaces of square-integrable holomorphic functions proved expensive. If $V$ is contained in $U$, the restriction of volume to $V$ is dominated by that to $U$. This gives the [restriction map](../lean/AWC/TauRestriction.lean) directly. A first adaptation reused some names from TauCeti. Testing both import orders exposed the collision. The revised maps have their own namespaces.

## Verification of the public statements

A clean build of [bf31c19](https://github.com/jerome-queck/alperins-weight-conjecture/tree/bf31c196ad2f95fbc72e11436ffb99b8a9233dd0) checked all 41 declarations with Lean 4.36.0. The export of 31 theorems and their dependencies matched the earlier export from `52d67ff` byte for byte. Nanoda accepted it with the three standard axioms. Lean then replayed the same proof terms from an empty environment. The remaining ten declarations were checked separately by Lean.

An anonymous checkout of [52d67ff](https://github.com/jerome-queck/alperins-weight-conjecture/tree/52d67ffd208bd9c6b7177397cea69eff52bba4cf) was built with an empty home directory and package cache, using the installed Lean 4.36.0 toolchain. The build resolved ten pinned dependencies and completed 11,913 jobs. The export was 1,199,305,706 bytes and reproduced the digest below. Lean replayed the export from an empty environment in 135 seconds and replayed the library from scratch in 629 seconds. These are timings from one run.

The [block counts](../lean/BlockCounts.lean) and [character sums](../lean/CharacterSums.lean) were checked against that build. Lean reported only the three standard axioms for the eight additional declarations. Replacing the intersection with its complement in a copy of the character sum broke the trace calculation. Restoring the summation condition recovered the proof. These checks and the two [counting declarations](../lean/Counting.lean) are separate from the 31-target export.

For the Lean sources at [4d7b8aa](https://github.com/jerome-queck/alperins-weight-conjecture/tree/4d7b8aa13f034973253d42368c015ec117dd351a/lean), Nanoda accepted the 31-theorem export with SHA-256 `437b29df9488621b3cb159ab32190a6651fe88571b47294e6b3158389875eed3`. Disallowing `propext` caused the checker to reject the same export. The digest identifies this run. The important comparison across revisions is the statement of each theorem.

The 31-theorem export from the sources at [d667c42](https://github.com/jerome-queck/alperins-weight-conjecture/tree/d667c4207f3ef11d9c655c9a9425aa5f4cd53e34) had SHA-256 `81cc412c1b8ad25e14ed4f381f88cf8cf30f09b1f0e2c4f54986129929e74c01`. It contains the named global and blockwise results and their dependencies. Two additional statements in [Counting.lean](../lean/Counting.lean) were checked by Lean. Rebuild instructions and the scope of each check are in the [proof guide](../lean/README.md).

The argument adapts the method of [The Blockwise Alperin Weight Conjecture](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/The-Blockwise-Alperin-Weight-Conjecture-September-23-2026/paper.pdf). [Robinson, p. 1064](https://msp.org/ant/2011/5-8/ant-v5-n8-p04-s.pdf#page=3) describes the numerical formulations. The named Lean declarations use no conjectural mathematical premise.
