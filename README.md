# Alperin’s weight conjecture in Lean

**[Read the main paper](alperins-weight-conjecture.pdf)** · [TeX](alperins-weight-conjecture.tex) · [Lean statements](lean/Audit.lean) · [Verify the proof](lean/README.md) · [Manuscript map](CONTENTS.md)

**The Lean formalization is complete.** For every finite group and prime, Lean proves the global and blockwise forms of [Alperin’s weight conjecture](https://jerome-queck.github.io/alperins-weight-conjecture/). Both results hold for modular weights and ordinary characters.

## The blockwise result

Fix a finite group $G$, a prime $p$, and an algebraically closed field $k$ of characteristic $p$. A block $b$ is a primitive central idempotent of $kG$. A weight is a pair $(Q,S)$ consisting of a $p$-subgroup $Q$ and a projective simple module $S$ for $k[N_G(Q)/Q]$, taken up to isomorphism.

**The number of simple modules in $b$ up to isomorphism equals the number of weights in $b$ up to simultaneous conjugation by $G$.**

A simple module belongs to $b$ when $b$ acts as the identity. A weight belongs to $b$ when the coefficient restriction of $b$ to $N_G(Q)$ acts as the identity on the inflated module. The [two membership tests](lean/Block/Statement.lean) identify this condition with the Brauer map. The [modular theorem](lean/Block/Theorem.lean) also covers sums of blocks. It gives existence of a bijection without a canonical choice.

The [block-count check](lean/BlockCounts.lean) proves that both counts are finite and strictly positive for each block. It also proves that every weight has radical support, meaning $O_p(N_G(Q)/Q)=1$. Requiring this explicitly preserves the count.

### Ordinary characters

For a fixed reduction of the algebraic integers to $k$, one can replace $S$ by a complex irreducible character $\chi$ of $N_G(Q)/Q$ whose degree has the full $p$-part of the quotient order. The [ordinary theorem](lean/Block/OrdinaryTheorem.lean) holds for every such reduction. Each weight belongs to [exactly one block](lean/Block/Partition.lean).

The [character-sum check](lean/CharacterSums.lean) gives a direct test. For each conjugacy class $C$ of $G$ form

$$
z_C=\frac{1}{\chi(1)}\sum_{n\in C\cap N_G(Q)}\chi(nQ).
$$

Divide in characteristic zero. The result is an algebraic integer. Its reduction must agree with the scalar by which the class sum of $C$ acts on a fixed simple module in $b$. Lean proves that this test is equivalent to [Brauer induction on the whole center](lean/Block/InductionTheorem.lean).

## The global count

Taking all blocks gives the [modular count](lean/AWC/PairTheorem.lean). The [conjugacy relation](lean/AWC/WeightPairs.lean) transports the subgroup and module together. The [ordinary formulation](lean/AWC/OrdinaryTheorem.lean) counts $p$-regular conjugacy classes and weights defined by complex irreducible characters of defect zero.

## Verification

Lean 4.36.0 replayed [the proof library](https://github.com/jerome-queck/alperins-weight-conjecture/tree/52d67ffd208bd9c6b7177397cea69eff52bba4cf/lean) in a fresh kernel. A clean build of [the full set of Lean files](https://github.com/jerome-queck/alperins-weight-conjecture/tree/bf31c196ad2f95fbc72e11436ffb99b8a9233dd0/lean) passed all 41 axiom checks. Lean and Nanoda accepted the export of 31 named results and their dependencies. The only axioms were `propext`, `Classical.choice` and `Quot.sound`. Lean checked the other ten declarations separately. They cover generating tuples, positive block counts, radical subgroups and character sums.

[Reproduce the checks](lean/README.md) · [Verification record and digest](reasoning_traces/research-record.md#verification-of-the-public-statements)

## Reading the proof

| Manuscript | Contents | Source |
| --- | --- | --- |
| **[The blockwise Alperin weight conjecture in Lean](alperins-weight-conjecture.pdf)** | Modular weights, ordinary characters, Brauer induction and the two blocks of $S_3$ at $p=2$ | [TeX](alperins-weight-conjecture.tex) |
| [Generating tuples and marked elliptic curves in Lean](preprints/generating-tuples/generating-tuples.pdf) | Counting on a double cover, marked points, specialization and rigidity | [TeX](preprints/generating-tuples/generating-tuples.tex) |
| [Weighted counts on marked elliptic covers](preprints/weighted-covers/weighted-covers.pdf) | Compatible inertia generators and simultaneous divisibility for subgroups | [TeX](preprints/weighted-covers/weighted-covers.tex) |

The main paper proves Theorem 6.1 from an earlier result on prescribed conjugacy classes. The Lean development proves the required divisibility internally. The two companions give that argument.

- [Manuscript map](CONTENTS.md) links the arguments to the Lean modules.
- [Proof guide](lean/README.md) gives the build, axiom audit, kernel replay and independent checker commands.
- [Formalization catalogue](lean/formalization.yaml) lists the principal declarations.
- [Research record](reasoning_traces/README.md) describes the model roles, task prompts and checks.
- [History](history.md) identifies each release.

## Credit and scope

This independent project by [jerome-queck](https://github.com/jerome-queck) uses OpenAI models in Codex. Model attribution does not imply institutional authorship or endorsement. The mathematical strategy draws on OpenAI’s [The Blockwise Alperin Weight Conjecture](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/The-Blockwise-Alperin-Weight-Conjecture-September-23-2026/paper.pdf). The Lean proof establishes the counting result it needs. No priority or human peer-review claim is made.

The project uses the [Apache 2.0 license](LICENSE). See the [dependency notes](lean/README.md#dependencies) for the adapted TauCeti material.
