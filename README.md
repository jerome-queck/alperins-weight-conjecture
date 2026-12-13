# Alperin’s weight conjecture in Lean

**[Read the blockwise paper](alperins-weight-conjecture.pdf)** · [TeX](alperins-weight-conjecture.tex) · [Blockwise statement](lean/Block/Statement.lean) · [Modular theorem](lean/Block/Theorem.lean) · [Ordinary theorem](lean/Block/InductionTheorem.lean) · [Verify the proof](lean/README.md)

**Work on the blockwise proof and formalization is ongoing.** The current Lean sources contain proofs of the modular and ordinary-character counts for every finite group and prime. The three manuscripts present these arguments for review.

## The blockwise statement

Let $G$ be a finite group, $p$ a prime and $k$ an algebraically closed field of characteristic $p$. A weight is a pair $(Q,S)$ consisting of a $p$-subgroup $Q$ and an isomorphism class of projective simple modules $S$ for $k[N_G(Q)/Q]$. Let $b$ be a primitive central idempotent of $kG$.

**The number of simple modules in $b$ up to isomorphism equals the number of weights in $b$ up to simultaneous conjugation by $G$.**

A simple module belongs to $b$ when $b$ acts as the identity. A weight belongs to $b$ when the coefficient restriction of $b$ to the normalizer acts as the identity on the inflated module. [Two equivalent tests](lean/Block/Statement.lean) give this assignment by coefficient restriction and by the Brauer map. [The theorem](lean/Block/Theorem.lean) also covers sums of blocks. The bijection is existential.

### Ordinary characters

For a fixed reduction of algebraic integers to $k$, one can replace $S$ by a complex irreducible character $\chi$ whose degree has the full $p$-part of $|N_G(Q)/Q|$. The [ordinary theorem](lean/Block/OrdinaryTheorem.lean) holds for any such reduction and includes existence of a single reduction that works for every finite group. [Brauer induction](lean/Block/BrauerInduction.lean) tests the reduced central character of the inflated representation on the entire center. Each weight belongs to [exactly one block](lean/Block/Partition.lean).

## The global count

Taking all blocks gives [the modular count](lean/AWC/PairTheorem.lean). The [definitions](lean/AWC/Definitions.lean) use module projectivity. The [conjugacy relation](lean/AWC/WeightPairs.lean) transports the subgroup and the module together. The [global ordinary formulation](lean/AWC/OrdinaryTheorem.lean) counts $p$-regular conjugacy classes and weights defined by complex irreducible characters of defect zero.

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
