# Alperin’s weight conjecture in Lean

[Read the paper](alperins-weight-conjecture.pdf) · [Inspect the statement](lean/Challenge.lean) · [Run the checks](lean/README.md) · [Proof map](CONTENTS.md) · [Project site](https://jerome-queck.github.io/alperins-weight-conjecture/)

**For every finite group, prime $p$ and $p$-block $B$, the number of irreducible Brauer characters in $B$ equals the number of conjugacy classes of weights assigned to $B$.**

This repository gives a Lean proof of the numerical equality. It follows the geometric strategy of OpenAI’s [September preprint](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/The-Blockwise-Alperin-Weight-Conjecture-September-23-2026/paper.pdf). The proof includes the tuple count and its application to blocks. An [optional check](lean/CompareOpenAI.lean) proves the equality with OpenAI’s own definitions of both sides.

## Cyclic equivariance and extension counts

The [Lean extension](mrr73/README.md) proves equivariance for stable blocks when the outer image is cyclic of order prime to $p$. It also proves [Martínez–Rizo–Rossi Conjecture 7.3 for cyclic prime-to-$p$ quotients](mrr73/MRRDefect.lean#L138), including nonsplit extensions and moving blocks. [Replay record](mrr73/REPLAY.md) · [Next goal — full inductive BAW](ROADMAP.md)

## What gets counted?

A weight consists of a $p$-subgroup $Q$ and an ordinary irreducible character $\chi$ of $N_G(Q)/Q$ whose degree has the full $p$-part of the quotient order. Count simultaneous conjugates once. Include $Q=1$.

The [character statement](lean/CharacterSums.lean) tests membership in $B$ on each conjugacy class $C$ using

$$
\frac{\sum_{g\in C\cap N_G(Q)}\chi(gQ)}{\chi(1)}.
$$

Divide in characteristic zero, then reduce the resulting algebraic integer. The reduced value must be the scalar by which the class sum acts on the simple modules in $B$. In $S_3$ at $p=2$, one weight has degree two. Reducing first would give a zero denominator. [Section 9](alperins-weight-conjecture.pdf) works out both blocks.

## Where to start

| Question | Starting point |
| --- | --- |
| What exactly does Lean mean by block, character and weight? | [Definitions using Mathlib](lean/AWC/CharacterStatement.lean) |
| Does the class test agree with induction of normalizer blocks? | [Brauer characters and block induction](lean/Block/InductionTheorem.lean) |
| How do the counts compare in the defect group normalizer? | [Brauer correspondence](lean/BlockCounts.lean) and [the bounds](lean/Block/Defect.lean) |
| What about modular weights or the global count? | [Central idempotents](lean/Block/Theorem.lean) and [the case $E=1$](lean/AWC/Theorem.lean) |
| Why does counting tuples suffice? | [The reduction at a fixed prime](lean/Block/TupleReduction.lean) |
| Where does divisibility come from? | [Generating tuples](preprints/generating-tuples/) and [weighted covers](preprints/weighted-covers/) |

The numerical theorem gives equal counts. The cyclic result gives an equivariant bijection under the hypotheses above. A canonical matching and the full inductive condition remain outside these results.

## Credit and verification

Jerome Queck initiated and maintains this project. OpenAI models in Codex developed the arguments, wrote the formal proofs and drafted the papers. The [research record](reasoning_traces/) describes the sources, model roles and checks. Independent human review of the full proof remains open.

[Citation](CITATION.cff) · [Formalization metadata](formalization.yaml) · [History](history.md) · [Apache 2.0](LICENSE) · [Dependencies](lean/README.md#dependencies)
