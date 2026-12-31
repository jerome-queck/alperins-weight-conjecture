# Alperin’s weight conjecture in Lean

[Read the paper](alperins-weight-conjecture.pdf) · [Inspect the statement](lean/Challenge.lean) · [Run the checks](lean/README.md) · [Proof map](CONTENTS.md) · [Project site](https://jerome-queck.github.io/alperins-weight-conjecture/)

**For every finite group, prime $p$ and $p$-block $B$, the number of irreducible Brauer characters in $B$ equals the number of conjugacy classes of weights assigned to $B$.**

The numerical proof follows the geometric strategy of OpenAI’s [September preprint](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/The-Blockwise-Alperin-Weight-Conjecture-September-23-2026/paper.pdf). An [optional comparison](lean/CompareOpenAI.lean) checks the equality using OpenAI’s definitions of both counts.

## What Lean proves

| Result | Hypotheses | Conclusion |
| --- | --- | --- |
| [Blockwise count](lean/CharacterSums.lean) | Any finite group and any block | The two counts above agree. |
| [Cyclic equivariance](mrr73/CyclicOuter.lean#L37) | An action preserving the block, with cyclic image of order prime to $p$ in the outer automorphism group | There is an equivariant bijection between simple module classes and weight classes in the block. |
| [Extension count](mrr73/MRRDefect.lean#L138) | $G\trianglelefteq \Gamma$ with $\Gamma/G$ cyclic of order prime to $p$ | The number of Brauer character extensions equals the sum of the corresponding local extension counts. The block may move and the extension need not split. |

The last row is the cyclic prime-to-$p$ case of Martínez–Rizo–Rossi Conjecture 7.3. See [the cyclic proofs](mrr73/README.md) and their [replay record](mrr73/REPLAY.md). The [full inductive condition](ROADMAP.md) remains open in this project.

## What gets counted?

A weight consists of a $p$-subgroup $Q$ and an ordinary irreducible character $\chi$ of $N_G(Q)/Q$ whose degree has the full $p$-part of the quotient order. Count simultaneous conjugates once. Include $Q=1$.

The [character statement](lean/CharacterSums.lean) tests membership in $B$ on each conjugacy class $C$ using

$$
\frac{\sum_{g\in C\cap N_G(Q)}\chi(gQ)}{\chi(1)}.
$$

First divide in characteristic zero. Then reduce the resulting algebraic integer modulo the chosen prime above $p$. The reduced value must be the scalar by which the class sum acts on the simple modules in $B$. In $S_3$ at $p=2$, one weight has degree two. Reducing first would give a zero denominator.

## Where to start

For a worked example, read §9 of the [paper](alperins-weight-conjecture.pdf). To check the proof locally, follow the [Lean instructions](lean/README.md#run-the-checks).

| Question | Starting point |
| --- | --- |
| What exactly does Lean mean by block, character and weight? | [Definitions using Mathlib](lean/AWC/CharacterStatement.lean) |
| Does the class test agree with induction of normalizer blocks? | [Brauer characters and block induction](lean/Block/InductionTheorem.lean) |
| How do the counts compare in the defect group normalizer? | [Brauer correspondence](lean/BlockCounts.lean) and [the bounds](lean/Block/Defect.lean) |
| What about modular weights or the global count? | [Central idempotents](lean/Block/Theorem.lean) and [the case $E=1$](lean/AWC/Theorem.lean) |
| Why does counting tuples suffice? | [The reduction at a fixed prime](lean/Block/TupleReduction.lean) |
| Where does divisibility come from? | [Generating tuples](preprints/generating-tuples/) and [weighted covers](preprints/weighted-covers/) |

## Credit and verification

Jerome Queck initiated and maintains this project. OpenAI models in Codex developed the arguments, wrote the formal proofs and drafted the papers. The [research record](reasoning_traces/) describes the sources, model roles and checks. Independent human review of the full proof remains open.

[Citation](CITATION.cff) · [Formalization metadata](formalization.yaml) · [History](history.md) · [Apache 2.0](LICENSE) · [Dependencies](lean/README.md#dependencies)
