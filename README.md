# The numerical Alperin weight conjecture

**[Read the paper](alperins-weight-conjecture.pdf)** · [TeX](alperins-weight-conjecture.tex) · [Lean theorem](lean/AWC/PairTheorem.lean) · [Verify the proof](lean/README.md)

The Lean proof covers the **numerical** conjecture for every finite group and every prime. **Work continues on the stronger blockwise conjecture.** We are still working toward a proof and Lean formalization of the equality for each block separately.

## The theorem

Let $G$ be a finite group and $k$ an algebraically closed field of prime characteristic $p$. A weight is a pair $(Q,S)$ consisting of a $p$-subgroup $Q$ and an isomorphism class $S$ of projective simple modules over the group algebra of $N_G(Q)/Q$.

**The number of simple $kG$-modules up to isomorphism equals the number of weights up to simultaneous conjugation by $G$.**

The [definitions](lean/AWC/Definitions.lean) use module projectivity. The [conjugacy relation](lean/AWC/WeightPairs.lean) transports the subgroup and the module together. The [ordinary formulation](lean/AWC/OrdinaryTheorem.lean) counts $p$-regular conjugacy classes and weights defined by complex irreducible characters of defect zero.

## Reading the proof

The [main paper](alperins-weight-conjecture.pdf) reduces the theorem to a divisibility statement for generating tuples. It includes an example for the symmetric group on three letters. The [companion paper](preprints/generating-tuples/generating-tuples.pdf) proves the divisibility statement using marked elliptic curves. Both parts are formalized.

- [Manuscript map](CONTENTS.md) links the arguments to the Lean modules.
- [Proof guide](lean/README.md) gives the build, axiom audit, kernel replay and independent checker commands.
- [Formalization catalogue](lean/formalization.yaml) lists the principal declarations.
- [Research record](reasoning_traces/README.md) describes the model roles, task prompts and checks.
- [History](history.md) identifies each release.

## Credit and scope

This independent project by [jerome-queck](https://github.com/jerome-queck) uses OpenAI models in Codex. Model attribution does not imply institutional authorship or endorsement. The mathematical strategy draws on OpenAI’s [The Blockwise Alperin Weight Conjecture](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/The-Blockwise-Alperin-Weight-Conjecture-September-23-2026/paper.pdf). The Lean proof establishes the counting result it needs. No priority or human peer-review claim is made.

The project uses the [Apache 2.0 license](LICENSE). See the [dependency notes](lean/README.md#dependencies) for the adapted TauCeti material.
