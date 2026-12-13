# The numerical Alperin weight conjecture

**Status.** The numerical theorem is proved in Lean. Work continues on a proof and Lean formalization of the stronger blockwise conjecture, which asks for a separate equality in each block. That part of this project remains open.

[Theorem in Lean](lean/AWC/PairTheorem.lean) · [Definitions](lean/AWC/Definitions.lean) · [Verification](lean/README.md) · [History](history.md)

For a finite group $G$, a prime $p$ and an algebraically closed field $k$ of characteristic $p$, a **weight** is a pair $(Q,S)$ where $Q$ is a $p$-subgroup of $G$ and $S$ is a projective simple $k[N_G(Q)/Q]$-module up to isomorphism.

**Theorem.** The number of simple $kG$-modules up to isomorphism equals the number of weights up to simultaneous $G$-conjugation.

```lean
import AWC.PairTheorem

#check AWC.alperin_weight_pairs
#print axioms AWC.alperin_weight_pairs
```

[The proof](lean/AWC/Theorem.lean) also gives the sum over subgroup representatives. [The equivalent count](lean/AWC/PairTheorem.lean) uses conjugacy classes of $p$-regular elements. The [ordinary character formulation](lean/AWC/OrdinaryTheorem.lean) counts pairs in which the second entry is an irreducible complex character of the quotient whose degree has the full $p$-part of its order. These are numerical statements. They do not assert a blockwise correspondence.

This independent project uses OpenAI models in Codex. The geometric strategy draws on OpenAI's earlier preprint [The Blockwise Alperin Weight Conjecture](https://github.com/openai/math/tree/main/preprints/The-Blockwise-Alperin-Weight-Conjecture-September-23-2026). The [Lean sources](lean/) prove the required counting theorem. The project makes no priority claim for the underlying mathematical result.

## License

[Apache 2.0](LICENSE). The [Lean guide](lean/README.md) identifies the excerpts adapted from TauCeti.
