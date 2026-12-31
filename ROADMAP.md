# The inductive blockwise Alperin weight condition

[Proved results](README.md#what-lean-proves) · [Cyclic proof](mrr73/README.md) · [Proof guide](CONTENTS.md)

## What remains open here

[Martínez–Rizo–Rossi, Conjecture 4.1](https://arxiv.org/pdf/2311.05536#page=16) asks for a single matching with two properties. For every normal inclusion $G\trianglelefteq A$ of finite groups and every prime $p$, it must

1. give an $A$-equivariant bijection from irreducible Brauer characters of $G$ to $G$-conjugacy classes of weights, and
2. satisfy the block isomorphism condition on modular character triples for every matched pair.

For example, if $\vartheta$ is matched to the class of $(Q,\psi)$, the comparison concerns $(A_\vartheta,G,\vartheta)$ and $(N_A(Q)_\psi,N_G(Q),\psi)$. It must respect block induction throughout the required intermediate groups. The same choice of matching has to work throughout.

## What the current proofs supply

The [numerical theorem](lean/CharacterSums.lean) gives equality of the two cardinalities in each block. The [cyclic theorem](mrr73/CyclicOuter.lean#L37) gives an equivariant matching on stable blocks when the outer image is cyclic of order prime to $p$. The [normal subgroup theorem](mrr73/MRRDefect.lean#L138) compares extension counts for a cyclic quotient of order prime to $p$.

The next step is to formalize the triple relation and check compatibility of a matching across intermediate groups. For general stabilizers there is a further obstacle. Fixed counts for individual elements need not determine an action of a noncyclic group.
