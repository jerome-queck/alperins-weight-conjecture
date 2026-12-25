# Next goal — the inductive blockwise Alperin weight condition

The [numerical theorem](lean/CharacterSums.lean) counts characters and weights. The [cyclic extension](mrr73/README.md) matches them equivariantly for stable blocks with cyclic outer image of order prime to $p$. Its [extension count](mrr73/MRRDefect.lean#L138) covers the cyclic prime-to-$p$ case of Conjecture 7.3.

Our research target is [Martínez–Rizo–Rossi, Conjecture 4.1](https://arxiv.org/pdf/2311.05536#page=16). For every normal inclusion $G \trianglelefteq A$, seek an $A$-equivariant bijection from irreducible Brauer characters to weight classes satisfying the block isomorphism condition on the associated modular character triples. This remains unproved here.

1. Formalise the triple relation and its block induction tests for all intermediate groups.
2. Test whether the cyclic matching can satisfy these conditions simultaneously. The current proof compares counts at each intermediate group and leaves this compatibility open.
3. Address general stabilizers, including noncyclic actions and quotients of order divisible by $p$. Cyclic fixed-point data alone cannot determine arbitrary group actions.

A complete result must verify the triple condition for every matched pair. The published numerical and cyclic statements remain separate verification targets.
