# From a character count to ordered tuples

[Main paper](../alperins-weight-conjecture.pdf) · [Guide by section](../CONTENTS.md) · [Statements in Lean](../lean/Audit.lean)

## Reading the statement

Fix a prime, an algebraically closed field of that characteristic and one reduction of the algebraic integers. [The theorem](../lean/CharacterSums.lean) proves that a reduction exists and gives the equality for **every** choice. Both sides use the same choice for every group and block.

- **Global side.** For a simple module in the block, sum the lifted eigenvalues of each $p$-regular element with multiplicities. [These functions](../lean/Block/BrauerFunctions.lean) distinguish the simple classes.
- **Local side.** Take one representative $Q$ per conjugacy class of radical $p$-subgroups. Count irreducible ordinary characters of $N_G(Q)/Q$ of defect zero that pass the block test. Conjugation inside the normalizer gives no further identifications.
- **Block test.** For each class $C$ of $G$, sum the inflated character over $C\cap N_G(Q)$, divide by its degree in characteristic zero, then reduce. The quotient is integral even when the degree is divisible by $p$. The [normalizer theorem](../lean/Block/NormalizerBlock.lean) relates this test to block induction.

**A direct comparison.** [OpenAI’s Lean file](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/RepresentationTheory/AlperinWeights/Brauer.lean#L530-L551) defines `l` and `W`. [CompareOpenAI](../lean/CompareOpenAI.lean) proves the equality for those definitions. It identifies the two ways to quotient by conjugation, compares the degree tests, and proves that testing all central elements is equivalent to testing class sums. The general theorem then applies to the reduction chosen in that file.

Compare [Alperin’s original question](https://doi.org/10.1090/pspum/047.1/933373), [Kessar and Malle, Conjecture 2.7](https://agag-malle.math.rptu.de/~malle/download/standrews.pdf#page=5) and [Malle, Conjecture 4.1](https://agag-malle.math.rptu.de/~malle/download/locglob.pdf#page=11). The result is numerical. An equivariant correspondence requires additional information.

## Where the arguments come from

The main strategy follows [OpenAI, The Blockwise Alperin Weight Conjecture](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/The-Blockwise-Alperin-Weight-Conjecture-September-23-2026/paper.pdf), especially Theorems 1.1 and 3.1 and §§3–7. The [RPTU reading programme](https://math.rptu.de/fileadmin/AG_Algebra_Geometrie_und_Computeralgebra/Abstracts/Abstract_Salati_Malle_WiSe_26-27_Obeseminar_AWC.pdf) highlights the passage from the tuple theorem to the algebraic reduction. We made that implication separately checkable.

| Ingredient | Sources and implementation |
| --- | --- |
| Defect zero and the cocenter | [Tsushima](https://doi.org/10.1017/S0027763000014549) and [Robinson](https://msp.org/ant/2011/5-8/ant-v5-n8-p04-s.pdf) give background on detection by group algebra elements. See [transfer](../lean/AWC/TransferScalar.lean) and [the section formula](../lean/Block/Rank.lean). |
| Brauer correspondence | [Webb, Theorems 9.3.6 and 12.6.4](https://www-users.cse.umn.edu/~webb/RepBook/RepBookLatex.pdf) gives the simple module count and the correspondence. The [normalizer bounds](../lean/Block/Defect.lean) include Alperin’s Consequences 1–2, recalled by [Hung, Sambale and Tiep, §3](https://www.iazd.uni-hannover.de/fileadmin/iazd/sambale/pdfs/HST.pdf). |
| Alternating counts | [Knörr and Robinson](https://doi.org/10.1112/jlms/s2-39.1.48) and [Thévenaz and Webb](https://www.numdam.org/book-part/AST_1990__181-182__263_0/) provide the background for [subgroup cancellation](../lean/Block/Cancellation.lean). |
| Elliptic covers | OpenAI credits [Chen’s work on Nielsen equivalence](https://arxiv.org/abs/2011.12940) as motivation. The [first companion](../preprints/generating-tuples/) constructs the covers. The [second](../preprints/weighted-covers/) keeps track of orientation and weights. |
| Formal infrastructure | [Mathlib and TauCeti](../lean/README.md#dependencies) supply substantial results, including the independence of Brauer characters and the analytic and algebraic theory used for curves. Each paper cites the sources for its steps. |

## What changed on 20 December 2026?

**One block argument.** The global theorem now sets the central idempotent equal to one. The old global count alone could not identify the block of an ordinary weight. [Character orthogonality](../lean/Block/Residue.lean) and [transfer](../lean/Block/Correspondence.lean) give a direct correspondence preserving reduced central characters.

**A consequence for blocks.** If $b$ is the Brauer correspondent of $B$ in its defect group normalizer, then $l(b)\le l(B)$. The local count is the contribution from weights whose subgroup is conjugate to the defect group. For abelian defect groups every contributing weight has this property, giving equality. [The statement](../lean/BlockCounts.lean) also specifies $b$ uniquely.

**A smaller analytic argument.** [Bounded holomorphic cocycles](../lean/AWC/BoundedCocycles.lean) on nested charts replace a separate construction using square-integrable functions. Restriction to a smaller chart is compact. A finite-dimensional obstruction then suffices to [construct a meromorphic function with a single pole](../lean/AWC/PrescribedPole.lean).

**A shorter period argument.** On the reduced curve, the same orbit calculation applies to the canonical divisor and to the points over the marks. Their degrees are both divisible by the period bound. Comparing their sum with the characteristic-zero count [removes a factor of two](../lean/AWC/FaithfulResidue.lean) from the required period. See [§§7–9 of the generating-tuples paper](../preprints/generating-tuples/generating-tuples.pdf).

**How many labels can be lost?** [TauCeti’s degree formula](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/FieldTheory/IntermediateField/LinearDisjoint.lean#L332-L356) separates the extension of constants from the choice of coordinate. Only the inseparable degree can cost labels. The quadratic step is separable even when $p=2$.

For a cover of degree $d$, the [tower calculation](../lean/AWC/MarkedMap.lean) allows at most $\max(b-1,0)+v_p(d)$ omitted labels. The [threshold](../lean/AWC/PlaceCycles.lean) decreases or stays the same when $d$ is replaced by a divisor. This is why [one marked curve](../lean/AWC/RigidFamily.lean) suffices for every subgroup of $G$.

**One bound for both tuple counts.** [The descent argument](../lean/Block/Divisibility.lean) gives divisibility by $p^b|G|_p$ for the ordered count when $O_p(G)=1$. Each coefficient of an integral polynomial counts tuples with a prescribed multiset of classes. The extra factor $|G|_p$ covers the $p$-part of the orbit size $|G:Z(G)|$. Hence the same threshold works modulo $p^b$ after dividing. In the other direction, [the algebraic reduction](../lean/Block/TupleReduction.lean) takes uniform divisibility of orbit counts as its sole additional hypothesis at a fixed prime. This file has no dependency on the geometric proof.

**Tests outside Lean.** The [GAP examples](../examples.g) use two block tests for each of 437 weights. One compares the reduced class sums. The other constructs each block idempotent from the ordinary character table, restricts to the normalizer and adds the coefficients in each coset of $Q$. They agree in all 85 group–prime cases. The script also checks the support of the Brauer map against containment in a conjugate of the defect group.

For all 369 blocks the rank on regular classes agrees with the number of columns meeting the block in the decomposition matrix. All 361 blocks with abelian defect give equality with their correspondents. Five of the other eight give strict inequality, including a block of $S_4$ at $p=2$ with $l(B)=2$ and $l(b)=1$.

For $p=2$, transpositions in $S_3$ give 16 generating orbits for two punctures and 160 for four. The general bound guarantees even counts for $2^s$ punctures when $s\ge5$, starting at $32$. Here the exact formula $2(3^{2^s}-1)$ already gives an even count for $s\ge1$. At $p=3$, the nontrivial normal $3$-subgroup invalidates the hypothesis. The counts for lengths 1, 3 and 9 are 3, 12 and 768, all nonzero modulo 9. See the [weighted paper, §6](../preprints/weighted-covers/weighted-covers.pdf).

## Related work checked on 20 December

These references concern related questions. None supplies a proof term or hypothesis to this project.

- For the Sylow normalizer bound, see [Malle, Navarro and Tiep, Theorem B](https://agag-malle.math.rptu.de/~malle/download/mnt2.pdf) at $p=2$ and [Feng, Theorem B](https://arxiv.org/abs/2609.32438) for $p>5$. [Feng, Martínez and Rossi, Theorem D](https://doi.org/10.1112/jlms.70470) gives the block inequality for $2$-blocks of maximal defect.
- [Baoyu Zhang](https://arxiv.org/abs/2609.24774v1) studies the inductive blockwise condition for types B and C and treats sporadic groups. The public Lean [application](https://github.com/BaoyuZhang747/ModularRep-Lean/blob/1623a626227f65670d035dbfa1170f07554ea2a8/ManuscriptIBAW/Main.lean#L42-L87) states deductions under [explicit inputs](https://github.com/BaoyuZhang747/ModularRep-Lean/blob/1623a626227f65670d035dbfa1170f07554ea2a8/SCOPE.md). This description applies only to that revision.
- [Geoffrey Robinson](https://arxiv.org/abs/2610.27988) studies related Green ring elements. [Xin Huang and Hanxiao Li](https://arxiv.org/abs/2611.05271v2) study dimension refinements for particular families.
- [A December preprint on Brauer’s $k(B)$ conjecture](https://hexagonmath.org/2612.00469v1) uses the numerical blockwise theorem in an application. The entry lists Shengmin Zhang as contributor and credits Baoyu Zhang for the AI-directed argument in its comments. This concerns a different conjecture.

[Earlier milestones and corrections](https://github.com/jerome-queck/alperins-weight-conjecture/blob/9888ffc4ac12a76c979466854d73fa9798ea3373/reasoning_traces/research-record.md) · [Current checks](../lean/README.md)
