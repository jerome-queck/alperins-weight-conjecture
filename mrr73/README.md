# The cyclic prime-to-p case of Martínez–Rizo–Rossi 7.3

[Main theorem](MRRDefect.lean#L138) · [Elaborated statement and definitions](statement.txt) · [Replay record](verification.txt) · [Paper, §7](https://arxiv.org/pdf/2311.05536#page=37)

## Claim

Let $G$ be normal in the finite group $\Gamma$, with $A=\Gamma/G$ cyclic and $p\nmid |A|$. For every block $B$ of $G$,

$$
 |\operatorname{EBr}(\Gamma\mid B)|
 = \sum_{[Q]} |\operatorname{EBr}(N_\Gamma(Q)\mid
       \operatorname{dz}^{\circ}(B_Q))|.
$$

The sum takes one representative per ambient conjugacy class of radical $p$-subgroups satisfying $\Gamma=G N_\Gamma(Q)$. The extension may be nonsplit. The block need not be invariant. The order of $G$ may share prime factors with the index.

The declaration is `AWC.Cyclic.Over.normal_mrr73`. Its group names are L for G and H for Γ. It works for any algebraically closed k of characteristic p and algebraically closed F of characteristic zero in the same universe, and any reduction σ of the integral closure of ℤ in F to k. The base library proves [existence of σ](https://github.com/jerome-queck/alperins-weight-conjecture/blob/9f957acd79ca2a736ae2d26ee9d75ca6bb8dcd44/lean/Block/ReductionPlace.lean#L18). Take F = ℂ for complex values. One common lift of roots of unity of order dividing the prime-to-p part of |Γ| is used throughout.

## Statement audit

| Paper object | Lean interpretation | Check |
|---|---|---|
| Irreducible Brauer characters | [value](MRRCharacters.lean#L15) gives a function on p-regular elements from an irreducible representation. | [character_count](MRRCharacters.lean#L55) uses linear independence to preclude collisions. |
| EBr | [characterExtensions](MRRCharacters.lean#L23) selects upstairs functions whose pointwise restriction belongs to the given set. | [extension_iff](MRRCharacters.lean#L36) uses semisimplicity on a normal subgroup and Brauer-character recognition to recover an isomorphism on restriction. |
| B_Q | [BQ](MRRLocal.lean) requires an actual normalizer block containing the character and inducing B via Tau Ceti's IsInducedBlock. | bq_iff identifies it with the projected block test on inflated projective simples. |
| dz° | [zeroBlocks and dzCircle](MRRDefect.lean#L94) use a block with trivial defect group on the quotient and inflate the resulting functions. | projective_defect proves the equivalence with projectivity. zero_eq also identifies the same set by reduced central characters of ordinary irreducibles of full p-part degree. |
| Radical and covering conditions | [Eligible](MRRCount.lean#L12) tests $O_p(N_G(Q))=Q$ and the product condition. | covers_iff proves surjectivity of the normalizer projection. |
| Ambient orbit representatives | [Index](MRRTheorem.lean) takes eligible representatives of G-orbits. | [orbit_iff](MRRTheorem.lean#L56) proves that global and ambient conjugacy coincide on these orbits. If $h=gn$ with $n$ normalizing Q, the conjugate by h is the conjugate by g. |
| Sum | [total](CyclicDouble.lean) uses a finite sum over the indicated subtype. | fixedDecomp gives a bijection with a dependent sum. No weight with full stabilizer is lost. |

The primary formulation of dz° follows [§4 of the paper](https://arxiv.org/pdf/2311.05536#page=15) directly. The extra ordinary-character comparison concerns common block membership. We do not assert a separate pointwise theorem identifying every ordinary defect-zero character on regular elements with its modular reduction. That theorem is unnecessary for this definition.

## Proof

1. Let X and Y be the simple and weight class sets selected by B. For invariant B, [cyclic equivariance](CyclicEquivariance.lean) identifies them as A-sets. This step invokes the established numerical blockwise theorem on the inverse images of subgroups of A. [The moment calculation](CyclicCounting.lean) equates the two sums of squared stabilizer sizes. [Mark inversion](CyclicMarks.lean) recovers all orbit multiplicities.
2. For arbitrary B, an ambient fixed class on either side determines a unique block. Conjugating it forces B to be invariant. Thus [fixed_count](MRRFixed.lean) gives $|X^A|=|Y^A|$ even for a moving block, where both sides are zero.
3. [ebr_card](MRRExt.lean) proves that each invariant downstairs irreducible contributes exactly $|A|$ extensions. The cyclic inertia calculation supplies the number of upstairs classes above it. [fixed_restrict](CyclicExtension.lean) proves that each such class actually restricts irreducibly. Conversely an extension is invariant on restriction and has a unique downstairs class. The left side is therefore $|A||X^A|$.
4. A fixed weight forces its subgroup orbit to be invariant and Q to be radical. The [local stabilizer calculation](CyclicInertia.lean) corrects a conjugator by G and identifies its image with the inertia image in the normalizer. [infl_image](MRRLocal.lean) transports that identity through inflation. The normalizer quotient for an eligible Q is A, so the same factor $|A|$ occurs in every summand. Summing gives $|A||Y^A|$.
5. [conjecture73](MRRTheorem.lean) assembles the module counts. [conjecture73_characters](MRRCharacters.lean) transfers them to functions. [normal_mrr73](MRRDefect.lean) uses the trivial defect group criterion and the literal normal subgroup inclusion.

## Difference from the inductive condition

[Conjecture 4.1](https://arxiv.org/pdf/2311.05536#page=16) asks for equivariance for arbitrary ambient groups together with block isomorphisms of the corresponding modular character triples. Those control compatible projective representations and block induction over intermediate groups. This proof applies numerical equalities at intermediate groups without constructing those compatible correspondences. Proposition 7.5 in the paper goes from 4.1 to 7.3. This proof reaches the indicated special case of 7.3 without assuming 4.1.

There is a close counting precedent in [Brough–Ruhstorfer, Lemma 4.1](https://arxiv.org/pdf/2108.05637) for McKay. The present deduction uses numerical BAW as proved in the base project following the [OpenAI preprint](https://github.com/openai/math/tree/main/preprints/The-Blockwise-Alperin-Weight-Conjecture-September-23-2026). No priority claim is made.

## Reproduction

Use the [reader edition at 9f957acd](https://github.com/jerome-queck/alperins-weight-conjecture/tree/9f957acd79ca2a736ae2d26ee9d75ca6bb8dcd44/lean), Lean 4.37.1, its pinned Mathlib and Tau Ceti revisions, and Python 3. From the reader edition's lean directory, run the following commands.

```bash
src="$(cd ../mrr73 && pwd)"
export LEAN_NUM_THREADS=2
lake exe cache get
lake build AWC Mathlib $(awk '/^import TauCeti\./ {print $2}' "$src"/*.lean | sort -u)
bash "$src/verify.sh" "$PWD" "$(mktemp -d)/mrr-replay"
```

The recorded build used the development checkout with matching reader sources. The script compiles each added file into a fresh directory, rejects warnings, exports named theorem bodies and their dependencies, inspects the axiom set, runs the Nanoda negative and positive controls and invokes Lean's empty-kernel replay on the same file. The generated proof stream is large and is omitted from the archive. The record redacts machine-specific paths. The review commands in Review.lean.txt print the statement for inspection after compilation.

CyclicInduction adapts Tau Ceti's Clifford correspondence to invertible index. Attribution is retained. See the accompanying [license](LICENSE) and [pinned source](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/RepresentationTheory/Induction/Clifford/Correspondence.lean).
