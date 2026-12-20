-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.Results

/-!
# Testing ordinary weight induction on class sums

Fix one simple module in the given block. On each conjugacy class C
compare its central character with the sum of the ordinary character
over C ∩ N(Q), divided by its degree in characteristic zero and then
reduced modulo p. Import only the public proof.
-/

@[expose] public section
open AWC AWC.Ordinary AWC.Block AWC.Block.Character MonoidAlgebra
open scoped MonoidAlgebra Classical
noncomputable section
namespace CharacterSums

universe u
variable {p : ℕ} [Fact p.Prime] {k F G : Type u}
  [Field k] [IsAlgClosed k] [CharP k p] [Field F] [IsAlgClosed F]
  [CharZero F] [Group G] [Finite G]
  (σ : Integers F →+* k) (W : Ordinary.Pair p F G)

/-- Normalized sum of the given character over the intersection of C with
the normalizer. All division takes place before reduction modulo p. -/
abbrev ratio := classRatio W.1.val W.2.val

/-- The scalar formula needs no choice of a lift of any modular character. -/
def characterTest (X : SimpleClass k G) : Prop :=
  ∀ C : ConjClasses G, ∃ z : Integers F, (z : F) = ratio W C ∧
    act X (fromInt k (classSum C)) = σ z • 1

omit [IsAlgClosed k] [CharP k p] in
private theorem trace_formula (C : ConjClasses G) (z : Integers F)
    (e : act (inflate (π W.1.val) (QuotientGroup.mk'_surjective _) (ordinaryClass W.2))
      (fromInt F (cut (N W.1.val) (classSum C))) = (z : F) • 1) :
    (z : F) = ratio W C := by
  let _ := Fintype.ofFinite (N W.1.val)
  let T := inflate (π W.1.val) (QuotientGroup.mk'_surjective _) (ordinaryClass W.2)
  have ht : character T = W.2.val ∘ π W.1.val := by
    unfold T
    rw [character_inflate, ordinaryClass_char]
  have hd : W.2.val 1 = (degree T : F) := by
    simpa [ht] using character_one T
  have hn : W.2.val 1 ≠ 0 := by
    rw [hd]
    exact Nat.cast_ne_zero.mpr (degree_pos T).ne'
  unfold ratio classRatio
  apply (eq_div_iff hn).mpr
  let a := fromInt F (cut (N W.1.val) (classSum C))
  have hs : traces a T = (z : F) * W.2.val 1 := by
    rw [traces_apply, e, map_smul, LinearMap.trace_one, smul_eq_mul, hd]
    rfl
  rw [← hs, ← expansion a, map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro n _
  rw [map_smul, Pi.smul_apply, trace_character, ht]
  simp [a, fromInt, classSum, ite_mul]

omit [IsAlgClosed k] [CharP k p] in
theorem ratio_integral (C : ConjClasses G) :
    ∃ z : Integers F, (z : F) = ratio W C ∧ σ z = inducedValue σ W (fromInt k (classSum C)) := by
  have hc := cut_central (N W.1.val) (classSum_central C)
  let T := inflate (π W.1.val) (QuotientGroup.mk'_surjective _) (ordinaryClass W.2)
  obtain ⟨z,hz⟩ := scalar_exists T hc
  refine ⟨z, trace_formula W C z hz, ?_⟩
  have e := residue_integral σ T (map_central (Int.castRingHom (Integers F)) hc)
    z (by rw [map_cast]; exact hz)
  rw [map_cast,fromInt,cut_map] at e
  exact e.symm

private def inducedLinear : k[G] →ₗ[k] k where
  toFun := inducedValue σ W
  map_add' a b := by
    simp [inducedValue, residue, add_mul, Finset.sum_add_distrib]
  map_smul' r a := by
    simp [inducedValue, residue, Finset.mul_sum, mul_assoc]

variable {B : k[G]} (h : IsBlock B) {X : SimpleClass k G}

include h in
theorem class_test (hx : Selected B X) :
    characterTest σ W X ↔ Induces σ B W := by
  constructor
  · intro t
    apply (assigned_iff_induces σ h W).mp
    change inducedValue σ W B = 1
    let _ := Fintype.ofFinite (ConjClasses G)
    have e : act X B = inducedLinear σ W B • 1 := by
      rw [← central_expansion h.central, map_sum, map_sum, Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro C _
      obtain ⟨r,hr,u⟩ := t C
      obtain ⟨z,hz,v⟩ := ratio_integral σ W C
      have eq : r = z := Subtype.ext (hr.trans hz.symm)
      rw [map_smul, map_smul, u, eq, v, smul_eq_mul, mul_smul]
      rfl
    exact smul_left_injective k (one_ne_zero : (1 : Module.End k (M X)) ≠ 0)
      (e.symm.trans ((show act X B = 1 from hx).trans (one_smul k _).symm))
  · intro m C
    obtain ⟨z,hz,v⟩ := ratio_integral σ W C
    refine ⟨z,hz,?_⟩
    rw [v]
    exact m _ (map_central (Int.castRingHom k) (classSum_central C)) X hx

include h in
/-- The module X may be any one of the simple modules of the block. -/
theorem ordinary_block_count (hx : Selected B X) :
    Nat.card {Y : SimpleClass k G // act Y B = 1} =
    Nat.card {c : Ordinary.Classes p F G //
      ∀ V : Ordinary.Pair p F G, Quotient.mk _ V = c → characterTest σ V X} := by
  refine (blockwise_alperin_weight_induction p k F G σ B h).trans (Nat.card_congr ?_)
  apply (Equiv.refl _).subtypeEquiv
  intro c
  exact ⟨fun m V e => (class_test σ V h hx).mpr (m V e),
         fun m V e => (class_test σ V h hx).mp (m V e)⟩

omit [IsAlgClosed k] [CharP k p] in
private theorem sum_eq (C : ConjClasses G) : classElement k C = fromInt k (classSum C) := by
  let _ := Fintype.ofFinite G
  rw [classElement, ← expansion (fromInt k (classSum C))]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases h : ConjClasses.mk g = C <;> simp [h, fromInt, classSum]

omit [IsAlgClosed k] [CharP k p] [Finite G] in
theorem scalar_cls (S : Irrep k G) (a : k[G]) (r : k) :
    act S.cls a = r • 1 ↔ S.ρ.asAlgebraHom a = r • 1 := by
  have hs := selected_cls (a - r • (1 : k[G]) + 1) S
  simp only [Selected, map_add, map_sub, map_smul, map_one, add_eq_right,
    sub_eq_zero] at hs
  exact hs

include h in
/-- The explicit class test on every irreducible in B agrees with block induction. -/
theorem inBlock_iff :
    inBlock σ B W.1.val W.2.val ↔ Induces σ B W := by
  have e (S : Irrep k G) :
      characterTest σ W S.cls ↔ ∀ C : ConjClasses G, ∃ z : Integers F, (z : F) = ratio W C ∧
        S.ρ.asAlgebraHom (classElement k C) = σ z • 1 := by
    simp only [characterTest, scalar_cls, sum_eq]
  constructor
  · intro t
    obtain ⟨X, hX⟩ := h.simple
    have hx : Selected B X.out.cls := by rwa [show X.out.cls = X from Quotient.out_eq X]
    exact (class_test σ W h hx).mp ((e X.out).mpr (t X.out ((selected_cls _ _).mp hx)))
  · intro m S hS
    exact (e S).mp ((class_test σ W h ((selected_cls _ _).mpr hS)).mpr m)

include h in
/-- Passing to one representative per subgroup orbit counts every pair class once. -/
theorem local_count :
    Nat.card (BrauerValues p σ B) = Nat.card (LocalWeights p σ B) := by
  rw [show BrauerValues p σ B = IBr p σ B from Set.ext fun f => (mem_IBr_iff p σ B f).symm,
    ← Nat.card_congr (brauerEquiv p σ B)]
  refine (blockwise_alperin_weight_characters p k F G σ B h).trans (Nat.card_congr ?_)
  symm
  apply (Ordinary.orbitEquiv p F G).subtypeEquiv
  rintro ⟨o, χ⟩
  let V : Ordinary.Pair p F G := ⟨o.out, χ⟩
  change (_ ∧ inBlock σ B V.1.val V.2.val) ↔ assigned σ h.central (Quotient.mk _ V)
  rw [weight_induction σ h V, inBlock_iff σ V h, and_iff_right (radical_normalizer σ V)]

end CharacterSums

namespace AWC
open Block.Character

/-- Alperin's blockwise weight conjecture with ordinary complex characters. -/
theorem blockwise_alperin_weight_character_sum (p : ℕ) [Fact p.Prime]
    (k : Type) [Field k] [CharP k p] [IsAlgClosed k] :
    Nonempty (Integers ℂ →+* k) ∧
    ∀ (σ : Integers ℂ →+* k) (G : Type) [Group G] [Finite G] (B : k[G]),
      Block.IsBlock B →
        0 < Nat.card (BrauerValues p σ B) ∧
        Nat.card (BrauerValues p σ B) = Nat.card (LocalWeights p σ B) := by
  refine ⟨reduction_exists ℂ k, fun σ G _ _ B h => ?_⟩
  refine ⟨?_, CharacterSums.local_count (p := p) σ h⟩
  rw [show BrauerValues p σ B = IBr p σ B from Set.ext fun f =>
    (mem_IBr_iff p σ B f).symm]
  exact brauer_count_pos p σ B h

end AWC

#print axioms CharacterSums.ratio_integral
#print axioms CharacterSums.class_test
#print axioms CharacterSums.ordinary_block_count
#print axioms CharacterSums.inBlock_iff
#print axioms CharacterSums.local_count
#print axioms AWC.blockwise_alperin_weight_character_sum
