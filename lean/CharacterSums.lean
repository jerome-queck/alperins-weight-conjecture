import AWC.Results

/-!
# Testing ordinary weight induction on class sums

Fix one simple module in the given block. On each conjugacy class C
compare its central character with the sum of the ordinary character
over C ∩ N(Q), divided by its degree in characteristic zero and then
reduced modulo p. Import only the public proof.
-/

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
def ratio (C : ConjClasses G) : F :=
  let _ := Fintype.ofFinite (N W.1.val)
  (∑ n : N W.1.val, if ConjClasses.mk n.val = C then W.2.val (π W.1.val n) else 0) /
    W.2.val 1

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
  unfold ratio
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

theorem ratio_integral (C : ConjClasses G) :
    ∃ z : Integers F, (z : F) = ratio W C ∧ σ z = inducedValue σ W (fromInt k (classSum C)) := by
  have hc := cut_central (N W.1.val) (classSum_central C)
  let T := inflate (π W.1.val) (QuotientGroup.mk'_surjective _) (ordinaryClass W.2)
  obtain ⟨z,hz⟩ := scalar_exists T hc
  refine ⟨z, trace_formula W C z hz, ?_⟩
  obtain ⟨Y,hy⟩ := (correspondence (G := Local W.1.val) p σ).surjective W.2
  have m := ((matches_iff σ Y _).mpr hy).inflate (π W.1.val) (QuotientGroup.mk'_surjective _)
  have e := m _ hc z hz
  have e' := m.action (cut_central (N W.1.val)
    (map_central (Int.castRingHom k) (classSum_central C)))
  have f : fromInt k (cut (N W.1.val) (classSum C)) =
      cut (N W.1.val) (fromInt k (classSum C)) := by
    ext n
    simp only [fromInt, coeff_mapRingHom, cut_coeff]
  rw [f] at e
  exact smul_left_injective k (one_ne_zero :
    (1 : Module.End k (M (inflate (π W.1.val) (QuotientGroup.mk'_surjective _) Y.val))) ≠ 0)
    (e.symm.trans e')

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

#print axioms CharacterSums.ratio_integral
#print axioms CharacterSums.class_test
#print axioms CharacterSums.ordinary_block_count

end CharacterSums
