import CyclicTheorem
noncomputable section
namespace AWC.Cyclic
open Subgroup MulAction Function Block
open scoped MonoidAlgebra
universe u
variable {p : ℕ} {G H A k : Type u} [Group G] [Group H] [Group A] [Field k]
variable [Finite H] [IsCyclic A] [Fact p.Prime]

/-- A cyclic subgroup of prime-to-p order mapping onto the quotient.
Its intersection with the kernel may be nontrivial. -/
theorem cyclic_cover (π : H →* A) (hs : Surjective π) (hp : ¬ p ∣ Nat.card A) :
    ∃ C : Subgroup H, IsCyclic C ∧ ¬ p ∣ Nat.card C ∧ Surjective (π.comp C.subtype) := by
  obtain ⟨a,ha⟩ := IsCyclic.exists_zpow_surjective (G := A)
  obtain ⟨h,rfl⟩ := hs a
  have pp := Fact.out (p := p.Prime)
  obtain ⟨r,n,hn,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos h).ne' p pp.ne_one
  let C := zpowers (h ^ (p ^ r))
  refine ⟨C,inferInstance,?_,?_⟩
  · have hpr := pow_ne_zero r pp.ne_zero
    rw [Nat.card_zpowers,orderOf_pow_of_dvd hpr (show p ^ r ∣ orderOf h from ⟨n,he⟩),he,
      Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hpr)]
    exact hn
  · have hc := (pp.coprime_iff_not_dvd.mpr hp).pow_left r
    obtain ⟨m,hm⟩ := exists_pow_eq_self_of_coprime (hc.of_dvd_right (orderOf_dvd_natCard (π h)))
    intro y
    obtain ⟨z,rfl⟩ := ha y
    let c : C := ⟨_,mem_zpowers (h ^ (p ^ r))⟩
    refine ⟨(c ^ m) ^ z,?_⟩
    change π (((h ^ (p ^ r)) ^ m) ^ z) = (π h) ^ z
    rw [map_zpow,map_pow,map_pow,hm]

variable [Finite G] [CharP k p] [IsAlgClosed k]

/-- The acting group need only be cyclic of prime-to-p order modulo
automorphisms acting by inner conjugation. -/
theorem outer_equivariant (α : H →* MulAut G) (π : H →* A) (hs : Surjective π)
    (inner : ∀ h : H, π h = 1 → ∃ g, α h = MulAut.conj g)
    (hp : ¬ p ∣ Nat.card A) {b : k[G]} (hc : Central b) (hi : IsIdempotentElem b)
    (stable : ∀ h, push (α h).toMonoidHom b = b) :
    letI := selectedSimpleAction α stable
    letI := selectedWeightAction (p := p) α hc stable
    ∃ f : {x : SimpleClass k G // Selected b x} ≃ WeightClasses p hc,
      ∀ (h : H) x, f (h • x) = h • f x := by
  obtain ⟨C,hC,hpC,onto⟩ := cyclic_cover π hs hp
  let := selectedSimpleAction α stable
  let := selectedWeightAction (p := p) α hc stable
  obtain ⟨f,hf⟩ := action_equivariant (α.comp C.subtype) hpC hc hi (fun c => stable c.val)
  refine ⟨f,fun h x => ?_⟩
  obtain ⟨c,ht⟩ := onto (π h)
  change π c.val = π h at ht
  let d := h * c.val⁻¹
  obtain ⟨g,hg⟩ := inner d⁻¹ (by simp [d,ht])
  have hX (x : {x : SimpleClass k G // Selected b x}) : d • x = x := by
    apply Subtype.ext
    change simplePull (α d⁻¹) x.val = x.val
    rw [hg,simplePull_inner]
  have hY (y : WeightClasses p hc) : d • y = y := by
    apply Subtype.ext
    change preWeight (α d⁻¹) y.val = y.val
    rw [hg,preWeight_inner]
  rw [show h = d * c.val by simp [d],mul_smul d c.val x,mul_smul d c.val (f x),hX,hY]
  exact hf c x
end AWC.Cyclic
#print axioms AWC.Cyclic.outer_equivariant
