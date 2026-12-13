module

public import AWC.LiftAction

/-! # A small orbit gives a semilinear symmetry normalizing the descent group -/

@[expose] public section
noncomputable section
namespace AWC.Arithmetic
open Function Subgroup AWC.Curve
variable {B U : Type} [Field B] [Field U] [Algebra B U]
    {θ : B ≃+* B} {τ : U ≃+* U} {p b j : ℕ}
variable {K : Type} [Field K] [Algebra K B] [Algebra K U] [IsScalarTower K B U]
    {β : K ≃+* K} {G : Type*} [Group G]
variable {P : (geometric K B U →* G) → Prop}

open LiftGroup

theorem over_conj_incl (g : liftGroup θ U) {θ' : B ≃+* B} (h : Extends (top θ U g) θ')
    (f : Gal(U/B)) : incl θ U (overConj h f) = g * incl θ U f * g⁻¹ := by
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · exact RingEquiv.ext fun _ => rfl
  change (1 : zpowers θ) = proj θ U g * 1 * (proj θ U g)⁻¹
  simp

structure Chosen (p : ℕ) (M : Subgroup Gal(U/B)) (φ : geometric K B U →* G)
    (h : Extends τ θ) (ht : Extends τ β) : Prop where
  p_group : IsPGroup p M
  stable : Invariant φ M
  normalizes : ∀ f : Gal(U/B), f ∈ M ↔ overConj h f ∈ M
  fixes : ∀ z, φ (geomConj h ht z) = φ z

variable [FiniteDimensional B U] [Fact p.Prime]

theorem Stable.select (s : Stable θ β P) (he : Extends θ β) (hf : IsOfFinOrder θ)
    (hτ : Extends τ θ) [Finite (Subtype P)] (hd : ¬ p^b ∣ Nat.card (Subtype P)) :
    ∃ (φ : geometric K B U →* G) (M : Subgroup Gal(U/B)) (j : ℕ) (η : U ≃+* U)
        (h : Extends η (θ^j)),
      P φ ∧ Chosen p M φ h (h.trans (he.pow _)) ∧ ¬ p^b ∣ j*M.index := by
  let _ := LiftGroup.finite (U:=U) hf
  let _ := s.action he hf
  obtain ⟨φ,H,hp,hH,hh⟩ := small_stabilizer (liftGroup θ U) hd
  obtain ⟨j,g,hg,ht,hj⟩ := LiftGroup.select hτ hf hh
  refine ⟨φ.val,H.comap (incl θ U),j,_,ht,φ.property,
    ⟨hp.comap_of_injective _ incl_inj,?_,?_,?_⟩,hj⟩
  · intro f hfm z
    exact s.fixes he hf (g:=incl θ U f) (x:=φ) (hH hfm) z (MulAut.conjNormal f z)
      (fun _ => rfl)
  · intro f
    rw [mem_comap,mem_comap,over_conj_incl]
    exact (mem_normalizer_iff.mp (H.le_normalizer hg)) _
  · intro z
    exact s.fixes he hf (x:=φ) (hH hg) z _ (fun _ => rfl)

end AWC.Arithmetic
