module

public import AWC.RestrictMotion

/-! # The quotient over the descended constants and its symmetry -/

@[expose] public section
noncomputable section
namespace AWC.Arithmetic
open Function Subgroup AWC.Curve
variable {B U : Type} [Field B] [Field U] [Algebra B U]
    {θ : B ≃+* B} {τ : U ≃+* U} {p b j : ℕ}
variable {K : Type} [Field K] [Algebra K B] [Algebra K U] [IsScalarTower K B U]
    {β : K ≃+* K} {G : Type*} [Group G]
open IntermediateField Module
variable {M : Subgroup Gal(U/B)} {R : Type} [Field R] [Algebra K R] [Algebra R U]
    [IsScalarTower K R U]
variable {E : Type} [Field E] [Algebra B E] [Algebra E U] [IsScalarTower B E U]
    [Algebra R E] [IsScalarTower R E U]
    {φ : geometric K B U →* G} {ψ : Gal(U/E) →* G}

abbrev forget (B E U : Type) [Field B] [Field E] [Field U]
    [Algebra B E] [Algebra E U] [Algebra B U] [IsScalarTower B E U] :
    Gal(U/E) →* Gal(U/B) := AlgEquiv.restrictScalarsHom B

theorem forget_inj : Injective (forget B E U) :=
  fun _ _ h => AlgEquiv.ext fun z => DFunLike.congr_fun h z

theorem forget_range {f : Gal(U/B)} :
    f ∈ (forget B E U).range ↔ ∀ x : E, f (algebraMap E U x) = algebraMap E U x := by
  constructor
  · rintro ⟨g,rfl⟩
    exact g.commutes
  intro h
  exact ⟨{f.toRingEquiv with commutes' := h},rfl⟩

def Generated (B R E U : Type) [Field B] [Field R] [Field E] [Field U]
    [Algebra B U] [Algebra R U] [Algebra E U] : Prop :=
  ∀ f : Gal(U/B), (∀ r : R, f (algebraMap R U r) = algebraMap R U r) →
    ∀ e : E, f (algebraMap E U e) = algebraMap E U e

omit [Algebra K R] [IsScalarTower K R U] in
theorem Constants.full [FiniteDimensional K (algebraicClosure K U)] (a : Constants M K R)
    (h : Generated B R E U) : (forget B E U).range = geometric K B U ⊔ M := by
  ext g
  rw [forget_range,← a.fixed_iff]
  exact ⟨fun he r => by rw [IsScalarTower.algebraMap_apply R E U,he],h g⟩

theorem index_forget [FiniteDimensional B U] [IsGalois B U] [FiniteDimensional E U]
    [IsGalois E U] [FiniteDimensional B E] : (forget B E U).range.index = finrank B E := by
  apply Nat.eq_of_mul_eq_mul_right (finrank_pos (R:=E) (M:=U))
  rw [finrank_mul_finrank,← IsGalois.card_aut_eq_finrank E U,
    ← IsGalois.card_aut_eq_finrank B U,Nat.card_congr
      (MonoidHom.ofInjective (forget_inj (B:=B) (E:=E) (U:=U))).toEquiv]
  exact index_mul_card _

theorem Enlarges.preserves
    (d : Enlarges (forget B E U) M φ ψ) {h : Extends τ θ} {ht : Extends τ β}
    (hc : Chosen p M φ h ht) {ρ : E ≃+* E} (hr : Extends τ ρ) :
    Preserves hr ψ.ker := by
  intro f
  obtain ⟨x,m,hx⟩ := decompose d.full f
  have he : forget B E U (overConj hr f) =
      (geomConj h ht x).val * overConj h m.val := by
    change overConj h (forget B E U f) = _
    rw [hx,geomConj_val]
    apply AlgEquiv.ext
    intro z
    rw [AlgEquiv.mul_apply,overConj_apply,overConj_apply,overConj_apply,
      AlgEquiv.mul_apply,τ.symm_apply_apply]
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,d.agrees f x m hx,
    d.agrees _ _ ⟨_,(hc.normalizes _).mp m.property⟩ he,hc.fixes]

end AWC.Arithmetic
