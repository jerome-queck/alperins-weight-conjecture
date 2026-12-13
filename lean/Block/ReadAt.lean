module

public import Block.Frames

/-! # Reading a class function from any compatible lift -/

@[expose] public section
noncomputable section
namespace AWC.Block.Marked
open Function Module IntermediateField TauCeti Subgroup AWC.Arithmetic AWC.Curve
open scoped Classical
universe u
variable {K C B E U V : Type} [Field K] [Field C] [Field B] [Field E] [Field U] [Field V]
variable [Algebra B E] [Algebra B U] [Algebra B V] [Algebra E V] [Algebra U V]
    [IsScalarTower B E V] [IsScalarTower B U V]
    [Algebra K C] [Algebra K U] [Algebra K V] [Algebra C E] [Algebra C V]
    [IsScalarTower K C V] [IsScalarTower K U V] [IsScalarTower C E V] [IsAlgClosed C]
variable [FiniteDimensional B U] [IsGalois B U] [FiniteDimensional E V] [IsGalois E V]
variable [Algebra K B] [Algebra K E] [IsScalarTower K B E] [IsScalarTower K C E]
    [IsScalarTower K B U] [CharZero K] [Algebra.IsAlgebraic K C]
variable {m : ℕ} {z : K} {c : ℤ} {W : Place C V} {g : Gal(V/E)}
variable [Algebra.IsIntegral B E] [Algebra.IsIntegral U V]
    {T : Finset (Place K B)} {D : Finset (Place C E)}
    {L : Type} [Field L] [Algebra C L] [Algebra E L] [Algebra L V]
    [IsScalarTower C E L] [IsScalarTower C L V] [IsScalarTower E L V]
    [FiniteDimensional E L] [IsGalois E L] [FiniteDimensional L V] [IsGalois L V]
    {G R : Type u} [Group G] [CommRing R] {w : MonoidAlgebra R G}
    {φ : geometric K B U →* G} {ψ : Gal(L/E) →* G}

theorem read_at (hf : IsFunctionField C E)
    (he : constantCompositum B C E = ⊤) (hv : constantCompositum U C V = ⊤)
    (hm : m ≠ 0) (hz : orderOf (algebraMap K C z) = m) (hn : Nat.card G ∣ m)
    (hd : ∀ W : Place C E, W ∈ D ↔ W.restrict K B ∈ T)
    (hj : Set.BijOn (fun Q => Place.restrict K B Q) (D : Set (Place C E)) T)
    (hw : Central w) (hφ : ∀ g : Gal(V/E), φ (geometricEquiv (K:=K) he hv g) = ψ (res E L V g))
    {Y : Place C L} (hY : Y.restrict C E ∈ D) {x : Gal(L/E)}
    (hi : inertia E Y = zpowers x) (hx : Tuned Y x m (algebraMap K C z) c)
    {f : geometric K B U} (hb : Based m z c ((Y.restrict C E).restrict K B) f) :
    w.coeff (φ f) = w.coeff (ψ x) := by
  let _ := Algebra.charZero_of_charZero K C
  obtain ⟨P,hP,hf',hr⟩ := hb
  obtain ⟨W,rfl⟩ := Place.restrict_surjective (k:=K) (F:=U)
    (show IsFunctionField C V from hf.finite_extension) P
  rw [double_restrict (E:=E)] at hP
  have hW : W.restrict C E ∈ D := (hd _).mpr (hP.symm ▸ (hd _).mp hY)
  have hh : Y.restrict C E = (W.restrict C L).restrict C E := by
    rw [Place.restrict_restrict]
    exact hj.injOn hY hW hP.symm
  obtain ⟨a,ha⟩ := Place.exists_smul_eq_of_restrict_eq hh
  have hY' : inertia E (W.restrict C L) = zpowers (a*x*a⁻¹) := by
    rw [← ha,inertia_smul (show IsFunctionField C L from hf.finite_extension),hi,mapped_zpowers]
    rfl
  have hx' := hx.move a
  rw [ha] at hx'
  rw [← pull_inertia he hv] at hf'
  obtain ⟨b,hb,rfl⟩ := hf'
  have hr' := (response_pull he hv hb hm).mp hr
  change w.coeff (φ (geometricEquiv (K:=K) he hv b)) = _
  rw [hφ,identify hb hY' hx' hr' hz (Nat.pos_of_ne_zero hm) hn ψ,
    map_mul ψ,map_mul ψ,map_inv ψ]
  exact (hw.coeff (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨ψ a,rfl⟩))).symm

end AWC.Block.Marked
