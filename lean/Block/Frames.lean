module

public import Block.Permitted

/-! # Choosing compatible local elements at all arithmetic marks -/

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

def MarkedLoops (m : ℕ) (z : C) (c : ℤ) (D : Finset (Place C E)) (L : Type)
    [Field L] [Algebra C L] [Algebra E L] [IsScalarTower C E L] [FiniteDimensional E L] :=
  ∀ W : Place C L, W.restrict C E ∈ D →
    ∃ x : Gal(L/E), inertia E W = zpowers x ∧ Tuned W x m z c

omit [IsAlgClosed C] [FiniteDimensional B U] [FiniteDimensional E V] [CharZero K]
    [Algebra.IsAlgebraic K C] in
theorem double_restrict (W : Place C V) :
    (W.restrict K U).restrict K B = (W.restrict C E).restrict K B := by
  let _ := IsScalarTower.to₁₂₄ K B U V
  let _ := IsScalarTower.to₁₃₄ K C E V
  let _ : Algebra.IsIntegral B V := Algebra.IsIntegral.trans E
  rw [Place.restrict_restrict,Place.restrict_restrict]

theorem frame_exists (hf : IsFunctionField C E)
    (he : constantCompositum B C E = ⊤) (hv : constantCompositum U C V = ⊤)
    (hm : m ≠ 0) (hd : Set.BijOn (fun Q => Place.restrict K B Q) (D : Set (Place C E)) T)
    (ht : MarkedLoops m (algebraMap K C z) c D L) :
    ∃ u : Place K B → geometric K B U, Frame m z c T u := by
  let _ := Algebra.charZero_of_charZero K C
  have h (P : Place K B) (hp : P ∈ T) : ∃ g : geometric K B U, Based m z c P g := by
    obtain ⟨Q,hQ,hp⟩ := hd.surjOn hp
    obtain ⟨W,rfl⟩ := Place.restrict_surjective (k:=C) (F:=E)
      (show IsFunctionField C V from hf.finite_extension) Q
    have hw : (W.restrict C L).restrict C E ∈ D := by
      rw [Place.restrict_restrict];exact hQ
    obtain ⟨x,hi,hx⟩ := ht _ hw
    have hh : x ∈ (inertia E W).map (res E L V) := by
      rw [res_inertia,hi]
      exact mem_zpowers _
    obtain ⟨g,hg,hg'⟩ := hh
    rw [← hg'] at hx
    refine ⟨geometricEquiv (K:=K) he hv g,W.restrict K U,?_,?_,?_⟩
    · exact (double_restrict W).trans hp
    · rw [← pull_inertia he hv]
      exact ⟨g,hg,rfl⟩
    exact (response_pull he hv hg hm).mpr hx.up.response
  choose! u hu using h
  exact ⟨u,hu⟩

end AWC.Block.Marked
