module

public import Block.Models

/-! # One compatible family of counts on a finite arithmetic cover -/

@[expose] public section
noncomputable section
namespace AWC.Block.Marked
open Function Module IntermediateField TauCeti Subgroup AWC.Arithmetic AWC.Curve
open scoped Classical
universe u
open AWC.Sheets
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

variable {F : Type} [Field F] [Algebra C F] [Algebra F E] [Algebra F L]
    [IsScalarTower C F E] [IsScalarTower C F L] [IsScalarTower F E L]
    [FiniteDimensional F E] [FiniteDimensional F L] [IsGalois F E] [IsGalois F L]
    [Finite G] [IsDomain R] [CharZero R]
    {p r : ℕ} {u : Place K B → geometric K B U}
    {v : Fin r → Place C L} {a : Fin r → Gal(L/F)}

variable {θ : B ≃+* B} {β : K ≃+* K}

set_option maxHeartbeats 900000 in
theorem all_subgroups (he : constantCompositum B C E = ⊤)
    (hv : constantCompositum U C V = ⊤)
    (hz : orderOf (algebraMap K C z) = Nat.card G)
    (hd : ∀ W : Place C E, W ∈ D ↔ W.restrict K B ∈ T)
    (hj : Set.BijOn (fun Q => Place.restrict K B Q) (D : Set (Place C E)) T)
    (hw : Central w) (hp : Supported p w)
    (h : Systems C F) (d : DoubleCover C F E)
    (ha : SphereData (Arithmetic.project F D) v a)
    (hg : Realizes a (Double G)) {ζ : C} (he' : algebraMap K C z = ζ^2)
    (ht : ∀ i, Tuned (v i) (a i) (2*Nat.card G) ζ c)
    (hs : Extends θ β)
    (ht' : ∀ i : ℕ, ∀ P : Place K B, Place.equivOfRingEquiv (β^i) (θ^i) (hs.pow i) P ∈ T ↔ P ∈ T)
    (hfix : ∀ i : ℕ, (β^i) z = z) :
    ∃ u : Place K B → geometric K B U, Models p D.card θ β T w u := by
  let _ := Algebra.charZero_of_charZero K C
  have hm : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have hl : MarkedLoops (Nat.card G) (algebraMap K C z) c D L := by
    obtain ⟨χ,t,s⟩ := two_exists (V:=L) d.two
    rw [he']
    exact fun _ => tuned_over s d.top.finite_extension ha ht
  obtain ⟨u,hu⟩ := frame_exists d.top he hv hm hj hl
  have hh := fun H : Subgroup G => arithmetic_formula d.top he hv hm hz
    H.card_subgroup_dvd_card hd hj (cut_central H hw) (support_cut hp H) hu h d ha
    (hg.subgroup ha.toLoops H) he' ht
  exact ⟨u,fun H => (hh H).1,fun H => invariant_product hu hs ht' hfix (hh H).2⟩

end AWC.Block.Marked
