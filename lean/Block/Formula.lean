module

public import Block.AllWeights

/-! # An exact weighted formula on the arithmetic cover -/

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

instance finite_permitted :
    Finite {φ : geometric K B U →* G // Permitted p T φ} :=
  let _ := finite_homs (geometric K B U) G
  Subtype.finite

set_option maxHeartbeats 800000 in
theorem arithmetic_formula (hf : IsFunctionField C E)
    (he : constantCompositum B C E = ⊤) (hv : constantCompositum U C V = ⊤)
    (hm : m ≠ 0) (hz : orderOf (algebraMap K C z) = m) (hn : Nat.card G ∣ m)
    (hd : ∀ W : Place C E, W ∈ D ↔ W.restrict K B ∈ T)
    (hj : Set.BijOn (fun Q => Place.restrict K B Q) (D : Set (Place C E)) T)
    (hw : Central w)
    (hp : Supported p w) (hu : Frame m z c T u)
    (h : Systems C F) (d : DoubleCover C F E)
    (ha : SphereData (Arithmetic.project F D) v a)
    (hg : Realizes a (Double G)) {ζ : C} (he' : algebraMap K C z = ζ^2)
    (ht : ∀ i, Tuned (v i) (a i) (2*m) ζ c) :
    tally (fun φ : {φ : geometric K B U →* G // Permitted p T φ} => product w T u φ.val) =
      moment D.card w ∧
      ∀ φ : geometric K B U →* G, Permitted p T φ → Consistent m z c T w φ := by
  let _ := Algebra.charZero_of_charZero K C
  have sat := saturation (p:=p) h d ha hg V
  let e : MarkedMaps p D L G ≃ {φ : geometric K B U →* G // Permitted p T φ} :=
    (Equiv.ofBijective inflate sat).trans (arithmeticEquiv hf he hv hd).symm
  have ha' (ψ : MarkedMaps p D L G) (g : Gal(V/E)) :
      (e ψ).val (geometricEquiv (K:=K) he hv g) = ψ.val (res E L V g) := by
    change ψ.val (res E L V ((geometricEquiv (K:=K) he hv).symm (geometricEquiv (K:=K) he hv g))) = _
    rw [MulEquiv.symm_apply_apply]
  constructor
  · let q := fun ψ : MarkedMaps p D L G => product w T u (e ψ).val
    rw [← tally_equiv e q (fun φ => product w T u φ.val) (fun _ => rfl)]
    apply evaluate d ha ht hg hw hp q
    intro ψ
    rw [← he']
    exact reads_of_factor hf he hv hm hz hn hd hj hw hu (ψ:=ψ.val) (ha' ψ)
  intro φ hφ
  obtain ⟨ψ,hψ⟩ := e.surjective ⟨φ,hφ⟩
  have hh := ha' ψ
  rw [hψ] at hh
  apply consistent_of_factor hf he hv hm hz hn hd hj hw _ (ψ:=ψ.val) hh
  obtain ⟨χ,t,s⟩ := two_exists (V:=L) d.two
  rw [he']
  exact fun _ => tuned_over s hf.finite_extension ha ht

end AWC.Block.Marked
