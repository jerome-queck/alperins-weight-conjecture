module

public import Block.ProductAction

/-! # Consistency of the local weights and their product -/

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

def Reads (m : ℕ) (z : C) (c : ℤ) (D : Finset (Place C E))
    (w : MonoidAlgebra R G) (ψ : Gal(L/E) →* G) (f : Place C E → R) :=
  ∀ Y : Place C L, Y.restrict C E ∈ D → ∀ x : Gal(L/E), inertia E Y = zpowers x →
    Tuned Y x m z c → f (Y.restrict C E) = w.coeff (ψ x)

theorem consistent_of_factor (hf : IsFunctionField C E)
    (he : constantCompositum B C E = ⊤) (hv : constantCompositum U C V = ⊤)
    (hm : m ≠ 0) (hz : orderOf (algebraMap K C z) = m) (hn : Nat.card G ∣ m)
    (hd : ∀ W : Place C E, W ∈ D ↔ W.restrict K B ∈ T)
    (hj : Set.BijOn (fun Q => Place.restrict K B Q) (D : Set (Place C E)) T)
    (hw : Central w)
    (ht : MarkedLoops m (algebraMap K C z) c D L)
    (hφ : ∀ g : Gal(V/E), φ (geometricEquiv (K:=K) he hv g) = ψ (res E L V g)) :
    Consistent m z c T w φ := by
  intro P hp f g hu hv'
  obtain ⟨Q,hQ,rfl⟩ := hj.surjOn hp
  obtain ⟨Y,rfl⟩ := Place.restrict_surjective (k:=C) (F:=E)
    (show IsFunctionField C L from hf.finite_extension) Q
  obtain ⟨x,hi,hx⟩ := ht Y hQ
  exact (read_at hf he hv hm hz hn hd hj hw hφ hQ hi hx hu).trans
    (read_at hf he hv hm hz hn hd hj hw hφ hQ hi hx hv').symm

theorem reads_of_factor (hf : IsFunctionField C E)
    (he : constantCompositum B C E = ⊤) (hv : constantCompositum U C V = ⊤)
    (hm : m ≠ 0) (hz : orderOf (algebraMap K C z) = m) (hn : Nat.card G ∣ m)
    (hd : ∀ W : Place C E, W ∈ D ↔ W.restrict K B ∈ T)
    (hj : Set.BijOn (fun Q => Place.restrict K B Q) (D : Set (Place C E)) T)
    (hw : Central w)
    {u : Place K B → geometric K B U} (hu : Frame m z c T u)
    (hφ : ∀ g : Gal(V/E), φ (geometricEquiv (K:=K) he hv g) = ψ (res E L V g)) :
    ∃ f : Place C E → R, Reads m (algebraMap K C z) c D w ψ f ∧ product w T u φ = ∏ Q ∈ D, f Q := by
  let f (Q : Place C E) := w.coeff (φ (u (Q.restrict K B)))
  refine ⟨f,?_,?_⟩
  · intro Y hY x hi hx
    exact read_at hf he hv hm hz hn hd hj hw hφ hY hi hx (hu _ ((hd _).mp hY))
  symm
  exact Finset.prod_bij (fun Q _ => Q.restrict K B) (fun Q hQ => (hd Q).mp hQ)
    (fun _ h _ h' hq => hj.injOn h h' hq) (fun Q h => by
      obtain ⟨P,hP,heq⟩ := hj.surjOn h
      exact ⟨P,hP,heq⟩) (fun _ _ => rfl)

end AWC.Block.Marked
