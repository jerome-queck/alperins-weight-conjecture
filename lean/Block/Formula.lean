-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import Block.Frames

/-! # The weighted arithmetic count -/

@[expose] public section
noncomputable section
namespace AWC.Block.Marked
open Function Module IntermediateField TauCeti Subgroup AWC.Arithmetic AWC.Curve
open scoped Classical
universe u

/-! ## Consistency of the local weights and their product -/

section
section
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

end

/-! ## Recovering the local label on a split or ramified fibre -/

section
open AWC.Sheets AWC.Sheets.Side
variable {C F E V : Type} [Field C] [Field F] [Field E] [Field V]
    [Algebra C F] [Algebra C E] [Algebra C V] [Algebra F E] [Algebra F V] [Algebra E V]
    [IsScalarTower C F E] [IsScalarTower C F V] [IsScalarTower C E V] [IsScalarTower F E V]
variable {χ : Gal(V/F) →* Side} {t g : Gal(V/F)}
variable {W : Place C V} {G R : Type u} [Group G] [CommRing R] {p : ℕ}
    {D : Finset (Place C E)}
variable [FiniteDimensional F E] [FiniteDimensional E V] [FiniteDimensional F V]
    [IsGalois F E] [IsGalois F V] [IsGalois E V]
variable {r : ℕ} {v : Fin r → Place C V} {a : Fin r → Gal(V/F)}
    [IsAlgClosed C] [CharZero C]

variable {m : ℕ} {z : C} {c : ℤ} {x : Gal(V/E)}
variable {w : MonoidAlgebra R G} {ψ : Gal(V/E) →* G} {f : Place C E → R}

omit [FiniteDimensional E V] [IsAlgClosed C] [CharZero C] in
theorem local_value (hr : Reads m z c D w ψ f) (hi : inertia E W = zpowers x)
    (ht : Tuned W x m z c) :
    value w (W.restrict C E ∈ D) (ψ x) =
      if W.restrict C E ∈ D then f (W.restrict C E) else 1 := by
  by_cases hw : W.restrict C E ∈ D
  · rw [value,ite_eq_left hw,ite_eq_left hw,hr W hw x hi ht]
  rw [value,ite_eq_right hw,ite_eq_right hw]

omit [IsScalarTower C F E] [FiniteDimensional F E] in
theorem weight_at (s : Two (forget F E V) χ t) (hv : IsFunctionField C V)
    (hi : inertia F W = zpowers g) (ht : Tuned W g (2*m) z c)
    (hw : Central w) (hr : Reads m (z^2) c D w ψ f) (b : G) :
    weight w (shape D t W (χ g)) (s.induce ψ b g) =
      ∏ Q ∈ lifts E t W, if Q ∈ D then f Q else 1 := by
  have he := one_lift s hv hi
  cases hg : χ g
  · obtain ⟨x,hx⟩ := (s.even g).mp hg
    obtain ⟨y,hy⟩ := (s.even (t*g*t⁻¹)).mp (by rw [map_mul,map_mul,map_inv,hg,s.odd];rfl)
    have hi' : inertia F (t • W) = zpowers (t*g*t⁻¹) := by
      rw [inertia_smul hv,hi,mapped_zpowers]
      rfl
    have hn : W.restrict C E ≠ (t • W).restrict C E := fun hx => by
      have hz := (he.mp hx.symm).symm.trans hg
      contradiction
    rw [shape,weight_split s hw ψ b hx hy,
      local_value hr (inertia_plain hi hx) (plain_tuned hi ht hx),
      local_value hr (inertia_plain hi' hy) (plain_tuned hi' (ht.move t) hy),
      lifts,Finset.prod_insert (by simpa only [Finset.mem_singleton] using hn),Finset.prod_singleton]
  obtain ⟨x,hx⟩ := (s.even (g^2)).mp (by rw [map_pow,hg,sq];rfl)
  rw [shape,weight_ramified s ψ b hg hx,
    local_value hr (inertia_cross s hi hg hx) (cross_tuned s hi ht hg hx),
    lifts,he.mpr hg,Finset.insert_eq_of_mem (Finset.mem_singleton_self _),Finset.prod_singleton]

end

/-! ## The product of the class function over the marked curve -/

open AWC.Sheets AWC.Sheets.Side
variable {C F E V : Type} [Field C] [Field F] [Field E] [Field V]
    [Algebra C F] [Algebra C E] [Algebra C V] [Algebra F E] [Algebra F V] [Algebra E V]
    [IsScalarTower C F E] [IsScalarTower C F V] [IsScalarTower C E V] [IsScalarTower F E V]
variable {χ : Gal(V/F) →* Side} {t g : Gal(V/F)}
variable {W : Place C V} {G R : Type u} [Group G] [CommRing R] {p : ℕ}
    {D : Finset (Place C E)}
variable [FiniteDimensional F E] [FiniteDimensional E V] [FiniteDimensional F V]
    [IsGalois F E] [IsGalois F V] [IsGalois E V]
variable {r : ℕ} {v : Fin r → Place C V} {a : Fin r → Gal(V/F)}
    [IsAlgClosed C] [CharZero C]

variable {m : ℕ} {z : C} {c : ℤ} {x : Gal(V/E)}
variable {w : MonoidAlgebra R G} {ψ : Gal(V/E) →* G} {f : Place C E → R}

theorem all_weights (s : Two (forget F E V) χ t) (hv : IsFunctionField C V)
    (h : SphereData (Arithmetic.project F D) v a) (ht : ∀ i, Tuned (v i) (a i) (2*m) z c)
    (hw : Central w) (hr : Reads m (z^2) c D w ψ f) (b : G) :
    ∏ Q ∈ D, f Q = ∏ i, weight w (shape D t (v i) (χ (a i))) (s.induce ψ b (a i)) := by
  obtain ⟨hdis,hu,hd⟩ := h.lift_partition s hv
  simp_rw [fun i => weight_at s hv (h.cyclic i) (ht i) hw hr b]
  rw [← Finset.prod_biUnion hdis,hu,Finset.prod_ite_mem,Finset.inter_eq_right.mpr hd]

variable [Finite G] [IsDomain R] [CharZero R]

theorem evaluate (d : DoubleCover C F E) (h : SphereData (Arithmetic.project F D) v a)
    (ht : ∀ i, Tuned (v i) (a i) (2*m) z c) (hf : Realizes a (Double G))
    (hw : Central w) (hp : Supported p w) (q : MapsWith (p ∣ ·) D V G → R)
    (ha : ∀ ψ : MapsWith (p ∣ ·) D V G, ∃ f : Place C E → R,
      Reads m (z^2) c D w ψ.val f ∧ q ψ = ∏ Q ∈ D, f Q) :
    tally q = moment D.card w := by
  obtain ⟨χ,t,s⟩ := two_exists (V:=V) d.two
  apply (h.record (G:=G) (p ∣ ·) d s).formula hw hp h.toLoops hf q
  intro ψ b
  obtain ⟨f,hr,hq⟩ := ha ψ
  exact hq.trans (all_weights s d.top.finite_extension h ht hw hr b)

end

/-! ## An exact weighted formula on the arithmetic cover -/

section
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
  have sat := h.saturation (p ∣ ·) d ha hg V
  let transport : {φ : geometric K B U →* G // Permitted p T φ} ≃ MapsWith (p ∣ ·) D V G :=
    Equiv.subtypeEquiv (Arithmetic.reindex he hv) (permits_iff (p ∣ ·) hf he hv hd)
  let e := (Equiv.ofBijective _ sat).trans transport.symm
  have ha' (ψ : MapsWith (p ∣ ·) D L G) (g : Gal(V/E)) :
      (e ψ).val (geometricEquiv (K:=K) he hv g) = ψ.val (res E L V g) := by
    change ψ.val (res E L V ((geometricEquiv (K:=K) he hv).symm (geometricEquiv (K:=K) he hv g))) = _
    rw [MulEquiv.symm_apply_apply]
  constructor
  · let q := fun ψ : MapsWith (p ∣ ·) D L G => product w T u (e ψ).val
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

end

/-! ## Simultaneous weighted counts for all subgroups -/

open scoped MonoidAlgebra
variable {K B U : Type} [Field K] [Field B] [Field U] [Algebra K B] [Algebra K U]
    [Algebra B U] [IsScalarTower K B U] [FiniteDimensional B U]
    {θ : B ≃+* B} {β : K ≃+* K} {τ : U ≃+* U}
    {m p n : ℕ} {z : K} {c : ℤ} {P : Place K B} {g : geometric K B U}
    {T : Finset (Place K B)} {G : Type u} [Group G]
variable [Finite G] {R : Type u} [CommRing R] {w : R[G]}

structure Models (p n : ℕ) (θ : B ≃+* B) (β : K ≃+* K) (T : Finset (Place K B))
    (w : R[G]) (u : Place K B → geometric K B U) : Prop where
  total : ∀ H : Subgroup G,
    tally (fun φ : {φ : geometric K B U →* H // Permitted p T φ} =>
      product (cut H w) T u φ.val) = moment n (cut H w)
  invariant : ∀ H : Subgroup G, InvariantValue p θ β T (product (cut H w) T u)

def Realized (p n : ℕ) (θ : B ≃+* B) (β : K ≃+* K) (T : Finset (Place K B)) (w : R[G]) :=
  ∃ (U : Type) (_ : Field U) (_ : Algebra K U) (_ : Algebra B U) (_ : IsScalarTower K B U)
    (_ : FiniteDimensional B U) (_ : IsGalois B U) (τ : U ≃+* U)
    (u : Place K B → geometric K B U), Extends τ θ ∧ Models p n θ β T w u

end AWC.Block.Marked
