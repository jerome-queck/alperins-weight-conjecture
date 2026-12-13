module

public import Block.Reading

/-! # Recovering the local label on a split or ramified fibre -/

@[expose] public section
noncomputable section
namespace AWC.Block.Marked
open Function Module IntermediateField TauCeti Subgroup AWC.Arithmetic AWC.Curve
open scoped Classical
universe u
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

end AWC.Block.Marked
