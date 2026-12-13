module

public import Block.AtPoint

/-! # The product of the class function over the marked curve -/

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

theorem all_weights (s : Two (forget F E V) χ t) (hv : IsFunctionField C V)
    (h : SphereData (Arithmetic.project F D) v a) (ht : ∀ i, Tuned (v i) (a i) (2*m) z c)
    (hw : Central w) (hr : Reads m (z^2) c D w ψ f) (b : G) :
    ∏ Q ∈ D, f Q = ∏ i, weight w (shape D t (v i) (χ (a i))) (s.induce ψ b (a i)) := by
  have hdis : (↑(Finset.univ : Finset (Fin r)) : Set _).PairwiseDisjoint
      (fun i => lifts E t (v i)) := by
    intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun _ hx hy =>
      hij (h.distinct (((mem_lifts s hv).mp hx).symm.trans ((mem_lifts s hv).mp hy)))
  have hu : (Finset.univ.biUnion (fun i => lifts E t (v i))) = fibre C E (points F v) := by
    ext P
    rw [Finset.mem_biUnion,mem_fibre,points,mem_labels]
    simp only [Finset.mem_univ,true_and,mem_lifts s hv]
    exact exists_congr fun i => eq_comm
  have hd : D ⊆ fibre C E (points F v) :=
    fun _ hp => mem_fibre.mpr (h.contains (project_mem hp))
  simp_rw [fun i => weight_at s hv (h.cyclic i) (ht i) hw hr b]
  rw [← Finset.prod_biUnion hdis,hu,Finset.prod_ite_mem,Finset.inter_eq_right.mpr hd]

variable [Finite G] [IsDomain R] [CharZero R]

theorem evaluate (d : DoubleCover C F E) (h : SphereData (Arithmetic.project F D) v a)
    (ht : ∀ i, Tuned (v i) (a i) (2*m) z c) (hf : Realizes a (Double G))
    (hw : Central w) (hp : Supported p w) (q : MarkedMaps p D V G → R)
    (ha : ∀ ψ : MarkedMaps p D V G, ∃ f : Place C E → R,
      Reads m (z^2) c D w ψ.val f ∧ q ψ = ∏ Q ∈ D, f Q) :
    tally q = moment D.card w := by
  obtain ⟨χ,t,s⟩ := two_exists (V:=V) d.two
  apply (record (G:=G) (p:=p) h d s).formula hw hp h.toLoops hf q
  intro ψ b
  obtain ⟨f,hr,hq⟩ := ha ψ
  exact hq.trans (all_weights s d.top.finite_extension h ht hw hr b)

end AWC.Block.Marked
