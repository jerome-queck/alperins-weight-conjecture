module

public import AWC.SphereData

/-! # Hurwitz gives four turns, with each marked place counted once -/

@[expose] public section
noncomputable section
namespace AWC.Arithmetic
open Function Module IntermediateField TauCeti Subgroup AWC.Sheets AWC.Sheets.Side
variable {C F E V : Type} [Field C] [Field F] [Field E] [Field V]
    [Algebra C F] [Algebra C E] [Algebra C V] [Algebra F E] [Algebra F V] [Algebra E V]
    [IsScalarTower C F E] [IsScalarTower C F V] [IsScalarTower C E V] [IsScalarTower F E V]
variable {χ : Gal(V/F) →* Side} {t g : Gal(V/F)}
variable {W : Place C V} {G : Type*} [Group G] {p : ℕ}
    {D : Finset (Place C E)}
variable [FiniteDimensional F E] [FiniteDimensional E V] [FiniteDimensional F V]
    [IsGalois F E] [IsGalois F V] [IsGalois E V]
open scoped Classical
open AWC.Curve
variable {r : ℕ} {v : Fin r → Place C V} {a : Fin r → Gal(V/F)}
    [IsAlgClosed C] [CharZero C]

omit [IsAlgClosed C] in
theorem SphereData.unramified (h : SphereData (project F D) v a)
    (hv : IsFunctionField C V) (P : Place C E) (hp : P.restrict C F ∉ points F v) :
    Place.ramificationIdx F P = 1 := by
  obtain ⟨W,rfl⟩ := Place.restrict_surjective hv P
  rw [Place.restrict_restrict] at hp
  rw [← inertia_card,← res_inertia (E:=E) (V:=V) (F:=F),h.away W hp,Subgroup.map_bot,
    Subgroup.card_bot]

theorem SphereData.totals (h : SphereData (project F D) v a) (d : DoubleCover C F E)
    (s : Two (forget F E V) χ t) (hv : IsFunctionField C V) :
    (∑ i, (shape D t (v i) (χ (a i))).turns) = 4 ∧
    (∑ i, (shape D t (v i) (χ (a i))).marks) = D.card := by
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
  have hs := fun i => shape_numbers s hv (h.cyclic i) D
  constructor
  · have hf := d.fibres _ (h.unramified hv)
    rw [← hu,Finset.card_biUnion hdis,h.size] at hf
    have ht := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => (hs i).1)
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      smul_eq_mul] at ht
    omega
  have hd : D ⊆ fibre C E (points F v) :=
    fun _ hp => mem_fibre.mpr (h.contains (project_mem hp))
  simp_rw [fun i => (hs i).2]
  rw [← Finset.sum_biUnion hdis,hu]
  unfold flag
  let _ : DecidablePred (fun P : Place C E => P ∈ D) := fun P => Classical.propDecidable (P ∈ D)
  rw [Finset.sum_boole (fun P => P ∈ D),Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr hd,Nat.cast_id]

end AWC.Arithmetic
