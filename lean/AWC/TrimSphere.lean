module

public import AWC.SphereSystems

/-! # Delete auxiliary unramified points from a generating system -/

@[expose] public section
noncomputable section
namespace AWC.Arithmetic
open Function Module IntermediateField TauCeti Subgroup AWC.Sheets AWC.Sheets.Side
variable {C F V : Type} [Field C] [Field F] [Field V]
    [Algebra C F] [Algebra C V] [Algebra F V] [IsScalarTower C F V]
    [FiniteDimensional F V]
open AWC.Curve
variable {r : ℕ} {v : Fin r → Place C V} {a : Fin r → Gal(V/F)} {S : Finset (Place C F)}

def UnramifiedAway (S : Finset (Place C F)) (V : Type) [Field V] [Algebra F V]
    [Algebra C V] [IsScalarTower C F V] [FiniteDimensional F V] :=
  ∀ P : Place C V, P.restrict C F ∉ S → inertia F P = ⊥

theorem filter_prod {J : Type*} [Group J] (f : Fin r → J) (p : Fin r → Bool)
    (hp : ∀ i, p i ≠ true → f i = 1) (l : List (Fin r)) :
    ((l.filter p).map f).prod = (l.map f).prod := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases hi : p i = true
    · simp [hi,ih]
    simp [hi,hp i hi,ih]

theorem SphereData.trim (h : SphereData S v a) (hu : UnramifiedAway S V) :
    ∃ (n : ℕ) (w : Fin n → Place C V) (b : Fin n → Gal(V/F)),
      SphereData S w b ∧ points F w = S := by
  classical
  let p (i : Fin r) := decide ((v i).restrict C F ∈ S)
  have hp (i : Fin r) (hi : p i ≠ true) : a i = 1 := by
    have hn : (v i).restrict C F ∉ S := fun hm => hi (decide_eq_true hm)
    have hm := mem_zpowers (a i)
    rw [← h.cyclic i,hu _ hn,Subgroup.mem_bot] at hm
    exact hm
  let l := (List.finRange r).filter p
  have hl (i : Fin r) : (∃ j, l.get j = i) ↔ (v i).restrict C F ∈ S := by
    rw [← List.mem_iff_get]
    simp [l,p]
  have hw : points F (v ∘ l.get) = S := by
    ext P
    rw [points,mem_labels]
    constructor
    · rintro ⟨i,rfl⟩
      exact (hl _).mp ⟨i,rfl⟩
    intro hm
    obtain ⟨i,rfl⟩ := mem_labels.mp (h.contains hm)
    obtain ⟨j,rfl⟩ := (hl i).mpr hm
    exact ⟨j,rfl⟩
  refine ⟨_,v ∘ l.get,a ∘ l.get,⟨⟨?_,?_⟩,?_,hw.ge,fun i => h.cyclic _,?_⟩,hw⟩
  · rw [← List.map_ofFn,List.ofFn_get,filter_prod a p hp,← List.ofFn_eq_map]
    exact h.prod
  · apply top_unique
    rw [← h.gen,Subgroup.closure_le]
    rintro _ ⟨i,rfl⟩
    by_cases hi : p i = true
    · obtain ⟨j,rfl⟩ := (hl i).mpr (of_decide_eq_true hi)
      exact Subgroup.subset_closure ⟨j,rfl⟩
    rw [hp i hi]
    exact one_mem _
  · exact h.distinct.comp (fun _ _ e => ((List.nodup_finRange r).filter p).get_inj_iff.mp e)
  rw [hw]
  exact hu

end AWC.Arithmetic
