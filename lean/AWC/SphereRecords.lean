-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.QuadraticPoints

/-! # Counting the marked lifts -/

@[expose] public section
noncomputable section
namespace AWC.Arithmetic
open Function Module IntermediateField TauCeti Subgroup AWC.Sheets AWC.Sheets.Side

/-! ## Records of local monodromy on the quadratic cover -/

section
section
variable {C F E V : Type} [Field C] [Field F] [Field E] [Field V]
    [Algebra C F] [Algebra C E] [Algebra C V] [Algebra F E] [Algebra F V] [Algebra E V]
    [IsScalarTower C F E] [IsScalarTower C F V] [IsScalarTower C E V] [IsScalarTower F E V]
variable {χ : Gal(V/F) →* Side} {t g : Gal(V/F)}
variable {W : Place C V} {G : Type*} [Group G] {P : ℕ → Prop}
    {D : Finset (Place C E)}
open scoped Classical
variable [FiniteDimensional E V]

def shape (D : Finset (Place C E)) (t : Gal(V/F)) (W : Place C V) : Side → Profile
  | plain => .split (W.restrict C E ∈ D) ((t • W).restrict C E ∈ D)
  | cross => .ramified (W.restrict C E ∈ D)

omit [IsScalarTower C F E]
    [Algebra F E] [IsScalarTower F E V] in
theorem shape_side (b : Side) : (shape D t W b).side = b := by cases b <;> rfl

variable [FiniteDimensional F V] [IsGalois E V] [IsAlgClosed C]

omit [IsScalarTower C F E] in
theorem shape_numbers (s : Two (forget F E V) χ t) (hv : IsFunctionField C V)
    (hi : inertia F W = zpowers g) (D : Finset (Place C E)) :
    (shape D t W (χ g)).turns + (lifts E t W).card = 2 ∧
    (shape D t W (χ g)).marks = ∑ P ∈ lifts E t W, flag (P ∈ D) := by
  have he := one_lift s hv hi
  cases hg : χ g
  · have hn : W.restrict C E ≠ (t • W).restrict C E := fun hx => by
      have hz := (he.mp hx.symm).symm.trans hg
      contradiction
    simp [shape,Profile.marks,Profile.turns,Profile.left,Profile.right,Profile.side,flag,lifts,hn]
  rw [lifts,he.mpr hg]
  simp [shape,Profile.marks,Profile.turns,Profile.left,Profile.right,Profile.side,flag]

variable [IsGalois F E]

omit [IsScalarTower C F E] in
theorem shape_test (s : Two (forget F E V) χ t) (hv : IsFunctionField C V)
    (hi : inertia F W = zpowers g) (φ : Gal(V/E) →* G) (c : G) :
    (shape D t W (χ g)).allows (fun x => P (orderOf x)) (s.induce φ c g) ↔
      allowedAt P D φ W ∧ allowedAt P D φ (t • W) := by
  cases hg : χ g
  · obtain ⟨x,hx⟩ := (s.even g).mp hg
    obtain ⟨y,hy⟩ := (s.even (t*g*t⁻¹)).mp (by rw [map_mul,map_mul,map_inv,hg,s.odd];rfl)
    have ht : inertia F (t • W) = zpowers (t*g*t⁻¹) := by
      rw [inertia_smul hv,hi,mapped_zpowers]
      rfl
    rw [shape,s.allows_split (order_invariant P) φ c hx hy,allowedAt_cyclic (inertia_plain hi hx),
      allowedAt_cyclic (inertia_plain ht hy)]
  obtain ⟨x,hx⟩ := (s.even (g^2)).mp (by rw [map_pow,hg,sq];rfl)
  rw [shape,s.allows_ramified (L := fun x => P (orderOf x)) φ c hg hx,allowedAt_congr hv ((one_lift s hv hi).mpr hg),
    and_self,allowedAt_cyclic (inertia_cross s hi hg hx)]

end

/-! ## A generating system of inertia elements for a Galois function field -/

variable {C F V : Type} [Field C] [Field F] [Field V]
    [Algebra C F] [Algebra C V] [Algebra F V] [IsScalarTower C F V]
    [FiniteDimensional F V]
open AWC.Curve
variable {r : ℕ} {v : Fin r → Place C V} {a : Fin r → Gal(V/F)} {S : Finset (Place C F)}

def points (F : Type) [Field F] [Algebra C F] [Algebra F V] [IsScalarTower C F V]
    [FiniteDimensional F V] (v : Fin r → Place C V) : Finset (Place C F) :=
  labels (fun i => (v i).restrict C F)

structure SphereData (S : Finset (Place C F)) (v : Fin r → Place C V)
    (a : Fin r → Gal(V/F)) : Prop extends Loops a where
  distinct : Injective (fun i => (v i).restrict C F)
  contains : S ⊆ points F v
  cyclic : ∀ i, inertia F (v i) = zpowers (a i)
  away : ∀ Q : Place C V, Q.restrict C F ∉ points F v → inertia F Q = ⊥

theorem SphereData.size (h : SphereData S v a) : (points F v).card = r := by
  classical
  rw [points,labels,Finset.card_image_of_injective _ h.distinct,Finset.card_univ,Fintype.card_fin]

theorem marked_closed [IsAlgClosed C] (hf : IsFunctionField C F) (A : Finset (Place C F)) :
    markedNu C A = 2 * (genus C F : ℤ) - 2 + A.card := by
  simp [markedNu,nu,Module.finrank_self,reducedDegree_sum,Marks.f,
    fun Q : Place C F => Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hf]

variable {E : Type} [Field E] [Algebra C E] [Algebra F E] [IsScalarTower C F E]
    [FiniteDimensional F E]

structure DoubleCover (C F E : Type) [Field C] [Field F] [Field E] [Algebra C F]
    [Algebra C E] [Algebra F E] : Prop where
  base : IsFunctionField C F
  top : IsFunctionField C E
  base_exact : IsIntegrallyClosedIn C F
  top_exact : IsIntegrallyClosedIn C E
  sphere : genus C F = 0
  torus : genus C E = 1
  two : finrank F E = 2

theorem DoubleCover.fibres [IsAlgClosed C] [CharZero C] [IsGalois F E]
    (d : DoubleCover C F E) (A : Finset (Place C F))
    (ha : ∀ Q : Place C E, Q.restrict C F ∉ A → Place.ramificationIdx F Q = 1) :
    (fibre C E A).card + 4 = 2 * A.card := by
  have h := marked_charZero d.base d.top d.base_exact d.top_exact A ha
  rw [marked_closed d.top,marked_closed d.base,d.sphere,d.torus,d.two] at h
  omega

def project (F : Type) [Field F] [Algebra C F] [Algebra F E] [IsScalarTower C F E]
    [FiniteDimensional F E] (D : Finset (Place C E)) : Finset (Place C F) := by
  classical
  exact D.image (fun P => P.restrict C F)

theorem project_mem {P : Place C E} {D : Finset (Place C E)} (hp : P ∈ D) :
    P.restrict C F ∈ project F D := by
  classical
  unfold project
  exact Finset.mem_image_of_mem _ hp

end

/-! ## Hurwitz gives four turns, with each marked place counted once -/

variable {C F E V : Type} [Field C] [Field F] [Field E] [Field V]
    [Algebra C F] [Algebra C E] [Algebra C V] [Algebra F E] [Algebra F V] [Algebra E V]
    [IsScalarTower C F E] [IsScalarTower C F V] [IsScalarTower C E V] [IsScalarTower F E V]
variable {χ : Gal(V/F) →* Side} {t g : Gal(V/F)}

section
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

omit [IsGalois F E] [IsGalois E V] [IsAlgClosed C] [CharZero C] in
theorem SphereData.lift_partition (h : SphereData (project F D) v a)
    (s : Two (forget F E V) χ t) (hv : IsFunctionField C V) :
    (↑(Finset.univ : Finset (Fin r)) : Set _).PairwiseDisjoint (fun i => lifts E t (v i)) ∧
    (Finset.univ.biUnion (fun i => lifts E t (v i))) = fibre C E (points F v) ∧
    D ⊆ fibre C E (points F v) := by
  refine ⟨?_, ?_, fun _ hp => mem_fibre.mpr (h.contains (project_mem hp))⟩
  · intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun _ hx hy =>
      hij (h.distinct (((mem_lifts s hv).mp hx).symm.trans ((mem_lifts s hv).mp hy)))
  ext P
  rw [Finset.mem_biUnion,mem_fibre,points,mem_labels]
  simp only [Finset.mem_univ,true_and,mem_lifts s hv]
  exact exists_congr fun i => eq_comm

theorem SphereData.totals (h : SphereData (project F D) v a) (d : DoubleCover C F E)
    (s : Two (forget F E V) χ t) (hv : IsFunctionField C V) :
    (∑ i, (shape D t (v i) (χ (a i))).turns) = 4 ∧
    (∑ i, (shape D t (v i) (χ (a i))).marks) = D.card := by
  obtain ⟨hdis,hu,hd⟩ := h.lift_partition s hv
  have hs := fun i => shape_numbers s hv (h.cyclic i) D
  constructor
  · have hf := d.fibres _ (h.unramified hv)
    rw [← hu,Finset.card_biUnion hdis,h.size] at hf
    have ht := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => (hs i).1)
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      smul_eq_mul] at ht
    omega
  simp_rw [fun i => (hs i).2]
  rw [← Finset.sum_biUnion hdis,hu]
  unfold flag
  let _ : DecidablePred (fun P : Place C E => P ∈ D) := fun P => Classical.propDecidable (P ∈ D)
  rw [Finset.sum_boole (fun P => P ∈ D),Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr hd,Nat.cast_id]

end

/-! ## Counts on a double cover from a system of inertia generators downstairs -/

variable {W : Place C V} {G : Type*} [Group G] {P : ℕ → Prop}
    {D : Finset (Place C E)}
variable [FiniteDimensional F E] [FiniteDimensional E V] [FiniteDimensional F V]
    [IsGalois F E] [IsGalois F V] [IsGalois E V]
open scoped Classical
open AWC.Curve
variable {r : ℕ} {v : Fin r → Place C V} {a : Fin r → Gal(V/F)}
    [IsAlgClosed C] [CharZero C]

omit [IsAlgClosed C] [CharZero C] [IsGalois E V] in
theorem SphereData.off (h : SphereData (project F D) v a)
    (hw : W.restrict C F ∉ points F v) (φ : Gal(V/E) →* G) : allowedAt P D φ W := by
  have hn : W.restrict C E ∉ D := by
    intro hw'
    apply hw
    have hh := h.contains (project_mem hw')
    rw [Place.restrict_restrict] at hh
    exact hh
  have hi : inertia E W = ⊥ := by
    apply Subgroup.map_injective (f:=forget F E V) forget_inj
    rw [← inertia_intersection,h.away W hw,inf_bot_eq,Subgroup.map_bot]
  simp [allowedAt,inertiaTest,hn,hi]

theorem SphereData.record (P : ℕ → Prop) (h : SphereData (project F D) v a) (d : DoubleCover C F E)
    (s : Two (forget F E V) χ t) :
    Records s (fun x => P (orderOf x)) D.card a (fun i => shape D t (v i) (χ (a i)))
      (AcceptsOrders P D (V:=V) (G:=G)) := by
  have hv : IsFunctionField C V := d.top.finite_extension
  obtain ⟨ht,hm⟩ := h.totals d s hv
  refine ⟨ht,hm,fun i => shape_side _,fun φ c => ?_⟩
  simp_rw [fun i => shape_test (D:=D) (P:=P) s hv (h.cyclic i) φ c]
  constructor
  · exact fun hh i => ⟨hh _,hh _⟩
  intro hh W
  by_cases hw : W.restrict C F ∈ points F v
  · obtain ⟨i,hi⟩ := mem_labels.mp hw
    rcases either_side s hi with hw'|hw'
    · exact (allowedAt_congr hv hw').mpr (hh i).1
    exact (allowedAt_congr hv hw').mpr (hh i).2
  exact h.off hw φ

variable [Finite G]

theorem SphereData.upper (P : ℕ → Prop) (h : SphereData (project F D) v a) (d : DoubleCover C F E) :
    Nat.card (MapsWith P D V G) ≤ labelCount (fun x : G => P (orderOf x)) D.card := by
  obtain ⟨χ,t,s⟩ := two_exists (V:=V) d.two
  exact (h.record P d s).upper (order_invariant P) h.toLoops

theorem SphereData.count (P : ℕ → Prop) (h : SphereData (project F D) v a) (d : DoubleCover C F E)
    (hf : Realizes a (Double G)) :
    Nat.card (MapsWith P D V G) = labelCount (fun x : G => P (orderOf x)) D.card := by
  obtain ⟨χ,t,s⟩ := two_exists (V:=V) d.two
  exact (h.record P d s).exact_count (order_invariant P) h.toLoops hf

end AWC.Arithmetic
