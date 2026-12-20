-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.Cuts
public import AWC.SphereRecords
public import AWC.RootModel
public import AWC.AnalyticRoot
public import AWC.SphereSystems

/-! # Transition automorphisms and global generation -/

@[expose] public section
noncomputable section
namespace AWC.Sphere
open Function Module TauCeti Polynomial Filter Topology

section
open Set
variable {n : ℕ}
open Arithmetic IntermediateField Subgroup

section
namespace Cuts
variable {V : Type} [Field V] [Algebra Base V] [FiniteDimensional Base V]
    {s : Cuts n} {b : Model V (region s.U)} {d : Model V (region s.D)}
    {k : Fin (n+1) → Gal(V/Base)}

def Transitions (s : Cuts n) (b : Model V (region s.U)) (d : Model V (region s.D))
    (k : Fin (n+1) → Gal(V/Base)) : Prop :=
  ∀ i x, b.val (k i x) =ᶠ[region (s.strip i)] d.val x

theorem Transitions.fixed (h : s.Transitions b d k) (x : V)
    (hx : ∀ i, jump k i x = x) :
    ∃ r : Base, algebraMap Base V r = x := by
  have hh (i : Fin (n+1)) : k i x = k 0 x := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have he := hx i.castSucc
      rw [jump,advance_cast] at he
      exact ((k i.castSucc).symm_apply_eq.mp he).trans ih
  let _ := s.ne_region
  refine glue_rational (b:=b) (d:=d) (y:=k 0 x) s.openU s.openD s.cofinite ?_
  apply eventually_inf_principal.mpr
  have ht (i : Fin (n+1)) : ∀ᶠ z in Filter.cofinite, z ∈ s.strip i →
      b.val (k i x) z = d.val x z := eventually_inf_principal.mp (h i x)
  filter_upwards [eventually_all.mpr ht] with z hz hm
  obtain ⟨i,hi⟩ := (s.overlap z).mp hm
  rw [← hh i]
  exact hz i hi

theorem Transitions.generate (h : s.Transitions b d k) :
    Subgroup.closure (Set.range (jump k)) = ⊤ := by
  let H := Subgroup.closure (Set.range (jump k))
  have he : fixedField H = ⊥ := by
    refine eq_bot_iff.mpr ?_
    intro x hx
    exact IntermediateField.mem_bot.mpr (h.fixed x (fun i =>
      (mem_fixedField_iff H x).mp hx _ (Subgroup.subset_closure ⟨i,rfl⟩)))
  change H = ⊤
  rw [← fixingSubgroup_fixedField H,he,fixingSubgroup_bot]

omit [FiniteDimensional Base V]

theorem Transitions.edge (h : s.Transitions b d k) {i j : Fin (n+1)}
    (hn : (side (s.q i) (s.strip j)).NeBot) :
    Edge (b.restrict (side_region (s.q i) _)) (d.restrict (side_region (s.q i) _)) (k j) :=
  ⟨_,hn,side_mono _ ((s.strip_le _).trans inter_subset_left),
    side_mono _ ((s.strip_le _).trans inter_subset_right),
    fun x => ((h j x).filter_mono (side_region _ _)).symm⟩

theorem Transitions.agree (h : s.Transitions b d k) (i : Fin (n+1)) (x : V)
    (hx : k i x = k (advance i) x) :
    b.val (k i x) =ᶠ[side (s.q i) (s.U ∩ s.D)] d.val x := by
  have he (j : Fin (n+1)) : ∀ᶠ z in Filter.cofinite, z ∈ s.strip j →
      b.val (k j x) z = d.val x z := eventually_inf_principal.mp (h j x)
  have hm := (side_le (s.q i) (s.U ∩ s.D)).trans (around_le _)
  filter_upwards [s.near i,(he i).filter_mono hm,(he (advance i)).filter_mono hm]
    with z hz ha hb
  exact hz.elim ha fun hp => hx.symm ▸ hb hp

end Cuts

end

/-! ## From analytic continuation across the strips to a full system of generators -/

namespace Cuts
variable {V : Type} [Field V] [Algebra Base V] [FiniteDimensional Base V]
    {s : Cuts n} {b : Model V (region s.U)} {d : Model V (region s.D)}
    {k : Fin (n+1) → Gal(V/Base)}
variable [Algebra ℂ V] [IsScalarTower ℂ Base V] [IsGalois Base V]
open AWC.Curve

theorem Transitions.at_point (h : s.Transitions b d k) (i : Fin (n+1)) :
    ∃ P : Place ℂ V, P.restrict ℂ Base = point (s.q i) ∧
      inertia Base P = zpowers (jump k i) := by
  let _ := s.neU i
  let _ := s.neD i
  exact (h.edge (s.left i)).generates (h.edge (s.right i)) (s.conU i) (s.conD i)
    s.openU s.openD (s.cofinite.filter_mono (around_le _)) (h.agree i)

theorem away_model {U : Set ℂ} (b : Model V (region U)) (ho : IsOpen U)
    {z : ℂ} (hz : z ∈ U) (W : Place ℂ V) (hw : W.restrict ℂ Base = point (some z)) :
    inertia Base W = ⊥ := by
  have he : U ∈ around (some z) := mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hz)
  have hs : side (some z) U = around (some z) := inf_eq_left.mpr (le_principal_iff.mpr he)
  have hc : ConnectedBasis (side (some z) U) := hs ▸ around_connected _
  have : (side (some z) U).NeBot := hs.symm ▸ around_ne _
  obtain ⟨P,hp,h⟩ := no_cut (b.restrict (side_region _ _)) hc ho he
  obtain ⟨g,rfl⟩ := Place.exists_smul_eq_of_restrict_eq (hp.trans hw.symm)
  have hf : IsFunctionField ℂ V := (IsFunctionField.ratFunc ℂ).finite_extension
  rw [inertia_smul hf,h,Subgroup.map_bot]

theorem Transitions.system (h : s.Transitions b d k) (S : Finset (Place ℂ Base))
    (hs : ∀ P ∈ S, point.symm P ∈ range s.q) :
    ∃ v : Fin (n+1) → Place ℂ V, SphereData S v (jump k) := by
  choose v hv hi using h.at_point
  have he (q : Option ℂ) : point q ∈ points Base v ↔ q ∈ range s.q := by
    rw [points,mem_labels]
    simp only [hv,point.injective.eq_iff,Set.mem_range]
  refine ⟨v,⟨jump_prod k,h.generate⟩,?_,?_,hi,?_⟩
  · intro i j hij
    exact s.distinct (point.injective ((hv i).symm.trans (hij.trans (hv j))))
  · intro P hp
    exact point.apply_symm_apply P ▸ (he _).mpr (hs P hp)
  intro W hw
  obtain ⟨q,hq⟩ := point.surjective (W.restrict ℂ Base)
  rw [← hq,he] at hw
  cases q with
  | none => exact (hw ⟨_,s.infinity⟩).elim
  | some z =>
    rcases (s.plane z).mpr hw with hu|hd
    · exact away_model b s.openU hu W hq.symm
    exact away_model d s.openD hd W hq.symm

end Cuts

end

/-! ## Two branches differ by one Galois automorphism on each strip -/

variable {V : Type} [Field V] [Algebra Base V] {l m : Filter ℂ} {q : Option ℂ}
open Set

section
omit [Algebra Base V] in
theorem compare_embeddings {K R : Type} [Field K] [CommRing R] [IsDomain R]
    [Algebra K V] [Normal K V] (f g : V →+* R)
    (h : ∀ x, f (algebraMap K V x) = g (algebraMap K V x)) :
    ∃ k : Gal(V/K), ∀ x, f (k x) = g x := by
  let L := FractionRing R
  let i := algebraMap R L
  let _ := (i.comp f).toAlgebra
  let _ := ((i.comp f).comp (algebraMap K V)).toAlgebra
  let _ : IsScalarTower K V L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let a : V →ₐ[K] L := { i.comp g with commutes' := fun x => congrArg i (h x).symm }
  exact ⟨a.restrictNormal' V,fun x =>
    IsFractionRing.injective R L (a.restrictNormal_commutes V x)⟩

def Model.regular (b : Model V l) : V →+* regularRing l :=
  b.toValues.germ.codRestrict _ (fun x => ⟨b.val x,rfl,b.analytic x⟩)

theorem Model.compare [Normal Base V] {U : Set ℂ} [NeBot (region U)]
    (b d : Model V (region U)) (ho : IsOpen U) (hc : IsPreconnected U) :
    ∃ k : Gal(V/Base), ∀ x, b.val (k x) =ᶠ[region U] d.val x := by
  let _ := regular_domain ho hc
  have h (x : Base) : b.regular (algebraMap Base V x) = d.regular (algebraMap Base V x) :=
    Subtype.ext (Germ.coe_eq.mpr ((b.scalar x).trans (d.scalar x).symm))
  obtain ⟨k,hk⟩ := compare_embeddings b.regular d.regular h
  exact ⟨k,fun x => Germ.coe_eq.mp (congrArg Subtype.val (hk x))⟩

variable [Algebra ℂ V] [IsScalarTower ℂ Base V] [FiniteDimensional Base V] [IsGalois Base V]

theorem Cuts.system_of_branches {n : ℕ} (s : Cuts n)
    (b : Model V (region s.U)) (d : Model V (region s.D))
    (ho : ∀ i, IsOpen (s.strip i)) (hc : ∀ i, IsPreconnected (s.strip i))
    (S : Finset (Place ℂ Base)) (hs : ∀ P ∈ S, point.symm P ∈ range s.q) :
    ∃ (r : ℕ) (v : Fin r → Place ℂ V) (a : Fin r → Gal(V/Base)),
      Arithmetic.SphereData S v a := by
  have h (i : Fin (n+1)) : ∃ k : Gal(V/Base),
      ∀ x, b.val (k x) =ᶠ[region (s.strip i)] d.val x := by
    let _ := (s.left i).mono (side_region _ _)
    exact (b.restrict (region_mono ((s.strip_le i).trans inter_subset_left))).compare
      (d.restrict (region_mono ((s.strip_le i).trans inter_subset_right))) (ho i) (hc i)
  choose k hk using h
  obtain ⟨v,hv⟩ := (show s.Transitions b d k from hk).system S hs
  exact ⟨_,v,_,hv⟩

end

/-! ## The generating system associated to a simply connected cut atlas -/

structure Atlas (n : ℕ) extends Cuts n where
  scU : SimplyConnectedSpace U
  scD : SimplyConnectedSpace D
  openStrip : ∀ i, IsOpen (strip i)
  connectedStrip : ∀ i, IsPreconnected (strip i)
  unique : ∀ {z i j}, z ∈ strip i → z ∈ strip j → i = j

def HasAtlases : Prop :=
  ∀ T : Set ℂ, T.Finite → ∃ (n : ℕ) (s : Atlas n), ∀ z ∈ T, some z ∈ range s.q

theorem exists_models (V : Type) [Field V] [Algebra Base V] [FiniteDimensional Base V]
    [Algebra.IsSeparable Base V] :
    ∃ T : Set ℂ, T.Finite ∧ ∀ U : Set ℂ, IsOpen U → SimplyConnectedSpace U → Disjoint U T →
      Nonempty (Model V (region U)) := by
  obtain ⟨x,hx⟩ := Field.exists_primitive_element Base V
  have hi := IsIntegral.of_finite Base x
  obtain ⟨T,ht,h⟩ := branches (minpoly.monic hi) (Algebra.IsSeparable.isSeparable Base x)
    (minpoly.natDegree_pos hi)
  refine ⟨T,ht,fun U ho hsc hd => ?_⟩
  obtain ⟨g,ha,hr⟩ := h U ho hsc hd
  exact model_of_root x hx hi ha hr

theorem HasAtlases.systems (atls : HasAtlases) : Arithmetic.Systems ℂ Base := by
  classical
  intro V _ _ _ _ _ _ S
  obtain ⟨T,ht,h⟩ := exists_models V
  let R := some ⁻¹' (point.symm '' (S : Set (Place ℂ Base)))
  have hr : R.Finite := (S.finite_toSet.image _).preimage (Option.some_injective ℂ).injOn
  obtain ⟨n,s,hs⟩ := atls _ (ht.union hr)
  have hd : Disjoint (s.U ∪ s.D) T := disjoint_left.mpr fun z hz h' =>
    (s.plane z).mp hz (hs z (.inl h'))
  obtain ⟨b⟩ := h s.U s.openU s.scU (hd.mono_left subset_union_left)
  obtain ⟨d⟩ := h s.D s.openD s.scD (hd.mono_left subset_union_right)
  apply s.system_of_branches b d s.openStrip s.connectedStrip S
  intro P hP
  cases he : point.symm P with
  | none => exact ⟨_,s.infinity⟩
  | some z => exact hs z (.inr ⟨P,hP,he⟩)

end AWC.Sphere
