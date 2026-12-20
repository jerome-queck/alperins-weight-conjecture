-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.Moment
public import Block.MassChain
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Divisibility of weighted generating tuples

The geometric count assigns weights to homomorphisms by exact image.
Here we identify those contributions with an explicit sum over ordered
tuples. Equality of the totals for every subgroup determines each summand.
-/

@[expose] public section
noncomputable section
namespace AWC.Block
open Function MonoidAlgebra
open scoped Classical MonoidAlgebra

namespace Tuples

abbrev Entries (n : ℕ) (G : Type*) := G × G × (Fin n → G)

variable {G R : Type*} [Group G] [CommRing R] {n : ℕ}

/-- In this order the relation says that the commutator of x and y
times the ordered product of the n letters is one. -/
def relation (a : Entries n G) : Prop :=
  (List.ofFn a.2.2).prod = a.2.1 * a.1 * a.2.1⁻¹ * a.1⁻¹

def generated (a : Entries n G) : Subgroup G :=
  Subgroup.closure (insert a.1 (insert a.2.1 (Set.range a.2.2)))

def weight (d : R[G]) (a : Entries n G) : R := ∏ i, d.coeff (a.2.2 i)

variable [Finite G]

/-- Each tuple in G generating precisely J contributes once. -/
def total (n : ℕ) (d : R[G]) (J : Subgroup G) : R :=
  tally (fun a : {a : Entries n G // relation a ∧ generated a = J} => weight d a.val)

theorem moment_eq (n : ℕ) (d : R[G]) :
    moment n d = tally (fun a : {a : Entries n G // relation a} => weight d a.val) := by
  let _ := Fintype.ofFinite G
  have he := finite_word_expansion (fun _ : Fin n => G)
    (fun _ g => single g (d.coeff g))
  have hs : ∑ g : G, single g (d.coeff g) = d := by
    simpa only [of_apply, smul_single, smul_eq_mul, mul_one] using expansion d
  rw [hs, List.ofFn_const, List.prod_replicate] at he
  rw [moment_sum, tally_subtype (f := weight d), tally_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [he, coeff_sum, _root_.sum_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [prod_single g (fun i => d.coeff (g i)), coeff_single, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

def includeEntries (H : Subgroup G) (a : Entries n H) : Entries n G :=
  (a.1.val, a.2.1.val, H.subtype ∘ a.2.2)

omit [Finite G] in
theorem include_range (H : Subgroup G) (a : Entries n G) :
    a ∈ Set.range (includeEntries H) ↔ generated a ≤ H := by
  rw [generated, Subgroup.closure_le, Set.insert_subset_iff, Set.insert_subset_iff,
    Set.range_subset_iff]
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨b.1.property, b.2.1.property, fun i => (b.2.2 i).property⟩
  rintro ⟨hx, hy, hu⟩
  exact ⟨(⟨a.1,hx⟩, ⟨a.2.1,hy⟩, fun i => ⟨a.2.2 i, hu i⟩), rfl⟩

/-- View tuples in H as tuples in G, with a condition on their exact image. -/
theorem restrict_test (n : ℕ) (d : R[G]) (H : Subgroup G)
    {P : Entries n H → Prop} {Q : Entries n G → Prop}
    (hh : ∀ a, Q a → generated a ≤ H) (he : ∀ a, Q (includeEntries H a) ↔ P a) :
    tally (fun a : {a // P a} => weight (cut H d) a.val) =
      tally (fun a : {a // Q a} => weight d a.val) := by
  let _ := Fintype.ofFinite G
  rw [tally_subtype (f := weight (cut H d)), tally_subtype (f := weight d),
    tally_sum, tally_sum]
  refine Fintype.sum_of_injective (includeEntries H) ?_ _ _ ?_ ?_
  · intro a b h
    simp only [includeEntries, Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) (Prod.ext (Subtype.ext h.2.1)
      (funext fun i => Subtype.ext (congrFun h.2.2 i)))
  · intro a ha
    exact ite_eq_right fun h => ha ((include_range H a).mpr (hh _ h))
  intro a
  rw [if_congr (he a) rfl rfl]
  simp only [weight, includeEntries, comp_apply, cut_coeff, Subgroup.subtype_apply]

omit [Finite G] in
theorem include_relation (H : Subgroup G) (a : Entries n H) :
    relation (includeEntries H a) ↔ relation a := by
  rw [relation, relation, ← H.subtype_injective.eq_iff]
  simp only [includeEntries, map_list_prod, List.map_ofFn, map_mul, map_inv,
    Subgroup.subtype_apply]

theorem restricted (n : ℕ) (d : R[G]) (H : Subgroup G) :
    moment n (cut H d) =
      tally (fun a : {a : Entries n G // relation a ∧ generated a ≤ H} => weight d a.val) := by
  rw [moment_eq]
  apply restrict_test n d H (fun _ h => h.2)
  exact fun a => (and_iff_left ((include_range H _).mp (Set.mem_range_self a))).trans
    (include_relation H a)

theorem total_cut (n : ℕ) (d : R[G]) (H : Subgroup G) :
    total n (cut H d) ⊤ = total n d H := by
  apply restrict_test n d H (fun _ h => h.2.le)
  intro a
  have hg : generated (includeEntries H a) = (generated a).map H.subtype := by
    rw [generated,generated,MonoidHom.map_closure,Set.image_insert_eq,Set.image_insert_eq,
      ← Set.range_comp]
    rfl
  rw [include_relation, hg]
  apply and_congr_right'
  simpa only [Subgroup.map_top,H.range_subtype] using
    (Subgroup.map_subtype_inj (K := generated a) (L := ⊤))

theorem partition [Fintype (Subgroup G)] (n : ℕ) (d : R[G]) (H : Subgroup G) :
    moment n (cut H d) = ∑ J, if J ≤ H then total n d J else 0 :=
  (restricted n d H).trans (tally_by_image relation generated (weight d) H)

theorem exact_image [Fintype (Subgroup G)] {d : R[G]} {v : Subgroup G → R}
    (hv : ∀ H, moment n (cut H d) = ∑ J, if J ≤ H then v J else 0) (J : Subgroup G) :
    total n d J = v J :=
  (Poset.coefficient_eq (partition n d) J).symm.trans (Poset.coefficient_eq hv J)

abbrev Polys (G : Type*) [Group G] := MvPolynomial (ConjClasses G) ℤ

def classVariables (p : ℕ) (G : Type*) [Group G] [Finite G] : (Polys G)[G] :=
  fromCoeffs fun x => if p ∣ orderOf x then MvPolynomial.X (ConjClasses.mk x) else 0

/-- Specialization of class variables is valid also in positive characteristic. -/
theorem eval_dvd {p b : ℕ} {d : R[G]} (hc : Central d) (hs : Supported p d)
    (J : Subgroup G) (hp : (p : Polys G)^b ∣ total n (classVariables p G) J) :
    (p : R)^b ∣ total n d J := by
  let φ := MvPolynomial.eval₂Hom (Int.castRingHom R) (fun c => d.coeff (rep c))
  have he (x : G) : φ ((classVariables p G).coeff x) = d.coeff x := by
    rw [classVariables,coeff_fromCoeffs]
    split
    · exact (MvPolynomial.eval₂Hom_X' _ _ _).trans (hc.coeff (mk_rep _))
    · rename_i h
      rw [map_zero,hs x h]
  have h := map_dvd φ hp
  rw [map_pow,map_natCast] at h
  have e : φ (total n (classVariables p G) J) = total n d J := by
    let _ := Fintype.ofFinite {a : Entries n G // relation a ∧ generated a = J}
    simp only [total,tally_sum,weight,map_sum,map_prod,he]
  rwa [e] at h

end Tuples
end AWC.Block
