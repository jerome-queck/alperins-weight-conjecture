-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import Block.BlockScalar
public import Block.Theorem
public import TauCeti.RepresentationTheory.GroupAlgebra.Brauer.FirstMain
public import Mathlib.Algebra.Field.ULift
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# A block and its Brauer correspondent

Alperin's Consequences 1 and 2. See Hung–Sambale–Tiep, §3 and OpenAI,
Corollary 1.2. These applications depend on the numerical equality.
-/

@[expose] public section
noncomputable section
namespace AWC
open scoped MonoidAlgebra
universe u
/-! ## Contribution of a defect group

The chain at a defect group has only its initial term.
-/

open Subgroup MonoidAlgebra
open scoped Classical
namespace Block

variable {p : ℕ} [Fact p.Prime] {k G : Type u} [Field k] [CharP k p] [IsAlgClosed k]
    [Group G] [Finite G] {E : k[G]} {D : Subgroup G}

private theorem defect_contribution (he : Central E) (hi : IsIdempotentElem E)
    (hd : TauCeti.IsDefectGroup k p E D) :
    simpleCount (mark D (N D) E) = projCount (atSubgroup D E) := by
  let _ := Fintype.ofFinite (Subgroup G)
  have s : State p D (N D) := ⟨hd.isPGroup,le_normalizer,centralizer_le_normalizer _,le_rfl⟩
  have h := holds_of_criterion p (Marked.criterion p) (mark_central s.upper he) (mark_idem s.group s.cent he hi)
  rw [Holds,mass_chain he s,Finset.sum_eq_single_of_mem D (Finset.mem_univ _)] at h
  · rw [ite_eq_left s.self,inf_idem,chainTerm,term,atSubgroup_apply] at h
    let e : N (D.subgroupOf (N D)) ≃* N D :=
      (nIso s.lower).trans (MulEquiv.subgroupCongr (inf_idem _))
    rw [Nat.card_congr e.toEquiv] at h
    refine (Nat.eq_of_mul_eq_mul_left Nat.card_pos h).trans ?_
    rw [atSubgroup_eq s.group he]
    exact projCount_quot e (fun _ => Iff.rfl) _ _ (fun x => cut_coeff _ _ x)
  intro Q _ hQ
  split
  · rename_i hq
    have hz : TauCeti.brauerProjection Q E = 0 := by
      by_contra ne
      exact hQ ((TauCeti.isDefectGroup_iff.mp hd).2.2 Q hq.2.2 ne hq.1)
    have hm : mark Q (N D ⊓ N Q) E = 0 := by simp [mark,project,hz]
    simp [chainTerm, hm, term, projCount, Selected]
  rfl

private def weightAt (he : Central E) (Q : PSub p G)
    (Y : {X : ProjectiveClasses k (Local Q.val) // Selected (atSubgroup Q.val E) X.val}) :
    WeightClasses p he :=
  ⟨Quotient.mk _ (⟨Q,Y.val⟩ : Weight.Pair p k G),Y.property⟩

/-- The simples in the Brauer correspondent count exactly the weights based
at the defect group. These give a subset of the weights of the original block. -/
theorem normalizer_bound (he : Central E) (hi : IsIdempotentElem E)
    (hd : TauCeti.IsDefectGroup k p E D) :
    simpleCount (TauCeti.brauerCorrespondent (D := D) (centralizer_le_normalizer _) E)
      ≤ simpleCount E := by
  rw [← mark_eq_correspondent, defect_contribution he hi hd,
    simpleCount, central_idempotent_weight_card p k G E he hi]
  refine Nat.card_le_card_of_injective (weightAt he ⟨D,hd.isPGroup⟩) ?_
  intro Y Z h
  obtain ⟨g,hg,eq⟩ := Quotient.exact (congrArg Subtype.val h)
  exact Subtype.ext (eq.symm.trans (Weight.pull_inner hg Z.val))

end Block

variable (p : ℕ) [Fact p.Prime] (G : Type u) [Group G] [Finite G]

/-- Alperin's lower bound for the number of p-regular conjugacy classes.
A Sylow subgroup contributes all simples of its normalizer. -/
theorem sylow_normalizer_bound (P : Sylow p G) :
    Nat.card (Regular p (normalizer (P : Set G))) ≤ Nat.card (Regular p G) := by
  let k := AlgebraicClosure (ULift.{u} (ZMod p))
  have hD : TauCeti.IsDefectGroup k p (1 : k[G]) P.toSubgroup :=
    TauCeti.isDefectGroup_iff.mpr
      ⟨P.isPGroup, by rw [TauCeti.brauerProjection_one]; exact one_ne_zero,
       fun Q h _ le => (P.maximal_isPGroup.eq_of_le h le).symm⟩
  have h := Block.normalizer_bound central_one .one hD
  rw [TauCeti.brauerCorrespondent_one, Block.simpleCount_one, Block.simpleCount_one] at h
  rw [← brauer p k _, ← brauer p k G]
  exact h

end AWC

/-! ## Lifting the detector from the image of the centralizer

For a surjection f with p-group kernel, put T = f(C(ker f)).
The sum of p-elements of T acts as one on projective simples of the target.
Its square is supported on elements whose centralizers in T are p'-groups.
These have unique regular lifts. The lift of the square detects any
extra defect in C(ker f) by vanishing under the corresponding Brauer map.
-/

namespace AWC.Block
open Function Subgroup MonoidAlgebra TauCeti
open scoped MonoidAlgebra Classical Pointwise
universe u
variable {p : ℕ} [hp : Fact p.Prime] {k G H : Type u} [Field k] [CharP k p]
    [Group G] [Group H] [Finite G] [Finite H]

omit [Finite H] in
private theorem in_coeff (T : Subgroup H) (a : k[T]) (y : T) :
    (push T.subtype a).coeff y.val = a.coeff y :=
  Finsupp.mapDomain_apply_of_injective T.subtype_injective a.coeff y

omit [Finite H] in
private theorem out_coeff {T : Subgroup H} (a : k[T]) {y : H} (hy : y ∉ T) :
    (push T.subtype a).coeff y = 0 :=
  Finsupp.mapDomain_of_notMem_range (f := T.subtype) a.coeff y (by rintro ⟨t,rfl⟩; exact hy t.property)

omit hp [CharP k p] in
private theorem pSum_sub (T : Subgroup H) (y : H) :
    (push T.subtype (pSum p k T)).coeff y = if y ∈ T then (pSum p k H).coeff y else 0 := by
  split
  · rename_i hy
    rw [in_coeff T _ (⟨y,hy⟩ : T)]
    simp only [pSum,coeff_fromCoeffs,pelem_coe T ⟨y,hy⟩]
  · exact out_coeff _ (by assumption)

omit hp [CharP k p] in
private theorem sum_normal (p : ℕ) (T : Subgroup H) [T.Normal] :
    Central (push T.subtype (pSum p k T)) := by
  refine central_of_coeff fun x y h => ?_
  obtain ⟨g,hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  have hm : x ∈ T ↔ y ∈ T := hg ▸ (mem_normalizer_iff.mp
    (show g ∈ normalizer (T : Set H) by rw [normalizer_eq_top]; trivial) x)
  rw [pSum_sub,pSum_sub,hm,pSum_central.coeff h]

private theorem projective_sub [IsAlgClosed k] (T : Subgroup H) [T.Normal]
    (X : ProjectiveClasses k H) :
    Selected (push T.subtype (pSum p k T ^ 2)) X.val := by
  unfold Selected
  rw [map_pow,map_pow,projective_regular X.val X.property (sum_normal p T),one_pow]
  intro y hy
  have h := pSum_regular (k:=k) hy
  rw [coeff_sub,_root_.sub_apply,sub_eq_zero] at h ⊢
  rw [pSum_sub,h]
  split
  · rfl
  rename_i hn
  have he : y ≠ 1 := fun e => hn (e ▸ T.one_mem)
  simp [one_def,he]

variable (f : G →* H)

omit [Finite G] [Finite H] in
private theorem unique_regular (hk : IsPGroup p f.ker) {x y : G}
    (hc : x ∈ centralizer (f.ker : Set G)) (hx : ¬ p ∣ orderOf x)
    (hy : ¬ p ∣ orderOf y) (he : f y = f x) : y = x := by
  have h : y * x⁻¹ ∈ f.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel]
  have hc' : Commute y x := by
    have h' : Commute (y * x⁻¹) x := mem_centralizer_iff.mp hc _ h
    simpa only [inv_mul_cancel_right] using h'.mul_left (Commute.refl x)
  apply mul_inv_eq_one.mp
  refine (pelem_coe f.ker ⟨_,h⟩).mpr (hk _) |>.eq_one ?_
  intro hd
  have := (hp.out.dvd_mul.mp (hd.trans hc'.inv_right.orderOf_mul_dvd_mul_orderOf)).resolve_left hy
  exact hx (by rwa [orderOf_inv] at this)

private theorem regular_lift {y : H} (hy : y ∈ (centralizer (f.ker : Set G)).map f)
    (hr : ¬ p ∣ orderOf y) :
    ∃ x ∈ centralizer (f.ker : Set G), f x = y ∧ ¬ p ∣ orderOf x := by
  obtain ⟨u,hu,rfl⟩ := hy
  obtain ⟨s,_,hs⟩ := exists_extracts p G 0
  obtain ⟨t,hle,ht⟩ := exists_extracts p H s
  refine ⟨u^(p^t),Subgroup.pow_mem _ hu _, by rw [map_pow,ht.fixes _ hr], ?_⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [pow_add,pow_mul]
  exact fun h => hs.regular u (h.trans (orderOf_pow_dvd _))

/-- Pull back coefficients only along regular lifts. -/
private def liftRegularPart (p : ℕ) (a : k[H]) : k[G] :=
  fromCoeffs fun x => if p ∣ orderOf x then 0 else a.coeff (f x)

omit hp [CharP k p] [Finite H] in
private theorem central_lift {a : k[H]} (ha : Central a) : Central (liftRegularPart f p a) := by
  refine central_of_coeff fun x y h => ?_
  rw [liftRegularPart, coeff_fromCoeffs, coeff_fromCoeffs, order_congr h,
    ha.coeff (x := f x) (y := f y) (congrArg (ConjClasses.map f) h)]

omit [CharP k p] in
private theorem push_lift (hk : IsPGroup p f.ker) {a : k[H]}
    (ha : ∀ y, a.coeff y ≠ 0 →
      y ∈ (centralizer (f.ker : Set G)).map f ∧ ¬ p ∣ orderOf y) :
    push f (liftRegularPart f p a) = a := by
  ext y
  let _ := Fintype.ofFinite G
  change Finsupp.mapDomain f (liftRegularPart f p a).coeff y = a.coeff y
  rw [Finsupp.mapDomain_apply,Finsupp.sum_fintype _ _ (by simp)]
  simp only [Finsupp.single_apply, liftRegularPart, coeff_fromCoeffs]
  by_cases hz : a.coeff y = 0
  · rw [hz]
    refine Finset.sum_eq_zero fun x _ => ?_
    split
    · rename_i he
      rw [← he, hz, ite_self]
    rfl
  obtain ⟨x,hc,rfl,hx⟩ := regular_lift f (ha y hz).1 (ha y hz).2
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _),ite_eq_left rfl,ite_eq_right hx]
  intro u _ hu
  split
  · rename_i he
    exact ite_eq_left (by_contra fun h => hu (unique_regular f hk hc hx h he.symm))
  rfl

private theorem sub_support (T : Subgroup H) {y : H}
    (hy : (push T.subtype (pSum p k T ^ 2)).coeff y ≠ 0) :
    ∃ u : T, u.val = y ∧ ¬ p ∣ centSize u := by
  have h : y ∈ T := by_contra fun hn => hy (out_coeff _ hn)
  refine ⟨⟨y,h⟩,rfl,fun hr => hy ?_⟩
  rw [in_coeff T _ (⟨y,h⟩ : T)]
  exact pSum_square_support _ hr

variable [IsAlgClosed k]

/-- A projective simple of the quotient inflates to a block with no extra
defect inside the centralizer of the kernel. Here the defect group itself
centralizes the kernel. -/
private theorem defect_in_kernel (hf : Surjective f) (hk : IsPGroup p f.ker)
    (X : ProjectiveClasses k H) {b : Center k G} (hb : IsBlockIdempotent b)
    (hs : Selected b.val (inflate f hf X.val)) {D : Subgroup G}
    (hD : IsDefectGroup k p b.val D) (hc : D ≤ centralizer (f.ker : Set G)) : D ≤ f.ker := by
  let T := (centralizer (f.ker : Set G)).map f
  have : T.Normal := Normal.map inferInstance f hf
  let a := push T.subtype (pSum p k T ^ 2)
  have ha : Central a := by rw [show a = _ from map_pow _ _ _]; exact (sum_normal p T).pow _
  let w := inCenter (central_lift f (p:=p) ha)
  obtain ⟨φ,hφ⟩ := scalarCharacter (inflate f hf X.val)
  have h1 : φ w = 1 := by
    apply (selected_iff_scalar hφ _).mp
    rw [selected_inflate]
    change Selected (push f (liftRegularPart f p a)) X.val
    rw [push_lift f hk]
    · exact projective_sub T X
    intro y hy
    obtain ⟨u,rfl,hu⟩ := sub_support T hy
    refine ⟨u.property,fun h => hu ?_⟩
    rw [Subgroup.orderOf_coe] at h
    exact h.trans (order_dvd_cent (Commute.refl _))
  intro z hz
  by_contra hn
  apply one_ne_zero (h1.symm.trans (hb.apply_eq_zero_of_brauerProjection_eq_zero
    ((selected_iff_scalar hφ b).mp hs) hD ?_))
  rw [brauerProjection_eq_zero_iff]
  intro y hy
  change (liftRegularPart f p a).coeff y = 0
  rw [liftRegularPart, coeff_fromCoeffs]
  split
  · rfl
  by_contra he
  obtain ⟨u,hu,hp'⟩ := sub_support T he
  let v : T := ⟨f z, z,hc hz,rfl⟩
  have hpz : PElem p (f z) := by
    obtain ⟨s,he⟩ := hD.isPGroup (⟨z,hz⟩ : D)
    exact ⟨s, by rw [← map_pow,show z^(p^s) = 1 from congrArg Subtype.val he,map_one]⟩
  have hm : Commute v u := by
    apply Subtype.ext
    change f z * u.val = u.val * f z
    rw [hu]
    exact ((show Commute z y from mem_centralizer_iff.mp hy _ hz).map f).eq
  apply hn
  apply hpz.eq_one
  change ¬ p ∣ orderOf v.val
  rw [Subgroup.orderOf_coe]
  exact fun h => hp' (h.trans (order_dvd_cent hm))

/-! ## Abelian defect forces every weight subgroup to be a defect group -/

variable {B : Center k G} {D : Subgroup G}

private theorem local_block (hB : IsBlockIdempotent B) (W : Weight.Pair p k G)
    (hW : Selected (atSubgroup W.1.val B.val) W.2.val) :
    ∃ b : Center k (N W.1.val),
      IsInducedBlock k (N W.1.val).subtype Subtype.val_injective b B ∧
      Selected b.val (inflate (π W.1.val) (QuotientGroup.mk'_surjective _) W.2.val) := by
  let Y := inflate (π W.1.val) (QuotientGroup.mk'_surjective _) W.2.val
  obtain ⟨φ,hφ⟩ := scalarCharacter Y
  obtain ⟨b, ⟨hb,hb'⟩, -⟩ := existsUnique_isBlockIdempotent_apply_eq_one φ
  refine ⟨b,?_,(selected_iff_scalar hφ b).mpr hb'⟩
  by_contra hn
  have hz := congrArg φ (hB.centerBrauerCorrespondent_mul_eq_zero W.1.property
    le_normalizer (centralizer_le_normalizer _) le_rfl hb hb' hn)
  rw [map_mul, hb', mul_one, map_zero] at hz
  apply one_ne_zero (Eq.trans _ hz)
  symm
  apply (selected_iff_scalar hφ _).mp
  rw [coe_centerBrauerCorrespondent, ← mark_eq_correspondent]
  exact (selected_inflate _ _ _ _).mpr (by rwa [← atSubgroup_eq W.1.property (central_val B)])

omit [Finite G] in
private theorem abelian_sub {R : Subgroup (N D)} {E : Subgroup G}
    (hab : IsMulCommutative E) (h : R.map (N D).subtype ≤ E) :
    R ≤ centralizer (R : Set (N D)) := by
  intro r hr
  apply mem_centralizer_iff.mpr
  intro u hu
  apply Subtype.ext
  exact mem_centralizer_iff.mp ((le_centralizer_iff_isMulCommutative.mpr hab)
    (h (mem_map_of_mem _ hr))) _ (h (mem_map_of_mem _ hu))

private theorem local_defect (hB : IsBlockIdempotent B) (hd : IsDefectGroup k p B.val D)
    (hab : IsMulCommutative D) (W : Weight.Pair p k G)
    (hW : Selected (atSubgroup W.1.val B.val) W.2.val) :
    ∃ b : Center k (N W.1.val),
      IsInducedBlock k (N W.1.val).subtype Subtype.val_injective b B ∧
      IsDefectGroup k p b.val (W.1.val.subgroupOf (N W.1.val)) := by
  obtain ⟨b,hb,hy⟩ := local_block hB W hW
  have h := hb.isBlockIdempotent_left
  obtain ⟨R,hR⟩ := h.exists_isDefectGroup p
  obtain ⟨E,hE,le⟩ := hb.exists_isDefectGroup_le hR
  obtain ⟨g,rfl⟩ := hB.isDefectGroup_conj hd hE
  have he : IsMulCommutative (MulAut.conj g • D : Subgroup G) := by
    change IsMulCommutative (D.map (MulAut.conj g).toMonoidHom)
    infer_instance
  have hl := h.subgroupOf_le_of_isDefectGroup W.1.property le_normalizer le_rfl hR
  have hk : (π W.1.val).ker = W.1.val.subgroupOf (N W.1.val) := QuotientGroup.ker_mk' _
  have hu : R ≤ (π W.1.val).ker := by
    apply defect_in_kernel _ (QuotientGroup.mk'_surjective _) _ W.2 h hy hR
    · rw [hk]; exact (abelian_sub he le).trans (centralizer_le hl)
    · rw [hk]; exact W.1.property.comap_subtype
  rw [hk] at hu
  exact ⟨b,hb,(le_antisymm hu hl) ▸ hR⟩

/-- Alperin's second consequence. For an abelian defect group all selected
weights have their subgroup conjugate to D. -/
theorem abelian_defect (hB : IsBlockIdempotent B) (hd : IsDefectGroup k p B.val D)
    (hab : IsMulCommutative D) :
    simpleCount (brauerCorrespondent (D := D) (centralizer_le_normalizer _) B.val)
       = simpleCount B.val := by
  have h := (isBlock_iff B).mpr hB
  refine le_antisymm (normalizer_bound h.central h.idempotent hd) ?_
  rw [← mark_eq_correspondent, defect_contribution h.central h.idempotent hd,
    simpleCount, central_idempotent_weight_card p k G B.val h.central h.idempotent]
  let Q : PSub p G := ⟨D,hd.isPGroup⟩
  refine Nat.card_le_card_of_surjective (weightAt h.central Q) ?_
  rintro ⟨c,hc⟩
  induction c using Quotient.inductionOn with
  | _ W =>
    obtain ⟨b,hb,hq⟩ := local_defect hB hd hab W hc
    have hw := hb.isDefectGroup_of_normalizer_le (D := W.1.val) le_rfl hq
    obtain ⟨g,hg⟩ := hB.isDefectGroup_conj hd hw
    have e : g • Q = W.1 := Subtype.ext hg.symm
    have hcon : Weight.Conjugate (⟨Q,Weight.pull e W.2⟩ : Weight.Pair p k G) W := ⟨g,e,rfl⟩
    exact ⟨⟨_,(belongs_iff h.central hcon).mpr hc⟩,Subtype.ext (Quotient.sound hcon)⟩

end AWC.Block
