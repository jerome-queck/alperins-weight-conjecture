-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import Block.Vanishing
public import Block.Weights

/-! # Blockwise reduction along subgroup chains -/

@[expose] public section
noncomputable section
namespace AWC.Block
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
universe u

/-! ## Compatibility of local weights at consecutive subgroups -/

section
section
variable {p : ℕ} {k G L : Type u} [Field k] [Group G] [Group L]
    [Finite G] [Finite L] {U P H Q : Subgroup G} {V : Subgroup L} {E : k[G]}

omit [Finite G] [Finite L] in
theorem push_comp (f : G →* L) {B : Type u} [Group B] (g : L →* B) (a : k[G]) :
    push g (push f a) = push (g.comp f) a := by
  exact coeff_injective (Finsupp.mapDomain_comp (f := f) (g := g) (v := a.coeff)).symm

theorem projCount_quot [U.Normal] [V.Normal] (e : G ≃* L)
    (hs : ∀ x : G, x ∈ U ↔ e x ∈ V)
    (a : k[G]) (b : k[L]) (hab : ∀ x, a.coeff x = b.coeff (e x)) :
    projCount (push (QuotientGroup.mk' U) a) = projCount (push (QuotientGroup.mk' V) b) := by
  let g := (QuotientGroup.mk' V).comp e.toMonoidHom
  let q := QuotientGroup.liftEquiv U (φ:=g) ((QuotientGroup.mk'_surjective _).comp e.surjective)
    (by ext x; exact (hs x).trans (QuotientGroup.eq_one_iff (N:=V) (e x)).symm)
  have he : q.toMonoidHom.comp (QuotientGroup.mk' U) = g := MonoidHom.ext fun _ => rfl
  rw [projCount_push q,push_comp,he,← push_coeff e a b hab, push_comp]

omit [Finite G] in
theorem cent_subgroup (h : Q ≤ H) (x : H) :
    x ∈ C (Q.subgroupOf H) ↔ x.val ∈ C Q := by
  refine ⟨fun hx t ht => congrArg Subtype.val (hx ⟨t,h ht⟩ ht),?_⟩
  exact fun hx t ht => Subtype.ext (hx t.val ht)

def nIso (h : Q ≤ H) : N (Q.subgroupOf H) ≃* (H ⊓ N Q : Subgroup G) :=
  (MulEquiv.subgroupCongr ((subgroupOf_normalizer_eq h).symm.trans
    (inf_subgroupOf_left (N Q) H).symm)).trans (subgroupOfEquivOfLe inf_le_left)

def nextIso (h : Q ≤ H) :
    N (Q.subgroupOf H) ≃* N (Q.subgroupOf (H ⊓ N Q)) :=
  (nIso h).trans ((nIso (le_inf h le_normalizer)).trans
    (MulEquiv.subgroupCongr (inf_eq_left.mpr inf_le_right))).symm

omit [Finite G] in
theorem nextIso_val (h : Q ≤ H) (x : N (Q.subgroupOf H)) :
    (nextIso h x).val.val = x.val.val := rfl

omit [Finite G] in
theorem step_coeff (h : P ≤ Q) (hq : Q ≤ H) (x : N (Q.subgroupOf H)) :
    (mark (Q.subgroupOf H) (N (Q.subgroupOf H)) (mark P H E)).coeff x =
    (mark (Q.subgroupOf (H ⊓ N Q)) (N (Q.subgroupOf (H ⊓ N Q)))
      (mark Q (H ⊓ N Q) E)).coeff (nextIso hq x) := by
  simp only [mark_coeff,cent_subgroup hq,cent_subgroup (le_inf hq le_normalizer),nextIso_val]
  by_cases hx : x.val.val ∈ C Q
  · have hy : x.val.val ∈ C P := centralizer_le h hx
    simp [hx,hy]
  simp [hx]

def chainTerm (E : k[G]) (P H : Subgroup G) := term (mark P H E) (P.subgroupOf H)

variable [Fact p.Prime] [CharP k p]

theorem term_step (he : Central E) (h : State p P H) (q : between p P H Q) :
    term (mark P H E) (Q.subgroupOf H) = chainTerm E Q (H ⊓ N Q) := by
  let e := nextIso q.2.1
  have hc := h.next q
  have hQ := q.2.2.of_equiv (subgroupOfEquivOfLe q.2.1).symm
  have hQ' := q.2.2.of_equiv (subgroupOfEquivOfLe hc.lower).symm
  rw [chainTerm,term,term,Nat.card_congr e.toEquiv,
    atSubgroup_eq hQ (mark_central h.upper he),
    atSubgroup_eq hQ' (mark_central hc.upper he)]
  exact congrArg (Nat.card (N (Q.subgroupOf (H ⊓ N Q))) * ·)
    (projCount_quot e (fun _ => Iff.rfl) _ _ (step_coeff q.1 q.2.1))

end

/-! ## Weight mass as a sum over the next subgroup -/

variable {p : ℕ} {k G : Type u} [Field k] [Group G] [Finite G]
    {P H : Subgroup G} {E : k[G]} [Fintype (Subgroup G)] [Fact p.Prime] [CharP k p]

theorem mass_chain (he : Central E) (h : State p P H) :
    mass p (mark P H E) =
      ∑ Q : Subgroup G, if between p P H Q then chainTerm E Q (H ⊓ N Q) else 0 := by
  let _ := Fintype.ofFinite (PSub p H)
  let i (A : PSub p H) := A.val.map H.subtype
  have hinj : Injective i := fun _ _ heq => Subtype.ext (map_injective H.subtype_injective heq)
  unfold mass
  apply Fintype.sum_of_injective i hinj
  · intro Q hq
    exact ite_eq_right (fun ht => hq ⟨⟨Q.subgroupOf H,
      ht.2.2.of_equiv (subgroupOfEquivOfLe ht.2.1).symm⟩,map_subgroupOf_eq_of_le ht.2.1⟩)
  intro A
  have hi : (i A).subgroupOf H = A.val :=
    comap_map_eq_self_of_injective H.subtype_injective _
  by_cases ha : P ≤ i A
  · have hb : between p P H (i A) := ⟨ha,map_subtype_le _,A.property.map _⟩
    rw [ite_eq_left hb,← term_step he h hb,hi]
  have hn : ¬ P.subgroupOf H ≤ A.val := fun hl => ha
    ((map_subgroupOf_eq_of_le h.lower).symm.le.trans (map_mono hl))
  let _ := normal_subgroupOf_of_le_normalizer h.upper
  have hz := local_z_zero k A.property
    (h.group.of_equiv (subgroupOfEquivOfLe h.lower).symm) hn
  rw [ite_eq_right (fun hb => ha hb.1), term,projCount_zero _ hz,mul_zero]

def higher (R : Type*) [CommRing R] (E : k[G]) (P H : Subgroup G) : R :=
  if P = ⊥ then 0 else (chainTerm E P H : R)

def reducedL (R : Type*) [CommRing R] (E : k[G]) (P H : Subgroup G) : R :=
  (Lmass E P H : R) - (Nat.card H : R) * rootCorrection E P H

theorem chain_weight_sum (R : Type*) [CommRing R] (he : Central E) (h : State p P H) :
    chainSum p (higher R E) P H =
      (mass p (mark P H E) : R) - (Nat.card H : R) * rootCorrection E P H := by
  rw [mass_chain he h,Nat.cast_sum,eq_sub_iff_add_eq]
  have heq : (Nat.card H : R) * rootCorrection E P H =
      ∑ Q : Subgroup G, if Q = ⊥ then
        (if between p P H Q then (chainTerm E Q (H ⊓ N Q) : R) else 0) else 0 := by
    rw [Fintype.sum_ite_eq',N,normalizer_eq_top,inf_of_le_left le_top]
    by_cases ht : P = ⊥
    · subst P
      rw [ite_eq_left h.self,rootCorrection,ite_eq_left rfl,chainTerm,bot_subgroupOf,
        term_bot,Nat.cast_mul]
    rw [rootCorrection,ite_eq_right ht,Nat.cast_zero,mul_zero,
      ite_eq_right (show ¬ between p P H ⊥ from fun q => ht (le_bot_iff.mp q.1))]
  rw [heq,chainSum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Q _ => ?_
  unfold higher
  by_cases hb : between p P H Q
  · rw [ite_eq_left hb, ite_eq_left hb, ite_eq_left hb]
    by_cases hq : Q = ⊥
    · rw [ite_eq_left hq, ite_eq_left hq,zero_add]
    rw [ite_eq_right hq, ite_eq_right hq,add_zero]
  rw [ite_eq_right hb, ite_eq_right hb, ite_eq_right hb,Nat.cast_zero,ite_self,zero_add]

theorem mass_of_cancel (R : Type*) [CommRing R] (he : Central E)
    (h : Cancels p (reducedL R E))
    (ih : ∀ P H : Subgroup G, State p P H → P ≠ ⊥ → Holds p (mark P H E)) :
    (Nat.card (⊤ : Subgroup G) : R) * simpleCount (mark ⊥ ⊤ E) =
      (mass p (mark ⊥ ⊤ E) : R) := by
  have hh (P H : Subgroup G) (hs : State p P H) (hp : P ≠ ⊥) :
      reducedL R E P H = chainSum p (higher R E) P H := by
    rw [chain_weight_sum R he hs,← ih P H hs hp,reducedL,Lmass]
  have hh' := h.root (higher R E) (by simp [higher]) hh
  rw [chain_weight_sum R he root_state,reducedL,Lmass,Nat.cast_mul,sub_left_inj] at hh'
  exact hh'

end

/-! ## The weighted genus-one criterion for blockwise equality -/

variable {p : ℕ} {k G : Type u} {R : Type*} [Group G] [Finite G] [CommRing R]

def Supported (p : ℕ) (d : R[G]) : Prop :=
  ∀ x : G, ¬ p ∣ orderOf x → d.coeff x = 0

omit [Finite G] in
theorem support_cut {w : R[G]} (hp : Supported p w) (H : Subgroup G) : Supported p (cut H w) := by
  intro x hx
  rw [cut_coeff]
  exact hp _ (by rw [← show H.subtype x = x.val from rfl,orderOf_injective _ H.subtype_injective]; exact hx)

def Decomposes (p b n : ℕ) (d : R[G]) [Fintype (Subgroup G)] : Prop :=
  ∃ w : Subgroup G → R,
    (∀ H : Subgroup G, moment n (cut H d) = ∑ J, if J ≤ H then w J else 0) ∧
    ∀ J : Subgroup G, CoreFree p J → (p : R)^b ∣ w J

/-- At arbitrarily large exponents the coefficients attached to images with trivial
normal p-core vanish to any specified p-adic precision. -/
def CriterionAt (p : ℕ) : Prop :=
  ∀ (G : Type u) [Group G] [Finite G] [Fintype (Subgroup G)]
    (R : Type u) [CommRing R] [IsDomain R] [CharZero R] (d : R[G]),
    Central d → Supported p d → ∀ b j : ℕ, ∃ s ≥ j, Decomposes p b (p^s) d

abbrev Criterion : Prop := ∀ (p : ℕ) [Fact p.Prime], CriterionAt.{u} p

variable [Fact p.Prime] [Fintype (Subgroup G)]

theorem Decomposes.cancel {b n : ℕ} {d : R[G]} (h : Decomposes p b n d) :
    let I := Ideal.span {(p : R)^b}
    Cancels p (fun _ H => Ideal.Quotient.mk I (moment n (cut H d))) := by
  let I := Ideal.span {(p : R)^b}
  let q := Ideal.Quotient.mk I
  obtain ⟨w,hw,hv⟩ := h
  apply (cancels_core (fun J => q (w J)) (p := p)
    (fun J hj => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (hv J hj)))).congr
  intro P H _
  rw [hw,map_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  by_cases hJ : J ≤ H
  · rw [ite_eq_left hJ,ite_eq_left hJ]
  rw [ite_eq_right hJ,ite_eq_right hJ,map_zero]

variable [Field k] [CharP k p] [IsAlgClosed k] {E : k[G]}

theorem cancel_lifted (c : CriterionAt.{u} p) (he : Central E) (hi : IsIdempotentElem E) (m : ℕ) :
    Cancels p (reducedL (WittVector p k ⧸ Ideal.span {(p : WittVector p k)^(m+1)}) E) := by
  let _ := witt_charZero (p := p) (k := k)
  let I := Ideal.span {(p : WittVector p k)^(m+1)}
  obtain ⟨j,hj⟩ := uniform_trace p he hi
  obtain ⟨e,he',hd⟩ := c G (WittVector p k) (lifted p E) (lifted_central he)
    (fun _ => lifted_support he hi) (m+1) (j+m)
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le he'
  rw [Nat.add_assoc j] at hd
  apply (hd.cancel.sub (cancel_sections p (WittVector p k ⧸ I) he hi)).congr
  intro P H h
  have hq := Ideal.Quotient.eq (I := I) |>.mpr (Ideal.mem_span_singleton.mpr
    (dvd_trans (pow_dvd_pow _ (Nat.succ_le_succ (Nat.le_add_right m t))) (hj (m+t) P H h)))
  rw [hq,map_mul,map_sub,map_natCast,map_natCast,map_natCast,reducedL,Kmass,Nat.cast_mul,
    mul_sub,sub_sub_sub_cancel_left]

theorem holds_root (c : CriterionAt.{u} p) (he : Central E) (hi : IsIdempotentElem E)
    (ih : ∀ P H : Subgroup G, State p P H → P ≠ ⊥ → Holds p (mark P H E)) :
    Holds p (mark ⊥ ⊤ E) := by
  refine eq_of_witt_dvd p k fun m => ?_
  let I := Ideal.span {(p : WittVector p k)^(m+1)}
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.eq (I := I)).mp
  rw [map_natCast,map_natCast,Nat.cast_mul]
  exact mass_of_cancel _ he (cancel_lifted c he hi m) ih

end AWC.Block
