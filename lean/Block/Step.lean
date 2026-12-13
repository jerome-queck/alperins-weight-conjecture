module

public import Block.Vanishing
public import Block.Weights

/-! # Compatibility of local weights at consecutive subgroups -/

@[expose] public section
noncomputable section
namespace AWC.Block
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
universe u
variable {p : ℕ} {k G L : Type u} [Field k] [Group G] [Group L]
    [Finite G] [Finite L] {U P H Q : Subgroup G} {V : Subgroup L} {E : k[G]}

omit [Finite G] [Finite L] in
theorem push_comp (f : G →* L) {B : Type u} [Group B] (g : L →* B) (a : k[G]) :
    push g (push f a) = push (g.comp f) a := by
  induction a using on_basis with
  | z => simp
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
  | smul r a ha => rw [map_smul,map_smul,map_smul,ha]
  | basis x => rw [push_of,push_of,push_of]; rfl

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

end AWC.Block
