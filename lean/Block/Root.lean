-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import Block.Projection
public import Block.Rank

/-! # The detector restricted to a subgroup with a normal p-subgroup -/

@[expose] public section
noncomputable section
namespace AWC.Block
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
universe u

section
variable {p : ℕ} {k G : Type u} [Field k] [Group G] [Finite G]
    {P H : Subgroup G} {E : k[G]}

def detector (p : ℕ) (E : k[G]) : k[G] := E * (1 - pSum p k G)

theorem detector_central (he : Central E) : Central (detector p E) :=
  he.mul (central_one.sub pSum_central)

variable [hp : Fact p.Prime] [CharP k p]

theorem detector_support (he : Central E) (hi : IsIdempotentElem E)
    {x : G} (hx : ¬ p ∣ orderOf x) : (detector p E).coeff x = 0 := by
  obtain ⟨s,_,hs⟩ := exists_extracts p G 0
  have h := singular_mul_pow hs (pSum_central.sub central_one) pSum_regular he hx
  rw [hi.pow_eq (pow_pos hp.out.pos s).ne', ← he] at h
  rw [detector, ← neg_sub (pSum p k G) 1, mul_neg, coeff_neg, _root_.neg_apply, h, neg_zero]

theorem mark_square_zero (hP : IsPGroup p P) (ht : P ≠ ⊥) :
    mark P H (pSum p k G ^ 2) = 0 := by
  have hd := hP.card_eq_or_dvd.resolve_left (P.one_lt_card_iff_ne_bot.mpr ht).ne'
  ext x
  rw [mark_coeff]
  change _ = (0 : k)
  split
  · next hx =>
    have hc : P ≤ centralizer ({x.val} : Set G) := fun y hy =>
      mem_centralizer_singleton_iff.mpr (show Commute y x.val from hx y hy)
    exact pSum_square_support x.val (hd.trans (card_dvd_of_le hc))
  · rfl

omit [Finite G] hp in
theorem charP_algebra : CharP k[G] p := ⟨fun n => by
  rw [← map_natCast (algebraMap k k[G]) n, map_eq_zero_iff _ (algebraMap k k[G]).injective,
    CharP.cast_eq_zero_iff k p]⟩

theorem mark_detector_pow (hP : IsPGroup p P) (ht : P ≠ ⊥)
    (hc : C P ≤ H) (hn : H ≤ N P) (he : Central E) (hi : IsIdempotentElem E)
    {s : ℕ} (hs : 2 ≤ p^s) : mark P H (detector p E) ^ (p^s) = mark P H E := by
  let _ := charP_algebra (p := p) (k := k) (G := H)
  have hz : (mark P H (pSum p k G))^2 = 0 := by
    rw [sq,← mark_mul hP hc pSum_central pSum_central,← sq,mark_square_zero hP ht]
  have hd : Central (mark P H E) := mark_central hn he
  rw [detector,mul_sub,mul_one,mark_sub,mark_mul hP hc he pSum_central,
    sub_pow_char_pow_of_commute p s (show Commute (mark P H E) _ from hd _),
    (Commute.mul_pow (show Commute (mark P H E) _ from hd _)),pow_eq_zero_of_le hs hz,
    mul_zero,sub_zero]
  exact (mark_idem hP hc he hi).pow_eq (pow_pos hp.out.pos s).ne'

/-- A bound uniform in the central idempotent and the normal p-subgroup. -/
theorem cut_bound (p : ℕ) [Fact p.Prime] (k G : Type u) [Field k] [CharP k p]
    [Group G] [Finite G] (H : Subgroup G) :
    ∃ n, ∀ s : ℕ, n ≤ p^s → ∀ (P : Subgroup G), IsPGroup p P → P ≠ ⊥ →
      P ≤ H → C P ≤ H → H ≤ N P → ∀ E : k[G], Central E → IsIdempotentElem E →
      cut H (detector p E) ^ (p^s) = mark P H E := by
  let _ := charP_algebra (p := p) (k := k) (G := H)
  obtain ⟨n,hn⟩ := radical_nilpotence k H
  refine ⟨max 2 n,fun s hs P hP ht hl hc hn' E he hi => ?_⟩
  have hd := detector_central (p:=p) he
  have hz := hn (cut H (detector p E) - mark P H (detector p E)) (fun X => by
    rw [map_sub,act_cut_eq hP hl hn' hd,sub_self])
  have h := pow_eq_zero_of_le ((le_max_right 2 n).trans hs) hz
  have hcomm : Commute (cut H (detector p E)) (mark P H (detector p E)) :=
    cut_central H hd _
  rw [sub_pow_char_pow_of_commute p s hcomm,sub_eq_zero] at h
  exact h.trans (mark_detector_pow hP ht hc hn' he hi ((le_max_left 2 n).trans hs))

end

/-! ## The rank at the trivial subgroup -/

open Module
variable {p : ℕ} {k G : Type u} [Field k] [Group G] [Finite G] {E : k[G]}

theorem classOp_product {a b : k[G]} (ha : Central a) (hb : Central b) :
    classOp (a*b) = classOp a * classOp b := by
  apply LinearMap.ext
  intro v
  rw [← classes_lift v,classOp_of (ha.mul hb),mul_apply_eq_comp,classOp_of hb,
    classOp_of ha,mul_assoc]

theorem classOp_power {a : k[G]} (ha : Central a) (n : ℕ) :
    classOp a ^ n = classOp (a ^ n) := by
  apply LinearMap.ext
  intro v
  rw [← classes_lift v,classOp_pow ha,classOp_of (ha.pow n)]

theorem classOp_commute {a b : k[G]} (ha : Central a) (hb : Central b) :
    Commute (classOp a) (classOp b) := by
  change _ * _ = _ * _
  rw [← classOp_product ha hb,ha b,classOp_product hb ha]

theorem classOp_idem (he : Central E) (hi : IsIdempotentElem E) :
    IsIdempotentElem (classOp E) := by
  unfold IsIdempotentElem
  rw [← classOp_product he he,hi.eq]

theorem classOp_fixes (he : Central E) (hi : IsIdempotentElem E)
    (x : LinearMap.range (classOp E)) : classOp E x.val = x.val := by
  obtain ⟨v,hv⟩ := x.property
  rw [← hv]
  exact LinearMap.congr_fun (classOp_idem he hi).eq v

variable [hp : Fact p.Prime]

theorem detector_action (he : Central E) (hi : IsIdempotentElem E) (s : ℕ) :
    classOp (detector p E) ^ (p^s) = U p k G ^ (p^s) * classOp E := by
  rw [detector,he _,classOp_product (central_one.sub pSum_central) he,
    (classOp_commute (central_one.sub pSum_central) he).mul_pow,
    (classOp_idem he hi).pow_eq (pow_pos hp.out.pos s).ne']
  rfl

theorem fixes_detector (p : ℕ) [hp : Fact p.Prime] (he : Central E) (hi : IsIdempotentElem E)
    (s : ℕ) (v : ConjClasses G → k) :
    classOp E ((classOp (detector p E) ^ (p^s)) v) = (classOp (detector p E) ^ (p^s)) v := by
  have hc : Commute (classOp E) (U p k G ^ (p^s)) :=
    (classOp_commute he (central_one.sub pSum_central)).pow_right _
  rw [detector_action he hi,← mul_apply_eq_comp,← mul_assoc,hc.eq,mul_assoc,
    (classOp_idem he hi).eq]

variable [IsAlgClosed k] [CharP k p]

theorem detector_idem (he : Central E) (hi : IsIdempotentElem E) :
    IsIdempotentElem (classOp (detector p E) ^ (p^2)) := by
  unfold IsIdempotentElem
  apply LinearMap.ext
  intro v
  change (classOp (detector p E) ^ (p^2)) ((classOp (detector p E) ^ (p^2)) v) = _
  have h := fixes_detector p he hi 2 v
  rw [detector_action he hi] at h ⊢
  rw [mul_apply_eq_comp,h,mul_apply_eq_comp]
  exact U_fixes_ker _ (U_kills_projTr _)

theorem root_power (he : Central E) (hi : IsIdempotentElem E) {s : ℕ} (hs : 2 ≤ s) :
    classOp (detector p E) ^ (p^s) = classOp (detector p E) ^ (p^2) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [pow_add,pow_mul,(detector_idem he hi).pow_eq (pow_pos hp.out.pos n).ne']

omit hp [CharP k p] in
theorem projTr_selected (he : Central E) (hi : IsIdempotentElem E) (v : ConjClasses G → k)
    (x : ProjectiveClasses k G) :
    projTr (classOp E v) x = if Selected E x.val then projTr v x else 0 := by
  rw [← classes_lift v,classOp_of he,projTr_classes,projTr_classes,traces_mul he hi]

theorem detector_rank (p : ℕ) [Fact p.Prime] [CharP k p]
    (he : Central E) (hi : IsIdempotentElem E) :
    finrank k (LinearMap.range (classOp (detector p E) ^ (p^2))) + projCount E = K E := by
  apply rank_remainder (fun i : ProjectiveClasses k G => Selected E i.val)
    (classOp E) _ projTr projTr_surjective (projTr_selected he hi)
  · exact fixes_detector p he hi 2
  · intro v
    rw [detector_action he hi,mul_apply_eq_comp]
    exact U_kills_projTr _
  · intro x hx
    rw [detector_action he hi,mul_apply_eq_comp,classOp_fixes he hi]
    exact U_fixes_ker _ hx

end AWC.Block
