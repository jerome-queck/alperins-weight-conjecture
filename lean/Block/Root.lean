module

public import Block.Rank
public import Block.Detector

/-! # The rank at the trivial subgroup -/

@[expose] public section
noncomputable section
namespace AWC.Block
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
universe u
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
