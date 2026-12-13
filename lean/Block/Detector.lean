module

public import Block.Invariant
public import AWC.Detector

/-! # The detector restricted to a subgroup with a normal p-subgroup -/

@[expose] public section
noncomputable section
namespace AWC.Block
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
universe u
variable {p : ℕ} {k G : Type u} [Field k] [Group G] [Finite G]
    {P H : Subgroup G} {E : k[G]}

def detector (p : ℕ) (E : k[G]) : k[G] := E * (1 - pSum p k G)

theorem detector_central (he : Central E) : Central (detector p E) :=
  he.mul (central_one.sub pSum_central)

variable [hp : Fact p.Prime] [CharP k p]

theorem detector_support (he : Central E) (hi : IsIdempotentElem E)
    {x : G} (hx : ¬ p ∣ orderOf x) : (detector p E).coeff x = 0 := by
  obtain ⟨s,_,hs⟩ := exists_extracts p G 0
  have h := singular_power hs (E * of k G x⁻¹)
  have hc : Commute E (of k G x⁻¹) := he _
  rw [hc.mul_pow,hi.pow_eq (pow_pos hp.out.pos s).ne',← map_pow (of k G),
    hs.fixes _ (by rwa [orderOf_inv])] at h
  change atOne ((pSum p k G - 1) * (E * of k G x⁻¹)) = 0 at h
  rw [← mul_assoc,← he] at h
  have h' : pairing (E * (pSum p k G - 1)) (of k G x⁻¹) = 0 := h
  rw [pairing_of,inv_inv] at h'
  rw [detector,← neg_sub (pSum p k G) 1,mul_neg,coeff_neg,Finsupp.neg_apply,h',neg_zero]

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

end AWC.Block
