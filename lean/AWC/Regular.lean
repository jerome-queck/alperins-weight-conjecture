module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.GroupAction.ConjAct

/-! Simultaneous extraction of the prime-to-p parts by a single exponent. -/

@[expose] public section
noncomputable section
namespace AWC
variable {G : Type*} [Group G] {p : ℕ}

def rep (C : ConjClasses G) : G := C.exists_rep.choose

@[simp] theorem mk_rep (C : ConjClasses G) : ConjClasses.mk (rep C) = C :=
  C.exists_rep.choose_spec

theorem order_congr {x y : G} (h : ConjClasses.mk x = ConjClasses.mk y) :
    orderOf x = orderOf y := by
  obtain ⟨a, ha⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  exact SemiconjBy.orderOf_eq a (mul_inv_eq_iff_eq_mul.mp ha)

theorem mk_mul_comm (x y : G) : ConjClasses.mk (x*y) = ConjClasses.mk (y*x) :=
  ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr
    ⟨y, by rw [← mul_assoc, mul_inv_cancel_right]⟩)

abbrev Regular (p : ℕ) (G : Type*) [Group G] :=
  {C : ConjClasses G // ¬ p ∣ orderOf (rep C)}

def regularMk (x : G) (h : ¬ p ∣ orderOf x) : Regular p G :=
  ⟨ConjClasses.mk x, by rw [order_congr (mk_rep (ConjClasses.mk x))]; exact h⟩

structure Extracts (p : ℕ) (G : Type*) [Group G] (s : ℕ) : Prop where
  regular : ∀ x : G, ¬ p ∣ orderOf (x ^ (p^s))
  fixes : ∀ x : G, (¬ p ∣ orderOf x) → x ^ (p^s) = x

theorem exists_extracts (p : ℕ) [hp : Fact p.Prime] (G : Type*) [Group G] [Finite G] (b : ℕ) :
    ∃ s ≥ b, Extracts p G s := by
  let n := Nat.card G
  have hn : n ≠ 0 := Nat.card_pos.ne'
  let a := n.factorization p
  let m := n / p^a
  have ham : p^a * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hc : p.Coprime m := Nat.coprime_ordCompl hp.out hn
  let s := m.totient * (a+b)
  have hs : a+b ≤ s := Nat.le_mul_of_pos_left _ (Nat.totient_pos.mpr (Nat.ordCompl_pos p hn))
  refine ⟨s, by omega, ?_, ?_⟩
  · intro x hbad
    have hd : n ∣ p^s * m := by rw [← ham]; exact Nat.mul_dvd_mul_right (pow_dvd_pow p (by omega : a ≤ s)) m
    have hx : (x ^ (p^s)) ^ m = 1 := by
      rw [← pow_mul]
      exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard x).trans hd)
    exact (hp.out.coprime_iff_not_dvd.mp hc) (hbad.trans (orderOf_dvd_of_pow_eq_one hx))
  · intro x h
    have hd : orderOf x ∣ p^a * m := by rw [ham]; exact orderOf_dvd_natCard x
    have hm := ((hp.out.coprime_iff_not_dvd.mpr h).pow_left a).symm.dvd_of_dvd_mul_left hd
    have hmod : p^s ≡ 1 [MOD m] := by
      rw [show s = m.totient * (a+b) from rfl, pow_mul]
      simpa using (Nat.ModEq.pow_totient hc).pow (a+b)
    exact (pow_eq_pow_of_modEq hmod (orderOf_dvd_iff_pow_eq_one.mp hm)).trans (pow_one x)

end AWC
