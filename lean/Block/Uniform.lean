-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import Mathlib.RingTheory.WittVector.DiscreteValuationRing
public import Mathlib.RingTheory.WittVector.Complete
public import Block.Matrix
public import Block.Root
public import Block.Rank

/-! # Detecting integer identities with Witt vectors -/

@[expose] public section
noncomputable section
namespace AWC.Block

section
open WittVector
variable {p : ℕ} [hp : Fact p.Prime] {k : Type*} [Field k] [CharP k p] [PerfectRing k p]

omit [PerfectRing k p] in
theorem witt_charZero : CharZero (WittVector p k) := by
  apply (CharZero.charZero_iff_forall_prime_ne_zero _).mpr
  intro q hq he
  have h : (q : k) = 0 := by
    simpa only [map_natCast,map_zero] using congrArg (constantCoeff (p := p) (R := k)) he
  have heq := (Nat.prime_dvd_prime_iff_eq hp.out hq).mp ((CharP.cast_eq_zero_iff k p q).mp h)
  exact WittVector.p_ne_zero p k (by rwa [← heq] at he)

theorem witt_separated {x : WittVector p k}
    (h : ∀ n : ℕ, (p : WittVector p k) ^ (n+1) ∣ x) : x = 0 := by
  ext n
  have hx := (mem_span_p_pow_iff_le_coeff_eq_zero x (n+1)).mp
    (Ideal.mem_span_singleton.mpr (h n)) n (Nat.lt_succ_self _)
  simpa using hx

theorem eq_of_witt_dvd (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
    {x y : ℕ} (h : ∀ n : ℕ, (p : WittVector p k) ^ (n+1) ∣ x - (y : WittVector p k)) : x = y := by
  let _ := witt_charZero (p := p) (k := k)
  exact Nat.cast_injective (R := WittVector p k) (sub_eq_zero.mp (witt_separated h))

end

/-! ## A common trace bound for all subgroup chains -/

open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
universe u
open Module WittVector
variable {p : ℕ} {k G : Type u} [Field k] [Group G] [Finite G]
    {E : k[G]} {P H : Subgroup G}

structure State (p : ℕ) (P H : Subgroup G) : Prop where
  group : IsPGroup p P
  lower : P ≤ H
  cent : C P ≤ H
  upper : H ≤ N P

omit [Finite G] in
theorem C_bot : C (⊥ : Subgroup G) = ⊤ := by
  ext x
  refine iff_of_true ?_ (mem_top _)
  intro a ha
  rw [mem_bot.mp ha,one_mul,mul_one]

omit [Finite G] in
theorem root_state : State p (⊥ : Subgroup G) ⊤ :=
  ⟨IsPGroup.of_bot,bot_le,le_top,by rw [N,normalizer_eq_top]⟩

omit [Finite G] in
theorem mark_bot (H : Subgroup G) (E : k[G]) : mark ⊥ H E = cut H E := by
  ext x
  rw [mark_coeff,cut_coeff,C_bot,ite_eq_left (mem_top _)]

theorem cut_detector_top (E : k[G]) :
    cut ⊤ (detector p E) = detector p (cut ⊤ E) := by
  let e := (topEquiv (G := G)).symm
  have h (a : k[G]) : push e.toMonoidHom a = cut ⊤ a :=
    push_coeff e a _ fun x => (cut_coeff ⊤ a (e x)).symm
  have hs : push e.toMonoidHom (pSum p k G) = pSum p k (⊤ : Subgroup G) := by
    rw [h]
    ext x
    rw [cut_coeff,pSum,pSum,coeff_fromCoeffs,coeff_fromCoeffs,pelem_coe]
  rw [← h, ← h, detector, map_mul, map_sub, map_one, hs]
  rfl

def rootCorrection (E : k[G]) (P H : Subgroup G) : ℕ :=
  if P = ⊥ then projCount (mark P H E) else 0

variable [hp : Fact p.Prime] [CharP k p] [IsAlgClosed k]

theorem uniform_rank (p : ℕ) [Fact p.Prime] [CharP k p] (he : Central E)
    (hi : IsIdempotentElem E) :
    ∃ j : ℕ, ∀ (P H : Subgroup G), State p P H →
      IsIdempotentElem (classOp (cut H (detector p E)) ^ (p^j)) ∧
      finrank k (LinearMap.range (classOp (cut H (detector p E)) ^ (p^j))) +
        rootCorrection E P H = K (mark P H E) := by
  choose n hn using cut_bound p k G
  obtain ⟨m,hm⟩ := (Set.finite_range n).bddAbove
  let j := max 2 m
  refine ⟨j,fun P H h => ?_⟩
  have hc := mark_central h.upper he
  have hd := mark_idem h.group h.cent he hi
  by_cases ht : P = ⊥
  · subst P
    have hH := h.cent
    rw [C_bot] at hH
    have heq := top_unique hH
    subst H
    rw [rootCorrection,ite_eq_left rfl,mark_bot,cut_detector_top]
    rw [mark_bot] at hc hd
    rw [root_power hc hd (le_max_left _ _)]
    exact ⟨detector_idem hc hd,detector_rank p hc hd⟩
  have hb : n H ≤ p^j := (show n H ≤ m from hm ⟨H,rfl⟩).trans
    ((le_max_right _ _).trans (Nat.lt_pow_self (Nat.Prime.one_lt (Fact.out : p.Prime))).le)
  rw [classOp_power (cut_central H (detector_central he)),
    hn H j hb P h.group ht h.lower h.cent h.upper E he hi,rootCorrection,ite_eq_right ht,Nat.add_zero]
  exact ⟨classOp_idem hc hd,rfl⟩

def lifted (p : ℕ) [Fact p.Prime] (E : k[G]) : (WittVector p k)[G] :=
  fromCoeffs fun x => teichmuller p ((detector p E).coeff x)

omit [CharP k p] [IsAlgClosed k] in
theorem lifted_central (he : Central E) : Central (lifted p E) := by
  apply central_of_coeff
  intro x y h
  rw [lifted,coeff_fromCoeffs,coeff_fromCoeffs,(detector_central he).coeff h]

omit [CharP k p] [IsAlgClosed k] in
theorem reduces_lifted (E : k[G]) :
    mapRingHom G constantCoeff (lifted p E) = detector p E := by
  ext x
  rw [coeff_mapRingHom, lifted,coeff_fromCoeffs,constantCoeff_apply,teichmuller_coeff_zero]

omit [IsAlgClosed k] in
theorem lifted_support (he : Central E) (hi : IsIdempotentElem E) {x : G}
    (hx : ¬ p ∣ orderOf x) : (lifted p E).coeff x = 0 := by
  rw [lifted,coeff_fromCoeffs,detector_support he hi hx,teichmuller_zero]

theorem uniform_trace (p : ℕ) [Fact p.Prime] [CharP k p] (he : Central E)
    (hi : IsIdempotentElem E) :
    ∃ j : ℕ, ∀ s : ℕ, ∀ (P H : Subgroup G), State p P H →
      (p : WittVector p k) ^ (s+1) ∣ moment (p^(j+s)) (cut H (lifted p E)) -
        (Nat.card H : WittVector p k) * ((K (mark P H E) : WittVector p k) - rootCorrection E P H) := by
  obtain ⟨j,hj⟩ := uniform_rank p he hi
  refine ⟨j,fun s P H h => ?_⟩
  obtain ⟨h1,h2⟩ := hj P H h
  rw [← h2,Nat.cast_add,add_sub_cancel_right]
  exact moment_rank (a := cut H (detector p E)) WittVector.ker_constantCoeff
    (cut_central H (lifted_central he)) (by rw [cut_map, reduces_lifted]) j s h1
    (fun _ => IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective)

end AWC.Block
