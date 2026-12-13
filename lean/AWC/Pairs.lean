module

public import AWC.Generate
public import AWC.Inversion

/-! Counting p-singular commuting pairs removes the extra class term. -/

@[expose] public section
noncomputable section
namespace AWC
open scoped Classical
open Subgroup

variable {G : Type*} [Group G] {p : ℕ}

def singPair (p : ℕ) (t : G × G) : Prop := p ∣ orderOf t.1 ∧ Commute t.2 t.1

def pairGroup (t : G × G) : Subgroup G := closure {t.1, t.2}

def singularMass (p : ℕ) (G : Type*) [Group G] : ℤ :=
  (Nat.card G : ℤ) * ((Nat.card (ConjClasses G) : ℤ) - Nat.card (Regular p G))

theorem sing_count (p : ℕ) (G : Type*) [Group G] [Finite G] :
    singularMass p G = (Nat.card {t : G × G // singPair p t} : ℤ) := by
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite (ConjClasses G)
  let v (i : ConjClasses G) := if p ∣ orderOf (rep i) then (1 : ℤ) else 0
  have hv : (Nat.card (ConjClasses G) : ℤ) - Nat.card (Regular p G) = ∑ i, v i := by
    rw [Regular, sum_count, Nat.card_eq_fintype_card]
    have he : (Fintype.card (ConjClasses G) : ℤ) = ∑ _i : ConjClasses G, (1 : ℤ) := by simp
    rw [he, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : p ∣ orderOf (rep i) <;> simp [v,h]
  rw [singularMass, hv, weighted_classes, sum_count, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold v
  rw [order_congr (mk_rep (ConjClasses.mk x))]
  by_cases hx : p ∣ orderOf x
  · simp only [hx, ↓reduceIte, mul_one, singPair, true_and]
    exact centSize_sum x
  · simp [hx, singPair]

theorem pair_incl (H : Subgroup G) (p : ℕ) [Finite G] :
    singularMass p H =
      (Nat.card {t : G × G // singPair p t ∧ pairGroup t ≤ H} : ℤ) := by
  rw [sing_count]
  refine restrict_count (singPair p) (singPair p) pairGroup H
    (fun t : H × H => (t.1.val,t.2.val)) ?_ ?_ ?_
  · intro x y h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  · intro t
    rw [pairGroup, closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨by rintro ⟨⟨x,y⟩,rfl⟩; exact ⟨x.property,y.property⟩,
      fun h => ⟨(⟨t.1,h.1⟩,⟨t.2,h.2⟩),rfl⟩⟩
  · intro t
    simp only [singPair, Subgroup.orderOf_coe, Commute, SemiconjBy]
    exact and_congr_right fun _ => ⟨fun h => Subtype.ext h, fun h => congrArg (fun x : H => x.val) h⟩

theorem center_prime_to_p [Fact p.Prime] [Finite G] (hc : CoreFree p G) :
    ¬ p ∣ Nat.card (center G) := by
  intro hd
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' p hd
  rw [← Subgroup.orderOf_coe] at hx
  have hP : IsPGroup p (zpowers x.val) := IsPGroup.of_card (n := 1)
    (by rw [Nat.card_zpowers, hx, pow_one])
  have he := hc _ (normal_of_le_center (zpowers_le.mpr x.property)) hP
  exact (Fact.out : p.Prime).ne_one (hx.symm.trans (orderOf_eq_one_iff.mpr (zpowers_eq_bot.mp he)))

theorem sieve_pairs [Fact p.Prime] [Finite G] (hc : CoreFree p G) :
    sieve (fun H : Subgroup G => singularMass p H) = 0 := by
  simp_rw [pair_incl]
  rw [sieve_count (singPair p) pairGroup]
  suffices IsEmpty {t : G × G // singPair p t ∧ pairGroup t = ⊤} by simp
  refine ⟨fun ⟨t,⟨hd,hc'⟩,ht⟩ => ?_⟩
  have hle : pairGroup t ≤ centralizer ({t.1} : Set G) := by
    rw [pairGroup, closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨mem_centralizer_singleton_iff.mpr (Commute.refl _),
      mem_centralizer_singleton_iff.mpr hc'⟩
  rw [ht] at hle
  have hm : t.1 ∈ center G := mem_center_iff.mpr fun g =>
    (mem_centralizer_singleton_iff.mp (hle (mem_top g))).eq
  apply center_prime_to_p hc
  rw [← Nat.card_zpowers] at hd
  exact hd.trans (card_dvd_of_le (zpowers_le.mpr hm))

end AWC
