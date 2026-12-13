module

public import Block.Matrix
public import Block.SectionMass
public import Block.Witt
public import AWC.Generate

/-! # A common trace bound for all subgroup chains -/

@[expose] public section
noncomputable section
namespace AWC.Block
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

theorem mark_bot (H : Subgroup G) (E : k[G]) : mark ⊥ H E = cut H E := by
  ext x
  rw [mark_coeff,cut_coeff,C_bot,ite_eq_left (mem_top _)]

theorem cut_detector_top (E : k[G]) :
    cut ⊤ (detector p E) = detector p (cut ⊤ E) := by
  have h1 : cut ⊤ (1 : k[G]) = 1 := by
    have hz := cut_of_mem (R:=k) (⊤ : Subgroup G) (mem_top (1 : G))
    change cut ⊤ (of k G 1) = of k (⊤ : Subgroup G) 1 at hz
    rwa [map_one (of k G),map_one (of k (⊤ : Subgroup G))] at hz
  have h2 : cut ⊤ (pSum p k G) = pSum p k (⊤ : Subgroup G) := by
    ext x
    rw [cut_coeff,pSum,pSum,coeff_fromCoeffs,coeff_fromCoeffs,pelem_coe]
  rw [detector,cut_mul (fun x hx => (hx (mem_top _)).elim),map_sub,h1,h2]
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
  obtain ⟨m,hm⟩ := Finite.bddAbove_range n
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
theorem reduces_lifted (E : k[G]) : Reduces constantCoeff (lifted p E) (detector p E) := by
  intro x
  rw [lifted,coeff_fromCoeffs,constantCoeff_apply,teichmuller_coeff_zero]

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
  exact moment_rank WittVector.ker_constantCoeff (cut_central H (lifted_central he))
    (cut_central H (detector_central he)) ((reduces_lifted E).cut H) j s h1

end AWC.Block
