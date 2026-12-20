-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import Block.NormalizerBlock
public import Block.RootReduction
public import TauCeti.RepresentationTheory.BrauerCharacter.LinearIndependent

/-!
# Numerical blockwise Alperin weight conjecture with Brauer characters

The left side counts distinct characteristic-zero functions on p-regular
elements. The right side uses ordinary characters of normalizer quotients.
Both sides use one reduction of the algebraic integers. The argument below
uses TauCeti's linear independence theorem to rule out collisions.
-/

@[expose] public section
noncomputable section
namespace AWC
open Block Block.Character
open scoped MonoidAlgebra
universe u

namespace Block.Character

variable (p : ℕ) [hp : Fact p.Prime] {k F G : Type u} [Field k] [IsAlgClosed k] [CharP k p]
    [Field F] [IsAlgClosed F] [CharZero F] [Group G] [Finite G]
    (σ : Integers F →+* k)

local instance : NeZero (regularPart p G) := ⟨(Nat.ordCompl_pos p Nat.card_pos.ne').ne'⟩

local instance : NeZero (regularPart p G : k) :=
  ⟨(CharP.cast_eq_zero_iff k p _).not.mpr (Nat.not_dvd_ordCompl hp.out Nat.card_pos.ne')⟩

/-- Irreducible Brauer characters in E as functions on the p-regular elements. -/
def IBr (E : k[G]) : Set ({g : G // p.Coprime (orderOf g)} → F) :=
  {f | ∃ S : Irrep k G, S.ρ.asAlgebraHom E = 1 ∧
    (fun g => S.ρ.brauerCharacter p (liftRoots σ (regularPart p G)) g.val) = f}

omit [Finite G] in
theorem regular_dvd (g : G) (hg : p.Coprime (orderOf g)) : orderOf g ∣ regularPart p G :=
  Nat.dvd_ordCompl_of_dvd_not_dvd (orderOf_dvd_natCard g) (hp.out.coprime_iff_not_dvd.mp hg)

/-- The function values are precisely the sums of lifted eigenvalues, with
multiplicity. All eigenvalues use the same reduction as the block test. -/
theorem mem_IBr_iff (E : k[G]) (f : {g : G // p.Coprime (orderOf g)} → F) :
    f ∈ IBr p σ E ↔ f ∈ BrauerValues p σ E := by
  constructor
  · rintro ⟨S, hS, rfl⟩
    refine ⟨S, hS, fun g => ?_⟩
    obtain ⟨b, d, hb, hd⟩ := Representation.exists_basis_apply_eq_smul
      (ρ := S.ρ) (regular_dvd p g.val g.property)
    let z := fun i => liftRoots σ _ (rootsOfUnity.mkOfPowEq (d i) (hd i))
    refine ⟨b, fun i => integralRoot (z i), fun i => ⟨?_, ?_⟩, ?_⟩
    · exact (mem_rootsOfUnity' _ (z i).val).mp (z i).property
    · dsimp only [z]
      rw [liftRoots_spec]
      exact hb i
    dsimp only
    rw [Representation.brauerCharacter_eq_sum_of_apply_eq_smul _ _ _ g.property b hb]
    exact Finset.sum_congr rfl fun i _ => TauCeti.rootsOfUnityLift_of_pow_eq_one _ (hd i)
  rintro ⟨S, hS, hs⟩
  refine ⟨S, hS, funext fun g => ?_⟩
  obtain ⟨b, z, hb, he⟩ := hs g
  rw [he, Representation.brauerCharacter_eq_sum_of_apply_eq_smul _ _ _ g.property b
    (d := fun i => σ (z i)) (fun i => (hb i).2)]
  refine Finset.sum_congr rfl fun i _ => ?_
  let u := rootsOfUnity.mkOfPowEq (z i : F) (hb i).1
  change TauCeti.rootsOfUnityLift (liftRoots σ _) ((liftRoots σ _).symm u).val.val = _
  rw [TauCeti.rootsOfUnityLift_coe, MulEquiv.apply_symm_apply]
  rfl

def brauer (X : SimpleClass k G) (g : {g : G // p.Coprime (orderOf g)}) : F :=
  X.out.ρ.brauerCharacter p (liftRoots σ (regularPart p G)) g.val

theorem brauer_injective : Function.Injective (brauer (G := G) p σ) := by
  refine (TauCeti.linearIndependent_brauerCharacter p (regular_dvd p) (liftRoots σ (regularPart p G))
    (fun X : SimpleClass k G => X.out.ρ) ?_).injective
  exact fun X Y hxy => ⟨fun e => hxy ((Quotient.out_eq X).symm.trans
    (((Irrep.cls_eq_iff X.out Y.out).mpr ⟨e⟩).trans (Quotient.out_eq Y)))⟩

def brauerEquiv (E : k[G]) : {X : SimpleClass k G // Selected E X} ≃ IBr p σ E := by
  let f : {X : SimpleClass k G // Selected E X} → IBr p σ E := fun X =>
    ⟨brauer p σ X.val, X.val.out, (selected_cls E _).mp (by
      change Selected E (Quotient.mk _ X.val.out)
      rw [Quotient.out_eq]
      exact X.property), rfl⟩
  refine Equiv.ofBijective f ⟨fun _ _ h => Subtype.ext
    (brauer_injective p σ (congrArg Subtype.val h)), ?_⟩
  rintro ⟨_, S, hS, rfl⟩
  refine ⟨⟨S.cls, (selected_cls E S).mpr hS⟩, Subtype.ext ?_⟩
  obtain ⟨e⟩ := (Irrep.cls_eq_iff S.cls.out S).mp (Quotient.out_eq _)
  funext g
  exact congrFun (e.brauerCharacter_eq p (liftRoots σ (regularPart p G))) g.val

theorem brauer_count_pos (E : k[G]) (h : IsBlock E) : 0 < Nat.card (IBr p σ E) := by
  obtain ⟨X, hx⟩ := h.simple
  rw [← Nat.card_congr (brauerEquiv p σ E)]
  let _ : Nonempty {Y : SimpleClass k G // Selected E Y} := ⟨X, hx⟩
  exact Nat.card_pos

end Block.Character

end AWC
