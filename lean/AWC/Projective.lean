-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.Definitions
public import TauCeti.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.Subrepresentation
public import TauCeti.RepresentationTheory.PGroupInvariants
public import AWC.Finiteness
public import TauCeti.RepresentationTheory.GroupAlgebra.TraceSplit
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective

/-! # Inflation and projective simple modules -/

@[expose] public section
noncomputable section
namespace AWC

/-!
## Inflation along a quotient map

Inflation along epimorphisms is fully faithful. It is essentially surjective
on simple representations if the kernel is a p-group.
-/

section
universe u
variable {p : ℕ} {k G H : Type u} [Field k] [Group G] [Group H]

theorem Irrep.trivial_on_normal [Fact p.Prime] [CharP k p] [Finite G] (S : Irrep k G)
    (P : Subgroup G) [P.Normal] (hP : IsPGroup p P) : P ≤ S.ρ.ker :=
  fun g hg => MonoidHom.mem_ker.mpr
    (DFunLike.congr_fun (S.irr.comp_eq_trivial_of_isPGroup p P hP) (⟨g,hg⟩ : P))

def Irrep.inflate (f : G →* H) (hf : Function.Surjective f) (S : Irrep k H) : Irrep k G where
  V := S.V
  ρ := S.ρ.comp f
  irr := (f.isIrreducible_comp_surjective_iff hf _).mpr S.irr

theorem Irrep.inflate_iso_iff (f : G →* H) (hf : Function.Surjective f) (S T : Irrep k H) :
    Nonempty ((S.inflate f hf).ρ.Equiv (T.inflate f hf).ρ) ↔ Nonempty (S.ρ.Equiv T.ρ) :=
  Representation.nonempty_equiv_comp_iff_of_surjective (ρ := S.ρ) (σ := T.ρ) f hf

def inflate (f : G →* H) (hf : Function.Surjective f) : SimpleClass k H → SimpleClass k G :=
  Quotient.map (Irrep.inflate f hf) (fun {S T} => (Irrep.inflate_iso_iff f hf S T).mpr)

theorem inflate_injective (f : G →* H) (hf : Function.Surjective f) :
    Function.Injective (inflate (k := k) f hf) := by
  intro x y
  induction x using Quotient.inductionOn with
  | _ S =>
    induction y using Quotient.inductionOn with
    | _ T =>
      exact fun h => Quotient.sound ((Irrep.inflate_iso_iff f hf S T).mp (Quotient.exact h))

theorem Irrep.inflated_of_factors (f : G →* H) (hf : Function.Surjective f)
    (S : Irrep k G) (σ : Representation k H S.V) (hσ : σ.comp f = S.ρ) :
    ∃ T : Irrep k H, (T.inflate f hf).cls = S.cls := by
  let T : Irrep k H :=
    { V := S.V, ρ := σ
      irr := (f.isIrreducible_comp_surjective_iff hf σ).mp (by rw [hσ]; exact S.irr) }
  refine ⟨T, (Irrep.cls_eq_iff _ _).mpr ⟨.mk (LinearEquiv.refl k S.V) ?_⟩⟩
  intro g
  change (σ.comp f) g = S.ρ g
  rw [hσ]

theorem inflate_surjective_of_pKernel [Fact p.Prime] [CharP k p] [Finite G]
    (f : G →* H) (hf : Function.Surjective f) (hker : IsPGroup p f.ker) :
    Function.Surjective (inflate (k := k) f hf) := by
  intro x
  induction x using Quotient.inductionOn with
  | _ S =>
    let e := QuotientGroup.quotientKerEquivOfSurjective f hf
    let τ := QuotientGroup.lift f.ker S.ρ (S.trivial_on_normal f.ker hker)
    have he (g : G) : e.symm (f g) = (g : G ⧸ f.ker) := by
      apply e.injective
      rw [e.apply_symm_apply]
      rfl
    obtain ⟨T, hT⟩ := S.inflated_of_factors f hf (τ.comp e.symm.toMonoidHom) (by
      apply MonoidHom.ext
      intro g
      change τ (e.symm (f g)) = S.ρ g
      rw [he]
      rfl)
    exact ⟨T.cls, hT⟩

theorem inflate_surjective_of_equiv (e : G ≃* H) :
    Function.Surjective (inflate (k := k) e.toMonoidHom e.surjective) := by
  intro x
  induction x using Quotient.inductionOn with
  | _ S =>
    obtain ⟨T, hT⟩ := S.inflated_of_factors e.toMonoidHom e.surjective
      (S.ρ.comp e.symm.toMonoidHom) (by ext g; simp)
    exact ⟨T.cls, hT⟩

theorem l_congr (k : Type u) [Field k] (e : G ≃* H) : l k G = l k H :=
  Nat.card_congr (Equiv.ofBijective (inflate (k := k) e.toMonoidHom e.surjective)
    ⟨inflate_injective _ _, inflate_surjective_of_equiv e⟩).symm

end

/-!
## Higman's criterion

Higman's criterion and vanishing on groups with nontrivial normal p-subgroups.
-/

open scoped MonoidAlgebra
open MonoidAlgebra

universe u
variable {p : ℕ} {k G H : Type u} [Field k] [Group G] [Group H]

section Trace
variable [Fintype G] {M : Type u} [AddCommGroup M] [Module k M] [Module k[G] M]
  [IsScalarTower k k[G] M]

/-- Higman's criterion, indexed by g instead of its inverse. -/
theorem higman :
    Module.Projective k[G] M ↔
      ∃ t : Module.End k M, ∀ v : M,
        ∑ g : G, single g (1 : k) • t (single g⁻¹ (1 : k) • v) = v := by
  rw [TauCeti.moduleProjective_iff_exists_sumOfConjugates_eq_id (k := k)]
  refine exists_congr fun t => ?_
  rw [LinearMap.ext_iff]
  refine forall_congr' fun v => ?_
  rw [LinearMap.sumOfConjugates_apply, LinearMap.id_apply]
  apply iff_of_eq
  refine congrArg (· = v) (Fintype.sum_equiv (Equiv.inv G) _ _ fun g => ?_)
  simp only [LinearMap.conjugate_apply, Equiv.inv_apply, inv_inv]

end Trace

theorem Irrep.projective_iff [Finite G] (S : Irrep k G) :
    Module.Projective k[G] S.ρ.asModule ↔ S.HasTraceOne := by
  let _ := Fintype.ofFinite G
  rw [higman (k := k) (G := G)]
  let e := S.ρ.asModuleEquiv
  have act (g : G) (v : S.ρ.asModule) : e (single g (1 : k) • v) = S.ρ g (e v) := by
    exact (S.ρ.asModuleEquiv_map_smul _ _).trans (by simp [e])
  unfold HasTraceOne
  refine e.conj.toEquiv.exists_congr fun t => e.toEquiv.forall_congr fun v => ?_
  rw [← e.injective.eq_iff, map_sum]
  refine iff_of_eq (congrArg (· = e v) (Finset.sum_congr rfl fun g _ => ?_))
  change _ = S.ρ g (e (t (e.symm (S.ρ g⁻¹ (e v)))))
  rw [act, ← act g⁻¹ v, LinearEquiv.symm_apply_apply]

/-- Sum over left cosets, with a proof that the representatives cover G exactly once. -/
theorem sum_cosets [Fintype G] (P : Subgroup G) [Fintype P] [Fintype (G ⧸ P)]
    {A : Type*} [AddCommMonoid A] (f : G → A) :
    ∑ g : G, f g = ∑ q : G ⧸ P, ∑ a : P, f (q.out * a.val) := by
  let φ : (G ⧸ P) × P → G := fun x => x.1.out * x.2.val
  have hs : Function.Surjective φ := by
    intro g
    let q : G ⧸ P := g
    have h : q.out⁻¹ * g ∈ P := QuotientGroup.eq.mp (Quotient.out_eq' q)
    exact ⟨(q, ⟨_, h⟩), by simp [φ]⟩
  have hc : Fintype.card ((G ⧸ P) × P) = Fintype.card G :=
    Fintype.card_congr Subgroup.groupEquivQuotientProdSubgroup.symm
  have hb := (Fintype.bijective_iff_surjective_and_card φ).mpr ⟨hs, hc⟩
  rw [← (Equiv.ofBijective φ hb).sum_comp f, Fintype.sum_prod_type]
  rfl

theorem sum_eq_zero_of_invariant [Fact p.Prime] [CharP k p] [Fintype G]
    {V : Type u} [AddCommGroup V] [Module k V] (P : Subgroup G)
    (hP : IsPGroup p P) (hne : P ≠ ⊥) (f : G → V)
    (hf : ∀ g : G, ∀ a : P, f (g * a.val) = f g) : ∑ g, f g = 0 := by
  let _ := Fintype.ofFinite P
  let _ := Fintype.ofFinite (G ⧸ P)
  have hd : p ∣ Nat.card P := hP.card_eq_or_dvd.resolve_left
    (P.one_lt_card_iff_ne_bot.mpr hne).ne'
  have hz : (Fintype.card P : k) = 0 := by
    rw [← Nat.card_eq_fintype_card]
    exact (CharP.cast_eq_zero_iff k p _).mpr hd
  rw [sum_cosets P]
  simp only [hf, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, hz,
    zero_smul, smul_zero]

theorem Irrep.not_projective [Finite G] [Fact p.Prime] [CharP k p] (S : Irrep k G)
    (P : Subgroup G) [P.Normal] (hP : IsPGroup p P) (hne : P ≠ ⊥) :
    ¬ Module.Projective k[G] S.ρ.asModule := by
  rw [S.projective_iff]
  let _ := Fintype.ofFinite G
  rintro ⟨t, ht⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : S.V)
  apply hv
  refine (ht v).symm.trans (sum_eq_zero_of_invariant (k := k) P hP hne _ ?_)
  intro g a
  have h := MonoidHom.mem_ker.mp (S.trivial_on_normal P hP a.property)
  have hi := MonoidHom.mem_ker.mp (S.trivial_on_normal P hP (P.inv_mem a.property))
  simp only [mul_inv_rev, map_mul, h, hi, one_mul, mul_one]

theorem z_of_normal [Finite G] [Fact p.Prime] (k : Type u) [Field k] [CharP k p]
    (P : Subgroup G) [P.Normal] (hP : IsPGroup p P) (hne : P ≠ ⊥) : z k G = 0 := by
  have : IsEmpty (ProjectiveClasses k G) := ⟨by
    rintro ⟨_, S, _, hs⟩
    exact S.not_projective P hP hne hs⟩
  simp [z]

theorem z_of_coprime [Finite G] (k : Type u) [Field k] [CharP k p]
    (hp : ¬ p ∣ Nat.card G) : z k G = l k G := by
  have : NeZero (Nat.card G : k) := ⟨fun h => hp ((CharP.cast_eq_zero_iff k p _).mp h)⟩
  have hall : ProjectiveClasses k G = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    induction x using Quotient.inductionOn with
    | _ S => exact ⟨S, rfl, Module.projective_of_isSemisimpleRing ..⟩
  rw [z, hall, Nat.card_congr (Equiv.Set.univ _)]
  rfl

section Equiv
variable [Finite G] [Finite H]

theorem projective_inflate_equiv (e : G ≃* H) (S : Irrep k H) :
    Module.Projective k[G] (S.inflate e.toMonoidHom e.surjective).ρ.asModule ↔
      Module.Projective k[H] S.ρ.asModule := by
  rw [Irrep.projective_iff, Irrep.projective_iff]
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite H
  have eq (t : Module.End k S.V) (v : S.V) :
      ∑ g : G, S.ρ (e g) (t (S.ρ (e g⁻¹) v)) =
        ∑ h : H, S.ρ h (t (S.ρ h⁻¹ v)) :=
    Fintype.sum_equiv e.toEquiv _ _ fun g => by simp
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, fun v => (eq t v).symm.trans (ht v)⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, fun v => (eq t v).trans (ht v)⟩

def projectiveEmbedding (k : Type u) [Field k] (e : G ≃* H) :
    ProjectiveClasses k H ↪ ProjectiveClasses k G where
  toFun x := ⟨inflate e.toMonoidHom e.surjective x.val, by
    obtain ⟨S, hS, h⟩ := x.property
    rw [← hS]
    exact ⟨_, rfl, (projective_inflate_equiv e S).mpr h⟩⟩
  inj' := fun _ _ h => Subtype.ext (inflate_injective e.toMonoidHom e.surjective
    (congrArg Subtype.val h))

theorem z_congr (k : Type u) [Field k] (e : G ≃* H) : z k G = z k H :=
  Nat.le_antisymm (Nat.card_le_card_of_injective _ (projectiveEmbedding k e.symm).injective)
    (Nat.card_le_card_of_injective _ (projectiveEmbedding k e).injective)

end Equiv

end AWC
