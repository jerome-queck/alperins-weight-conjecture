module

public import AWC.Inflation
public import AWC.Finiteness
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective

/-! Higman's criterion and vanishing on groups with nontrivial normal p-subgroups. -/

@[expose] public section

noncomputable section
namespace AWC

open scoped MonoidAlgebra
open MonoidAlgebra

universe u
variable {p : ℕ} {k G H : Type u} [Field k] [Group G] [Group H]

section Trace
variable [Fintype G] {M : Type u} [AddCommGroup M] [Module k M] [Module k[G] M]
  [IsScalarTower k k[G] M]

theorem expand_action (a : k[G]) (v : M) :
    ∑ g : G, a.coeff g • (single g (1 : k) • v) = a • v := by
  have he : ∑ g : G, single g (a.coeff g) = a := by
    rw [← Finsupp.sum_fintype _ _ (fun g => single_zero g), sum_coeff_single]
  conv_rhs => rw [← he, Finset.sum_smul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← smul_assoc, smul_single, smul_eq_mul, mul_one]

/-- The projective criterion for simple modules, proved by splitting the cyclic
surjection in one direction and averaging a linear section in the other. -/
theorem higman [IsSimpleModule k[G] M] :
    Module.Projective k[G] M ↔
      ∃ t : Module.End k M, ∀ v : M,
        ∑ g : G, single g (1 : k) • t (single g⁻¹ (1 : k) • v) = v := by
  have := IsSimpleModule.nontrivial k[G] M
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  let s := LinearMap.toSpanSingleton k[G] M m
  have hs : Function.Surjective s := IsSimpleModule.toSpanSingleton_surjective k[G] hm
  rw [Module.Projective.iff_split_of_projective s hs]
  constructor
  · rintro ⟨i, hi⟩
    let c : M →ₗ[k] k := (Finsupp.lapply 1).comp
      ((coeffLinearEquiv k).toLinearMap.comp (i.restrictScalars k))
    refine ⟨(LinearMap.toSpanSingleton k M m).comp c, fun v => ?_⟩
    change ∑ g : G, single g (1 : k) • ((i (single g⁻¹ (1 : k) • v)).coeff 1 • m) = v
    simp only [map_smul, smul_eq_mul, coeff_single_mul_apply, inv_inv, mul_one, one_mul]
    have eq := LinearMap.congr_fun hi v
    change i v • m = v at eq
    refine Eq.trans ?_ ((expand_action (i v) m).trans eq)
    exact Finset.sum_congr rfl fun g _ => smul_comm _ _ _
  · rintro ⟨t, ht⟩
    obtain ⟨i, hi⟩ := Module.projective_lifting_property (s.restrictScalars k) t hs
    refine ⟨i.sumOfConjugatesEquivariant G, ?_⟩
    ext v
    rw [LinearMap.comp_apply, LinearMap.sumOfConjugatesEquivariant_apply, map_sum,
      LinearMap.id_apply]
    refine Eq.trans ?_ (ht v)
    refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g => ?_
    rw [LinearMap.conjugate_apply, map_smul]
    simp only [Equiv.inv_apply, inv_inv]
    exact congrArg (fun w => single g⁻¹ (1 : k) • w)
      (LinearMap.congr_fun hi (single g (1 : k) • v))

end Trace

theorem Irrep.projective_iff [Finite G] (S : Irrep k G) :
    Module.Projective k[G] S.ρ.asModule ↔ S.HasTraceOne := by
  let _ := Fintype.ofFinite G
  rw [higman (k := k) (G := G)]
  let e := S.ρ.asModuleEquiv
  have act (g : G) (v : S.ρ.asModule) : e (single g (1 : k) • v) = S.ρ g (e v) := by
    exact (S.ρ.asModuleEquiv_map_smul _ _).trans (by simp [e])
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨e.toLinearMap.comp (t.comp e.symm.toLinearMap), fun v => ?_⟩
    have h := congrArg e (ht (e.symm v))
    rw [map_sum, e.apply_symm_apply] at h
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [act, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe]
    rw [show e.symm (S.ρ g⁻¹ v) = single g⁻¹ (1 : k) • e.symm v from
      S.ρ.asModuleEquiv_symm_map_rho _ _]
  · rintro ⟨t, ht⟩
    refine ⟨e.symm.toLinearMap.comp (t.comp e.toLinearMap), fun v => ?_⟩
    apply e.injective
    rw [map_sum]
    refine Eq.trans ?_ (ht (e v))
    exact Finset.sum_congr rfl fun g _ => by simp only [act, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]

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
