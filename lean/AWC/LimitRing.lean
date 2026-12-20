-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.SpherePoint
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic
public import Mathlib.Analysis.Meromorphic.Order

/-! # The valuation ring of algebraic functions with finite limits -/

@[expose] public section
noncomputable section
namespace AWC.Sphere
open Function Module TauCeti Polynomial Filter Topology

section
section
namespace Values
variable {V : Type} [Field V] {l m : Filter ℂ} (b : Values V l)

theorem neg (x : V) : b.val (-x) =ᶠ[l] -b.val x :=
  Germ.coe_eq.mp (map_neg b.germ x)

theorem sub (x y : V) : b.val (x-y) =ᶠ[l] b.val x - b.val y :=
  Germ.coe_eq.mp (map_sub b.germ x y)

theorem pow (x : V) (n : ℕ) : b.val (x^n) =ᶠ[l] b.val x ^ n :=
  Germ.coe_eq.mp (map_pow b.germ x n)

theorem unit {x : V} (hx : x ≠ 0) : ∀ᶠ z in l, b.val x z * b.val x⁻¹ z = 1 := by
  have h := b.mul x x⁻¹
  rw [mul_inv_cancel₀ hx] at h
  exact h.symm.trans b.one

theorem inv (x : V) : b.val x⁻¹ =ᶠ[l] (b.val x)⁻¹ := by
  by_cases hx : x = 0
  · subst x
    filter_upwards [b.zero] with z hz
    simp [show b.val 0 z = 0 from hz]
  filter_upwards [b.unit hx] with z hz
  exact (inv_eq_of_mul_eq_one_right hz).symm

theorem div (x y : V) : b.val (x/y) =ᶠ[l] b.val x / b.val y := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact (b.mul _ _).trans (EventuallyEq.rfl.mul (b.inv _))

def bounded (x : V) := ∃ a : ℂ, Tendsto (b.val x) l (𝓝 a)

def settled := ∀ x : V, b.bounded x ∨ b.bounded x⁻¹

def ring (hs : b.settled) : ValuationSubring V where
  carrier := {x | b.bounded x}
  zero_mem' := ⟨0,tendsto_const_nhds.congr' b.zero.symm⟩
  one_mem' := ⟨1,tendsto_const_nhds.congr' b.one.symm⟩
  add_mem' := by
    rintro x y ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u+v,(hu.add hv).congr' (b.add x y).symm⟩
  mul_mem' := by
    rintro x y ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u*v,(hu.mul hv).congr' (b.mul x y).symm⟩
  neg_mem' := by
    rintro x ⟨u,hu⟩
    exact ⟨-u,hu.neg.congr' (b.neg x).symm⟩
  mem_or_inv_mem' := hs

theorem bounded_inv {x : V} {c : ℂ} (h : Tendsto (b.val x) l (𝓝 c)) (hc : c ≠ 0) :
    b.bounded x⁻¹ := ⟨_,(h.inv₀ hc).congr' (b.inv x).symm⟩

theorem not_bounded_inv [l.NeBot] {x : V} (hx : x ≠ 0) (h : Tendsto (b.val x) l (𝓝 0)) :
    ¬b.bounded x⁻¹ := by
  rintro ⟨c,hc⟩
  have hh : Tendsto (fun _ : ℂ => (1:ℂ)) l (𝓝 (0*c)) := (h.mul hc).congr' (b.unit hx)
  exact zero_ne_one ((zero_mul c).symm.trans (tendsto_nhds_unique hh tendsto_const_nhds))

theorem proper [l.NeBot] {x : V} (hs : b.settled) (hx : x ≠ 0)
    (h : Tendsto (b.val x) l (𝓝 0)) : b.ring hs ≠ ⊤ := by
  intro he
  apply b.not_bounded_inv hx h
  change x⁻¹ ∈ b.ring hs
  rw [he]
  trivial

end Values

end

/-! ## Recognizing places of function fields from limits -/

namespace Values
variable {V : Type} [Field V] [Algebra ℂ V] {l m : Filter ℂ}
    {b : Values V l} {P : Place ℂ V}

def AtPlace (b : Values V l) (P : Place ℂ V) : Prop :=
  ∀ x, P.valuation x ≤ 1 ↔ b.bounded x

theorem AtPlace.zero [l.NeBot] (h : b.AtPlace P) {x : V} :
    P.valuation x < 1 ↔ Tendsto (b.val x) l (𝓝 0) := by
  by_cases hx : x = 0
  · subst x
    exact iff_of_true (by rw [map_zero]; exact zero_lt_one) (tendsto_const_nhds.congr' b.zero.symm)
  have ht : P.valuation x < 1 ↔ ¬ b.bounded x⁻¹ := by
    have hp : 0 < P.valuation x := lt_of_le_of_ne zero_le (Ne.symm (mt (map_eq_zero _).mp hx))
    rw [← h,map_inv₀,not_le,one_lt_inv₀ hp]
  constructor
  · intro hl
    obtain ⟨c,hc⟩ := (h x).mp hl.le
    have hz : c = 0 := by_contra fun hn => (ht.mp hl) (b.bounded_inv hc hn)
    exact hz ▸ hc
  exact fun hb => ht.mpr (b.not_bounded_inv hx hb)

theorem exists_place [l.NeBot] (hf : IsFunctionField ℂ V) (hs : b.settled)
    (hk : ∀ c : ℂ, b.bounded (algebraMap ℂ V c)) {x : V}
    (hx : x ≠ 0) (ht : Tendsto (b.val x) l (𝓝 0)) :
    ∃ P : Place ℂ V, b.AtPlace P := by
  let A := b.ring hs
  have hk' : ∀ c : ℂ, algebraMap ℂ V c ∈ A := hk
  have ha : A ≠ ⊤ := b.proper hs hx ht
  refine ⟨Place.ofValuationSubring hf hk' ha,fun y => ?_⟩
  rw [← Place.mem_integers_iff,Place.integers_ofValuationSubring]
  exact Iff.rfl

variable [Algebra Base V] [IsScalarTower ℂ Base V] [FiniteDimensional Base V]

theorem AtPlace.above [l.NeBot] (h : b.AtPlace P) {q : Option ℂ}
    (hp : Tendsto (b.val (algebraMap Base V (param q))) l (𝓝 0)) :
    P.restrict ℂ Base = point q := by
  rw [point_iff,Place.valuation_lt_one_iff_ord_pos _ (param_ne q),
    ← Place.ord_algebraMap_pos_iff]
  exact (P.valuation_lt_one_iff_ord_pos ((map_ne_zero (algebraMap Base V)).mpr (param_ne q))).mp (h.zero.mpr hp)

end Values

end

/-! ## Local coordinates at finite points and infinity -/

open Bornology (cobounded)

def around : Option ℂ → Filter ℂ
  | none => cobounded ℂ
  | some c => 𝓝[≠] c

instance around_ne (q : Option ℂ) : (around q).NeBot := by
  cases q <;> unfold around <;> infer_instance

theorem around_le (q : Option ℂ) : around q ≤ cofinite := by
  cases q with
  | none => exact Bornology.le_cofinite ℂ
  | some c => exact nhdsNE_le_cofinite c

def loc : Option ℂ → ℂ → ℂ
  | none => Inv.inv
  | some c => (· - c)

def unc : Option ℂ → ℂ → ℂ
  | none => Inv.inv
  | some c => (· + c)

@[simp] theorem loc_unc (q : Option ℂ) (z : ℂ) : loc q (unc q z) = z := by
  cases q <;> simp [loc,unc]

@[simp] theorem unc_loc (q : Option ℂ) (z : ℂ) : unc q (loc q z) = z := by
  cases q <;> simp [loc,unc]

theorem tendsto_loc (q : Option ℂ) : Tendsto (loc q) (around q) (𝓝[≠] 0) := by
  cases q with
  | none => exact tendsto_inv₀_cobounded'
  | some c =>
    rw [around,loc,tendsto_nhdsWithin_iff]
    refine ⟨?_,?_⟩
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s:={c}ᶜ) ((tendsto_id (x:=𝓝 c)).sub_const c))
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact sub_ne_zero.mpr hx

theorem tendsto_unc (q : Option ℂ) : Tendsto (unc q) (𝓝[≠] 0) (around q) := by
  cases q with
  | none => exact tendsto_inv₀_nhdsNE_zero
  | some c =>
    rw [around,unc,tendsto_nhdsWithin_iff]
    refine ⟨?_,?_⟩
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s:={(0:ℂ)}ᶜ)
        ((tendsto_id (x:=𝓝 (0:ℂ))).add_const c))
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact fun he => hx (add_right_cancel (he.trans (zero_add c).symm))

theorem tendsto_around_iff {q : Option ℂ} {f : ℂ → ℂ} {l : Filter ℂ} :
    Tendsto f (around q) l ↔ Tendsto (f ∘ unc q) (𝓝[≠] 0) l := by
  refine ⟨fun h => h.comp (tendsto_unc q),fun h => ?_⟩
  simpa [Function.comp_def] using h.comp (tendsto_loc q)

theorem rv_param (q : Option ℂ) : rv (param q) =ᶠ[cofinite] loc q := by
  have hx : rv (RatFunc.X : Base) = id := by ext; simp [rv]
  cases q with
  | none =>
    have h : rv (RatFunc.X⁻¹ : Base) =ᶠ[cofinite] (rv RatFunc.X)⁻¹ := Values.rational.inv _
    rw [hx] at h
    exact h
  | some c =>
    have h : rv (param (some c)) =ᶠ[cofinite] rv RatFunc.X - rv (algebraMap ℂ Base c) :=
      Values.rational.sub _ _
    rw [hx] at h
    exact h.trans (Eventually.of_forall fun z => by
      simp [rv,loc,show algebraMap ℂ Base = RatFunc.C from RatFunc.algebraMap_eq_C])

theorem param_limit (q : Option ℂ) : Tendsto (rv (param q)) (around q) (𝓝 0) :=
  ((tendsto_loc q).mono_right nhdsWithin_le_nhds).congr' ((rv_param q).filter_mono (around_le q)).symm

/-! ## The algebraic places on the sphere are the analytic limit rings -/

def HasLimit (f : ℂ → ℂ) (l : Filter ℂ) :=
  (∃ c, Tendsto f l (𝓝 c)) ∨ Tendsto f l (cobounded ℂ)

theorem meromorphic_limit {f : ℂ → ℂ} {q : Option ℂ} (hf : MeromorphicAt (f ∘ unc q) 0) :
    HasLimit f (around q) := by
  unfold HasLimit
  simp_rw [tendsto_around_iff]
  rcases le_or_gt 0 (meromorphicOrderAt (f ∘ unc q) 0) with hn|hn
  · exact Or.inl (tendsto_nhds_of_meromorphicOrderAt_nonneg hf hn)
  exact Or.inr (tendsto_cobounded_of_meromorphicOrderAt_neg hn)

theorem Values.settled_of_limits {V : Type} [Field V] {l : Filter ℂ} (b : Values V l)
    (h : ∀ x, HasLimit (b.val x) l) : b.settled := by
  intro x
  rcases h x with hx|hx
  · exact Or.inl hx
  exact Or.inr ⟨0,(tendsto_inv₀_cobounded.comp hx).congr' (b.inv x).symm⟩

theorem unc_mero (q : Option ℂ) : MeromorphicAt (unc q) 0 := by
  have hi : MeromorphicAt (id : ℂ → ℂ) 0 := analyticAt_id.meromorphicAt
  cases q with
  | none => exact hi.inv
  | some c => exact hi.add (.const c 0)

theorem mero_eval (q : Option ℂ) (p : ℂ[X]) :
    MeromorphicAt (fun z => p.eval (unc q z)) 0 := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [Polynomial.eval_add]
    exact hf.add hg
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact (MeromorphicAt.const c 0).mul ((unc_mero q).pow n)

theorem rv_limit (q : Option ℂ) (x : Base) : HasLimit (rv x) (around q) :=
  meromorphic_limit ((mero_eval q x.num).div (mero_eval q x.denom))

theorem rv_const (c : ℂ) : rv (algebraMap ℂ Base c) = fun _ => c := by
  funext z
  rw [rv,show algebraMap ℂ Base = RatFunc.C from RatFunc.algebraMap_eq_C,RatFunc.eval_C]
  rfl

theorem base_limit (q : Option ℂ) :
    (Values.rational.restrict (around_le q)).AtPlace (point q) := by
  let b := Values.rational.restrict (around_le q)
  have hs := b.settled_of_limits (rv_limit q)
  have hc (c : ℂ) : b.bounded (algebraMap ℂ Base c) :=
    ⟨c,by change Tendsto (rv _) _ _;rw [rv_const];exact tendsto_const_nhds⟩
  obtain ⟨P,hp⟩ := Values.exists_place (IsFunctionField.ratFunc ℂ) hs hc (param_ne q) (param_limit q)
  have he : P = point q := point_iff.mpr (hp.zero.mpr (param_limit q))
  exact he ▸ hp

theorem rv_bounded {q : Option ℂ} {x : Base} (hx : (point q).valuation x ≤ 1) :
    ∃ c : ℂ, Tendsto (rv x) (around q) (𝓝 c) :=
  (base_limit q x).mp hx

end AWC.Sphere
