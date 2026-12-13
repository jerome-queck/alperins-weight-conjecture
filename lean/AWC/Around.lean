module

public import AWC.PlaceOfLimits
public import Mathlib.Analysis.Meromorphic.Order

/-! # Local coordinates at finite points and infinity -/

@[expose] public section
noncomputable section
namespace AWC.Sphere
open Function Module TauCeti Polynomial Filter Topology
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

end AWC.Sphere
