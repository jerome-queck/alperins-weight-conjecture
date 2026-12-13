module

public import AWC.Cyclic
public import AWC.Density

/-!
# The joint trace

Over an algebraically closed field the traces of the distinct simple modules
are linearly independent. Every additive cyclic functional vanishing on the
radical factors through the tuple of simple traces.
-/

@[expose] public section
noncomputable section
namespace AWC
open scoped MonoidAlgebra
open LinearMap
universe u

section End
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V]
    [Nontrivial V]

theorem dual_pair (k V : Type*) [Field k] [AddCommGroup V] [Module k V]
    [Module.Finite k V] [Nontrivial V] :
    ∃ (w : V) (ψ : V →ₗ[k] k), ψ w = 1 := by
  let b := Module.finBasis k V
  let i := (⟨0, Module.finrank_pos⟩ : Fin (Module.finrank k V))
  exact ⟨b i, b.coord i, by simp [Module.Basis.coord_apply]⟩

theorem trace_surj : Function.Surjective (LinearMap.trace k V) := by
  obtain ⟨w, ψ, hw⟩ := dual_pair k V
  exact fun c => ⟨c • ψ.smulRight w, by rw [map_smul, trace_smulRight, hw, smul_eq_mul, mul_one]⟩

omit [Nontrivial V] in
theorem cyclic_End {B : Type*} [AddCommGroup B] (F : Module.End k V →+ B)
    (hF : ∀ a b, F (a*b) = F (b*a)) {w : V} {ψ : V →ₗ[k] k} (hw : ψ w = 1)
    (T : Module.End k V) : F T = F (trace k V T • ψ.smulRight w) := by
  have hr (φ : V →ₗ[k] k) (v : V) :
      F (φ.smulRight v) = F (trace k V (φ.smulRight v) • ψ.smulRight w) := by
    have e₁ : φ.smulRight v = ψ.smulRight v * φ.smulRight w := by
      ext x
      simp [hw]
    have e₂ : φ.smulRight w * ψ.smulRight v = φ v • ψ.smulRight w := by
      ext x
      simp [smul_smul, mul_comm]
    rw [trace_smulRight, e₁, hF, e₂]
  let b := Module.finBasis k V
  have he : T = ∑ i, (b.coord i).smulRight (T (b i)) := by
    ext x
    rw [LinearMap.sum_apply]
    simpa only [smulRight_apply, Module.Basis.coord_apply, map_sum, map_smul] using
      (congrArg T (b.sum_repr x)).symm
  rw [he, map_sum, map_sum, Finset.sum_smul, map_sum]
  exact Finset.sum_congr rfl fun i _ => hr _ _

theorem trace_pow_prime {p : ℕ} [hp : Fact p.Prime] [CharP k p] (T : Module.End k V) (s : ℕ) :
    trace k V (T ^ (p^s)) = (trace k V T) ^ (p^s) := by
  obtain ⟨w, ψ, hw⟩ := dual_pair k V
  have he : IsIdempotentElem (ψ.smulRight w) := by
    ext x
    simp [hw]
  have h := cyclic_End (cyclicPower (p := p) (trace k V).toAddMonoidHom
    (trace_mul_comm k) s) (fun a b => cyclic_mul_pow (trace_mul_comm k) a b _) hw T
  change trace k V (T ^ (p^s)) = trace k V ((trace k V T • ψ.smulRight w) ^ (p^s)) at h
  rw [h, smul_pow, he.pow_eq (pow_pos hp.out.pos s).ne', map_smul, trace_smulRight, hw, smul_eq_mul, mul_one]

end End

variable {k G : Type u} [Field k] [Group G] [Finite G]

abbrev Operators (k G : Type u) [Field k] [Group G] :=
  (X : SimpleClass k G) → Module.End k (M X)

def joint : k[G] →ₐ[k] Operators k G := AlgHom.pi act

def traces : k[G] →ₗ[k] (SimpleClass k G → k) :=
  LinearMap.pi fun X => (trace k (M X)).comp (act X).toLinearMap

omit [Finite G] in
theorem traces_apply (a : k[G]) (X : SimpleClass k G) :
    traces a X = trace k (M X) (act X a) := rfl

omit [Finite G] in
theorem traces_cyclic (a b : k[G]) : traces (a*b) = traces (b*a) := by
  ext X
  rw [traces_apply, traces_apply, map_mul (act X), map_mul (act X), trace_mul_comm]

theorem traces_pow {p : ℕ} [Fact p.Prime] [CharP k p] (a : k[G]) (s : ℕ) :
    traces (a ^ (p^s)) = traces a ^ (p^s) := by
  ext X
  rw [traces_apply, map_pow (act X), trace_pow_prime, Pi.pow_apply, traces_apply]

variable [IsAlgClosed k]

theorem joint_surjective : Function.Surjective (joint (k := k) (G := G)) := by
  intro t
  obtain ⟨a, ha⟩ := simultaneous_density t
  exact ⟨a, funext ha⟩

theorem traces_surjective : Function.Surjective (traces (k := k) (G := G)) := by
  intro t
  choose d hd using fun X => trace_surj (k := k) (V := M X) (t X)
  obtain ⟨a, ha⟩ := simultaneous_density d
  exact ⟨a, funext fun X => by rw [traces_apply, ha, hd]⟩

theorem cyclic_descent {B : Type*} [AddCommGroup B] (f : k[G] →+ B)
    (hf : ∀ a b, f (a*b) = f (b*a))
    (hz : ∀ a : k[G], (∀ X, act X a = 0) → f a = 0)
    {a : k[G]} (ha : traces a = 0) : f a = 0 := by
  classical
  let _ := Fintype.ofFinite (SimpleClass k G)
  obtain ⟨d, hd⟩ := (joint_surjective (k := k) (G := G)).hasRightInverse
  have respects (x y : k[G]) (h : joint x = joint y) : f x = f y := by
    rw [← sub_eq_zero, ← map_sub]
    exact hz _ fun X => by rw [map_sub, sub_eq_zero]; exact congrFun h X
  let F : Operators k G →+ B :=
    { toFun := fun t => f (d t)
      map_zero' := by rw [← map_zero f]; exact respects _ _ ((hd _).trans (map_zero _).symm)
      map_add' := fun x y => by
        rw [← map_add]; apply respects; rw [hd _, map_add, hd _, hd _] }
  have hF (x y : Operators k G) : F (x*y) = F (y*x) := by
    change f (d _) = f (d _)
    calc
      _ = f (d x * d y) := respects _ _ (by rw [hd _, map_mul, hd _, hd _])
      _ = f (d y * d x) := hf _ _
      _ = _ := respects _ _ (by rw [hd _, map_mul, hd _, hd _])
  have hfa : f a = F (joint a) := respects _ _ (hd _).symm
  rw [hfa, ← LinearMap.sum_single_apply _ (joint a), map_sum]
  refine Finset.sum_eq_zero fun X _ => ?_
  let FX := F.comp (LinearMap.single k (fun X => Module.End k (M X)) X).toAddMonoidHom
  have hFX (x y : Module.End k (M X)) : FX (x*y) = FX (y*x) := by
    change F (Pi.single X (x*y)) = F (Pi.single X (y*x))
    rw [Pi.single_mul, Pi.single_mul, hF]
  obtain ⟨w, ψ, hw⟩ := dual_pair k (M X)
  change FX (act X a) = 0
  rw [cyclic_End FX hFX hw, ← traces_apply, ha, Pi.zero_apply, zero_smul, map_zero]

theorem high_power_vanish {p : ℕ} [Fact p.Prime] [CharP k p] (f : k[G] →+ k)
    (hf : ∀ a b, f (a*b) = f (b*a)) {n s : ℕ} (hs : n ≤ p ^ s)
    (hn : ∀ a : k[G], (∀ X, act X a = 0) → a ^ n = 0)
    {a : k[G]} (ha : traces a = 0) : f (a ^ (p ^ s)) = 0 := by
  refine cyclic_descent (cyclicPower (p := p) f hf s)
    (fun x y => cyclic_mul_pow hf x y _) ?_ ha
  intro b hb
  change f (b ^ (p ^ s)) = 0
  rw [pow_eq_zero_of_le hs (hn b hb), map_zero]

end AWC
