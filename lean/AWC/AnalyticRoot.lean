-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.SpherePoint
public import Mathlib.Topology.Homotopy.Lifting
public import TauCeti.Analysis.Polynomial.SimpleRoots.Covering

/-! # Specializing separable polynomials over the rational function field -/

@[expose] public section
noncomputable section
namespace AWC.Sphere
open Function Module TauCeti Polynomial Filter Topology
variable {V : Type} [Field V] [Algebra Base V] {l m : Filter ℂ} {q : Option ℂ}

def spec (p : Base[X]) (z : ℂ) : ℂ[X] :=
  ∑ i ∈ Finset.range (p.natDegree + 1), C (rv (p.coeff i) z) * X ^ i

@[simp] theorem spec_coeff (p : Base[X]) (z : ℂ) (i : ℕ) :
    (spec p z).coeff i = rv (p.coeff i) z := by
  simp only [spec,finsetSum_coeff,coeff_C_mul_X_pow,Finset.sum_ite_eq,Finset.mem_range]
  split
  · rfl
  · rename_i h
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    exact (RatFunc.eval_zero _ _).symm

theorem degree_spec (p : Base[X]) (hp : p.Monic) (z : ℂ) :
    (spec p z).natDegree = p.natDegree := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr ?_) ?_
  · intro i hi
    rw [spec_coeff,coeff_eq_zero_of_natDegree_lt hi]
    exact RatFunc.eval_zero _ _
  · rw [spec_coeff,hp.coeff_natDegree]
    exact (RatFunc.eval_one _ _).trans_ne one_ne_zero

def germCoeff : Base →+* Germ (cofinite : Filter ℂ) ℂ[X] where
  toFun x := ↑(fun z => C (rv x z))
  map_zero' := Germ.coe_eq.mpr (Eventually.of_forall fun _ => by simp [rv])
  map_one' := Germ.coe_eq.mpr (Eventually.of_forall fun _ => by simp [rv])
  map_add' x y := Germ.coe_eq.mpr ((Values.rational.add x y).mono fun z h =>
    (congrArg (C : ℂ →+* ℂ[X]) h).trans (map_add C _ _))
  map_mul' x y := Germ.coe_eq.mpr ((Values.rational.mul x y).mono fun z h =>
    (congrArg (C : ℂ →+* ℂ[X]) h).trans (map_mul C _ _))

def germSpec : Base[X] →+* Germ (cofinite : Filter ℂ) ℂ[X] :=
  eval₂RingHom germCoeff (↑(fun _ : ℂ => (X : ℂ[X])))

theorem germSpec_eq (p : Base[X]) : germSpec p = ↑(spec p) := by
  change eval₂ germCoeff _ _ = Germ.coeRingHom _ _
  rw [eval₂_eq_sum_range]
  have h : spec p = ∑ i ∈ Finset.range (p.natDegree+1),
      fun z => C (rv (p.coeff i) z) * X ^ i := by ext; simp [spec,Finset.sum_apply]
  rw [h,map_sum]
  rfl

theorem germSpec_monomial (x : Base) (n : ℕ) :
    germSpec (C x * X ^ n) = ↑(fun z => C (rv x z) * (X : ℂ[X])^n) := by
  rw [map_mul,map_pow]
  unfold germSpec
  simp only [coe_eval₂RingHom,eval₂_C,eval₂_X]
  rfl

theorem germSpec_derivative (p : Base[X]) :
    germSpec (derivative p) = Germ.map derivative (germSpec p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,map_add,hp,hq,map_add,germSpec_eq,germSpec_eq]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => (map_add derivative _ _).symm)
  | monomial n x =>
    rw [← C_mul_X_pow_eq_monomial,derivative_C_mul_X_pow,germSpec_monomial]
    have he : (↑(rv (x * n)) : Germ (cofinite : Filter ℂ) ℂ) = Germ.ofFun (fun z => rv x z * n) := by
      change Values.rational.germ (x * n) = _
      rw [map_mul,map_natCast]
      rfl
    rw [germSpec_monomial]
    exact Germ.coe_eq.mpr ((Germ.coe_eq.mp he).mono fun z h => by
      change C (rv (x * n) z) * X ^ (n-1) = derivative (C (rv x z) * X ^ n)
      rw [derivative_C_mul_X_pow,h])

theorem spec_separable {p : Base[X]} (hp : p.Separable) :
    ∀ᶠ z in cofinite, (spec p z).Separable := by
  obtain ⟨a,b,h⟩ := hp
  have hh := congrArg germSpec h
  rw [map_add,map_mul,map_mul,map_one,germSpec_derivative,germSpec_eq,germSpec_eq,germSpec_eq] at hh
  have he : (Germ.ofFun (fun z => spec a z * spec p z + spec b z * derivative (spec p z)) :
    Germ (cofinite : Filter ℂ) ℂ[X]) = Germ.ofFun (fun _ : ℂ => (1 : ℂ[X])) := hh
  exact (Germ.coe_eq.mp he).mono fun z hz => ⟨spec a z,spec b z,hz⟩

/-! ## Lifting a simple root on a simply connected open set -/

open Set

theorem analytic_root {U : Set ℂ} (ho : IsOpen U) [SimplyConnectedSpace U]
    (f : ℂ → ℂ[X]) {d : ℕ} (hd : 0 < d)
    (ha : ∀ i ≤ d, AnalyticOnNhd ℂ (fun z => (f z).coeff i) U)
    (he : ∀ z ∈ U, (f z).natDegree = d) (hs : ∀ z ∈ U, (f z).Separable) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧ ∀ z ∈ U, (f z).IsRoot (g z) := by
  classical
  let _ := ho.locallyPathConnectedSpace
  let F : U → ℂ[X] := fun z => f z
  have hc := TauCeti.Polynomial.isCoveringMap_fst_isRoot (F:=F) (d:=d)
    (fun i hi => continuousOn_iff_continuous_domRestrict.mp (ha i hi).continuousOn)
    (fun z => he _ z.2) (fun z => hs _ z.2)
  obtain ⟨u⟩ := (inferInstance : Nonempty U)
  obtain ⟨a,ha'⟩ := IsAlgClosed.exists_root (F u)
    (natDegree_pos_iff_degree_pos.mp (hd.trans_eq (he _ u.2).symm)).ne'
  obtain ⟨s,⟨-,h⟩,-⟩ := hc.existsUnique_continuousMap_lifts (ContinuousMap.id U)
    u ⟨(u,a),ha'⟩ rfl
  let g (z : ℂ) := if hz : z ∈ U then (s ⟨z,hz⟩).1.2 else 0
  have hr (z : ℂ) (hz : z ∈ U) : (f z).IsRoot (g z) := by
    rw [show g z = _ from dite_eq_left hz]
    let w : U := ⟨z,hz⟩
    change (F w).IsRoot (s w).1.2
    have hx : (s w).1.1 = w := congrFun h w
    have h' := (s w).2
    rw [hx] at h'
    exact h'
  have hg : ContinuousOn g U := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact s.continuous.subtypeVal.snd.congr (fun z => by simp [g,z.2])
  refine ⟨g,TauCeti.Polynomial.analyticOnNhd_of_continuousOn_isRoot ho ha
    (fun z hz => (he z hz).le) hg hr ?_,hr⟩
  exact fun z hz => (hs z hz).eval₂_derivative_ne_zero (RingHom.id ℂ) (hr _ hz)

theorem branches {p : Base[X]} (hp : p.Monic) (hs : p.Separable) (hd : 0 < p.natDegree) :
    ∃ T : Set ℂ, T.Finite ∧ ∀ U : Set ℂ, IsOpen U → SimplyConnectedSpace U → Disjoint U T →
      ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧ ∀ z ∈ U, (spec p z).IsRoot (g z) := by
  let good (z : ℂ) := (spec p z).Separable ∧ ∀ i ≤ p.natDegree, AnalyticAt ℂ (rv (p.coeff i)) z
  have h : ∀ᶠ z in cofinite, good z := by
    refine (spec_separable hs).and ?_
    filter_upwards [(Finset.range (p.natDegree+1)).eventually_all.mpr
      (fun i _ => rv_analytic (p.coeff i))] with z hz i hi
    exact hz _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  refine ⟨_,eventually_cofinite.mp h,?_⟩
  intro U ho hsc hdis
  have hu (z : ℂ) (hz : z ∈ U) : good z := not_not.mp (disjoint_left.mp hdis hz)
  exact analytic_root ho (spec p) hd (fun i hi z hz => by
    simp only [spec_coeff]; exact (hu _ hz).2 _ hi)
    (fun z _ => degree_spec p hp z) (fun z hz => (hu z hz).1)

end AWC.Sphere
