module

public import AWC.SphereSpecialization
public import Mathlib.Topology.Homotopy.Lifting
public import TauCeti.Analysis.Polynomial.SimpleRoots.Covering

/-! # Lifting a simple root on a simply connected open set -/

@[expose] public section
noncomputable section
namespace AWC.Sphere
open Function Module TauCeti Polynomial Filter Topology
variable {V : Type} [Field V] [Algebra Base V] {l m : Filter ℂ} {q : Option ℂ}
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
    exact s.continuous.subtype_val.snd.congr (fun z => by simp [g,z.2])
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
