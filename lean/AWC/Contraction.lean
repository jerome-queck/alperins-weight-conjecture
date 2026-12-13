module

public import AWC.TransferScalar

/-! # Contracting the averaged rank-one operators -/

@[expose] public section
noncomputable section
namespace AWC.Ordinary
open Function MonoidAlgebra LinearMap
open scoped MonoidAlgebra
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G]

variable [IsAlgClosed k]

theorem contract_one (X : SimpleClass k G) [Fintype G]
    (v w : M X) (φ ψ : M X →ₗ[k] k) :
    ∑ g : G, φ (act X (of k G g⁻¹) w) * ψ (act X (of k G g) v) =
      φ v * factor X * ψ w := by
  have h := congrArg (fun A : Module.End k (M X) => ψ (A w)) (sum_eq X (φ.smulRight v))
  simpa only [conjugationSum_apply,LinearMap.sum_apply,map_sum,mul_apply_eq_comp,
    smulRight_apply,map_smul,smul_eq_mul,trace_smulRight,LinearMap.smul_apply,
    one_apply_eq_self] using h

omit [IsAlgClosed k] in
theorem trace_as_sum {I : Type*} [Fintype I] {V : Type*} [AddCommGroup V]
    [Module k V] [Module.Finite k V] (b : Module.Basis I k V) (A : Module.End k V) :
    trace k V A = ∑ i, b.coord i (A (b i)) := by
  classical
  rw [trace_eq_matrix_trace k b,Matrix.trace]
  simp only [Matrix.diag_apply,LinearMap.toMatrix_apply,Module.Basis.coord_apply]

theorem contract_trace (X : SimpleClass k G) [Fintype G] (w : M X) (φ : M X →ₗ[k] k) :
    ∑ g : G, traces (of k G g) X * φ (act X (of k G g⁻¹) w) = factor X * φ w := by
  let b := Module.finBasis k (M X)
  simp_rw [traces_apply,trace_as_sum b,Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ i, φ (b i) * factor X * b.coord i w := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← contract_one X (b i) w φ (b.coord i)]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = factor X * φ w := by
      have h : ∑ i, φ (b i) * b.coord i w = φ w := by
        have he := LinearMap.congr_fun (b.sum_dual_apply_smul_coord φ) w
        simpa only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] using he
      rw [← h,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring

theorem contract (X : SimpleClass k G) [Fintype G] :
    ∑ g : G, traces (of k G g) X • act X (of k G g⁻¹) = factor X • 1 := by
  ext w
  let b := Module.finBasis k (M X)
  apply b.ext_elem
  intro i
  change b.coord i _ = b.coord i _
  rw [LinearMap.sum_apply,map_sum]
  simp only [LinearMap.smul_apply,one_apply_eq_self,map_smul,smul_eq_mul]
  exact contract_trace X w _

end AWC.Ordinary
