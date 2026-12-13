module

public import AWC.Contraction
public import AWC.CommutatorMatrix

/-! # The commutator sum acts by the square of the transfer scalar -/

@[expose] public section
noncomputable section
namespace AWC.Ordinary
open Function MonoidAlgebra LinearMap
open scoped MonoidAlgebra
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G]
variable [IsAlgClosed k]

theorem comm_action (X : SimpleClass k G) :
    act X (commSum k G) = factor X ^ 2 • 1 := by
  let _ := Fintype.ofFinite G
  rw [commSum_eq,map_sum,sq,mul_smul,← contract X,Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_mul,transfer_eq,smul_mul_assoc,one_mul,mul_comm,mul_smul]

theorem comm_traces (X : SimpleClass k G) (a : k[G]) (n : ℕ) :
    traces (commSum k G ^ n * a) X = (factor X ^ 2)^n * traces a X := by
  rw [traces_apply,traces_apply,map_mul (act X),map_pow (act X),comm_action,smul_pow,
    one_pow,smul_mul_assoc,one_mul,map_smul,smul_eq_mul]

theorem comm_traces_classes (X : SimpleClass k G) (v : ConjClasses G → k) (n : ℕ) :
    traces (liftClasses ((classOp (commSum k G) ^ n) v)) X =
      (factor X ^ 2)^n * traces (liftClasses v) X := by
  have ht (a : k[G]) : traces (liftClasses (classes a)) = traces a :=
    factors_classes traces traces_cyclic a
  conv_lhs => rw [← classes_lift v,classOp_pow commSum_central,ht,comm_traces]

end AWC.Ordinary
