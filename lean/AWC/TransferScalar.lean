module

public import AWC.Transition

/-! # The scalar factor in the transfer of a matrix on a simple module -/

@[expose] public section
noncomputable section
namespace AWC.Ordinary
open Function MonoidAlgebra LinearMap
open scoped MonoidAlgebra
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G]

def conjugationSum (X : SimpleClass k G) :
    Module.End k (M X) →ₗ[k] Module.End k (M X) := by
  let _ := Fintype.ofFinite G
  exact
    { toFun := fun A => ∑ g, act X (of k G g) * A * act X (of k G g⁻¹)
      map_add' := fun A B => by simp only [mul_add,add_mul,Finset.sum_add_distrib]
      map_smul' := fun c A => by
        simp only [mul_smul_comm,smul_mul_assoc,RingHom.id_apply,Finset.smul_sum] }

theorem conjugationSum_apply (X : SimpleClass k G) [Fintype G] (A : Module.End k (M X)) :
    conjugationSum X A = ∑ g, act X (of k G g) * A * act X (of k G g⁻¹) := by
  unfold conjugationSum
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

theorem sum_action (X : SimpleClass k G) (a : k[G]) :
    conjugationSum X (act X a) = act X (transfer a) := by
  let _ := Fintype.ofFinite G
  rw [conjugationSum_apply,transfer_apply,map_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_mul,map_mul]

variable [IsAlgClosed k]

theorem action_surj (X : SimpleClass k G) : Surjective (act X) := by
  classical
  intro A
  obtain ⟨a,ha⟩ := simultaneous_density (k:=k) (G:=G) (Pi.single X A)
  exact ⟨a,(ha X).trans (Pi.single_eq_same _ _)⟩

theorem central_scalar (X : SimpleClass k G) {a : k[G]} (ha : Central a) :
    ∃ c : k, act X a = c • 1 := by
  let e : Module.End k[G] (M X) :=
    { toFun := act X a
      map_add' := map_add _
      map_smul' := fun b v => by simp only [act_apply,RingHom.id_apply,← mul_smul,ha b] }
  obtain ⟨c,hc⟩ := schur X e
  exact ⟨c,LinearMap.ext hc⟩

theorem factor_exists (X : SimpleClass k G) :
    ∃ c : k, ∀ A : Module.End k (M X), conjugationSum X A = (trace k (M X) A * c) • 1 := by
  obtain ⟨v,ψ,hv⟩ := dual_pair k (M X)
  obtain ⟨a,ha⟩ := action_surj X (ψ.smulRight v)
  obtain ⟨c,hc⟩ := central_scalar X (transfer_central a)
  have ht (A B : Module.End k (M X)) :
      conjugationSum X (A*B) = conjugationSum X (B*A) := by
    obtain ⟨x,rfl⟩ := action_surj X A
    obtain ⟨y,rfl⟩ := action_surj X B
    rw [← map_mul,← map_mul,sum_action,sum_action,transfer_cyclic]
  refine ⟨c,fun A => ?_⟩
  have h := cyclic_End (conjugationSum X).toAddMonoidHom ht hv A
  rw [mul_smul,← hc,← sum_action,ha,← map_smul]
  exact h

def factor (X : SimpleClass k G) := (factor_exists X).choose

theorem sum_eq (X : SimpleClass k G) (A : Module.End k (M X)) :
    conjugationSum X A = (trace k (M X) A * factor X) • 1 :=
  (factor_exists X).choose_spec _

theorem transfer_eq (X : SimpleClass k G) (a : k[G]) :
    act X (transfer a) = (traces a X * factor X) • 1 := (sum_action _ _).symm.trans (sum_eq X _)

theorem factor_ne (X : SimpleClass k G) :
    factor X ≠ 0 ↔ X ∈ ProjectiveClasses k G := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨A,hA⟩ := trace_surj (k:=k) (V:=M X) 1
    obtain ⟨a,rfl⟩ := action_surj X A
    have he := transfer_on_nonprojective X hn a
    rw [transfer_eq,traces_apply,hA,one_mul,smul_eq_zero] at he
    exact h (he.resolve_right one_ne_zero)
  intro hp h
  obtain ⟨a,ha⟩ := transfer_of_projective X hp
  rw [transfer_eq,h,mul_zero,zero_smul] at ha
  exact zero_ne_one ha

theorem factor_dim (X : SimpleClass k G) :
    factor X * (Module.finrank k (M X) : k) = (Nat.card G : k) := by
  let _ := Fintype.ofFinite G
  obtain ⟨A,hA⟩ := trace_surj (k:=k) (V:=M X) 1
  have h := congrArg (trace k (M X)) (sum_eq X A)
  rw [conjugationSum_apply,map_sum,hA,one_mul,map_smul,trace_one,smul_eq_mul] at h
  rw [← h,Nat.card_eq_fintype_card]
  calc
    _ = ∑ _ : G, (1:k) := Finset.sum_congr rfl fun g _ => by
      rw [trace_mul_comm,← mul_assoc,← map_mul,← map_mul,inv_mul_cancel,map_one,map_one,one_mul,hA]
    _ = _ := by simp

end AWC.Ordinary
