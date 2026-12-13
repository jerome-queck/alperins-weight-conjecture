module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.FieldTheory.Perfect

/-! # Section spaces with coefficients raised to a Frobenius power -/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module Submodule Function
variable {S k L I T : Type*} [Field S] [Field k] [Field L] [Algebra S L] [Algebra k L]

structure Power (S k L : Type*) [Field S] [Field k] [Field L] [Algebra S L] [Algebra k L] where
  σ : S ≃+* k
  q : L →+* L
  compat : ∀ (a : S) (x : L), q (a • x) = σ a • q x

namespace Power
variable (P : Power S k L) [Fintype T]

def eval (b x : T → L) : L := ∑ t, P.q (x t) * b t

theorem eval_add (b x y : T → L) :
    P.eval b (x+y) = P.eval b x + P.eval b y := by
  simp only [eval, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem eval_smul (b x : T → L) (c : S) :
    P.eval b (c • x) = P.σ c • P.eval b x := by
  simp only [eval, Pi.smul_apply, P.compat, smul_mul_assoc, Finset.smul_sum]

theorem eval_inj {b : T → L} (hb : LinearIndependent P.q.fieldRange b) :
    Injective (P.eval b) := by
  intro x y he
  have h : ∑ t, P.q.rangeRestrictField (x t-y t) • b t = 0 := by
    change ∑ t, P.q (x t-y t) * b t = 0
    simp only [map_sub,sub_mul,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr he
  funext t
  exact sub_eq_zero.mp ((map_eq_zero_iff _ P.q.rangeRestrictField.injective).mp
    (Fintype.linearIndependent_iff.mp hb _ h t))

def space (b : T → L) (D : T → Submodule S L) : Submodule k L where
  carrier := {z | ∃ x : T → L, (∀ t, x t ∈ D t) ∧ P.eval b x = z}
  zero_mem' := ⟨0,fun t => (D t).zero_mem,by simp [eval]⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x+y,fun t => (D t).add_mem (hx _) (hy _),P.eval_add b x y⟩
  smul_mem' := by
    rintro c _ ⟨x,hx,rfl⟩
    obtain ⟨a,rfl⟩ := P.σ.surjective c
    exact ⟨a • x,fun t => (D t).smul_mem _ (hx _),P.eval_smul b x a⟩

variable {P} {b : T → L} {D : T → Submodule S L}

theorem mem_space {z : L} : z ∈ P.space b D ↔
    ∃ x : T → L, (∀ t, x t ∈ D t) ∧ P.eval b x = z := Iff.rfl

theorem term (P : Power S k L) (b : T → L) (D : T → Submodule S L)
    (t : T) {x : L} (hx : x ∈ D t) : P.q x * b t ∈ P.space b D := by
  classical
  refine ⟨Pi.single t x, fun j => ?_,?_⟩
  · by_cases he : j = t
    · subst j; simpa
    rw [Pi.single_eq_of_ne he]
    exact (D j).zero_mem
  · rw [eval,Finset.sum_eq_single t]
    · rw [Pi.single_eq_same]
    · intro y _ hy
      rw [Pi.single_eq_of_ne hy,map_zero,zero_mul]
    · simp

theorem space_le {Z : Submodule k L} (h : ∀ t, ∀ x ∈ D t, P.q x * b t ∈ Z) :
    P.space b D ≤ Z := by
  rintro _ ⟨x,hx,rfl⟩
  exact Z.sum_mem fun t _ => h t _ (hx _)

theorem space_dim (hb : LinearIndependent P.q.fieldRange b)
    (D : T → Submodule S L) [∀ t, FiniteDimensional S (D t)] :
    finrank k (P.space b D) = ∑ t, finrank S (D t) := by
  let F : (∀ t, D t) →+ P.space b D :=
    { toFun x := ⟨P.eval b (fun t => (x t).val), _, fun t => (x t).property, rfl⟩
      map_zero' := Subtype.ext (by simp [eval])
      map_add' x y := Subtype.ext (P.eval_add b (fun t => (x t).val) (fun t => (y t).val)) }
  have hf : Bijective F := by
    constructor
    · intro x y h
      have he : P.eval b (fun t => (x t).val) = P.eval b (fun t => (y t).val) :=
        congrArg Subtype.val h
      exact funext fun t => Subtype.ext (congrFun (P.eval_inj hb he) t)
    · rintro ⟨_,x,hx,rfl⟩
      exact ⟨fun t => ⟨_,hx t⟩,rfl⟩
  have he := lift_rank_eq_of_equiv_equiv P.σ (AddEquiv.ofBijective F hf)
    P.σ.bijective (fun c x => Subtype.ext (P.eval_smul b (fun t => (x t).val) c))
  rw [← finrank_pi_fintype S]
  simpa only [finrank, Cardinal.toNat_lift] using (congrArg Cardinal.toNat he).symm

end Power
end AWC.Curve
