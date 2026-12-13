module

public import AWC.WeightTransport

/-! # Weights as pairs, modulo simultaneous conjugation -/

@[expose] public section
noncomputable section
namespace AWC
open Subgroup MulAction Function
universe u
variable {p : ℕ} {k G : Type u} [Field k] [Group G]
namespace Weight
variable {Q R T : PSub p G} {g h : G}
variable [Finite G]

abbrev Pair (p : ℕ) (k G : Type u) [Field k] [Group G] [Finite G] :=
  Σ Q : PSub p G, ProjectiveClasses k (Local Q.val)

/-- Read a module class on R as a class on Q by precomposing the action
with the isomorphism of their normalizer quotients induced by g. -/
def pull (e : g • Q = R) (Y : ProjectiveClasses k (Local R.val)) :=
  projectiveEmbedding k (transport e) Y

theorem pull_trans (e : g • Q = R) (f : h • R = T)
    (Z : ProjectiveClasses k (Local T.val)) :
    pull e (pull f Z) = pull (show (h*g) • Q = T by rw [mul_smul,e,f]) Z := by
  unfold pull
  rw [← transport_trans e f]
  apply Subtype.ext
  change inflate _ _ (inflate _ _ Z.val) = inflate _ _ Z.val
  induction Z.val using Quotient.inductionOn with
  | _ S => rfl

theorem pull_inner (e : g • Q = Q) (X : ProjectiveClasses k (Local Q.val)) : pull e X = X := by
  obtain ⟨y,hy⟩ := transport_inner e
  rw [pull,hy]
  apply Subtype.ext
  change inflate (MulAut.conj y).toMonoidHom _ X.val = X.val
  induction X.val using Quotient.inductionOn with
  | _ S => exact inner_trivial S y

/-- Simultaneous conjugation on the subgroup and module. -/
def Conjugate (X Y : Pair p k G) : Prop :=
  ∃ (g : G) (e : g • X.1 = Y.1), pull e Y.2 = X.2

theorem conjugate_refl (X : Pair p k G) : Conjugate X X :=
  ⟨1,one_smul _ _,pull_inner _ _⟩

theorem Conjugate.symm {X Y : Pair p k G} (h : Conjugate X Y) : Conjugate Y X := by
  obtain ⟨g,e,he⟩ := h
  refine ⟨g⁻¹,by rw [← e,inv_smul_smul],?_⟩
  rw [← he,pull_trans,pull_inner]

theorem Conjugate.trans {X Y Z : Pair p k G} (a : Conjugate X Y) (b : Conjugate Y Z) :
    Conjugate X Z := by
  obtain ⟨g,e,he⟩ := a
  obtain ⟨h,f,hf⟩ := b
  refine ⟨h*g,by rw [mul_smul,e,f],?_⟩
  rw [← pull_trans e f,hf,he]

def conjugacy (p : ℕ) (k G : Type u) [Field k] [Group G] [Finite G] :
    Setoid (Pair p k G) where
  r := Conjugate
  iseqv := ⟨conjugate_refl, .symm, .trans⟩

abbrev Classes (p : ℕ) (k G : Type u) [Field k] [Group G] [Finite G] :=
  Quotient (conjugacy p k G)

end Weight
end AWC
