module

public import AWC.OrdinaryCharacters
public import AWC.WeightTransport

/-! # Ordinary weights modulo simultaneous conjugation -/

@[expose] public section
noncomputable section
namespace AWC.Ordinary
open MulAction Function
universe u
variable {p : ℕ} {k G : Type u} [Field k] [Group G] [Finite G]
variable {Q R T : PSub p G} {g h : G}

abbrev Pair (p : ℕ) (k G : Type u) [Field k] [Group G] [Finite G] :=
  Σ Q : PSub p G, ZChar p k (Local Q.val)

/-- Transport a character along the isomorphism of normalizer quotients. -/
def pull (e : g • Q = R) (χ : ZChar p k (Local R.val)) : ZChar p k (Local Q.val) := by
  refine ⟨χ.val ∘ Weight.transport e,?_,?_⟩
  · obtain ⟨S,hS⟩ := χ.property.1
    rw [← hS]
    exact ⟨S.inflate (Weight.transport e).toMonoidHom (Weight.transport e).surjective,rfl⟩
  obtain ⟨d,hd,hp⟩ := χ.property.2
  refine ⟨d,?_,?_⟩
  · rw [comp_apply,map_one,hd]
  rw [Nat.card_congr (Weight.transport e).toEquiv,hp]

theorem pull_trans (e : g • Q = R) (f : h • R = T) (χ : ZChar p k (Local T.val)) :
    pull e (pull f χ) = pull (show (h*g) • Q = T by rw [mul_smul,e,f]) χ := by
  apply Subtype.ext
  change (χ.val ∘ Weight.transport f) ∘ Weight.transport e = χ.val ∘ Weight.transport _
  rw [← Weight.transport_trans e f]
  rfl

theorem pull_inner (e : g • Q = Q) (χ : ZChar p k (Local Q.val)) : pull e χ = χ := by
  apply Subtype.ext
  change χ.val ∘ Weight.transport e = χ.val
  obtain ⟨y,hy⟩ := Weight.transport_inner e
  obtain ⟨S,hS⟩ := χ.property.1
  rw [← hS,hy]
  exact funext fun x => Representation.char_conj S.ρ x y

/-- The subgroup is conjugated by g and the character is transported with it. -/
def Conjugate (X Y : Pair p k G) : Prop :=
  ∃ (g : G) (e : g • X.1 = Y.1), pull e Y.2 = X.2

theorem Conjugate.symm {X Y : Pair p k G} (a : Conjugate X Y) : Conjugate Y X := by
  obtain ⟨g,e,he⟩ := a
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
  iseqv := ⟨fun _ => ⟨1,one_smul _ _,pull_inner _ _⟩, .symm, .trans⟩

abbrev Classes (p : ℕ) (k G : Type u) [Field k] [Group G] [Finite G] :=
  Quotient (conjugacy p k G)

end AWC.Ordinary
