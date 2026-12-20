-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.Weights

/-! # Simultaneous conjugacy classes of weights -/

@[expose] public section
noncomputable section
namespace AWC
open Subgroup MulAction Function
universe u

/-! ## Conjugating normalizer quotients and their simple modules -/

section
variable {p : ℕ} {k G : Type u} [Field k] [Group G]
namespace Weight
variable {Q R T : PSub p G} {g h : G}

abbrev Pair (p : ℕ) (k G : Type u) [Field k] [Group G] [Finite G] :=
  Σ Q : PSub p G, ProjectiveClasses k (Local Q.val)

/-- The quotient map at a p-subgroup. -/
def quotient (Q : PSub p G) : normalizer (Q.val : Set G) →* Local Q.val :=
  QuotientGroup.mk' _

theorem quotient_surj (Q : PSub p G) : Surjective (quotient Q) :=
  QuotientGroup.mk'_surjective _

theorem comap_conj (e : g • Q = R) :
    Q.val = R.val.comap (MulAut.conj g).toMonoidHom := by
  have h : g⁻¹ • R = Q := by rw [← e,inv_smul_smul]
  rw [← h,val_smul,map_inv]
  exact map_equiv_eq_comap_symm (MulAut.conj g).symm R.val

/-- The group isomorphism induced by x ↦ g x g⁻¹. -/
def transport (e : g • Q = R) : Local Q.val ≃* Local R.val :=
  (show Q.val = R.val.comap (MulAut.conj g).toMonoidHom from comap_conj e).symm ▸
    localComapEquiv (MulAut.conj g).toMonoidHom (MulAut.conj g).surjective R.val

theorem transport_rep (e : g • Q = R) (x : normalizer (Q.val : Set G)) :
    ∃ y : normalizer (R.val : Set G),
      y.val = g*x.val*g⁻¹ ∧ transport e (quotient Q x) = quotient R y := by
  let f := (MulAut.conj g).toMonoidHom
  have hf : Surjective f := (MulAut.conj g).surjective
  have aux (A : Subgroup G) (he : A = R.val.comap f) (z : normalizer (A : Set G)) :
      ∃ y : normalizer (R.val : Set G), y.val = g*z.val*g⁻¹ ∧
        (he.symm ▸ localComapEquiv f hf R.val : Local A ≃* Local R.val)
          (QuotientGroup.mk z) = quotient R y := by
    subst A
    exact ⟨onNormalizer f hf R.val z,rfl,rfl⟩
  exact aux _ (comap_conj e) x

theorem transport_trans (e : g • Q = R) (f : h • R = T) :
    (transport e).trans (transport f) =
      transport (show (h*g) • Q = T by rw [mul_smul,e,f]) := by
  ext x
  obtain ⟨x,rfl⟩ := quotient_surj Q x
  obtain ⟨y,hy,hy'⟩ := transport_rep e x
  obtain ⟨z,hz,hz'⟩ := transport_rep f y
  obtain ⟨w,hw,hw'⟩ := transport_rep (show (h*g) • Q = T by rw [mul_smul,e,f]) x
  rw [MulEquiv.trans_apply,hy',hz',hw']
  exact congrArg _ (Subtype.ext (by rw [hz,hy,hw]; group))

theorem transport_inner (e : g • Q = Q) :
    ∃ y, transport e = MulAut.conj (y : Local Q.val) := by
  have hn : g ∈ normalizer (Q.val : Set G) := by
    rw [← stabilizer_eq Q,mem_stabilizer_iff]
    exact e
  let t : normalizer (Q.val : Set G) := ⟨g,hn⟩
  refine ⟨quotient Q t,?_⟩
  ext x
  obtain ⟨x,rfl⟩ := quotient_surj Q x
  obtain ⟨y,hy,hy'⟩ := transport_rep e x
  rw [hy',MulAut.conj_apply,← map_inv,← map_mul,← map_mul]
  exact congrArg _ (Subtype.ext hy)

end Weight

end

/-! ## Weights as pairs, modulo simultaneous conjugation -/

/-- The same pullback laws give simultaneous conjugacy for either kind of weight. -/
theorem fibreEquivalence {G X : Type*} [Group G] [MulAction G X] (Y : X → Type*)
    (pull : ∀ {x y : X} {g : G}, g • x = y → Y y → Y x)
    (inner : ∀ {x : X} {g : G} (e : g • x = x) (a : Y x), pull e a = a)
    (comp : ∀ {x y z : X} {g h : G} (e : g • x = y) (f : h • y = z) (a : Y z),
      pull e (pull f a) = pull (show (h*g) • x = z by rw [mul_smul,e,f]) a) :
    Equivalence (fun a b : Σ x, Y x => ∃ (g : G) (e : g • a.1 = b.1), pull e b.2 = a.2) where
  refl a := ⟨1, one_smul _ _, inner _ _⟩
  symm := by
    rintro a b ⟨g,e,he⟩
    refine ⟨g⁻¹,by rw [← e,inv_smul_smul],?_⟩
    rw [← he,comp,inner]
  trans := by
    rintro a b c ⟨g,e,he⟩ ⟨h,f,hf⟩
    refine ⟨h*g,by rw [mul_smul,e,f],?_⟩
    rw [← comp e f,hf,he]

section
variable {p : ℕ} {k G : Type u} [Field k] [Group G]
namespace Weight
variable {Q R T : PSub p G} {g h : G}
variable [Finite G]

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

def conjugacy (p : ℕ) (k G : Type u) [Field k] [Group G] [Finite G] :
    Setoid (Pair p k G) where
  r := Conjugate
  iseqv := fibreEquivalence (G := G) (fun Q : PSub p G => ProjectiveClasses k (Local Q.val))
    pull pull_inner pull_trans

abbrev Classes (p : ℕ) (k G : Type u) [Field k] [Group G] [Finite G] :=
  Quotient (conjugacy p k G)

end Weight

end

/-! ## Orbit representatives compute the quotient of actual weights -/

/-- For a family transported along orbits, one fibre per orbit suffices
when each stabilizer acts trivially. Both descriptions of a weight have
this property because inner automorphisms fix their local classes. -/
def orbitRepresentatives {G X : Type*} [Group G] [MulAction G X] (Y : X → Type*)
    (s : Setoid (Σ x, Y x))
    (pull : ∀ {x y : X} {g : G}, g • x = y → Y y → Y x)
    (inner : ∀ {x : X} {g : G} (e : g • x = x) (a : Y x), pull e a = a)
    (rel : ∀ a b, s.r a b ↔ ∃ (g : G) (e : g • a.1 = b.1), pull e b.2 = a.2) :
    (Σ o : orbitRel.Quotient G X, Y o.out) ≃ Quotient s := by
  refine Equiv.ofBijective (fun a => Quotient.mk s ⟨a.1.out, a.2⟩) ⟨?_, ?_⟩
  · rintro ⟨o, a⟩ ⟨b, c⟩ h
    obtain ⟨g, e, he⟩ := (rel ⟨o.out, a⟩ ⟨b.out, c⟩).mp (Quotient.exact h)
    have ht : b = o := by
      rw [← Quotient.out_eq b, ← Quotient.out_eq o]
      exact Quotient.sound (orbitRel_apply.mpr (mem_orbit_iff.mpr ⟨g, e⟩))
    subst b
    change pull (show g • o.out = o.out from e) c = a at he
    rw [inner] at he
    rw [he]
  · intro c
    induction c using Quotient.inductionOn with
    | _ a =>
      let o : orbitRel.Quotient G X := Quotient.mk _ a.1
      have h : orbitRel G X a.1 o.out := Quotient.exact (Quotient.out_eq o).symm
      obtain ⟨g, e⟩ := mem_orbit_iff.mp (orbitRel_apply.mp h)
      exact ⟨⟨o, pull e a.2⟩, Quotient.sound
        ((rel ⟨o.out, pull e a.2⟩ a).mpr ⟨g, e, rfl⟩)⟩

namespace Weight
variable {p : ℕ} {k G : Type u} [Field k] [Group G] [Finite G]

def orbitEquiv (p : ℕ) (k G : Type u) [Field k] [Group G] [Finite G] :
    WeightClass p k G ≃ Classes p k G :=
  orbitRepresentatives (G := G) (fun Q : PSub p G => ProjectiveClasses k (Local Q.val))
    (conjugacy p k G) pull pull_inner (fun _ _ => Iff.rfl)

instance : Finite (Classes p k G) := Finite.of_equiv _ (orbitEquiv p k G)

end Weight

end AWC
