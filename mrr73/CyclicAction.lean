import Block.Weights

noncomputable section

namespace AWC.Cyclic

open Subgroup Function
open scoped MonoidAlgebra

universe u

variable {A G k : Type u} [Group A] [Group G] [Field k]

def simplePull (e : MulAut G) (X : SimpleClass k G) : SimpleClass k G :=
  inflate e.toMonoidHom e.surjective X

/-- Each inner automorphism induces the identity on simple classes. -/
theorem simplePull_inner (g : G) (X : SimpleClass k G) :
    simplePull (MulAut.conj g) X = X := by
  induction X using Quotient.inductionOn with
  | _ S => exact inner_trivial S g

/-- Automorphisms act on simple classes by inverse pullback. -/
@[instance_reducible] def simpleAction (α : A →* MulAut G) : MulAction A (SimpleClass k G) where
  smul a X := simplePull (α a⁻¹) X
  one_smul X := by
    change simplePull (α (1 : A)⁻¹) X = X
    simp only [inv_one, map_one]
    induction X using Quotient.inductionOn with
    | _ S => rfl
  mul_smul a b X := by
    change simplePull (α (a * b)⁻¹) X = simplePull (α a⁻¹) (simplePull (α b⁻¹) X)
    simp only [mul_inv_rev, map_mul]
    induction X using Quotient.inductionOn with
    | _ S => rfl

/-- Inverse pullback preserves the simple classes selected by a stable element. -/
@[instance_reducible] def selectedSimpleAction (α : A →* MulAut G) {E : k[G]}
    (stable : ∀ a, Block.push (α a).toMonoidHom E = E) :
    MulAction A {X : SimpleClass k G // Block.Selected E X} := by
  let _ := simpleAction (k := k) α
  exact
    { smul := fun a X => ⟨a • X.val, (Block.selected_inflate _ (α a⁻¹).surjective _ _).2
          (by rw [stable]; exact X.property)⟩
      one_smul := fun X => Subtype.ext (one_smul A X.val)
      mul_smul := fun a b X => Subtype.ext (mul_smul a b X.val) }

variable {p : ℕ}

def preSub (e : MulAut G) (Q : PSub p G) : PSub p G :=
  ⟨Q.val.comap e.toMonoidHom, Q.property.comap_of_injective _ e.injective⟩

def localIso (e : MulAut G) {Q R : PSub p G}
    (h : Q.val = R.val.comap e.toMonoidHom) : Local Q.val ≃* Local R.val :=
  h.symm ▸ localComapEquiv e.toMonoidHom e.surjective R.val

theorem localIso_rep (e : MulAut G) {Q R : PSub p G}
    (h : Q.val = R.val.comap e.toMonoidHom) (x : normalizer (Q.val : Set G)) :
    ∃ y : normalizer (R.val : Set G), y.val = e x.val ∧
      localIso e h (Weight.quotient Q x) = Weight.quotient R y := by
  rcases Q with ⟨Q,hQ⟩
  change Q = R.val.comap e.toMonoidHom at h
  subst Q
  exact ⟨onNormalizer e.toMonoidHom e.surjective R.val x, rfl, rfl⟩

theorem localIso_ext {Q R : PSub p G}
    (f : Local Q.val ≃* Local R.val)
    (e : MulAut G) (he : Q.val = R.val.comap e.toMonoidHom)
    (hf : ∀ x : normalizer (Q.val : Set G), ∃ y : normalizer (R.val : Set G),
      y.val = e x.val ∧ f (Weight.quotient Q x) = Weight.quotient R y) :
    f = localIso e he := by
  ext z
  obtain ⟨x,rfl⟩ := Weight.quotient_surj Q z
  obtain ⟨y,hy,hy'⟩ := hf x
  obtain ⟨y',hy'',hy'''⟩ := localIso_rep e he x
  rw [hy',hy''',show y = y' from Subtype.ext (hy.trans hy''.symm)]

private theorem localIso_comp (e f : MulAut G) {Q R T : PSub p G}
    (h : Q.val = R.val.comap e.toMonoidHom) (j : R.val = T.val.comap f.toMonoidHom)
    (l : Q.val = T.val.comap (f * e).toMonoidHom) :
    (localIso e h).trans (localIso f j) = localIso (f * e) l := by
  apply localIso_ext
  intro x
  obtain ⟨y,hy,hy'⟩ := localIso_rep e h x
  obtain ⟨z,hz,hz'⟩ := localIso_rep f j y
  exact ⟨z, by rw [hz, hy]; rfl, by rw [MulEquiv.trans_apply, hy', hz']⟩

private theorem localIso_one (Q : PSub p G) (h : Q.val = Q.val.comap (1 : MulAut G).toMonoidHom) :
    localIso 1 h = MulEquiv.refl (Local Q.val) := by
  symm
  apply localIso_ext
  intro x
  exact ⟨x,rfl,rfl⟩

variable [Finite G]

def prePair (e : MulAut G) (X : Weight.Pair p k G) : Weight.Pair p k G :=
  ⟨preSub e X.1, projectiveEmbedding k (localIso e rfl) X.2⟩

private theorem projectiveEmbedding_comp {B C D : Type u} [Group B] [Group C] [Group D]
    [Finite B] [Finite C] [Finite D] (f : B ≃* C) (g : C ≃* D)
    (x : ProjectiveClasses k D) :
    projectiveEmbedding k f (projectiveEmbedding k g x) =
      projectiveEmbedding k (f.trans g) x := by
  apply Subtype.ext
  change inflate _ _ (inflate _ _ x.val) = inflate _ _ x.val
  induction x.val using Quotient.inductionOn with
  | _ S => rfl

private theorem projectiveEmbedding_one {B : Type u} [Group B] [Finite B]
    (x : ProjectiveClasses k B) : projectiveEmbedding k (MulEquiv.refl B) x = x := by
  apply Subtype.ext
  change inflate _ _ x.val = x.val
  induction x.val using Quotient.inductionOn with
  | _ S => rfl

theorem prePair_comp (e f : MulAut G) (X : Weight.Pair p k G) :
    prePair e (prePair f X) = prePair (f * e) X := by
  change (⟨preSub e (preSub f X.1), projectiveEmbedding k (localIso e rfl)
      (projectiveEmbedding k (localIso f rfl) X.2)⟩ : Weight.Pair p k G) = _
  rw [projectiveEmbedding_comp, localIso_comp e f rfl rfl rfl]
  rfl

theorem prePair_one (X : Weight.Pair p k G) : prePair 1 X = X := by
  change (⟨X.1, projectiveEmbedding k (localIso 1 rfl) X.2⟩ : Weight.Pair p k G) = X
  have h := localIso_one X.1 rfl
  exact congrArg (Sigma.mk X.1) ((congrFun (congrArg
    (fun f => (projectiveEmbedding k f : ProjectiveClasses k (Local X.1.val) → _)) h) X.2).trans
      (projectiveEmbedding_one X.2))

omit [Finite G] in
private theorem preSub_conj (e : MulAut G) {Q R : PSub p G} {g : G}
    (h : g • Q = R) : e.symm g • preSub e Q = preSub e R := by
  subst R
  apply Subtype.ext
  ext x
  change x ∈ (preSub e Q).val.map (MulAut.conj (e.symm g)).toMonoidHom ↔
    e x ∈ Q.val.map (MulAut.conj g).toMonoidHom
  rw [mem_map_equiv, mem_map_equiv]
  change e ((MulAut.conj (e.symm g)).symm x) ∈ Q.val ↔ (MulAut.conj g).symm (e x) ∈ Q.val
  simp [MulAut.conj_symm_apply]

omit [Finite G] in
private theorem localIso_conj (e : MulAut G) {Q R : PSub p G} {g : G} (h : g • Q = R) :
    (Weight.transport (preSub_conj e h)).trans
        (localIso e (Q := preSub e R) (R := R) rfl) =
      (localIso e (Q := preSub e Q) (R := Q) rfl).trans (Weight.transport h) := by
  ext z
  obtain ⟨x, rfl⟩ := Weight.quotient_surj (preSub e Q) z
  obtain ⟨y,hy,hy'⟩ := Weight.transport_rep (preSub_conj e h) x
  obtain ⟨z,hz,hz'⟩ := localIso_rep e (Q := preSub e R) (R := R) rfl y
  obtain ⟨y',hy₁,hy₁'⟩ := localIso_rep e (Q := preSub e Q) (R := Q) rfl x
  obtain ⟨z',hz₁,hz₁'⟩ := Weight.transport_rep h y'
  rw [MulEquiv.trans_apply, MulEquiv.trans_apply, hy', hz', hy₁', hz₁']
  congr 1
  apply Subtype.ext
  simp [hz,hz₁,hy,hy₁]

private theorem prePair_conj (e : MulAut G) {X Y : Weight.Pair p k G}
    (h : Weight.Conjugate X Y) : Weight.Conjugate (prePair e X) (prePair e Y) := by
  obtain ⟨g, hg, hclass⟩ := h
  refine ⟨e.symm g, preSub_conj e hg, ?_⟩
  change projectiveEmbedding k (Weight.transport (preSub_conj e hg))
      (projectiveEmbedding k (localIso e (Q := preSub e Y.1) (R := Y.1) rfl) Y.2) =
    projectiveEmbedding k (localIso e (Q := preSub e X.1) (R := X.1) rfl) X.2
  rw [projectiveEmbedding_comp, localIso_conj e hg, ← projectiveEmbedding_comp]
  rw [show projectiveEmbedding k (Weight.transport hg) Y.2 = X.2 from hclass]

/-- Conjugate pairs are precisely the inverse transports along inner automorphisms. -/
theorem pair_eq_prePair_conj {X Y : Weight.Pair p k G} {g : G}
    (h : g • X.1 = Y.1) (hclass : Weight.pull h Y.2 = X.2) :
    X = prePair (MulAut.conj g) Y := by
  have hs : X.1 = preSub (MulAut.conj g) Y.1 := Subtype.ext (Weight.comap_conj h)
  rcases X with ⟨Q, S⟩
  change Q = preSub (MulAut.conj g) Y.1 at hs
  subst Q
  simpa only [prePair] using congrArg (Sigma.mk (preSub (MulAut.conj g) Y.1)) hclass.symm

/-- Pull back a simultaneous conjugacy class along an automorphism. -/
def preWeight (e : MulAut G) (X : Weight.Classes p k G) : Weight.Classes p k G :=
  Quotient.map (prePair e) (fun _ _ h => prePair_conj e h) X

/-- Each inner automorphism induces the identity on weight classes. -/
theorem preWeight_inner (g : G) (X : Weight.Classes p k G) :
    preWeight (MulAut.conj g) X = X := by
  induction X using Quotient.inductionOn with
  | _ X =>
    apply Quotient.sound
    have h : g • preSub (MulAut.conj g) X.1 = X.1 := by
      apply Subtype.ext
      rw [val_smul]
      exact map_comap_eq_self ((MulAut.conj g).range_eq_top.symm ▸ le_top)
    exact ⟨g, h, rfl⟩

/-- Automorphisms act on weights by mapping the subgroup and inverse pullback on its quotient. -/
@[instance_reducible] def weightAction (α : A →* MulAut G) : MulAction A (Weight.Classes p k G) where
  smul a X := preWeight (α a⁻¹) X
  one_smul X := by
    change preWeight (α (1 : A)⁻¹) X = X
    simp only [inv_one, map_one]
    induction X using Quotient.inductionOn with
    | _ X => exact congrArg (Quotient.mk _) (prePair_one X)
  mul_smul a b X := by
    change preWeight (α (a * b)⁻¹) X = preWeight (α a⁻¹) (preWeight (α b⁻¹) X)
    simp only [mul_inv_rev, map_mul]
    induction X using Quotient.inductionOn with
    | _ X => exact congrArg (Quotient.mk _) (prePair_comp _ _ X).symm

private theorem prePair_belongs (e : MulAut G) {E : k[G]}
    (stable : Block.push e.toMonoidHom E = E) (X : Weight.Pair p k G) :
    Block.belongs E (prePair e X) ↔ Block.belongs E X := by
  let f := e.toMonoidHom
  let hf : Surjective f := e.surjective
  let l := localComapEquiv f hf X.1.val
  let hl : Surjective l.toMonoidHom := l.surjective
  change Block.Selected (Block.atSubgroup (X.1.val.comap f) E)
      (inflate l.toMonoidHom hl X.2.val) ↔
    Block.Selected (Block.atSubgroup X.1.val E) X.2.val
  refine (Block.selected_inflate l.toMonoidHom hl _ _).trans ?_
  have hp := Block.atSubgroup_push f hf X.1.val E
  change Block.push l.toMonoidHom (Block.atSubgroup (X.1.val.comap f) E) =
    Block.atSubgroup X.1.val (Block.push e.toMonoidHom E) at hp
  rw [hp, stable]

/-- Inverse pullback preserves selected weights of a stable central element. -/
@[instance_reducible] def selectedWeightAction (α : A →* MulAut G) {E : k[G]}
    (he : Central E) (stable : ∀ a, Block.push (α a).toMonoidHom E = E) :
    MulAction A (Block.WeightClasses p he) := by
  let _ := weightAction (k := k) (p := p) α
  refine
    { smul := fun a X => ⟨a • X.val, ?_⟩
      one_smul := fun X => Subtype.ext (one_smul A X.val)
      mul_smul := fun a b X => Subtype.ext (mul_smul a b X.val) }
  obtain ⟨X, hX⟩ := X
  induction X using Quotient.inductionOn with
  | _ Y => exact (prePair_belongs (α a⁻¹) (stable a⁻¹) Y).2 hX

end AWC.Cyclic

#print axioms AWC.Cyclic.selectedSimpleAction
#print axioms AWC.Cyclic.selectedWeightAction
