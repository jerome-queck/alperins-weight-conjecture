module

public import AWC.Weights

/-! # Conjugating normalizer quotients and their simple modules -/

@[expose] public section
noncomputable section
namespace AWC
open Subgroup MulAction Function
universe u
variable {p : ℕ} {k G : Type u} [Field k] [Group G]
namespace Weight
variable {Q R T : PSub p G} {g h : G}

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
end AWC
