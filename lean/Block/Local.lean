module

public import Block.Selection
public import AWC.PElements

/-! # Restriction to normalizers and pushforward to their quotients -/

@[expose] public section
noncomputable section
namespace AWC.Block
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
universe u
variable {k G H : Type u} [Field k] [Group G] [Group H]

section
variable {R : Type*} [CommRing R] [Finite G]

def cut (U : Subgroup G) : R[G] →ₗ[R] R[U] where
  toFun a := fromCoeffs fun x : U => a.coeff x.val
  map_add' a b := by ext; simp
  map_smul' r a := by ext; simp

@[simp] theorem cut_coeff (U : Subgroup G) (E : R[G]) (x : U) :
    (cut U E).coeff x = E.coeff x.val := coeff_fromCoeffs _ _

theorem cut_central (U : Subgroup G) {E : R[G]} (he : Central E) : Central (cut U E) := by
  apply central_of_coeff
  intro x y h
  rw [cut_coeff,cut_coeff]
  obtain ⟨g,rfl⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  exact he.coeff (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨g.val,rfl⟩))

theorem cut_of_mem (U : Subgroup G) {x : G} (h : x ∈ U) :
    cut U (of R G x) = of R U ⟨x,h⟩ := by
  ext y
  simp only [cut_coeff, of_apply, coeff_single,Finsupp.single_apply,Subtype.ext_iff]

theorem cut_of_out (U : Subgroup G) {x : G} (h : x ∉ U) :
    cut U (of R G x) = 0 := by
  ext y
  rw [cut_coeff, of_apply,coeff_single,Finsupp.single_apply,ite_eq_right]
  · rfl
  · exact fun he => h (he.symm ▸ y.property)
end

variable [Finite G] [Finite H]

abbrev N (Q : Subgroup G) := normalizer (Q : Set G)

abbrev π (Q : Subgroup G) := QuotientGroup.mk' (Q.subgroupOf (N Q))

/-- The image in the normalizer quotient. For p-subgroups this is the quotient
of the Brauer projection of a central element. -/
def atSubgroup (Q : Subgroup G) : k[G] →ₗ[k] k[Local Q] :=
  (push (π Q)).toLinearMap.comp (cut (N Q))

theorem atSubgroup_apply (Q : Subgroup G) (E : k[G]) :
    atSubgroup Q E = push (π Q) (cut (N Q) E) := rfl

theorem atSubgroup_mem (Q : Subgroup G) {x : G} (h : x ∈ N Q) :
    atSubgroup Q (of k G x) = of k (Local Q) (π Q ⟨x,h⟩) := by
  rw [atSubgroup_apply,cut_of_mem _ h,push_of]

theorem atSubgroup_out (Q : Subgroup G) {x : G} (h : x ∉ N Q) :
    atSubgroup Q (of k G x) = 0 := by
  rw [atSubgroup_apply,cut_of_out _ h,map_zero]

theorem atSubgroup_push (f : G →* H) (hf : Surjective f) (Q : Subgroup H) (E : k[G]) :
    push (localComapEquiv f hf Q).toMonoidHom (atSubgroup (Q.comap f) E) =
      atSubgroup Q (push f E) := by
  induction E using on_basis with
  | z => simp
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | smul r a ha => rw [map_smul,map_smul,map_smul,map_smul,ha]
  | basis x =>
    have hm : x ∈ N (Q.comap f) ↔ f x ∈ N Q := by
      rw [N,← comap_normalizer_eq_of_surjective Q hf]
      rfl
    rw [push_of]
    by_cases hx : x ∈ N (Q.comap f)
    · rw [atSubgroup_mem _ hx, atSubgroup_mem _ (hm.mp hx),push_of]
      rfl
    · rw [atSubgroup_out _ hx, atSubgroup_out _ (mt hm.mpr hx),map_zero]

theorem atSubgroup_bot (E : k[G]) :
    push localBotEquiv.toMonoidHom (atSubgroup ⊥ E) = E := by
  induction E using on_basis with
  | z => simp
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | smul r a ha => rw [map_smul,map_smul,ha]
  | basis x =>
    have hx : x ∈ N (⊥ : Subgroup G) := by rw [N, normalizer_eq_top]; trivial
    rw [atSubgroup_mem _ hx,push_of]
    rfl

end AWC.Block
