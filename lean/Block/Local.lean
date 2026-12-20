-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.WeightPairs
public import AWC.TransferScalar
public import TauCeti.Algebra.MonoidAlgebra.ComapDomain

/-! # The local contribution of a normalizer -/

@[expose] public section
noncomputable section
namespace AWC.Block
open Function MonoidAlgebra Subgroup

/-! ## Simple modules selected by a central element -/

section
open scoped MonoidAlgebra
universe u
variable {p : ℕ} {k G H : Type u} [Field k] [Group G] [Group H]

def Selected (E : k[G]) (X : SimpleClass k G) : Prop := act X E = 1

def simpleCount (E : k[G]) : ℕ := Nat.card {X : SimpleClass k G // Selected E X}

def projCount [Finite G] (E : k[G]) : ℕ :=
  Nat.card {X : ProjectiveClasses k G // Selected E X.val}

theorem selected_iff (E : k[G]) (X : SimpleClass k G) :
    Selected E X ↔ ∀ v : M X, E • v = v := by
  constructor
  · exact fun h v => LinearMap.congr_fun h v
  · exact fun h => LinearMap.ext h

theorem selected_cls (E : k[G]) (S : Irrep k G) :
    Selected E S.cls ↔ S.ρ.asAlgebraHom E = 1 := by
  obtain ⟨e⟩ := Irrep.moduleEquiv (S := S.cls.out) (T := S) (Quotient.out_eq S.cls)
  rw [selected_iff]
  constructor
  · intro h
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := (S.ρ.asModuleEquiv.surjective.comp e.surjective) x
    change S.ρ.asAlgebraHom E (S.ρ.asModuleEquiv (e v)) = S.ρ.asModuleEquiv (e v)
    rw [← Representation.asModuleEquiv_map_smul, ← map_smul, h]
  · intro h v
    apply e.injective
    apply S.ρ.asModuleEquiv.injective
    rw [map_smul, Representation.asModuleEquiv_map_smul, h, one_apply_eq_self]

abbrev push (f : G →* H) := mapDomainAlgHom k k f

theorem push_of (f : G →* H) (x : G) :
    push f (of k G x) = of k H (f x) := by
  simp only [push, of_apply, mapDomainAlgHom_apply, mapDomain_single]

theorem push_coeff (e : G ≃* H) (a : k[G]) (b : k[H])
    (h : ∀ x, a.coeff x = b.coeff (e x)) : push e.toMonoidHom a = b := by
  change domCongr k k e a = b
  ext y
  rw [coeff_domCongr,h,e.apply_symm_apply]

theorem inflate_action (f : G →* H) (hf : Surjective f) (S : Irrep k H) :
    (S.inflate f hf).ρ.asAlgebraHom = S.ρ.asAlgebraHom.comp (push f) := by
  refine MonoidAlgebra.algHom_ext (fun x => ?_) (Subsingleton.elim _ _)
  change (S.inflate f hf).ρ.asAlgebraHom (of k G x) = S.ρ.asAlgebraHom (push f (of k G x))
  rw [push_of,Representation.asAlgebraHom_of,Representation.asAlgebraHom_of]
  rfl

theorem selected_inflate (f : G →* H) (hf : Surjective f) (E : k[G]) (X : SimpleClass k H) :
    Selected E (inflate f hf X) ↔ Selected (push f E) X := by
  induction X using Quotient.inductionOn with
  | _ S =>
    change Selected E (S.inflate f hf).cls ↔ Selected (push f E) S.cls
    rw [selected_cls, selected_cls, inflate_action]
    rfl

theorem push_central (f : G →* H) (hf : Surjective f) {E : k[G]} (h : Central E) :
    Central (push f E) := by
  intro b
  obtain ⟨a, ha⟩ := Finsupp.mapDomain_surjective hf b.coeff
  have he : push f (⟨a⟩ : k[G]) = b := coeff_injective ha
  subst b
  rw [← map_mul,← map_mul,h ⟨a⟩]

theorem simpleCount_push [Finite G] [Fact p.Prime] [CharP k p] (f : G →* H)
    (hf : Surjective f) (hp : IsPGroup p f.ker) (E : k[G]) :
    simpleCount E = simpleCount (push f E) := by
  let e : SimpleClass k H ≃ SimpleClass k G := Equiv.ofBijective (inflate f hf)
    ⟨inflate_injective f hf, inflate_surjective_of_pKernel f hf hp⟩
  exact (Nat.card_congr (e.subtypeEquiv (fun X => (selected_inflate f hf E X).symm))).symm

variable [Finite G] [Finite H]

theorem projCount_push (e : G ≃* H) (E : k[G]) :
    projCount E = projCount (push e.toMonoidHom E) := by
  let i := projectiveEmbedding k e
  have hb : Bijective i := (Nat.bijective_iff_injective_and_card i).mpr
    ⟨i.injective, z_congr k e.symm⟩
  let f := Equiv.ofBijective i hb
  exact (Nat.card_congr (f.subtypeEquiv (fun X =>
    (selected_inflate e.toMonoidHom e.surjective E X.val).symm))).symm

theorem projCount_zero (E : k[G]) (h : z k G = 0) : projCount E = 0 := by
  have hi : IsEmpty (ProjectiveClasses k G) := by
    refine ⟨fun X => ?_⟩
    let _ := Nonempty.intro X
    exact (Nat.card_pos (α := ProjectiveClasses k G)).ne' h
  simp [projCount]

theorem projCount_eq_of_all (E : k[G])
    (h : ∀ X : SimpleClass k G, X ∈ ProjectiveClasses k G) : projCount E = simpleCount E := by
  let e : ProjectiveClasses k G ≃ SimpleClass k G :=
    ⟨Subtype.val, fun X => ⟨X,h X⟩, fun _ => rfl, fun _ => rfl⟩
  exact Nat.card_congr (e.subtypeEquiv fun _ => Iff.rfl)

theorem selected_or_zero [IsAlgClosed k] {E : k[G]} (he : Central E)
    (hi : IsIdempotentElem E) (X : SimpleClass k G) : Selected E X ∨ act X E = 0 := by
  obtain ⟨a,h⟩ := Ordinary.central_scalar X he
  have h' := congrArg (act X) hi.eq
  rw [map_mul,h,smul_mul_assoc,mul_smul_comm,one_mul,smul_smul] at h'
  have ha : a * a = a := (smul_left_inj (one_ne_zero (α := Module.End k (M X)))).mp h'
  rw [← sub_eq_zero, ← mul_sub_one, mul_eq_zero, sub_eq_zero] at ha
  unfold Selected
  rw [h]
  rcases ha with rfl|rfl
  · exact Or.inr (zero_smul _ _)
  · exact Or.inl (one_smul _ _)

end

/-! ## Restriction to normalizers and pushforward to their quotients -/

open scoped MonoidAlgebra Classical
universe u
variable {k G H : Type u} [Field k] [Group G] [Group H]

section
variable {R : Type*} [CommRing R]

def cut (U : Subgroup G) : R[G] →ₗ[R] R[U] :=
  comapDomainLinearMap U.subtype Subtype.val_injective

@[simp] theorem cut_coeff (U : Subgroup G) (E : R[G]) (x : U) :
    (cut U E).coeff x = E.coeff x.val :=
  coeff_comapDomainLinearMap U.subtype Subtype.val_injective E x

theorem cut_map {S : Type*} [CommRing S] (f : R →+* S) (U : Subgroup G) (a : R[G]) :
    mapRingHom U f (cut U a) = cut U (mapRingHom G f a) :=
  (comapDomainLinearMap_mapRingHom f U.subtype U.subtype_injective a).symm

theorem cut_central (U : Subgroup G) {E : R[G]} (he : Central E) : Central (cut U E) := by
  apply central_of_coeff
  intro x y h
  rw [cut_coeff,cut_coeff]
  obtain ⟨g,rfl⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  exact he.coeff (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨g.val,rfl⟩))

theorem cut_of_mem (U : Subgroup G) {x : G} (h : x ∈ U) :
    cut U (of R G x) = of R U ⟨x,h⟩ := by
  ext y
  simp only [cut_coeff, of_apply, coeff_single, Finsupp.single_apply,Subtype.ext_iff]

theorem cut_of_out (U : Subgroup G) {x : G} (h : x ∉ U) :
    cut U (of R G x) = 0 := by
  ext y
  rw [cut_coeff, of_apply,coeff_single, Finsupp.single_apply,ite_eq_right]
  · rfl
  · exact fun he => h (he ▸ y.property)
end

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

theorem atSubgroup_one (Q : Subgroup G) : atSubgroup Q (1 : k[G]) = 1 := by
  exact (congrArg (push (k := k) (π Q)) (comapDomainLinearMap_one (R := k)
    (N Q).subtype Subtype.val_injective)).trans (map_one _)

theorem atSubgroup_out (Q : Subgroup G) {x : G} (h : x ∉ N Q) :
    atSubgroup Q (of k G x) = 0 := by
  rw [atSubgroup_apply,cut_of_out _ h,map_zero]

theorem atSubgroup_push (f : G →* H) (hf : Surjective f) (Q : Subgroup H) (E : k[G]) :
    push (localComapEquiv f hf Q).toMonoidHom (atSubgroup (Q.comap f) E) =
      atSubgroup Q (push f E) := by
  induction E using MonoidAlgebra.induction_on with
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | smul r a ha => rw [map_smul,map_smul,map_smul,map_smul,ha]
  | of x =>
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
  induction E using MonoidAlgebra.induction_on with
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | smul r a ha => rw [map_smul,map_smul,ha]
  | of x =>
    have hx : x ∈ N (⊥ : Subgroup G) := by rw [N, normalizer_eq_top]; trivial
    rw [atSubgroup_mem _ hx,push_of]
    rfl

end AWC.Block
