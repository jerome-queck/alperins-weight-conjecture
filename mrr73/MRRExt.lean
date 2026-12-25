import CyclicCounting
import CyclicEquivariance
noncomputable section
namespace AWC.Cyclic
open Subgroup Function MulAction Block
open scoped Classical MonoidAlgebra
universe u
variable {G H A k : Type u} [Group G] [Group H] [Group A] [Field k] {p : ℕ}
namespace Over
variable (e : Over G H A)
def EBr (P : SimpleClass k G → Prop) :=
  {Y : SimpleClass k H // ∃ X, P X ∧ e.Extends X Y}
def Full {Z : Type*} [MulAction H Z] (x : Z) : Prop :=
  (stabilizer H x).map e.proj = ⊤

theorem full_iff {Z : Type*} [MulAction H Z] (sur : Surjective e.proj)
    (x : Z) (tr : ∀ g, e.inc g • x = x) : e.Full x ↔ ∀ h : H, h • x = x := by
  constructor
  · intro hx h
    obtain ⟨r,hr,he⟩ := (show e.proj h ∈ (stabilizer H x).map e.proj by rw [hx]; trivial)
    obtain ⟨g,hg⟩ : h * r⁻¹ ∈ e.inc.range := by rw [e.exact,MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel]
    rw [show h = e.inc g * r by rw [hg,inv_mul_cancel_right],mul_smul,
      show r • x = x from hr,tr]
  · intro h
    exact top_unique fun a _ => by obtain ⟨r,rfl⟩ := sur a; exact ⟨r,h r,rfl⟩

theorem ext_fixed {X : SimpleClass k G} {Y : SimpleClass k H} (h : e.Extends X Y) :
    letI := simpleAction (k := k) e.conj
    ∀ a : H, a • X = X := by
  obtain ⟨i⟩ := h
  intro a
  let S := X.out.inflate (e.conj a⁻¹).toMonoidHom (e.conj a⁻¹).surjective
  have eq : simplePull (e.conj a⁻¹) X = S.cls := by
    conv_lhs => rw [← (Quotient.out_eq X : X.out.cls = X)]
    rfl
  refine eq.trans (Eq.trans ?_ (Quotient.out_eq X : X.out.cls = X))
  apply (Irrep.cls_eq_iff S X.out).mpr
  let t := i.toLinearEquiv.trans ((LinearMap.GeneralLinearGroup.generalLinearEquiv k Y.out.V) (Y.out.ρ.asGroupHom a))
  refine ⟨(Representation.Equiv.mk t (σ := Y.out.ρ.comp e.inc) (ρ := S.ρ) ?_).trans i.symm⟩
  intro g
  ext x
  change Y.out.ρ a (i (X.out.ρ (e.conj a⁻¹ g) x)) = Y.out.ρ (e.inc g) (Y.out.ρ a (i x))
  rw [show i (X.out.ρ (e.conj a⁻¹ g) x) = Y.out.ρ (e.inc (e.conj a⁻¹ g)) (i x) from
    LinearMap.congr_fun (i.toIntertwiningMap.isIntertwining' _) x,e.conj_spec,inv_inv,
    ← mul_apply_eq_comp,← mul_apply_eq_comp,← map_mul,← map_mul]
  simp [mul_assoc]

theorem ext_above {X : SimpleClass k G} {Y : SimpleClass k H} (h : e.Extends X Y) :
    e.Above X Y := by
  obtain ⟨i⟩ := h
  refine ⟨i.toLinearEquiv.toLinearMap,?_,fun g x => ?_⟩
  · intro hz
    obtain ⟨v,hv⟩ := exists_ne (0 : M X)
    apply hv
    apply i.toLinearEquiv.injective
    exact (LinearMap.congr_fun hz v).trans i.toLinearEquiv.map_zero.symm
  · rw [act_of,act_of]
    exact LinearMap.congr_fun (i.toIntertwiningMap.isIntertwining' g) x

theorem ext_unique {X Z : SimpleClass k G} {Y : SimpleClass k H}
    (h : e.Extends X Y) (hz : e.Extends Z Y) : X = Z := by
  have h' := (Irrep.cls_eq_iff X.out Z.out).mpr ⟨h.some.trans hz.some.symm⟩
  exact (Quotient.out_eq X).symm.trans (h'.trans (Quotient.out_eq Z))

variable [Finite G] [Finite H] [Finite A] [IsCyclic A] [IsAlgClosed k] [Fact p.Prime] [CharP k p]

theorem ebr_card (hp : ¬ p ∣ Nat.card A) (sur : Surjective e.proj)
    (P : SimpleClass k G → Prop) :
    letI := simpleAction (k := k) e.conj
    Nat.card (e.EBr P) = Nat.card A * Nat.card {X : SimpleClass k G // P X ∧ e.Full X} := by
  let := simpleAction (k := k) e.conj
  let T := {X : SimpleClass k G // P X ∧ e.Full X}
  let B (x : T) := {Y : SimpleClass k H // e.Above x.val Y}
  have ex (x : T) (y : B x) : e.Extends x.val y.val :=
    e.fixed_extension y.property ((e.full_iff sur _ (e.simple_inner _)).mp x.property.2)
  let f : (Σ x : T, B x) → e.EBr P := fun z => ⟨z.2.val,z.1.val,z.1.property.1,ex z.1 z.2⟩
  have hf : Bijective f := by
    constructor
    · rintro ⟨x,y⟩ ⟨x',y'⟩ h
      have hy : y.val = y'.val := congrArg Subtype.val h
      have hx : x = x' := Subtype.ext (e.ext_unique (ex x y) (hy.symm ▸ ex x' y'))
      subst x'
      exact congrArg (Sigma.mk x) (Subtype.ext hy)
    · rintro ⟨y,x,hx,hy⟩
      exact ⟨⟨⟨x,hx,(e.full_iff sur _ (e.simple_inner _)).mpr (e.ext_fixed hy)⟩,
        ⟨y,e.ext_above hy⟩⟩,rfl⟩
  let _ := Fintype.ofFinite T
  have hb (x : T) : Nat.card (B x) = Nat.card A := by
    change Nat.card {Y : SimpleClass k H // e.Above x.val Y} = _
    rw [e.card_above hp,x.property.2,card_top]
  rw [← Nat.card_congr (Equiv.ofBijective f hf),Nat.card_sigma]
  simp only [hb,Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card]
  exact Nat.mul_comm _ _
end Over
end AWC.Cyclic
