module

public import Block.Projection

/-! # Conjugacy classes by p-section -/

@[expose] public section
noncomputable section
namespace AWC.Block
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
universe u
variable {p : ℕ} {G : Type u} [Group G]

abbrev Z (u : G) := centralizer ({u} : Set G)

theorem C_zpowers (u : G) : C (zpowers u) = Z u := by
  rw [C,zpowers_eq_closure,centralizer_closure]

theorem commutes (u : G) (x : Z u) : Commute u x.val :=
  (mem_centralizer_singleton_iff.mp x.property).symm

abbrev PClass (p : ℕ) (G : Type u) [Group G] := {c : ConjClasses G // PElem p (rep c)}
abbrev PClass.u (c : PClass p G) := rep c.val

def pClassMk (x : G) (h : PElem p x) : PClass p G :=
  ⟨ConjClasses.mk x,(pelem_congr (mk_rep (ConjClasses.mk x))).mpr h⟩

abbrev SectionIndex (p : ℕ) (G : Type u) [Group G] :=
  Σ c : PClass p G, Regular p (Z c.u)

def label (i : SectionIndex p G) : ConjClasses G :=
  ConjClasses.mk (i.1.u * (rep i.2.val).val)

variable [hp : Fact p.Prime]

theorem group_zpowers {u : G} (hu : PElem p u) : IsPGroup p (zpowers u) := by
  obtain ⟨n,hn⟩ := hu
  obtain ⟨m,_,hm⟩ := (Nat.dvd_prime_pow hp.out).mp (orderOf_dvd_of_pow_eq_one hn)
  exact IsPGroup.of_card ((Nat.card_zpowers _).trans hm)

theorem extract_product {s : ℕ} (hs : Extracts p G s) {u : G} (hu : PElem p u)
    (x : Z u) (hx : ¬ p ∣ orderOf x) : (u * x.val) ^ (p^s) = x.val := by
  have hu' : PElem p (u^(p^s)) := by
    obtain ⟨n,hn⟩ := hu
    exact ⟨n,by rw [← pow_mul,Nat.mul_comm,pow_mul,hn,one_pow]⟩
  rw [(commutes u x).mul_pow,hu'.eq_one (hs.regular _),one_mul]
  exact hs.fixes _ (by rwa [Subgroup.orderOf_coe])

variable [Finite G]

theorem conj_parts {u v : G} (hu : PElem p u) (hv : PElem p v)
    (x : Z u) (y : Z v) (hx : ¬ p ∣ orderOf x) (hy : ¬ p ∣ orderOf y)
    {g : G} (h : g * (u*x.val) * g⁻¹ = v*y.val) :
    g * u * g⁻¹ = v ∧ g * x.val * g⁻¹ = y.val := by
  obtain ⟨s,_,hs⟩ := exists_extracts p G 0
  have he : MulAut.conj g (u*x.val) = v*y.val := h
  have h' := congrArg (fun a : G => a^(p^s)) he
  rw [← map_pow,extract_product hs hu x hx,extract_product hs hv y hy] at h'
  rw [map_mul,h'] at he
  exact ⟨mul_right_cancel he,h'⟩

theorem label_injective : Injective (label (p := p) (G := G)) := by
  rintro ⟨c,i⟩ ⟨d,j⟩ h
  obtain ⟨g,hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  have hc : c = d := by
    have h' := (conj_parts c.property d.property (rep i.val) (rep j.val)
      i.property j.property hg).1
    apply Subtype.ext
    rw [← mk_rep c.val,← mk_rep d.val]
    exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨g,h'⟩)
  subst d
  obtain ⟨h1,h2⟩ := conj_parts c.property c.property (rep i.val) (rep j.val)
    i.property j.property hg
  have hz : g ∈ Z c.u := mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp h1)
  have hi : i = j := by
    apply Subtype.ext
    rw [← mk_rep i.val,← mk_rep j.val]
    exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr
      ⟨⟨g,hz⟩,Subtype.ext h2⟩)
  rw [hi]

theorem label_surjective : Surjective (label (p := p) (G := G)) := by
  intro a
  obtain ⟨s,_,hs⟩ := exists_extracts p G 0
  let x := rep a
  let t := x ^ (p^s)
  let u := x * t⁻¹
  have hu : PElem p u :=
    ⟨s,by rw [show u = x*t⁻¹ from rfl,(Commute.self_pow x (p^s)).inv_right.mul_pow,
      inv_pow,hs.fixes _ (hs.regular x),mul_inv_cancel]⟩
  let c := pClassMk u hu
  have he : ConjClasses.mk u = ConjClasses.mk c.u := (mk_rep c.val).symm
  obtain ⟨g,hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp he)
  have hc : Commute t u :=
    (Commute.pow_self x (p^s)).mul_right (Commute.refl t).inv_right
  let y : Z c.u := ⟨g*t*g⁻¹,mem_centralizer_singleton_iff.mpr
    (hg ▸ (Commute.conj_iff g).mpr hc)⟩
  have hy : ¬ p ∣ orderOf y := by
    rw [← Subgroup.orderOf_coe,order_congr (ConjClasses.mk_eq_mk_iff_isConj.mpr
      (show IsConj y.val t from (isConj_iff.mpr ⟨g,rfl⟩).symm))]
    exact hs.regular _
  refine ⟨⟨c,regularMk y hy⟩,?_⟩
  let r := rep (ConjClasses.mk y)
  obtain ⟨w,hw⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp (mk_rep (ConjClasses.mk y)))
  change ConjClasses.mk (c.u*r.val) = a
  calc
    _ = ConjClasses.mk (c.u*y.val) := by
      apply ConjClasses.mk_eq_mk_iff_isConj.mpr
      refine isConj_iff.mpr ⟨w.val,?_⟩
      change MulAut.conj w.val (c.u*r.val) = _
      have hwu : MulAut.conj w.val c.u = c.u :=
        mul_inv_eq_iff_eq_mul.mpr (commutes c.u w).symm.eq
      rw [map_mul,hwu]
      exact congrArg (c.u * ·) (congrArg Subtype.val hw)
    _ = ConjClasses.mk x := by
      apply ConjClasses.mk_eq_mk_iff_isConj.mpr
      symm
      refine isConj_iff.mpr ⟨g,?_⟩
      change MulAut.conj g x = _
      have hgt : MulAut.conj g u = c.u := hg
      conv => lhs; rw [show x = u*t from (inv_mul_cancel_right x t).symm,map_mul,hgt]
      rfl
    _ = a := mk_rep a

def sectionEquiv (p : ℕ) [Fact p.Prime] (G : Type u) [Group G] [Finite G] :
    SectionIndex p G ≃ ConjClasses G :=
  Equiv.ofBijective label ⟨label_injective,label_surjective⟩

end AWC.Block
