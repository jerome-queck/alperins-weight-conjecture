module

public import Block.Local
public import AWC.OrbitVanishing

/-! # Brauer projection and coefficient restriction -/

@[expose] public section
noncomputable section
namespace AWC.Block
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
universe u
variable {p : ℕ} {k G : Type u} [Field k] [Group G] [Finite G]
    {P H : Subgroup G} {a b : k[G]}

abbrev C (P : Subgroup G) := centralizer (P : Set G)

def project (P : Subgroup G) (a : k[G]) : k[G] :=
  fromCoeffs fun x : G => if x ∈ C P then a.coeff x else 0

def mark (P H : Subgroup G) (a : k[G]) := cut H (project P a)

theorem project_coeff (P : Subgroup G) (a : k[G]) (x : G) :
    (project P a).coeff x = if x ∈ C P then a.coeff x else 0 :=
  coeff_fromCoeffs _ _

theorem mark_coeff (P H : Subgroup G) (a : k[G]) (x : H) :
    (mark P H a).coeff x = if x.val ∈ C P then a.coeff x.val else 0 := by
  rw [mark,cut_coeff,project_coeff]

theorem mark_sub (P H : Subgroup G) (a b : k[G]) :
    mark P H (a - b) = mark P H a - mark P H b := by
  ext x
  simp only [coeff_sub,Finsupp.sub_apply,mark_coeff]
  split <;> simp

omit [Finite G] in
theorem conj_coeff (ha : Central a) (g x : G) : a.coeff (g*x*g⁻¹) = a.coeff x :=
  ha.coeff (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨g,rfl⟩)).symm

theorem mark_central (hn : H ≤ N P) (ha : Central a) : Central (mark P H a) := by
  apply central_of_coeff
  intro x y h
  obtain ⟨g,rfl⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  have hc : g.val ∈ N (C P) := normalizes_centralizer (hn g.property)
  rw [mark_coeff,mark_coeff]
  change _ = if g.val*x.val*g.val⁻¹ ∈ C P then a.coeff (g.val*x.val*g.val⁻¹) else 0
  rw [← mem_normalizer_iff.mp hc _,conj_coeff ha]

theorem cut_mul (hs : ∀ x ∉ H, a.coeff x = 0) (b : k[G]) :
    cut H (a*b) = cut H a * cut H b := by
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite H
  ext x
  rw [cut_coeff,coeff_mul_apply_left,coeff_mul_apply_left,
    Finsupp.sum_fintype _ _ (fun _ => zero_mul _),Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
  symm
  apply Fintype.sum_of_injective H.subtype H.subtype_injective
  · intro g hg
    rw [hs _ (fun h => hg ⟨⟨g,h⟩,rfl⟩),zero_mul]
  · intro g
    rw [cut_coeff,cut_coeff]
    rfl

variable [Fact p.Prime] [CharP k p]

omit [Finite G] in
theorem sum_project [Fintype G] {V : Type*} [AddCommGroup V]
    (k : Type u) [Field k] [CharP k p] [Module k V]
    (hP : IsPGroup p P) (f : G → V) (hf : ∀ g ∈ P, ∀ x, f (g*x*g⁻¹) = f x) :
    ∑ x, f x = ∑ x, if x ∈ C P then f x else 0 := by
  let _ : MulAction P G :=
    { smul g x := g.val*x*g.val⁻¹
      one_smul x := by change 1*x*1⁻¹ = x; simp
      mul_smul g h x := by
        change g.val*h.val*x*(g.val*h.val)⁻¹ = g.val*(h.val*x*h.val⁻¹)*g.val⁻¹
        group }
  rw [← sub_eq_zero,← Finset.sum_sub_distrib]
  refine sum_vanish_module k hP _ ?_ ?_
  · intro g x
    change f (g.val*x*g.val⁻¹) - (if g.val*x*g.val⁻¹ ∈ C P then f (g.val*x*g.val⁻¹) else 0) = _
    have hg : g.val ∈ N (C P) := normalizes_centralizer (le_normalizer g.property)
    simp only [hf g.val g.property,← mem_normalizer_iff.mp hg x]
  · intro x hx
    have hm : x ∈ C P := fun g hg => mul_inv_eq_iff_eq_mul.mp (hx (⟨g,hg⟩ : P))
    rw [ite_eq_left hm,sub_self]

theorem project_mul (hP : IsPGroup p P) (ha : Central a) (hb : Central b) :
    project P (a*b) = project P a * project P b := by
  let _ := Fintype.ofFinite G
  ext x
  rw [project_coeff,coeff_mul_apply_left,coeff_mul_apply_left,
    Finsupp.sum_fintype _ _ (fun _ => zero_mul _),Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
  by_cases hx : x ∈ C P
  · have hf (g : G) (hg : g ∈ P) (y : G) :
        a.coeff (g*y*g⁻¹) * b.coeff ((g*y*g⁻¹)⁻¹*x) = a.coeff y * b.coeff (y⁻¹*x) := by
      have hc : Commute g x := hx _ hg
      have h' : (g*y*g⁻¹)⁻¹ * x = g * (y⁻¹*x) * g⁻¹ := by
        rw [mul_inv_rev,mul_inv_rev,inv_inv,mul_assoc,mul_assoc,mul_assoc,mul_assoc,hc.inv_left.eq]
      rw [h',conj_coeff ha,conj_coeff hb]
    rw [ite_eq_left hx,sum_project k hP _ hf]
    apply Finset.sum_congr rfl
    intro y _
    rw [project_coeff,project_coeff]
    by_cases hy : y ∈ C P
    · rw [ite_eq_left hy,ite_eq_left hy,ite_eq_left ((C P).mul_mem ((C P).inv_mem hy) hx)]
    rw [ite_eq_right hy,ite_eq_right hy,zero_mul]
  · rw [ite_eq_right hx]
    symm
    apply Finset.sum_eq_zero
    intro y _
    rw [project_coeff,project_coeff]
    by_cases hy : y ∈ C P
    · have hn : y⁻¹*x ∉ C P := fun h => hx (by simpa using (C P).mul_mem hy h)
      rw [ite_eq_right hn,mul_zero]
    rw [ite_eq_right hy,zero_mul]

theorem mark_mul (hP : IsPGroup p P) (hc : C P ≤ H) (ha : Central a) (hb : Central b) :
    mark P H (a*b) = mark P H a * mark P H b := by
  unfold mark
  rw [project_mul hP ha hb,cut_mul]
  intro x hx
  rw [project_coeff,ite_eq_right (mt (@hc x) hx)]

theorem mark_idem (hP : IsPGroup p P) (hc : C P ≤ H) (ha : Central a)
    (hi : IsIdempotentElem a) : IsIdempotentElem (mark P H a) := by
  unfold IsIdempotentElem
  rw [← mark_mul hP hc ha ha,hi.eq]

end AWC.Block
