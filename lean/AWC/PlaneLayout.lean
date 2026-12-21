-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.PunctureBasis
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Analysis.Convex.PathConnected

/-! # Contracting a plane domain first vertically and then horizontally -/

@[expose] public section
noncomputable section
namespace AWC.Sphere
open Function Filter Topology Set
variable {n : ℕ}

theorem contract_level (p : ℂ ≃ₜ ℝ × ℝ) (U : Set ℂ) (x y : ℝ)
    (h : p.symm (x,y) ∈ U)
    (hv : ∀ z ∈ U, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 →
      p.symm ((p z).1,a*(p z).2+b*y) ∈ U)
    (hh : ∀ z ∈ U, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 →
      p.symm (a*(p z).1+b*x,y) ∈ U) :
    ContractibleSpace U := by
  let m : C(U,U) := ⟨fun z => ⟨p.symm ((p z).1,y),by
    simpa using hv _ z.property 0 1 le_rfl zero_le_one (zero_add _)⟩,by fun_prop⟩
  let c : U := ⟨p.symm (x,y),h⟩
  apply (contractible_iff_id_nullhomotopic U).mpr
  refine ⟨c,ContinuousMap.Homotopic.trans (g:=m) ?_ ?_⟩
  · refine ⟨⟨⟨fun t => ⟨p.symm ((p t.2).1,(1-t.1.val)*(p t.2).2+t.1.val*y),
        hv _ t.2.property _ _ (sub_nonneg.mpr t.1.property.2) t.1.property.1
          (sub_add_cancel ..)⟩,by fun_prop⟩,?_,?_⟩⟩
    · intro z
      apply Subtype.ext
      simp
    · intro z
      apply Subtype.ext
      simp [m]
  · refine ⟨⟨⟨fun t => ⟨p.symm ((1-t.1.val)*(p t.2).1+t.1.val*x,y),
        hh _ t.2.property _ _ (sub_nonneg.mpr t.1.property.2) t.1.property.1
          (sub_add_cancel ..)⟩,by fun_prop⟩,?_,?_⟩⟩
    · intro z
      apply Subtype.ext
      simp [m]
    · intro z
      apply Subtype.ext
      simp [c]

theorem blend_gt {a b u v r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1)
    (hu : r < u) (hv : r < v) : r < a*u+b*v := by
  have he' := congrArg (· * r) he
  rcases ha.eq_or_lt with h|h
  · subst a; simp at he; simpa [he] using hv
  nlinarith [mul_lt_mul_of_pos_left hu h,mul_le_mul_of_nonneg_left hv.le hb]

theorem blend_lt {a b u v r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1)
    (hu : u < r) (hv : v < r) : a*u+b*v < r := by
  simpa only [mul_neg,← neg_add,neg_lt_neg_iff] using
    blend_gt ha hb he (neg_lt_neg hu) (neg_lt_neg hv)

/-! ## Coordinates with distinct, ordered abscissas for a finite set -/

def shear (a : ℝ) : ℂ ≃ₜ ℝ × ℝ :=
  Complex.equivRealProdCLM.toHomeomorph.trans {
    toFun z := (z.1 + a*z.2,z.2)
    invFun z := (z.1 - a*z.2,z.2)
    left_inv z := by simp
    right_inv z := by simp
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

theorem separate (T : Set ℂ) (ht : T.Finite) :
    ∃ p : ℂ ≃ₜ ℝ × ℝ, InjOn (fun z => (p z).1) T := by
  obtain ⟨a,ha⟩ := ((ht.prod ht).image (fun t => (t.2.re-t.1.re)/(t.1.im-t.2.im))).exists_notMem
  refine ⟨shear a,?_⟩
  intro z hz w hw h
  change z.re+a*z.im=w.re+a*w.im at h
  by_cases he : z.im=w.im
  · rw [he] at h
    exact Complex.ext (add_right_cancel h) he
  exact (ha ⟨(z,w),⟨hz,hw⟩,(div_eq_iff (sub_ne_zero.mpr he)).mpr (by linarith)⟩).elim

structure Layout (n : ℕ) where
  p : ℂ ≃ₜ ℝ × ℝ
  c : Fin n → ℂ
  M : ℝ
  pos : 0 < M
  sorted : StrictMono (fun i => (p (c i)).1)
  bound : ∀ i, |(p (c i)).2| < M

theorem layout_exists (T : Set ℂ) (ht : T.Finite) :
    ∃ (n : ℕ) (L : Layout n), T = range L.c := by
  classical
  obtain ⟨p,hp⟩ := separate T ht
  let X := fun z => (p z).1
  let F := (ht.image X).toFinset
  let e := F.orderIsoOfFin rfl
  have he (i : Fin F.card) : (e i).val ∈ X '' T := (ht.image X).mem_toFinset.mp (e i).property
  choose c hc he' using he
  obtain ⟨K,hK⟩ := (ht.image (fun z => |(p z).2|)).bddAbove
  refine ⟨F.card,⟨p,c,max K 0+1,by positivity,?_,?_⟩,?_⟩
  · intro i j h
    change X (c i) < X (c j)
    rw [he',he']
    exact e.strictMono h
  · intro i
    exact lt_of_le_of_lt (hK ⟨c i,hc i,rfl⟩)
      ((le_max_left K 0).trans_lt (lt_add_one _))
  · ext z
    constructor
    · intro hz
      obtain ⟨i,hi⟩ := e.surjective ⟨X z,(ht.image X).mem_toFinset.mpr ⟨_,hz,rfl⟩⟩
      exact ⟨i,hp (hc i) hz ((he' i).trans (congrArg Subtype.val hi))⟩
    rintro ⟨i,rfl⟩
    exact hc i

namespace Layout
variable (L : Layout n)

def x (z : ℂ) := (L.p z).1
def y (z : ℂ) := (L.p z).2
def mkPoint (a b : ℝ) := L.p.symm (a,b)
@[simp] theorem x_point (a b : ℝ) : L.x (L.mkPoint a b) = a := by simp [x,mkPoint]
@[simp] theorem y_point (a b : ℝ) : L.y (L.mkPoint a b) = b := by simp [y,mkPoint]
@[simp] theorem point_xy (z : ℂ) : L.mkPoint (L.x z) (L.y z) = z := by simp [x,y,mkPoint]
@[fun_prop] theorem cont_x : Continuous L.x := L.p.continuous.fst
@[fun_prop] theorem cont_y : Continuous L.y := L.p.continuous.snd
theorem xy {z w : ℂ} (h : L.x z = L.x w) (h' : L.y z = L.y w) : z = w :=
  L.p.injective (Prod.ext h h')
theorem mono : StrictMono (fun i => L.x (L.c i)) := L.sorted
theorem bounds (i : Fin n) : -L.M < L.y (L.c i) ∧ L.y (L.c i) < L.M := abs_lt.mp (L.bound i)
theorem inj : Injective L.c := fun _ _ h => L.mono.injective (congrArg L.x h)

def flip : Layout n where
  p := L.p.trans {
    toFun z := (z.1,-z.2)
    invFun z := (z.1,-z.2)
    left_inv z := by simp
    right_inv z := by simp
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  c := L.c
  M := L.M
  pos := L.pos
  sorted := L.sorted
  bound i := by change |-(L.p (L.c i)).2| < L.M; rw [abs_neg]; exact L.bound i

end Layout

end AWC.Sphere
