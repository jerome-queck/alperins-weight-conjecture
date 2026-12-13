module

public import Block.Statement

/-! # Fitting idempotents for central elements -/

@[expose] public section
noncomputable section
namespace AWC.Block
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] {a E : k[G]}

omit [Finite G] in
theorem projection_of_inverse (hb : Central a) (y : k[G]) (h : a * (a*y) = a) :
    Central (a*y) ∧ IsIdempotentElem (a*y) := by
  have h' : a*y*a = a := (hb _).symm.trans h
  constructor
  · intro z
    have right : a*y * z * (a*y) = z*(a*y) := by
      rw [← mul_assoc,mul_assoc _ z a,← hb z,← mul_assoc,h',hb z,mul_assoc]
    rw [← right]
    have hh : a*(y*a) = a := by rw [← hb y,h]
    rw [hb y,mul_assoc y a z,hb z,← mul_assoc y z a,mul_assoc (y*z),hh]
  · show a*y*(a*y) = a*y
    rw [← mul_assoc,h']

theorem projection_power (ha : Central a) :
    ∃ (n : ℕ) (y : k[G]), 0 < n ∧ Central (a^n*y) ∧
      IsIdempotentElem (a^n*y) ∧ a^n*(a^n*y) = a^n := by
  let f := LinearMap.mulLeft k a
  have hp (n : ℕ) (z : k[G]) : (f^n) z = a^n*z := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_apply_eq_comp,ih,pow_succ',mul_assoc]
      rfl
  obtain ⟨n,hc,hn⟩ := (f.eventually_codisjoint_ker_pow_range_pow.and
    (Filter.eventually_gt_atTop 0)).exists
  obtain ⟨x,hx,_,⟨y,rfl⟩,h⟩ := Submodule.mem_sup.mp (show (1 : k[G]) ∈
      LinearMap.ker (f^n) ⊔ LinearMap.range (f^n) by rw [codisjoint_iff.mp hc]; trivial)
  rw [LinearMap.mem_ker,hp] at hx
  rw [hp] at h
  have he : a^n*(a^n*y) = a^n := by
    conv => rhs; rw [← mul_one (a^n),← h,mul_add,hx,zero_add]
  obtain ⟨c,i⟩ := projection_of_inverse (ha.pow n) y he
  exact ⟨n,y,hn,c,i,he⟩

end AWC.Block
