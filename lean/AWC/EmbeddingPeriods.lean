module

public import AWC.IndexDivisor
public import Mathlib.FieldTheory.SeparableDegree

/-! # Translation on a finite set of geometric embeddings forces divisibility -/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module Function

theorem translated_card {I A : Type*} [Finite I] [AddGroup A] (f : I → I)
    (hi : Injective f) (g : I → A) (a : A) (h : ∀ i, g (f i) = g i + a) :
    addOrderOf a ∣ Nat.card I := by
  let _ := Fintype.ofFinite I
  have he (x : I) (n : ℕ) : g (f^[n] x) = g x + n • a := by
    induction n with
    | zero => simp
    | succ n ih => rw [iterate_succ_apply',h,ih,add_assoc,succ_nsmul]
  have hn (x : I) (n : ℕ) (hx : f^[n] x = x) : (addOrderOf a : ℤ) ∣ (n:ℤ) * 1 := by
    rw [mul_one]
    have hh := he x n
    rw [hx] at hh
    have ha : n • a = 0 := add_left_cancel (hh.symm.trans (add_zero _).symm)
    exact_mod_cast addOrderOf_dvd_of_nsmul_eq_zero ha
  have hh := orbit_divides (s := Finset.univ) hi (fun _ => 1) (fun _ => rfl) hn
    (fun _ _ => Finset.mem_univ _)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hh
  rw [Nat.card_eq_fintype_card]
  exact_mod_cast hh

variable {F R L : Type*} [Field F] [Field R] [Field L] [Algebra F R] [Algebra F L]
    {δ : F ≃+* F} {d : R ≃+* R} {τ : L ≃+* L}

def embedMove (hd : Extends d δ) (ht : Extends τ δ) (e : R →ₐ[F] L) : R →ₐ[F] L where
  toRingHom := τ.toRingHom.comp (e.toRingHom.comp d.symm.toRingHom)
  commutes' c := by
    change τ (e (d.symm (algebraMap F R c))) = _
    rw [hd.symm,e.commutes,ht,δ.apply_symm_apply]

theorem embedMove_inj (hd : Extends d δ) (ht : Extends τ δ) :
    Injective (embedMove hd ht) := by
  intro e f he
  apply AlgHom.ext
  intro x
  have h : τ (e (d.symm (d x))) = τ (f (d.symm (d x))) := DFunLike.congr_fun he (d x)
  rwa [τ.injective.eq_iff,d.symm_apply_apply] at h

theorem translation_degree [FiniteDimensional F R] [IsAlgClosed L]
    (hd : Extends d δ) (ht : Extends τ δ)
    {A : Type*} [AddGroup A] (g : (R →ₐ[F] L) → A) (a : A)
    (h : ∀ e, g (embedMove hd ht e) = g e + a) :
    addOrderOf a ∣ finrank F R := by
  apply dvd_trans _ (Field.finSepDegree_dvd_finrank F R)
  rw [Field.finSepDegree_eq_of_isAlgClosed F R L]
  exact translated_card _ (embedMove_inj hd ht) g a h

end AWC.Curve
