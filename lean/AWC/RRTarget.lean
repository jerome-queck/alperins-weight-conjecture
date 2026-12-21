-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.RRLocal
public import AWC.LabelField
public import TauCeti.FieldTheory.PurelyInseparable.Exponent

/-! # Marks and the pole divisor of a coordinate -/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module TauCeti TauCeti.AlgebraicGeometry
variable {C L : Type*} [Field C] [Field L] [Algebra C L]
variable {S : Type*} [Field S] [Algebra S C] [Algebra S L] [IsScalarTower S C L]

section
section
variable {I J : Type*} {p s : ℕ} {x : Lˣ} {c : I → S}

structure Marks (C : Type*) [Field C] [Algebra C L] (x : Lˣ) (c : I → S) where
  P : I → Place C L
  distinct : Function.Injective P
  r : I → ℕ
  pos : ∀ i, 0 < r i
  ord : ∀ i, (r i : ℤ) ≤ (P i).ord (localCoord (x:L) c i)

namespace Marks
variable (M : Marks C x c)

omit [Algebra S C] [IsScalarTower S C L] in
theorem nonzero (M : Marks C x c) (i : I) : localCoord (x:L) c i ≠ 0 := by
  intro he
  have hm := M.ord i
  rw [he,Place.ord_zero] at hm
  have := M.pos i
  omega

theorem outside (M : Marks C x c) (hf : IsFunctionField C L) (i : I) :
    (Divisor.poles hf x).coeff (M.P i) = 0 := by
  have hu := (M.P i).mem_integers_iff_ord_nonneg.mpr
    ((Int.natCast_nonneg _).trans (M.ord i))
  have hc : algebraMap S L (c i) ∈ (M.P i).integers := by
    rw [IsScalarTower.algebraMap_apply S C L]
    exact (M.P i).algebraMap_mem_integers _
  have hx : (x : L) ∈ (M.P i).integers := by simpa [localCoord] using add_mem hu hc
  rw [Divisor.coeff_poles,max_eq_right (neg_nonpos.mpr
    ((M.P i).mem_integers_iff_ord_nonneg.mp hx))]

theorem local_mem (hf : IsFunctionField C L) (x : Lˣ) (c : I → S) (i : I) :
    localCoord (x:L) c i ∈ riemannRochSpace (Divisor.poles hf x) := by
  have hx : (x : L) ∈ riemannRochSpace (Divisor.poles hf x) := by
    apply (mem_riemannRochSpace_iff_neg_le_ord x.ne_zero).mpr
    intro P
    rw [Divisor.coeff_poles]
    omega
  apply Submodule.sub_mem _ hx
  rw [IsScalarTower.algebraMap_apply S C L, ← mul_one (algebraMap C L _),← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (one_mem_riemannRochSpace_iff.mpr (Divisor.poles_nonneg hf x))

theorem term (M : Marks C x c) (hf : IsFunctionField C L) (i : I)
    {Q a N : ℕ} (hq : 0 < Q) (ha : a ≤ Q) (b : S) {y : L}
    (hy : y ∈ sections S (grow (N • Divisor.poles hf x) (M.P i) (a*M.r i/Q))) :
    y ^ Q * (algebraMap S L b * localCoord (x:L) c i ^ a) ∈
      sections S (((N+1)*Q) • Divisor.poles hf x) := by
  rw [mul_left_comm,← Algebra.smul_def]
  apply Submodule.smul_mem
  exact power_mul_rr (P := M.P i) (N := N) hq ha
    (fun R => by rw [Divisor.coeff_poles]; exact le_max_right _ _)
    (M.outside hf i) hy (local_mem hf x c i) (M.nonzero i) (M.ord i)

end Marks

end

/-! ## Pole data from a function field and its marked places -/

section
variable {I J : Type*} {p s : ℕ} {x : Lˣ} {c : I → S}

namespace Marks

variable [ExpChar L p] [ExpChar S p] [Fintype J]

def data (M : Marks C x c) (hf : IsFunctionField C L) (N : ℕ)
    (A : CoordinateSystem p s (x:L) c J) :
    PoleData (Power.standard S L p s) I (J × Fin (p^s)) where
  col i := col (p^s) (algebraMap S L ∘ A.b) (localCoord (x:L) c i)
  B := sections S (N • Divisor.poles hf x)
  R i := (regularAt (M.P i)).restrictScalars S
  D i t := sections S (grow (N • Divisor.poles hf x) (M.P i) (t.2.val*M.r i/(p^s)))
  ind := A.independent
  change i j t := A.change i j (Submodule.subset_span ⟨t,rfl⟩)
  le _ _ := grow_le _ _ _
  regular i := rr_regular (by rw [WeilDivisor.coeff_nsmul,M.outside,mul_zero])
  away i j hij t := rr_regular (by
    rw [grow_away (M.distinct.ne hij.symm),WeilDivisor.coeff_nsmul,M.outside,mul_zero])
  meet i t := grow_meet (by rw [WeilDivisor.coeff_nsmul,M.outside,mul_zero])

variable (M : Marks C x c) (hf : IsFunctionField C L) (N : ℕ)
    (A : CoordinateSystem p s (x:L) c J)

def f (S : Type*) [Field S] [Algebra S C] (P : Place C L) := finrank S C * P.degree

theorem data_dim (h : largeEnough S (N • Divisor.poles hf x)) (i : I)
    (t : J × Fin (p^s)) :
    finrank S ((M.data hf N A).D i t) =
      finrank S (M.data hf N A).B + (t.2.val * M.r i / p^s) * f S (M.P i) :=
  grow_dim h _ _

theorem data_le {Z : Submodule (iterateFrobenius S p s).fieldRange L}
    (hz : ∀ i (t : J × Fin (p^s)) (y : L),
      let z := y ^ (p^s) * (algebraMap S L (A.b t.1) * localCoord (x:L) c i ^ t.2.val)
      z ∈ sections S (((N+1)*p^s) • Divisor.poles hf x) → z ∈ Z)
    (i : I) : (M.data hf N A).extra i ≤ Z := by
  apply Power.space_le
  intro t y hy
  have ht := M.term hf i (N := N) (pow_pos (expChar_pos L p) s) t.2.isLt.le (A.b t.1) hy
  exact hz i t y ht

end Marks

end

/-! ## Sections pulled back from the base field -/

variable {E : Type*} [Field E] [Algebra S E] [Algebra E L] [IsScalarTower S E L]

def liftUnit (L : Type*) [Field L] [Algebra E L] (x : Eˣ) : Lˣ :=
  Units.map (algebraMap E L : E →* L) x

theorem pole_degree [FiniteDimensional S C] [FiniteDimensional E L]
    (hE : IsFunctionField S E) (hL : IsFunctionField C L) (x : Eˣ) :
    (finrank S C : ℤ) * Divisor.degree (Divisor.poles hL (liftUnit L x)) =
      finrank E L * Divisor.degree (Divisor.poles hE x) := by
  rw [liftUnit, ← Divisor.conorm_poles C L hE hL,Divisor.finrank_mul_degree_conorm _ _ hE]

variable {k : Type*} [Field k] [Algebra k S] [Algebra k E] [Algebra k L]
  [IsScalarTower k S E] [IsScalarTower k S L]

def target (k L : Type*) [Field k] [Field L] [Algebra E L] [Algebra S L] [IsScalarTower S E L]
    [Algebra k S] [Algebra k E] [Algebra k L] [IsScalarTower k S E] [IsScalarTower k S L]
    (D : Divisor S E) : Submodule k L :=
  ((riemannRochSpace D).restrictScalars k).map
    ((IsScalarTower.toAlgHom S E L).toLinearMap.restrictScalars k)

theorem target_finite [FiniteDimensional k S] (hE : IsFunctionField S E) (D : Divisor S E) :
    FiniteDimensional k (target k L D) := by
  let _ := finiteDimensional_riemannRochSpace hE D
  let _ : FiniteDimensional k ((riemannRochSpace D).restrictScalars k) :=
    FiniteDimensional.trans k S (riemannRochSpace D)
  unfold target
  infer_instance

theorem target_dim [FiniteDimensional k S] (hE : IsFunctionField S E) (D : Divisor S E) :
    finrank k (target k L D) ≤ finrank k S * D.dim := by
  let _ := finiteDimensional_riemannRochSpace hE D
  let _ : FiniteDimensional k ((riemannRochSpace D).restrictScalars k) :=
    FiniteDimensional.trans k S (riemannRochSpace D)
  rw [Divisor.dim_def, finrank_mul_finrank]
  exact Submodule.finrank_map_le _ _

theorem target_mem [FiniteDimensional E L] (hE : IsFunctionField S E) (hL : IsFunctionField C L)
    (N : ℕ) (x : Eˣ) {z : L} (hz : z ∈ (algebraMap E L).range)
    (hu : z ∈ sections S (N • Divisor.poles hL (liftUnit L x))) :
    z ∈ target k L (N • Divisor.poles hE x) := by
  obtain ⟨y,rfl⟩ := hz
  exact ⟨y,(mem_riemannRochSpace_nsmul_poles_map_iff hE hL N x y).mp hu,rfl⟩

end

/-! ## The pole count for Riemann–Roch spaces -/

variable {E : Type*} [Field E] [Algebra S E] [Algebra E L] [IsScalarTower S E L]
variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {p s : ℕ} [ExpChar S p] [ExpChar L p] [FiniteDimensional S C]
    [FiniteDimensional E L] {x : Eˣ} {c : I → S}

namespace Marks

omit [Fintype I] [Nonempty I] [Nonempty J] [FiniteDimensional S C] in
theorem pull_le (M : Marks C (liftUnit L x) c) (A : CoordinateSystem p s (algebraMap E L x) c J)
    (hE : IsFunctionField S E) (hL : IsFunctionField C L) (N : ℕ)
    (hq : ∀ y : L, y^(p^s) ∈ (algebraMap E L).range) (i : I) :
    (M.data hL N A).extra i ≤ target (iterateFrobenius S p s).fieldRange L
      (((N+1)*p^s) • Divisor.poles hE x) := by
  refine M.data_le hL N A ?_ i
  intro j t y z hz
  apply target_mem hE hL _ x _ hz
  have hm (b : S) : algebraMap S L b ∈ (algebraMap E L).range :=
    ⟨_,(IsScalarTower.algebraMap_apply S E L b).symm⟩
  exact mul_mem (hq y) (mul_mem (hm _) (pow_mem (sub_mem (show algebraMap E L x ∈
    (algebraMap E L).range from ⟨x,rfl⟩) (hm _)) _))

theorem count (M : Marks C (liftUnit L x) c) (A : CoordinateSystem p s (algebraMap E L x) c J)
    [FiniteDimensional (iterateFrobenius S p s).fieldRange S]
    (hE : IsFunctionField S E) (hL : IsFunctionField C L) (N : ℕ)
    (hq : ∀ y : L, y^(p^s) ∈ (algebraMap E L).range)
    (hr : ∀ i, M.r i ∣ p^s) (hf : ∀ i, M.r i * f S (M.P i) = finrank E L)
    (ha : powerDegree S p s ≤ Fintype.card J * finrank E L)
    {D : ℕ} (hx : Divisor.degree (Divisor.poles hE x) = D)
    (hl : largeEnough S (N • Divisor.poles hL (liftUnit L x)))
    (he : Divisor.dim (((N+1)*p^s) • Divisor.poles hE x) ≤ (N+1)*p^s*D) :
    (∑ i, ((finrank E L - f S (M.P i) : ℕ) : ℤ)) ≤ nu S C L + 2*D*finrank E L := by
  let k := (iterateFrobenius S p s).fieldRange
  let Z := target k L (((N+1)*p^s) • Divisor.poles hE x)
  let _ : FiniteDimensional k Z := target_finite hE _
  let U := M.data hL N A
  let _ : FiniteDimensional S U.B := finite_sections S hL _
  let _ : ∀ i t, FiniteDimensional S (U.D i t) := fun _ _ => finite_sections S hL _
  have hB : 2 * (finrank S U.B : ℤ) + nu S C L = 2*N*D*finrank E L := by
    have hh := hl _ le_rfl
    rw [degree_scale] at hh
    have hp := pole_degree hE hL x
    rw [hx] at hp
    refine hh.trans ?_
    rw [show 2*(finrank S C:ℤ)*((N:ℤ)*Divisor.degree (Divisor.poles hL (liftUnit L x))) =
      2*N*(finrank S C * Divisor.degree (Divisor.poles hL (liftUnit L x))) by ring,hp]
    ring
  exact inseparable_bound U M.r (fun i => f S (M.P i)) (pow_pos (expChar_pos L p) s).ne'
    hr hf _ hB (M.data_dim hL N A hl) (M.pull_le A hE hL N hq)
    ((target_dim hE _).trans (Nat.mul_le_mul ha he))

end Marks

/-! ## Choosing the auxiliary pole bound and the Frobenius power -/

theorem genus_one_upper {D : Divisor S E} (hd : largeEnough S D)
    (hg : 1 ≤ genus S E) : (Divisor.dim D : ℤ) ≤ Divisor.degree D := by
  have h := hd D le_rfl
  rw [section_dim,nu,Module.finrank_self,one_mul] at h
  push_cast at h
  linarith

theorem auxiliary_size (hE : IsFunctionField S E) (hL : IsFunctionField C L)
    (he : IsIntegrallyClosedIn S E) (hl : IsIntegrallyClosedIn C L)
    (hg : 1 ≤ genus S E) {D Q : ℕ} (hq : 0 < Q) (hd : 0 < D)
    (hx : Divisor.degree (Divisor.poles hE x) = D) :
    ∃ N : ℕ, largeEnough S (N • Divisor.poles hL (liftUnit L x)) ∧
      Divisor.dim (((N+1)*Q) • Divisor.poles hE x) ≤ (N+1)*Q*D := by
  have hu : 0 < Divisor.degree (Divisor.poles hE x) := hx.symm ▸ (by exact_mod_cast hd)
  have hv : 0 < Divisor.degree (Divisor.poles hL (liftUnit L x)) := by
    have hp := pole_degree hE hL x
    have ht : 0 < (finrank E L : ℤ) := by exact_mod_cast (finrank_pos (R := E) (M := L))
    exact pos_of_mul_pos_right (hp.symm ▸ mul_pos ht hu) (Int.natCast_nonneg _)
  obtain ⟨m,hm⟩ := sections_eventual S hL hl hv
  obtain ⟨n,hn⟩ := sections_eventual S hE he hu
  let N := max m n
  refine ⟨N,hm N (le_max_left _ _),?_⟩
  have hN : n ≤ (N+1)*Q := (le_max_right m n).trans
    ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hq))
  have ht := genus_one_upper (hn _ hN) hg
  rw [degree_scale,hx] at ht
  exact_mod_cast ht

namespace Marks
theorem bound (M : Marks C (liftUnit L x) c) (A : CoordinateSystem p s (algebraMap E L x) c J)
    [FiniteDimensional (iterateFrobenius S p s).fieldRange S] [IsPurelyInseparable E L]
    (hE : IsFunctionField S E) (hL : IsFunctionField C L)
    (he : IsIntegrallyClosedIn S E) (hl : IsIntegrallyClosedIn C L) (hg : 1 ≤ genus S E)
    (hq : finrank E L = p^s) (hf : ∀ i, M.r i * f S (M.P i) = finrank E L)
    (ha : powerDegree S p s ≤ Fintype.card J * finrank E L)
    {D : ℕ} (hd : 0 < D) (hx : Divisor.degree (Divisor.poles hE x) = D) :
    (∑ i, ((finrank E L - f S (M.P i) : ℕ) : ℤ)) ≤ nu S C L + 2*D*finrank E L := by
  let _ := (algebraMap E L).expChar (algebraMap E L).injective p
  have hr (i : I) : M.r i ∣ p^s := ⟨_, ((hf i).trans hq).symm⟩
  obtain ⟨N,h₁,h₂⟩ := auxiliary_size hE hL he hl hg (pow_pos (expChar_pos L p) s) hd hx
  exact M.count A hE hL N (TauCeti.IsPurelyInseparable.pow_mem_of_finrank_le_pow E L p hq.le)
    hr hf ha hx h₁ h₂

end Marks

end AWC.Curve
