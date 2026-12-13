module

public import AWC.ConstantMotion
public import AWC.PeriodLoss

/-! # The marks on every finite constant extension -/

@[expose] public section
noncomputable section
namespace AWC.Ell
open WeierstrassCurve AWC.Valued AWC.Curve TauCeti
open Module Function
open scoped WeierstrassCurve
variable {F K R κ T S Γ : Type} [Field F] [Field K] [Field R] [Field κ] [Field T] [Field S]
    [LinearOrderedCommGroupWithZero Γ] [Algebra F K] [Algebra K R] [Algebra F R]
    [IsScalarTower F K R] [Algebra κ T] [Algebra T S] [Algebra κ S] [IsScalarTower κ T S]
    {t : Valuation F Γ} {a : Reduction t κ} {v : Valuation K Γ} {q : Reduction v T}
    {w : Valuation R Γ} {r : Reduction w S}
    {β : Gal(K/F)} {δ : Gal(T/κ)} {σ : Gal(R/F)} {ρ : Gal(S/κ)}
    {n i j p b d : ℕ}

variable [DecidableEq F] [DecidableEq K] [DecidableEq R]
    [DecidableEq κ] [DecidableEq T] [DecidableEq S]
    {A : WeierstrassCurve F} {W : WeierstrassCurve κ} [A.IsElliptic] [W.IsElliptic]
    {P : A.toAffine.Point} {Q : W.toAffine.Point}
    {X : (A⁄K).toAffine.Point} {Z : (W⁄T).toAffine.Point}

omit [A.IsElliptic] [W.IsElliptic] [DecidableEq F] [DecidableEq κ] in
theorem Special.change (s : Special q (A⁄K) (W⁄T)) (s' : Special r (A⁄R) (W⁄S))
    (o : Prolongation q r) (X : (A⁄K).toAffine.Point) :
    s'.hom (Ell.change (IsScalarTower.toAlgHom F K R) X) =
      Ell.change (IsScalarTower.toAlgHom κ T S) (s.hom X) := by
  rw [change_transport,change_transport]
  exact s.natural s' _ _ o.over (fun x hx => (o.restrict x hx).symm) X

omit [A.IsElliptic] [W.IsElliptic] in
theorem Special.marks (s : Special a A W) (o : Prolongation a q)
    (s' : Special q (A⁄K) (W⁄T)) (h : Lifts q β.toRingEquiv δ.toRingEquiv)
    (he : s.hom P = Q) (hx : s'.hom X = Z) (i : ℕ) :
    s'.hom (mark P β X i) = mark Q δ Z i := by
  rw [mark,mark,map_add,map_nsmul,s'.act (lifts_pow h i),s.extend s' o,he,hx]

abbrev moved (R : Type) [Field R] [DecidableEq R] [Algebra F R] [Algebra K R]
    [IsScalarTower F K R] {A : WeierstrassCurve F} (P : A.toAffine.Point) (β : Gal(K/F))
    (X : (A⁄K).toAffine.Point) (i : ℕ) :=
  change (IsScalarTower.toAlgHom F K R) (mark P β X i)

abbrev marks (R : Type) [Field R] [DecidableEq R] [Algebra F R] [Algebra K R]
    [IsScalarTower F K R] {A : WeierstrassCurve F} [A.IsElliptic] (P : A.toAffine.Point)
    (β : Gal(K/F)) (X : (A⁄K).toAffine.Point) (n : ℕ) :=
  labels (fun i : Fin n => place (moved R P β X i.val))

omit [A.IsElliptic] in
theorem step_moved (he : Extends σ.toRingEquiv (β^j).toRingEquiv)
    (P : A.toAffine.Point) (X : (A⁄K).toAffine.Point) (i : ℕ) :
    act σ (moved R P β X i) + base R (j • P) = moved R P β X (i+j) := by
  rw [moved,moved,commute _ _ _ he,← mark_add,map_add,change_base]

theorem cycles_moved (hp : addOrderOf P = n) (hn : 0 < n) (hb : β^n = 1)
    (hi : Injective (fun i : Fin n => mark P β X i.val))
    (he : Extends σ.toRingEquiv (β^j).toRingEquiv) {m : ℕ} (hm : ∀ i, n ∣ j*i → m ∣ i) :
    Cycles (shift_over σ (j • P)) (marks R P β X n) m :=
  cycles_by_shift _ _ hn (moved R P β X) (fun i => congrArg (change (IsScalarTower.toAlgHom F K R)) (mark_period hp hb X i))
    ((change_inj _).comp hi) (step_moved he P X) hm

theorem finite_shift_nsmul (hδ : IsOfFinOrder β) (hn : 0 < n) (hp : addOrderOf P = n)
    (i : ℕ) : IsOfFinOrder (shift β (i • P)) := by
  have h : 0 < addOrderOf (i • P) := Nat.pos_of_dvd_of_pos
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by rw [smul_comm,← hp,addOrderOf_nsmul_eq_zero,smul_zero])) hn
  exact shift_finite hδ h rfl

end AWC.Ell
