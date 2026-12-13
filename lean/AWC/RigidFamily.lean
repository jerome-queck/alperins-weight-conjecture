module

public import AWC.Rigid
public import AWC.LiftTorsion

/-! # Unconditional existence of the rigid marked curves -/

@[expose] public section
noncomputable section
namespace AWC.Ell
open WeierstrassCurve AWC.Valued AWC.Curve TauCeti
open Module Function
open scoped WeierstrassCurve
variable {F K : Type} [Field F] [Field K] [DecidableEq F] [DecidableEq K] [Algebra F K]
    {A : WeierstrassCurve F} [A.IsElliptic]
    {P : A.toAffine.Point} {β : Gal(K/F)} {X : (A⁄K).toAffine.Point}
    {n j p b d : ℕ}

open Cardinal
variable {κ Γ : Type} [Field κ] [DecidableEq κ] [LinearOrderedCommGroupWithZero Γ]
    {t : Valuation F Γ} (a : Reduction t κ) [IsAlgClosed F] [Fact p.Prime] [CharP κ p]

theorem good_torsion (a : Reduction t κ) (p s : ℕ) [Fact p.Prime] [CharP κ p] :
    ∃ (A : WeierstrassCurve F) (W : WeierstrassCurve κ) (_ : A.IsElliptic) (_ : W.IsElliptic)
      (S : Special a A W) (P : A.toAffine.Point),
      Good a A W ∧ addOrderOf P = p^(s+1) ∧ addOrderOf (S.hom P) = p^(s+1) := by
  obtain ⟨U,hU,x,y,e,hx,hy⟩ := lift_torsion a p s
  have h : Good a (U.map t.valuationSubring.subtype) (U.map a.hom) :=
    ⟨U,hU,rfl,rfl⟩
  obtain ⟨S⟩ := h.special
  let P := pt t.valuationSubring.subtype e
  have hn := S.nonzero.mpr ⟨pt_ne_zero _ e,by rw [pt_x];exact x.property⟩
  have he : S.hom P = pt a.hom e := by
    apply Affine.Point.eq_of_coords hn (pt_ne_zero _ _)
    · rw [(S.info hn).2.1,pt_x,pt_x];rfl
    · rw [(S.info hn).2.2,pt_y,pt_y];rfl
  exact ⟨_,_,inferInstance,inferInstance,S,P,h,hx,he.symm ▸ hy⟩

theorem over_seed [Countable κ] [Countable Γ] [Countable F] [CharZero F] [IsAlgClosed κ]
    (a : Reduction t κ) (ho : Surjective t) (hp : t p < 1)
    {l : ℕ} (hm : Room p b d (p^(l+1))) :
    ∃ (K : Type) (_ : Field K) (_ : DecidableEq K) (_ : Algebra F K)
      (A : WeierstrassCurve F) (_ : A.IsElliptic) (P : A.toAffine.Point)
      (β : Gal(K/F)) (X : (A⁄K).toAffine.Point),
      CharZero K ∧ #K = 𝔠 ∧ Rigid p b d (p^(l+1)) P β X := by
  obtain ⟨A,W,_,_,S,P,h,hP,hQ⟩ := good_torsion a p l
  obtain ⟨T,L,Δ,_,_,_,_,_,_,_,_,_,_,_,⟨H⟩⟩ := marking p (l+1) W
  obtain ⟨K,_,_,v,q,β,o,hv,hb,hl⟩ :=
    lift_cyclic a ho hp H.δ (Nat.zero_lt_of_lt hm.enough) H.period
  let _ := Classical.decEq K
  obtain ⟨X,hX⟩ := H.rigid hm h S o hv hl hb hP hQ rfl
  exact ⟨K,inferInstance,inferInstance,inferInstance,A,inferInstance,P,β,X,hv.char,hv.card,hX⟩

abbrev Numbers := AlgebraicClosure ℚ

theorem rigid_family (p b d s : ℕ) [Fact p.Prime] [DecidableEq Numbers] :
    ∃ (e : ℕ) (_ : s ≤ e) (K : Type) (_ : Field K) (_ : DecidableEq K) (_ : Algebra Numbers K)
      (A : WeierstrassCurve Numbers) (_ : A.IsElliptic) (P : A.toAffine.Point)
      (β : Gal(K/Numbers)) (X : (A⁄K).toAffine.Point),
      CharZero K ∧ #K = 𝔠 ∧ Rigid p b d (p^e) P β X := by
  obtain ⟨l,hl,hm⟩ := room p b d s
  obtain ⟨Γ,_,_,v,ho,_,hp,_,_,_⟩ := padic_seed p
  let _ := countable_algebraic ℚ Numbers
  let _ := Classical.decEq (Reduction.Residue v)
  exact ⟨l+1,hl.trans l.le_succ,over_seed (Reduction.canonical v) ho hp hm⟩

end AWC.Ell
