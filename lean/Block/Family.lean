module

public import Block.UniformRigid
public import AWC.RigidFamily

/-! # A single family of curves works for all images -/

@[expose] public section
noncomputable section
namespace AWC.Block.Marked
open AWC.Ell
open scoped Classical
universe u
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

theorem uniform_seed [Countable κ] [Countable Γ] [Countable F] [CharZero F] [IsAlgClosed κ]
    (a : Reduction t κ) (ho : Surjective t) (hp : t p < 1)
    {l : ℕ} (hm : Room p b d (p^(l+1))) :
    ∃ (K : Type) (_ : Field K) (_ : DecidableEq K) (_ : Algebra F K)
      (A : WeierstrassCurve F) (_ : A.IsElliptic) (P : A.toAffine.Point)
      (β : Gal(K/F)) (X : (A⁄K).toAffine.Point),
      CharZero K ∧ #K = 𝔠 ∧ ∀ d' ≤ d, Rigid p b d' (p^(l+1)) P β X := by
  obtain ⟨A,W,_,_,S,P,h,hP,hQ⟩ := good_torsion a p l
  obtain ⟨T,L,Δ,_,_,_,_,_,_,_,_,_,_,_,⟨H⟩⟩ := marking p (l+1) W
  obtain ⟨K,_,_,v,q,β,o,hv,hb,hl⟩ :=
    lift_cyclic a ho hp H.δ (Nat.zero_lt_of_lt hm.enough) H.period
  let _ := Classical.decEq K
  obtain ⟨X,hX⟩ := uniform_rigid H hm h S o hv hl hb hP hQ rfl
  exact ⟨K,inferInstance,inferInstance,inferInstance,A,inferInstance,P,β,X,hv.char,hv.card,hX⟩

theorem simultaneous (p b d s : ℕ) [Fact p.Prime] [DecidableEq Numbers] :
    ∃ (e : ℕ) (_ : s ≤ e) (K : Type) (_ : Field K) (_ : DecidableEq K) (_ : Algebra Numbers K)
      (A : WeierstrassCurve Numbers) (_ : A.IsElliptic) (P : A.toAffine.Point)
      (β : Gal(K/Numbers)) (X : (A⁄K).toAffine.Point),
      CharZero K ∧ #K = 𝔠 ∧ ∀ d' ≤ d, Rigid p b d' (p^e) P β X := by
  obtain ⟨l,hl,hm⟩ := room p b d s
  obtain ⟨Γ,_,_,v,ho,_,hp,_,_,_⟩ := padic_seed p
  let _ := countable_algebraic ℚ Numbers
  let _ := Classical.decEq (Reduction.Residue v)
  exact ⟨l+1,hl.trans l.le_succ,uniform_seed (Reduction.canonical v) ho hp hm⟩

end AWC.Block.Marked
