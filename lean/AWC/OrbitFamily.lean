module

public import AWC.ExcludeSymmetry
public import AWC.ExtendValuation

/-! # Constructing the compatible simultaneous reductions from a single extension -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Function
variable {B Y E L Γ : Type*} [Field B] [Field Y] [Field E] [Field L]
    [LinearOrderedCommGroupWithZero Γ] {u : Valuation B Γ} {w : Valuation Y Γ}
    {r : Reduction u E} {s : Reduction w L}

variable [Algebra B Y] [Algebra E L]

def Reduction.along (s : Reduction w L) (g : Gal(Y/B)) :
    Reduction (w.comap g.toRingEquiv.toRingHom) L where
  red x := s.red (g x)
  add {x y} hx hy := by rw [map_add]; exact s.add hx hy
  mul {x y} hx hy := by rw [map_mul]; exact s.mul hx hy
  zero hx := s.zero hx
  one := by rw [map_one,s.one]
  onto a := by
    obtain ⟨x,hx,rfl⟩ := s.onto a
    refine ⟨g.symm x,?_,?_⟩
    · change w (g (g.symm x)) ≤ 1
      rwa [g.apply_symm_apply]
    · rw [g.apply_symm_apply]

def orbitVal (B : Type*) [Field B] [Algebra B Y] (w : Valuation Y Γ) (g : Gal(Y/B)) :=
  w.comap g.toRingEquiv.toRingHom

abbrev ValOrbit (B : Type*) [Field B] [Algebra B Y] (w : Valuation Y Γ) :=
  Set.range (orbitVal B w)

variable {K S : Type*} [Field K] [Field S] [Algebra K B] [Algebra K Y] [IsScalarTower K B Y]
    [Algebra S E] [Algebra S L] [IsScalarTower S E L] {v : Valuation K Γ} {q : Reduction v S}

theorem Prolongation.trans (a : Prolongation q r) (b : Prolongation r s) :
    Prolongation q s where
  over c := by rw [IsScalarTower.algebraMap_apply K B Y,b.over,a.over]
  restrict c hc := by
    rw [IsScalarTower.algebraMap_apply K B Y,b.restrict _ (by rwa [a.over]),a.restrict _ hc,
      ← IsScalarTower.algebraMap_apply]

theorem Prolongation.family (a : Prolongation q r) (b : Prolongation r s) :
    ∃ P : Places v (fun i : ValOrbit B w => i.val) S (fun _ => L), Curve.Compatible P r := by
  choose g hg using fun i : ValOrbit B w => i.property
  have ht (i : ValOrbit B w) : ∃ t : Reduction i.val L, Prolongation r t := by
    rw [← hg i]
    refine ⟨s.along (g i),⟨fun x => ?_,fun x hx => ?_⟩⟩
    · change w (g i (algebraMap B Y x)) = _
      rw [(g i).commutes,b.over]
    · change s.red (g i (algebraMap B Y x)) = _
      rw [(g i).commutes,b.restrict x hx]
  choose t ht' using ht
  refine ⟨⟨fun i => (a.trans (ht' i)).over,q,t,fun c hc i => (a.trans (ht' i)).restrict c hc⟩,
    fun i => (ht' i).over,fun i => (ht' i).restrict,?_⟩
  intro i j
  refine ⟨⟨_,g i*j,rfl⟩,fun y => ?_⟩
  change i.val (j y) = w ((g i*j) y)
  rw [← hg i]
  rfl

end AWC.Valued
