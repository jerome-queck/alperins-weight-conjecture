module

public import AWC.StandardValues

/-! # A spherically complete immediate extension inside an ultrapower -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Filter IntermediateField
variable {K L Γ : Type*} [Field K] [Field L] [LinearOrderedCommGroupWithZero Γ]


structure ImmediateOver [Algebra K L] (v : Valuation K Γ) (w : Valuation L Γ) : Prop where
  over : ∀ a, w (algebraMap K L a) = v a
  approx : ∀ x : L, x ≠ 0 → ∃ a : K, Approx w x (algebraMap K L a)

namespace Hyper
variable [Algebra K (Hyper L)] [IsAlgClosed L] [Countable Γ]

theorem maximal_spherical {v : Valuation L Γ} {M : IntermediateField K (Hyper L)}
    (hM : Maximal (Immediate (val v)) M) {w : Valuation M Γ}
    (hw : ∀ x : M, Germ.const (w x) = val v x.val) :
    Spherical w := by
  apply spherical_countable
  intro I hn a r h
  have he (i j : I) :
      val v ((a i).val - (a j).val) ≤
        max (Germ.const (r i)) (Germ.const (r j)) := by
    rw [← Germ.const_max]
    exact (hw (a i-a j)).symm.trans_le (Germ.const_le (h i j))
  obtain ⟨x,hx⟩ := intersect v (fun i => (a i).val) (fun i => Germ.const (r i)) he
  obtain ⟨y,hy⟩ := maximal_meets hM (a := a) (r := fun i => Germ.const (r i)) ⟨x,hx⟩
  refine ⟨y,fun i => ?_⟩
  rw [← Germ.const_le_iff (l := U),hw]
  exact hy i

theorem sphere (v : Valuation K Γ) (t : Valuation L Γ)
    (ht : ∀ b : K, val t (algebraMap K (Hyper L) b) = Germ.const (v b)) :
    ∃ (M : IntermediateField K (Hyper L)) (w : Valuation M Γ),
      ImmediateOver v w ∧ Spherical w := by
  obtain ⟨M,hM⟩ := maximal_immediate (val t) K
  have ha (x : M) : ∃ γ : Γ, Germ.const γ = val t x.val := by
    by_cases e : x.val = 0
    · exact ⟨0,by rw [e,map_zero];rfl⟩
    obtain ⟨b,hb⟩ := hM.prop x.val x.property e
    exact ⟨v b,(ht b).symm.trans hb.value⟩
  obtain ⟨w,hw⟩ := standard ((val t).comap M.val.toRingHom) ha
  refine ⟨M,w,⟨fun a => Germ.const_inj.mp ((hw _).trans (ht a)),?_⟩,maximal_spherical hM hw⟩
  intro x hx
  obtain ⟨b,hb⟩ := hM.prop x.val x.property (fun e => hx (Subtype.ext e))
  refine ⟨b,?_⟩
  rw [Approx,← Germ.const_lt_iff (φ := hyperfilter ℕ),hw,hw]
  exact hb

end Hyper
end AWC.Valued
