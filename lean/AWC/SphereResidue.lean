module

public import AWC.SphereExtension
public import AWC.CompatibleMotion

/-! # Preserving the residue field in a spherical extension -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Function
universe u
variable {K : Type u} {L Γ S : Type*} [Field K] [Field L] [Field S]
    [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {w : Valuation L Γ}

def Reduction.change {T : Type*} [Field T] (r : Reduction v S)
    (f : S ≃+* T) : Reduction v T where
  red x := f (r.red x)
  add hx hy := by rw [r.add hx hy,map_add]
  mul hx hy := by rw [r.mul hx hy,map_mul]
  zero hx := (map_eq_zero_iff f f.injective).trans (r.zero hx)
  one := by rw [r.one,map_one]
  onto c := by
    obtain ⟨x,hx,he⟩ := r.onto (f.symm c)
    exact ⟨x,hx,by rw [he,f.apply_symm_apply]⟩

theorem ImmediateOver.reduction [Algebra K L] (h : ImmediateOver v w) (r : Reduction v S) :
    ∃ s : Reduction w S, Prolongation r s := by
  let t := Reduction.canonical w
  obtain ⟨g,hg⟩ := reduce_map r t (algebraMap K L) h.over
  have hs : Surjective g := by
    intro y
    obtain ⟨x,hx,rfl⟩ := t.onto y
    by_cases hn : x = 0
    · exact ⟨0,by rw [hn,map_zero,t.at_zero]⟩
    obtain ⟨b,hb⟩ := h.approx x hn
    have hc := hb.value.trans_le hx
    exact ⟨r.red b,(hg _ ((h.over b).symm.trans_le hc)).trans
      ((t.eq hc hx).mpr (lt_of_lt_of_le hb hx))⟩
  let e := RingEquiv.ofBijective g ⟨g.injective,hs⟩
  refine ⟨t.change e.symm,h.over,fun x hx => ?_⟩
  change e.symm (t.red _) = r.red x
  rw [← hg _ hx]
  exact e.symm_apply_apply _

theorem sphere_extension [Countable Γ] (r : Reduction v S) (ho : Surjective v)
    (hr : RootClosed v) :
    ∃ (M : Type u) (_ : Field M) (_ : Algebra K M) (t : Valuation M Γ) (s : Reduction t S),
      Prolongation r s ∧ Surjective t ∧ RootClosed t ∧ Spherical t := by
  let A := AlgebraicClosure K
  obtain ⟨a,ha⟩ := extend v hr A
  let _ := ((Hyper.embed A).comp (algebraMap K A)).toAlgebra
  have he (b : K) : Hyper.val a (algebraMap K (Hyper A) b) = Filter.Germ.const (v b) :=
    (Hyper.val_const a _).trans (congrArg Filter.Germ.const (ha b))
  obtain ⟨M,t,h,hc⟩ := Hyper.sphere v a he
  obtain ⟨s,hs⟩ := h.reduction r
  refine ⟨M,inferInstance,inferInstance,t,s,hs,fun γ => ?_,fun y n hn => ?_,hc⟩
  · obtain ⟨x,hx⟩ := ho γ
    exact ⟨_,(h.over x).trans hx⟩
  · obtain ⟨x,hx⟩ := ho (t y)
    obtain ⟨c,hc⟩ := hr x n hn
    exact ⟨algebraMap K M c,by rw [h.over,hc,hx]⟩

end AWC.Valued
