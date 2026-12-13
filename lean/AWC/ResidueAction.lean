module

public import AWC.ResidueRank
public import Mathlib.FieldTheory.Galois.Basic

/-! # The action of valuation-preserving automorphisms on the residue field -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Module Function
variable {K E k L Γ : Type*} [Field K] [Field E] [Algebra K E]
    [Field k] [Field L] [Algebra k L]
    [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ} {u : Valuation E Γ}


structure Prolongation (r : Reduction v k) (s : Reduction u L) : Prop where
  over : ∀ a, u (algebraMap K E a) = v a
  restrict : ∀ a, v a ≤ 1 → s.red (algebraMap K E a) = algebraMap k L (r.red a)

def Preserves (u : Valuation E Γ) (g : Gal(E/K)) : Prop := ∀ x, u (g x) = u x

namespace Prolongation
variable {r : Reduction v k} {s : Reduction u L} (P : Prolongation r s)
    {g : Gal(E/K)} (h : Preserves u g)
include P h

theorem exists_action :
    ∃ σ : Gal(L/k), ∀ x, u x ≤ 1 → σ (s.red x) = s.red (g x) := by
  choose a ha he using s.onto
  let f : L → L := fun x => s.red (g (a x))
  have hf (x : E) (hx : u x ≤ 1) : f (s.red x) = s.red (g x) := by
    apply (s.eq (by rw [h]; exact ha _) (by rw [h]; exact hx)).mpr
    rw [← map_sub,h]
    exact (s.eq (ha _) hx).mp (he _)
  let φ : L →ₐ[k] L :=
    { toFun := f
      map_one' := by simpa only [s.one,map_one] using hf 1 (map_one u).le
      map_zero' := by simpa only [s.at_zero,map_zero] using hf 0 (by simp)
      map_add' := by
        intro b c
        obtain ⟨x,hx,rfl⟩ := s.onto b
        obtain ⟨y,hy,rfl⟩ := s.onto c
        rw [← s.add hx hy,hf _ (u.map_add_le hx hy),map_add,
          s.add (by rw [h];exact hx) (by rw [h];exact hy),hf x hx,hf y hy]
      map_mul' := by
        intro b c
        obtain ⟨x,hx,rfl⟩ := s.onto b
        obtain ⟨y,hy,rfl⟩ := s.onto c
        have ht : u (x*y) ≤ 1 := by
          rw [map_mul]; exact (mul_le_of_le_one_right zero_le hy).trans hx
        rw [← s.mul hx hy,hf _ ht,map_mul,
          s.mul (by rw [h];exact hx) (by rw [h];exact hy),hf x hx,hf y hy]
      commutes' := by
        intro b
        obtain ⟨x,hx,rfl⟩ := r.onto b
        rw [← P.restrict _ hx,hf _ (by rw [P.over];exact hx),g.commutes] }
  have hs : Surjective φ := by
    intro b
    obtain ⟨x,hx,rfl⟩ := s.onto b
    refine ⟨s.red (g.symm x),?_⟩
    change f _ = _
    rw [hf _ (by rw [← h (g.symm x),g.apply_symm_apply]; exact hx),g.apply_symm_apply]
  exact ⟨AlgEquiv.ofBijective φ ⟨φ.injective,hs⟩,hf⟩

def act := (P.exists_action h).choose

theorem act_red {x : E} (hx : u x ≤ 1) :
    P.act h (s.red x) = s.red (g x) := (P.exists_action h).choose_spec _ hx

omit h in
def action (hall : ∀ g : Gal(E/K), Preserves u g) : Gal(E/K) →* Gal(L/k) where
  toFun g := P.act (hall g)
  map_one' := by
    apply AlgEquiv.ext
    intro b
    obtain ⟨x,hx,rfl⟩ := s.onto b
    rw [P.act_red _ hx]
    rfl
  map_mul' g j := by
    apply AlgEquiv.ext
    intro b
    obtain ⟨x,hx,rfl⟩ := s.onto b
    rw [AlgEquiv.mul_apply,P.act_red _ hx,P.act_red _ hx,
      P.act_red _ (by rw [hall j]; exact hx)]
    rfl

end Prolongation
end AWC.Valued
