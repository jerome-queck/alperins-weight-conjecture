module

public import AWC.Residues

/-! # Reducing isometric embeddings of fields -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Function
variable {B Y E L Γ : Type*} [Field B] [Field Y] [Field E] [Field L]
    [LinearOrderedCommGroupWithZero Γ] {u : Valuation B Γ} {w : Valuation Y Γ}
    {r : Reduction u E} {s : Reduction w L}


theorem reduce_map (r : Reduction u E) (s : Reduction w L)
    (f : B →+* Y) (h : ∀ x, w (f x) = u x) :
    ∃ g : E →+* L, ∀ x, u x ≤ 1 → g (r.red x) = s.red (f x) := by
  choose a ha he using r.onto
  let g := fun b => s.red (f (a b))
  have hg (x : B) (hx : u x ≤ 1) : g (r.red x) = s.red (f x) := by
    apply (s.eq (by rw [h];exact ha _) (by rw [h];exact hx)).mpr
    rw [← map_sub,h]
    exact (r.eq (ha _) hx).mp (he _)
  refine ⟨{ toFun := g
            map_one' := by simpa only [r.one,map_one,s.one] using hg 1 (map_one u).le
            map_zero' := by simpa only [r.at_zero,map_zero,s.at_zero] using hg 0 (by simp)
            map_add' := ?_
            map_mul' := ?_ },hg⟩
  swap
  · intro b c
    obtain ⟨x,hx,rfl⟩ := r.onto b
    obtain ⟨y,hy,rfl⟩ := r.onto c
    rw [← r.add hx hy,hg _ (u.map_add_le hx hy),map_add,s.add
      (by rw [h];exact hx) (by rw [h];exact hy),hg _ hx,hg _ hy]
  · intro b c
    obtain ⟨x,hx,rfl⟩ := r.onto b
    obtain ⟨y,hy,rfl⟩ := r.onto c
    have ht : u (x*y) ≤ 1 := by
      rw [map_mul]; exact (mul_le_of_le_one_right zero_le hy).trans hx
    rw [← r.mul hx hy,hg _ ht,map_mul,s.mul
      (by rw [h];exact hx) (by rw [h];exact hy),hg _ hx,hg _ hy]

structure Lifts (r : Reduction u E) (τ : B ≃+* B) (ρ : E ≃+* E) : Prop where
  val : ∀ x, u (τ x) = u x
  red : ∀ x, u x ≤ 1 → ρ (r.red x) = r.red (τ x)

theorem reduce_motion (r : Reduction u E) (τ : B ≃+* B) (h : ∀ x, u (τ x) = u x) :
    ∃ ρ : E ≃+* E, Lifts r τ ρ := by
  obtain ⟨g,hg⟩ := reduce_map r r τ.toRingHom h
  have hs : Surjective g := by
    intro a
    obtain ⟨x,hx,rfl⟩ := r.onto a
    have he : u (τ.symm x) ≤ 1 := by rw [← h (τ.symm _),τ.apply_symm_apply]; exact hx
    exact ⟨r.red (τ.symm x),(hg _ he).trans (congrArg r.red (τ.apply_symm_apply x))⟩
  exact ⟨RingEquiv.ofBijective g ⟨g.injective,hs⟩,h,hg⟩

theorem Lifts.pow {τ : B ≃+* B} {ρ : E ≃+* E} (h : Lifts r τ ρ) (i : ℕ) :
    Lifts r (τ^i) (ρ^i) := by
  induction i with
  | zero => exact ⟨fun _ => rfl,fun _ _ => rfl⟩
  | succ i ih =>
    rw [pow_succ',pow_succ']
    constructor
    · intro x
      rw [RingAut.mul_apply,h.val,ih.val]
    · intro x hx
      rw [RingAut.mul_apply,RingAut.mul_apply,ih.red _ hx,h.red _ (by rw [ih.val]; exact hx)]

end AWC.Valued
