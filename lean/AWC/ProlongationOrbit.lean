module

public import AWC.OrbitSections
public import AWC.SeparateValuations

/-! # Prolongations of a surjective valuation in a Galois extension form one orbit -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Function Curve
variable {B Y Γ : Type*} [Field B] [Field Y] [Algebra B Y] [FiniteDimensional B Y]
    [IsGalois B Y] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation B Γ} {w t : Valuation Y Γ}

open Finset

omit [FiniteDimensional B Y] [IsGalois B Y] [Algebra B Y] in
theorem sym_small {I : Type*} [Fintype I] {x : I → Y} (hx : ∀ i, w (x i) < 1)
    {k : ℕ} (hk : k ≠ 0) : w (sym x k) < 1 := by
  classical
  apply w.map_sum_lt one_ne_zero
  intro a ha
  obtain ⟨j,hj⟩ := card_pos.mp ((mem_powersetCard.mp ha).2.trans_gt (Nat.pos_of_ne_zero hk))
  rw [← mul_prod_erase a x hj,map_mul]
  exact (mul_le_of_le_one_right zero_le (prod_integral fun i _ => (hx i).le)).trans_lt (hx j)

theorem orbit_unit (hw : ∀ b, w (algebraMap B Y b) = u b)
    (ht : ∀ b, t (algebraMap B Y b) = u b) (x : Y) (hx : t x = 1) :
    ¬ ∀ g : Gal(Y/B), w (g x) < 1 := by
  classical
  let _ := Fintype.ofFinite Gal(Y/B)
  intro h
  have hn : x ≠ 0 := fun e => one_ne_zero (hx.symm.trans (by rw [e,map_zero]))
  have ha : t (-1) < 1 := by
    rw [← sym_root (conjugates B x) hn ⟨1,rfl⟩]
    apply t.map_sum_lt one_ne_zero
    intro k hk
    obtain ⟨b,hb⟩ := conjugate_exists (E := B) x k
    rw [map_mul,map_pow,Valuation.map_neg,map_inv₀,hx,inv_one,one_pow,mul_one,
      ← hb,ht,← hw,hb]
    exact sym_small (x := conjugates B x) h (mem_erase.mp hk).1
  simp at ha

theorem prolongation_orbit (ho : Surjective u)
    (hw : ∀ b, w (algebraMap B Y b) = u b)
    (ht : ∀ b, t (algebraMap B Y b) = u b) :
    ∃ g : Gal(Y/B), ∀ x, w (g x) = t x := by
  classical
  let f (g : Gal(Y/B)) := w.comap g.toRingEquiv.toRingHom
  let A := insert t (Set.range f)
  let _ : Finite A := (Set.finite_range f).insert t
  let _ := Fintype.ofFinite A
  let v : A → Valuation Y Γ := Subtype.val
  have he : Over u v := by
    rintro ⟨a,ha⟩ b
    rcases ha with rfl | ⟨g,rfl⟩
    · exact ht b
    · change w (g (algebraMap B Y b)) = _
      rw [g.commutes,hw]
  let i : A := ⟨t,Set.mem_insert _ _⟩
  obtain ⟨x,_,hx,hs⟩ := separate he ho Subtype.val_injective i univ
  by_contra hn
  apply orbit_unit hw ht x hx
  intro g
  let j : A := ⟨f g,Set.mem_insert_of_mem _ ⟨g,rfl⟩⟩
  apply hs j (mem_univ j)
  intro e
  have hj : f g = t := congrArg Subtype.val e.symm
  exact hn ⟨g,fun y => DFunLike.congr_fun hj y⟩

end AWC.Valued
