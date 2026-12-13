module

public import AWC.InfinitySlits

/-! # Exactly the extreme strips meet infinity -/

@[expose] public section
noncomputable section
namespace AWC.Sphere
open Function Filter Topology Set
variable {n : ℕ}
namespace Layout
variable (L : Layout n) {z : ℂ} {i k : Fin (n+1)}

theorem high_strip {K : ℝ} (hk : ∀ j, |L.x (L.c j)| < K) (hy : |L.y z| < L.M)
    (hx : K < L.x z) : z ∈ L.strip (Fin.last n) :=
  ⟨hy,fun j => ⟨fun _ => (lt_of_abs_lt (hk j)).trans hx,fun h => (j.isLt.not_ge h).elim⟩⟩

theorem low_strip {K : ℝ} (hk : ∀ j, |L.x (L.c j)| < K) (hy : |L.y z| < L.M)
    (hx : K < -L.x z) : z ∈ L.strip 0 :=
  ⟨hy,fun j => ⟨fun h => (Nat.not_lt_zero _ h).elim,fun _ =>
    (show L.x z < -K by linarith).trans (neg_lt_of_abs_lt (hk j))⟩⟩

theorem inf_near :
    ∀ᶠ z in side none (L.U ∩ L.D), z ∈ L.strip (Fin.last n) ∨ z ∈ L.strip 0 := by
  obtain ⟨K,hK,hk,_⟩ := L.far (S:=univ) univ_mem
  filter_upwards [(side_le _ _) (L.outside_mem K),side_mem _ _] with z hz h
  have hy := (L.inter.mp h).1
  have hx : K < |L.x z| := hz.resolve_right (hy.trans hK).not_gt
  exact (lt_abs.mp hx).imp (L.high_strip hk hy) (L.low_strip hk hy)

theorem inf_left : (side none (L.strip (Fin.last n))).NeBot := by
  apply (frequently_iff_neBot (l:=around none) (p:=fun z => z ∈ L.strip (Fin.last n))).mp
  apply frequently_iff.mpr
  intro S hs
  obtain ⟨K,_,hk,h⟩ := L.far hs
  let z := L.mkPoint (K+1) 0
  have hx : K < L.x z := by simp [z]
  exact ⟨z,h (.inl (hx.trans_le (le_abs_self _))),L.high_strip hk (by simpa [z] using L.pos) hx⟩

theorem inf_right : (side none (L.strip 0)).NeBot := by
  apply (frequently_iff_neBot (l:=around none) (p:=fun z => z ∈ L.strip 0)).mp
  apply frequently_iff.mpr
  intro S hs
  obtain ⟨K,_,hk,h⟩ := L.far hs
  let z := L.mkPoint (-(K+1)) 0
  have hx : K < -L.x z := by simp [z]
  exact ⟨z,h (.inl (lt_abs.mpr (.inr hx))),L.low_strip hk (by simpa [z] using L.pos) hx⟩

end Layout
end AWC.Sphere
