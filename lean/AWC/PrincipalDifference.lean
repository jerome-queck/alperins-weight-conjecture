module

public import AWC.CocycleObstruction

/-! # Correcting a nonzero polynomial family by holomorphic functions -/

@[expose] public section
noncomputable section
namespace AWC.Surface
open Function Set TopologicalSpace Metric TauCeti RiemannSurface ChartBergman
open scoped ENNReal Manifold Topology
variable {X ι : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [T2Space X] [CompactSpace X]
namespace Discs
variable (s : Discs X ι) [Finite ι]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem solve (P : Polynomial ℂ →ₗ[ℂ] ι → X → ℂ)
    (h : ∀ p i j, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (P p i - P p j) (s.U i ∩ s.U j)) :
    ∃ (p : Polynomial ℂ) (_ : p ≠ 0) (g : ι → X → ℂ),
      (∀ i, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (g i) (s.B i)) ∧
      ∀ i j, ∀ x ∈ s.B i ⊓ s.B j, P p i x + g i x = P p j x + g j x := by
  have hZ (p : Polynomial ℂ) : ∃ ξ : s.Z, ∀ i j, ∀ x ∈ s.V i ⊓ s.V j,
      BergmanSpace.representative (ξ.val i j) (s.e i x) = P p i x - P p j x := by
    obtain ⟨Z,hz,hz'⟩ := exists_cocycle_representative_eq (fun _ _ _ => 1)
      s.he (W:=s.V) (U:=s.U) (fun _ => isClosed_closure.isCompact)
      (fun i _ hx => s.wu i (subset_closure (s.vw i hx)))
      (fun i _ hx => s.src i (s.vw i hx)) (fun i j => P p i - P p j)
      (h p) (by intros; simp)
    exact ⟨⟨Z,hz⟩,hz'⟩
  choose z hz using hZ
  have he (p : Polynomial ℂ) (i j : ι) (w : ℂ)
      (hw : w ∈ (s.e i).imageOpens (s.V i ⊓ s.V j)) :
      BergmanSpace.representative ((z p).val i j) w =
        P p i ((s.e i).symm w) - P p j ((s.e i).symm w) := by
    obtain ⟨h1,h2⟩ := (s.e i).mem_imageOpens.mp hw
    simpa only [(s.e i).right_inv h1] using hz p i j _ h2
  let F : Polynomial ℂ →ₗ[ℂ] s.Z := {
    toFun := z
    map_add' := by
      intro p q
      apply Subtype.ext
      funext i j
      apply BergmanSpace.ext
      intro w hw
      change _ = BergmanSpace.representative ((z p).val i j + (z q).val i j) w
      rw [BergmanSpace.representative_add _ _ hw,he _ _ _ _ hw,he _ _ _ _ hw,he _ _ _ _ hw]
      simp only [map_add,Pi.add_apply]
      abel
    map_smul' := by
      intro c p
      apply Subtype.ext
      funext i j
      apply BergmanSpace.ext
      intro w hw
      change _ = BergmanSpace.representative (c • (z p).val i j) w
      rw [BergmanSpace.representative_smul _ _ hw,he _ _ _ _ hw,he _ _ _ _ hw]
      simp only [map_smul,Pi.smul_apply,smul_sub] }
  obtain ⟨p,hp,g,hg,hg'⟩ := s.polynomial_splits F
  refine ⟨p,hp,g,hg,fun i j x hx => ?_⟩
  have e := (hz p i j x ⟨s.leV i hx.1,s.leV j hx.2⟩).symm.trans (hg' i j x hx)
  linear_combination e

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [CompactSpace X] [Finite ι] in
theorem patch (f : ι → X → ℂ)
    (h : ∀ i j, ∀ x ∈ s.B i ⊓ s.B j, f i x = f j x) :
    ∃ F : X → ℂ, ∀ i, EqOn F (f i) (s.B i) := by
  choose k hk using s.cov.exists_mem
  exact ⟨fun x => f (k x) x,fun i x hx => h _ _ _ ⟨hk x,hx⟩⟩

end Discs
end AWC.Surface
