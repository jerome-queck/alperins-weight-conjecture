module

public import AWC.NestedDiscs
public import TauCeti.Analysis.Fredholm.Schwartz
public import Mathlib.Algebra.Polynomial.Basis

/-! # Only finitely many independent obstructions to splitting a holomorphic cocycle -/

@[expose] public section
noncomputable section
namespace AWC.Surface
open Function Set TopologicalSpace Metric TauCeti RiemannSurface ChartBergman
open scoped ENNReal Manifold Topology
variable {X ι : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [T2Space X] [CompactSpace X]
namespace Discs
variable (s : Discs X ι) [Finite ι]

abbrev Z := cocycles₁ (fun _ _ _ => 1) (subset_source_of_le s.src s.leW)

def splits (ξ : s.Z) : Prop :=
  ∃ f : ι → X → ℂ, (∀ i, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (f i) (s.B i)) ∧
    ∀ i j, ∀ x ∈ s.B i ⊓ s.B j,
      BergmanSpace.representative (ξ.val i j) (s.e i x) = f j x - f i x

theorem polynomial_kernel {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace E] [CompleteSpace F]
    (m k : E →L[ℂ] F) (hm : Surjective m) (hk : IsCompactOperator k)
    (g : Polynomial ℂ →ₗ[ℂ] F) :
    ∃ p : Polynomial ℂ, p ≠ 0 ∧ ∃ t : E, g p = m t - k t := by
  let S := (m + -k).range
  let _ : Module.Finite ℂ (F ⧸ S) :=
    ContinuousLinearMap.cofg_range_add_of_surjective_of_isCompactOperator m (-k) hm hk.neg
  let f := S.mkQ.comp g
  have hn : ¬ Injective f := by
    intro hi
    let _ := Module.Finite.of_injective f hi
    let _ := (Polynomial.basisMonomials ℂ).linearIndependent.finite
    exact _root_.not_finite ℕ
  obtain ⟨p,hp,hne⟩ := IsConcreteLE.exists_of_lt
    (bot_lt_iff_ne_bot.mpr (mt LinearMap.ker_eq_bot.mp hn))
  have hs : g p ∈ S := (Submodule.Quotient.mk_eq_zero S).mp (LinearMap.mem_ker.mp hp)
  obtain ⟨t,ht⟩ := hs
  exact ⟨p,hne,t,by rw [sub_eq_add_neg]; exact ht.symm⟩

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1400000 in
theorem polynomial_splits (F : Polynomial ℂ →ₗ[ℂ] s.Z) :
    ∃ p : Polynomial ℂ, p ≠ 0 ∧ s.splits (F p) := by
  let _ := Fintype.ofFinite ι
  let g : ι → ι → X → ℂ := fun _ _ _ => 1
  let T := compatibleTriples g s.src s.leW s.leV
  let m : T →L[ℂ] s.Z := middleProjection g s.src s.leW s.leV
  let k : T →L[ℂ] s.Z := (restrictCocycles₁ g s.src s.leW).comp
    (outerProjection g s.src s.leW s.leV)
  have hC : IsCompactOperator k := by
    unfold k
    rw [ContinuousLinearMap.coe_comp]
    exact (isCompactOperator_restrictCocycles₁ g s.src
      (fun i => isClosed_closure.isCompact) s.vw).comp_clm _
  have hM : Surjective m := middleProjection_surjective g s.he s.src s.leW s.hr s.hu
    (fun i => isClosed_closure.isCompact) s.wu s.cover s.bv
    (fun _ _ => mdifferentiableOn_const) (fun _ _ _ => rfl) (fun _ _ _ _ _ => one_mul 1)
  let _ : CompleteSpace T := completeSpace_compatibleTriples g s.src s.leW s.leV
  let _ : CompleteSpace s.Z := completeSpace_cocycles₁ g _
  obtain ⟨p,hp,t,he⟩ := polynomial_kernel (E:=T) (F:=s.Z) m k hM hC F
  refine ⟨p,hp,?_⟩
  rw [he]
  refine ⟨fun i => BergmanSpace.representative (t.val.2.2 i) ∘ s.e i,fun i =>
    mdifferentiableOn_representative_comp_chart (s.he i)
      (fun _ hx => s.src i (s.leW i (s.leV i hx))) (t.val.2.2 i),?_⟩
  intro i j x hx
  have ht := ((mem_compatibleTriples_iff g s.src s.leW s.leV).mp t.property).2.2 i j x hx
  have hx' := (s.e i).map_mem_imageOpens (s.src i (s.leW i (s.leV i hx.1)))
    (V:=s.V i ⊓ s.V j) (show x ∈ s.V i ⊓ s.V j from ⟨s.leV i hx.1,s.leV j hx.2⟩)
  change BergmanSpace.representative (((m t - k t : s.Z).val) i j) _ = _
  simp only [m,k,Submodule.coe_sub,Pi.sub_apply,ContinuousLinearMap.comp_apply,
    coe_restrictCocycles₁,restrictCochains₁_apply,
    BergmanSpace.representative_sub _ _ hx',BergmanSpace.representative_restrict _ _ hx',
    Function.comp_apply]
  rw [coe_middleProjection g s.src s.leW s.leV t,coe_outerProjection g s.src s.leW s.leV t,ht]
  simp [g]

end Discs
end AWC.Surface
