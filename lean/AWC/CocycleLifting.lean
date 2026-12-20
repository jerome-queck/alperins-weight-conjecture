-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.BoundedCocycles

/-!
# Extending a cocycle modulo a coboundary

Use three successively smaller covers. The outer and middle cocycles need
only differ by a coboundary on the inner cover. These compatibility equations
are closed. The Dolbeault gluing theorem makes the middle projection onto.
-/

@[expose] public section
noncomputable section
namespace AWC.Surface.Discs
open Function Set TopologicalSpace TauCeti TauCeti.BoundedHolomorphicFunctions
open TauCeti.BoundedHolomorphicFunctions (extend)
open scoped Manifold
variable {X ι : Type} [TopologicalSpace X] [ChartedSpace ℂ X] (s : Discs X ι)

abbrev Z := cocycles s.e s.V
abbrev Outer := cocycles s.e s.W
abbrev Inner := (i : ι) → Bounded ((s.e i).imageOpens (s.B i))
abbrev Data := s.Outer × s.Z × s.Inner

def outer : s.Data →L[ℂ] s.Outer := ContinuousLinearMap.fst ℂ _ _
def middle : s.Data →L[ℂ] s.Z :=
  (ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _)
def inner (i : ι) (x : X) : s.Data →L[ℂ] ℂ :=
  (evaluate (s.e i x)).comp ((ContinuousLinearMap.proj (φ := fun i => Bounded ((s.e i).imageOpens (s.B i))) i).comp
    ((ContinuousLinearMap.snd ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _)))

def difference {E : Type} [AddCommGroup E] [TopologicalSpace E]
    [Module ℂ E] (a b c d : E →L[ℂ] ℂ) : E →L[ℂ] ℂ := a - b - c + d

def defect (i j : ι) (x : X) : s.Data →L[ℂ] ℂ :=
  let a : s.Data →L[ℂ] ℂ := (readAt s.e s.W i j x).comp (s.Outer.subtypeL.comp s.outer)
  let b : s.Data →L[ℂ] ℂ := (readAt s.e s.V i j x).comp (s.Z.subtypeL.comp s.middle)
  difference (E := s.Data) a b (s.inner j x) (s.inner i x)

def compatible : Submodule ℂ s.Data :=
  ⨅ (i) (j) (x) (_ : x ∈ s.B i ⊓ s.B j), LinearMap.ker (s.defect i j x).toLinearMap

theorem compatible_iff (a : s.Data) :
    a ∈ s.compatible ↔ ∀ i j, ∀ x ∈ s.B i ⊓ s.B j,
      extend (a.1.val i j) (s.e i x) - extend (a.2.1.val i j) (s.e i x) -
        extend (a.2.2 j) (s.e j x) + extend (a.2.2 i) (s.e i x) = 0 := by
  simp only [compatible, Submodule.mem_iInf, LinearMap.mem_ker]
  rfl

theorem closed_compatible : IsClosed (s.compatible : Set s.Data) := by
  simp only [compatible, Submodule.coe_iInf]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun x =>
    isClosed_iInter fun _ => (s.defect i j x).isClosed_ker

instance : CompleteSpace s.compatible := s.closed_compatible.completeSpace_coe

variable [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [CompactSpace X]

set_option maxHeartbeats 900000 in
theorem onto : Surjective (s.middle.comp s.compatible.subtypeL) := by
  intro ξ
  let f (i j : ι) := extend (ξ.val i j) ∘ s.e i
  have hf (i j : ι) : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (f i j) (s.V i ⊓ s.V j) :=
    chart_read (V := s.V i ⊓ s.V j) (s.he i) (fun _ hx => s.src i (s.leW i hx.1)) _
  obtain ⟨ζ, η, hζ, hc, hη, he, _⟩ :=
    exists_mdifferentiableOn_cocycle_eq_add_sub_of_chart_eball (V := fun i => s.V i)
      s.he s.hr s.hu (fun i => (s.V i).isOpen)
      (fun i _ hx => s.wu i (subset_closure (s.leW i hx))) s.cover.iSup_set_eq_univ
      hf (mem_cocycles.mp ξ.property)
  obtain ⟨a, ha⟩ := s.chart_cocycle s.src s.wu ζ hζ hc
  choose b hb using fun i => chart_write (s.he i) (V := s.B i)
    (fun _ hx => s.src i (s.leW i (s.leV i hx))) (s.bv i) (hη i)
  refine ⟨⟨(a, ξ, b), (s.compatible_iff _).mpr ?_⟩, rfl⟩
  intro i j x hx
  have hv : x ∈ s.V i ⊓ s.V j := ⟨s.leV i hx.1, s.leV j hx.2⟩
  rw [ha i j x ⟨s.leW i hv.1, s.leW j hv.2⟩, hb j x hx.2, hb i x hx.1, he i j x hv]
  simp only [f, comp_apply]
  abel

end AWC.Surface.Discs
