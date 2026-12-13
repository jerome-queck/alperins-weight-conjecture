module

public import AWC.PrincipalDifference
public import AWC.PolePolynomial

/-! # Holomorphic corrections away from a prescribed pole -/

@[expose] public section
noncomputable section
namespace AWC.Surface
open Function Set TopologicalSpace Metric TauCeti RiemannSurface IsManifold
open scoped ENNReal Manifold Topology
variable {X ι : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
open Filter Bornology
open scoped Classical
variable [T2Space X] [CompactSpace X]

theorem disc_refinement (a : X) :
    ∃ (ι : Type) (_ : Finite ι) (s : Discs X ι),
      ∀ i, a ∈ s.U i → s.U i ⊆ (chartAt ℂ a).source := by
  let O : Bool → Opens X := fun b => if b then
    ⟨(chartAt ℂ a).source,(chartAt ℂ a).open_source⟩ else ⟨{a}ᶜ,isOpen_compl_singleton⟩
  have hc : IsOpenCover O := by
    refine .mk (eq_top_iff.mpr fun x _ => Opens.mem_iSup.mpr ?_)
    by_cases hx : x = a
    · subst x;exact ⟨true,mem_chart_source _ _⟩
    exact ⟨false,hx⟩
  obtain ⟨ι,hι,s,h⟩ := nested_discs O hc
  refine ⟨ι,hι,s,?_⟩
  intro i ha
  obtain ⟨b,hb⟩ := h i
  cases b
  · exact ((show a ∉ ({a}ᶜ : Set X) by simp) (hb ha)).elim
  exact hb

namespace Discs
variable (s : Discs X ι) (a : X)

def pp : Polynomial ℂ →ₗ[ℂ] ι → X → ℂ where
  toFun p i := if a ∈ s.U i then pole a p else 0
  map_add' p q := by
    funext i z
    simp only [Pi.add_apply]
    split <;> simp [pole,mul_add]
  map_smul' c p := by
    funext i z
    simp only [RingHom.id_apply,Pi.smul_apply]
    split <;> simp [pole]

variable (h : ∀ i, a ∈ s.U i → s.U i ⊆ (chartAt ℂ a).source)
include h
omit [T2Space X] [CompactSpace X] in
theorem hol_pp (p : Polynomial ℂ) (i : ι) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (s.pp a p i) (s.U i \ {a}) := by
  change MDifferentiableOn _ _ (if a ∈ s.U i then pole a p else 0) _
  split
  · rename_i ha
    exact (hol_pole a p).mono (sdiff_subset_sdiff_left (h i ha))
  exact mdifferentiableOn_const

omit [T2Space X] [CompactSpace X] in
theorem hol_diff (p : Polynomial ℂ) (i j : ι) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (s.pp a p i - s.pp a p j) (s.U i ∩ s.U j) := by
  by_cases ha : a ∈ s.U i ∩ s.U j
  · have he : s.pp a p i = s.pp a p j := by simp [pp,ha.1,ha.2]
    rw [he,sub_self]
    exact mdifferentiableOn_const
  have hn {x : X} (hx : x ∈ s.U i ∩ s.U j) : x ∉ ({a} : Set X) := by
    rintro rfl;exact ha hx
  exact ((s.hol_pp a h p i).mono fun z (hx : z ∈ s.U i ∩ s.U j) => ⟨hx.1,hn hx⟩).sub
    ((s.hol_pp a h p j).mono fun z (hx : z ∈ s.U i ∩ s.U j) => ⟨hx.2,hn hx⟩)

omit h [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [CompactSpace X] in
theorem bU (i : ι) : (s.B i : Set X) ⊆ s.U i :=
  fun _ hx => s.wu i (subset_closure (s.leW i (s.leV i hx)))

variable [Finite ι]

theorem corrected :
    ∃ F : X → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F {a}ᶜ ∧
      RiemannSurface.MeromorphicAt F a ∧ Tendsto F (𝓝[≠] a) (cobounded ℂ) := by
  obtain ⟨p,hp,g,hg,hg'⟩ := s.solve (s.pp a) (s.hol_diff a h)
  obtain ⟨F,hF⟩ := s.patch (fun i => s.pp a p i + g i) hg'
  obtain ⟨i,hi⟩ := s.cov.exists_mem a
  have hloc : pole a p + g i =ᶠ[𝓝[≠] a] F := by
    have hP : s.pp a p i = pole a p := by simp [pp,s.bU _ hi]
    filter_upwards [nhdsWithin_le_nhds ((s.B i).isOpen.mem_nhds hi)] with z hz
    rw [hF i hz,hP]
  have hc : ∀ᶠ z in 𝓝 a, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (g i) z := by
    filter_upwards [(s.B i).isOpen.mem_nhds hi] with _ hz
    exact (hg i).mdifferentiableAt ((s.B i).isOpen.mem_nhds hz)
  refine ⟨F,?_,((mero_pole a p).add (meromorphicAt_of_eventually_mdifferentiableAt hc)).congr hloc,
    (pole_inf a hp hc.self_of_nhds.continuousAt).congr' hloc⟩
  intro x hx
  obtain ⟨j,hj⟩ := s.cov.exists_mem x
  have ho := (s.B j).isOpen.inter (isOpen_compl_singleton (x:=a))
  have hd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F ((s.B j : Set X) ∩ {a}ᶜ) := by
    refine MDifferentiableOn.congr (f:=s.pp a p j + g j) ?_ (fun z hz => hF j hz.1)
    exact ((s.hol_pp a h p j).mono fun z (hz : z ∈ (s.B j : Set X) ∩ {a}ᶜ) => ⟨s.bU j hz.1,hz.2⟩).add
      ((hg j).mono inter_subset_left)
  exact (hd.mdifferentiableAt (ho.mem_nhds ⟨hj,hx⟩)).mdifferentiableWithinAt

end Discs
end AWC.Surface
