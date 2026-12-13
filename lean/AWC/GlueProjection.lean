module

public import AWC.GlueBundle

/-! # The glued space covers the complement of finitely many points -/

@[expose] public section
noncomputable section
namespace AWC.Surface
open Function Set Filter Topology AWC.Sphere
open scoped Classical
variable {n : ℕ} {H : Type} [Group H]
local notation "B" => OnePoint ℂ
namespace Gluing
variable (s : Atlas n) (k : Fin (n+1) → H)
local notation "Ω₀" => Domain s
variable [TopologicalSpace H] [DiscreteTopology H]
local notation "Y" => FiberBundleCore.TotalSpace (bundle s k)

def base (x : Ω₀) : B := x.val

theorem emb : IsOpenEmbedding (base s) :=
  OnePoint.isOpenEmbedding_coe.comp (s.openU.union s.openD).isOpenEmbedding_subtypeVal

theorem missing : (range (base s))ᶜ.Finite := by
  have hf : {x | x ∉ s.U ∪ s.D}.Finite := eventually_cofinite.mp s.cofinite
  apply ((hf.image (OnePoint.some : ℂ → B)).insert (OnePoint.infty : B)).subset
  intro x hx
  induction x using OnePoint.rec with
  | infty => exact mem_insert _ _
  | coe z =>
    by_cases h : z ∈ s.U ∪ s.D
    · exact (hx ⟨⟨z,h⟩,rfl⟩).elim
    · exact mem_insert_of_mem _ ⟨z,h,rfl⟩

def project : Y → B := base s ∘ (bundle s k).proj

theorem even (x : Ω₀) : IsEvenlyCovered (project s k) (base s x) H := by
  have h : IsEvenlyCovered (bundle s k).proj x H :=
    .of_trivialization (t:=(bundle s k).localTrivAt x) ((bundle s k).mem_localTrivAt_baseSet x)
  exact (h.homeomorph_comp (emb s).isEmbedding.toHomeomorph).subtypeVal_comp _
    (emb s).isOpen_range

theorem proj [Finite H] : Projection (project s k) (range (base s)) where
  missing := missing s
  land x := ⟨x.1,rfl⟩
  covering := by
    rintro _ ⟨x,rfl⟩
    exact (even s k x).to_isEvenlyCovered_preimage
  finite y := by
    by_cases h : y ∈ range (base s)
    · obtain ⟨x,rfl⟩ := h
      exact Set.finite_coe_iff.mp (Finite.of_equiv H (even s k x).fiberHomeomorph.toEquiv)
    · exact (finite_empty.subset fun x hx => (h ⟨x.1,hx⟩).elim)

theorem hausdorff : T2Space Y := by
  have h : IsCoveringMap (bundle s k).proj := IsFiberBundle.isCoveringMap (F:=H)
    fun x => ⟨(bundle s k).localTrivAt x,(bundle s k).mem_localTrivAt_baseSet x⟩
  constructor
  intro x y hne
  by_cases he : (bundle s k).proj x = (bundle s k).proj y
  · exact h.isSeparatedMap x y he hne
  obtain ⟨u,v,hu,hv,hx,hy,hd⟩ := t2_separation he
  exact ⟨_,_,hu.preimage h.continuous,hv.preimage h.continuous,hx,hy,hd.preimage _⟩

end Gluing
end AWC.Surface
