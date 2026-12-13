module

public import AWC.StripTransitions
public import AWC.SphereData

/-! # From analytic continuation across the strips to a full system of generators -/

@[expose] public section
noncomputable section
namespace AWC.Sphere
open Function Module TauCeti Polynomial Filter Topology
open Set
variable {n : ℕ}
open Arithmetic IntermediateField Subgroup
namespace Cuts
variable {V : Type} [Field V] [Algebra Base V] [FiniteDimensional Base V]
    {s : Cuts n} {b : Model V (region s.U)} {d : Model V (region s.D)}
    {k : Fin (n+1) → Gal(V/Base)}
variable [Algebra ℂ V] [IsScalarTower ℂ Base V] [IsGalois Base V]
open AWC.Curve

theorem Transitions.at_point (h : s.Transitions b d k) (i : Fin (n+1)) :
    ∃ P : Place ℂ V, P.restrict ℂ Base = point (s.q i) ∧
      inertia Base P = zpowers (jump k i) := by
  let _ := s.neU i
  let _ := s.neD i
  exact (h.edge (s.left i)).generates (h.edge (s.right i)) (s.conU i) (s.conD i)
    s.openU s.openD (s.cofinite.filter_mono (around_le _)) (h.agree i)

theorem away_model {U : Set ℂ} (b : Model V (region U)) (ho : IsOpen U)
    {z : ℂ} (hz : z ∈ U) (W : Place ℂ V) (hw : W.restrict ℂ Base = point (some z)) :
    inertia Base W = ⊥ := by
  have he : U ∈ around (some z) := mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hz)
  have hs : side (some z) U = around (some z) := inf_eq_left.mpr (le_principal_iff.mpr he)
  have hc : ConnectedBasis (side (some z) U) := hs ▸ around_connected _
  have : (side (some z) U).NeBot := hs.symm ▸ around_ne _
  obtain ⟨P,hp,h⟩ := no_cut (b.restrict (side_region _ _)) hc ho he
  obtain ⟨g,rfl⟩ := Place.exists_smul_eq_of_restrict_eq (hp.trans hw.symm)
  have hf : IsFunctionField ℂ V := (IsFunctionField.ratFunc ℂ).finite_extension
  rw [inertia_smul hf,h,Subgroup.map_bot]

theorem Transitions.system (h : s.Transitions b d k) (S : Finset (Place ℂ Base))
    (hs : ∀ P ∈ S, point.symm P ∈ range s.q) :
    ∃ v : Fin (n+1) → Place ℂ V, SphereData S v (jump k) := by
  choose v hv hi using h.at_point
  have he (q : Option ℂ) : point q ∈ points Base v ↔ q ∈ range s.q := by
    rw [points,mem_labels]
    simp only [hv,point.injective.eq_iff,Set.mem_range]
  refine ⟨v,⟨jump_prod k,h.generate⟩,?_,?_,hi,?_⟩
  · intro i j hij
    exact s.distinct (point.injective ((hv i).symm.trans (hij.trans (hv j))))
  · intro P hp
    exact point.apply_symm_apply P ▸ (he _).mpr (hs P hp)
  intro W hw
  obtain ⟨q,hq⟩ := point.surjective (W.restrict ℂ Base)
  rw [← hq,he] at hw
  cases q with
  | none => exact (hw ⟨_,s.infinity⟩).elim
  | some z =>
    rcases (s.plane z).mpr hw with hu|hd
    · exact away_model b s.openU hu W hq.symm
    exact away_model d s.openD hd W hq.symm

end Cuts
end AWC.Sphere
