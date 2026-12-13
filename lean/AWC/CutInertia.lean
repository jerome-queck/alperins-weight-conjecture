module

public import AWC.EdgeComparison

/-! # The jump between the two transitions generates inertia -/

@[expose] public section
noncomputable section
namespace AWC.Sphere
open Function Module TauCeti Polynomial Filter Topology
open Arithmetic Subgroup
variable {V : Type} [Field V] [Algebra Base V] [Algebra ℂ V] [IsScalarTower ℂ Base V]
    [FiniteDimensional Base V] {q : Option ℂ} {P : Place ℂ V} {g : Gal(V/Base)}
variable {U D : Set ℂ} {b : Model V (side q U)} {d : Model V (side q D)}
    {k k' : Gal(V/Base)}
open scoped Classical
variable [NeBot (side q U)] [NeBot (side q D)] [IsGalois Base V]

theorem Edge.generates (h : Edge b d k) (h' : Edge b d k')
    (hu : ConnectedBasis (side q U)) (hd : ConnectedBasis (side q D))
    (ou : IsOpen U) (od : IsOpen D) (hc : ∀ᶠ z in around q, z ∈ U ∪ D)
    (he : ∀ x, k x = k' x → b.val (k x) =ᶠ[side q (U ∩ D)] d.val x) :
    ∃ P : Place ℂ V, P.restrict ℂ Base = point q ∧ Arithmetic.inertia Base P = zpowers (k⁻¹ * k') := by
  obtain ⟨P,hp,hq⟩ := d.above (side_le _ _) hd
  refine ⟨P,hq,inertia_by_division hq (h.inertia h' hu hd hp) ?_⟩
  intro x hx hv
  have he' : k x = k' x := by
    rw [← hx]
    change k (k.symm (k' x)) = k' (k.symm (k' x))
    rw [k.apply_symm_apply,show k.symm (k' x) = x from hx]
  have hl := he x he'
  have ht := hp.zero.mp hv
  have hf := merge_diff ou od hc hl
    ((b.analytic (k x)).mono fun _ hz => hz.differentiableAt)
    ((d.analytic x).mono fun _ hz => hz.differentiableAt)
  have hm := merge_tends hc hl ((h.tends hu hd x _).mp ht) ht
  obtain ⟨c,hr⟩ := vanishing_ratio hf hm
  apply (hp _).mpr
  refine ⟨c,(hr.mono_left (side_le q D)).congr' ?_⟩
  exact ((merge_right hl).div (d.parameter (side_le q D)).symm).trans
    (d.toValues.div x _).symm

omit [NeBot (side q D)] in
theorem no_cut (b : Model V (side q U)) (hu : ConnectedBasis (side q U))
    (ou : IsOpen U) (hc : U ∈ around q) :
    ∃ P : Place ℂ V, P.restrict ℂ Base = point q ∧ Arithmetic.inertia Base P = ⊥ := by
  have h : Edge b b 1 := ⟨side q U,inferInstance,le_rfl,le_rfl,fun _ => .rfl⟩
  simpa only [inv_one,mul_one,zpowers_one_eq_bot] using h.generates h hu hu ou ou
    (by rw [Set.union_self]; exact hc) (fun _ _ => .rfl)

end AWC.Sphere
