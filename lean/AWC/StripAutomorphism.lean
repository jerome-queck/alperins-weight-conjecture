module

public import AWC.StripDomain
public import AWC.CutSystem

/-! # Two branches differ by one Galois automorphism on each strip -/

@[expose] public section
noncomputable section
namespace AWC.Sphere
open Function Module TauCeti Polynomial Filter Topology
variable {V : Type} [Field V] [Algebra Base V] {l m : Filter ℂ} {q : Option ℂ}
open Set

omit [Algebra Base V] in
theorem compare_embeddings {K R : Type} [Field K] [CommRing R] [IsDomain R]
    [Algebra K V] [Normal K V] (f g : V →+* R)
    (h : ∀ x, f (algebraMap K V x) = g (algebraMap K V x)) :
    ∃ k : Gal(V/K), ∀ x, f (k x) = g x := by
  let L := FractionRing R
  let i := algebraMap R L
  let _ := (i.comp f).toAlgebra
  let _ := ((i.comp f).comp (algebraMap K V)).toAlgebra
  let _ : IsScalarTower K V L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let a : V →ₐ[K] L := { i.comp g with commutes' := fun x => congrArg i (h x).symm }
  exact ⟨a.restrictNormal' V,fun x =>
    IsFractionRing.injective R L (a.restrictNormal_commutes V x)⟩

def Model.regular (b : Model V l) : V →+* regularRing l :=
  b.toValues.germ.codRestrict _ (fun x => ⟨b.val x,rfl,b.analytic x⟩)

theorem Model.compare [Normal Base V] {U : Set ℂ} [NeBot (region U)]
    (b d : Model V (region U)) (ho : IsOpen U) (hc : IsPreconnected U) :
    ∃ k : Gal(V/Base), ∀ x, b.val (k x) =ᶠ[region U] d.val x := by
  let _ := regular_domain ho hc
  have h (x : Base) : b.regular (algebraMap Base V x) = d.regular (algebraMap Base V x) :=
    Subtype.ext (Germ.coe_eq.mpr ((b.scalar x).trans (d.scalar x).symm))
  obtain ⟨k,hk⟩ := compare_embeddings b.regular d.regular h
  exact ⟨k,fun x => Germ.coe_eq.mp (congrArg Subtype.val (hk x))⟩

variable [Algebra ℂ V] [IsScalarTower ℂ Base V] [FiniteDimensional Base V] [IsGalois Base V]

theorem Cuts.system_of_branches {n : ℕ} (s : Cuts n)
    (b : Model V (region s.U)) (d : Model V (region s.D))
    (ho : ∀ i, IsOpen (s.strip i)) (hc : ∀ i, IsPreconnected (s.strip i))
    (S : Finset (Place ℂ Base)) (hs : ∀ P ∈ S, point.symm P ∈ range s.q) :
    ∃ (r : ℕ) (v : Fin r → Place ℂ V) (a : Fin r → Gal(V/Base)),
      Arithmetic.SphereData S v a := by
  have h (i : Fin (n+1)) : ∃ k : Gal(V/Base),
      ∀ x, b.val (k x) =ᶠ[region (s.strip i)] d.val x := by
    let _ := (s.left i).mono (side_region _ _)
    exact (b.restrict (region_mono ((s.strip_le i).trans inter_subset_left))).compare
      (d.restrict (region_mono ((s.strip_le i).trans inter_subset_right))) (ho i) (hc i)
  choose k hk using h
  obtain ⟨v,hv⟩ := (show s.Transitions b d k from hk).system S hs
  exact ⟨_,v,_,hv⟩

end AWC.Sphere
