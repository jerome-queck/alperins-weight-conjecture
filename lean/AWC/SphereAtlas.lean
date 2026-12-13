module

public import AWC.StripAutomorphism
public import AWC.RootModel
public import AWC.AnalyticRoot
public import AWC.SphereSystems

/-! # The generating system associated to a simply connected cut atlas -/

@[expose] public section
noncomputable section
namespace AWC.Sphere
open Function Module TauCeti Polynomial Filter Topology
variable {V : Type} [Field V] [Algebra Base V] {l m : Filter ℂ} {q : Option ℂ}
open Set

structure Atlas (n : ℕ) extends Cuts n where
  scU : SimplyConnectedSpace U
  scD : SimplyConnectedSpace D
  openStrip : ∀ i, IsOpen (strip i)
  connectedStrip : ∀ i, IsPreconnected (strip i)
  unique : ∀ {z i j}, z ∈ strip i → z ∈ strip j → i = j

def HasAtlases : Prop :=
  ∀ T : Set ℂ, T.Finite → ∃ (n : ℕ) (s : Atlas n), ∀ z ∈ T, some z ∈ range s.q

theorem exists_models (V : Type) [Field V] [Algebra Base V] [FiniteDimensional Base V]
    [Algebra.IsSeparable Base V] :
    ∃ T : Set ℂ, T.Finite ∧ ∀ U : Set ℂ, IsOpen U → SimplyConnectedSpace U → Disjoint U T →
      Nonempty (Model V (region U)) := by
  obtain ⟨x,hx⟩ := Field.exists_primitive_element Base V
  have hi := IsIntegral.of_finite Base x
  obtain ⟨T,ht,h⟩ := branches (minpoly.monic hi) (Algebra.IsSeparable.isSeparable Base x)
    (minpoly.natDegree_pos hi)
  refine ⟨T,ht,fun U ho hsc hd => ?_⟩
  obtain ⟨g,ha,hr⟩ := h U ho hsc hd
  exact model_of_root x hx hi ha hr

theorem HasAtlases.systems (atls : HasAtlases) : Arithmetic.Systems ℂ Base := by
  classical
  intro V _ _ _ _ _ _ S
  obtain ⟨T,ht,h⟩ := exists_models V
  let R := some ⁻¹' (point.symm '' (S : Set (Place ℂ Base)))
  have hr : R.Finite := (S.finite_toSet.image _).preimage (Option.some_injective ℂ).injOn
  obtain ⟨n,s,hs⟩ := atls _ (ht.union hr)
  have hd : Disjoint (s.U ∪ s.D) T := disjoint_left.mpr fun z hz h' =>
    (s.plane z).mp hz (hs z (.inl h'))
  obtain ⟨b⟩ := h s.U s.openU s.scU (hd.mono_left subset_union_left)
  obtain ⟨d⟩ := h s.D s.openD s.scD (hd.mono_left subset_union_right)
  apply s.system_of_branches b d s.openStrip s.connectedStrip S
  intro P hP
  cases he : point.symm P with
  | none => exact ⟨_,s.infinity⟩
  | some z => exact hs z (.inr ⟨P,hP,he⟩)

end AWC.Sphere
