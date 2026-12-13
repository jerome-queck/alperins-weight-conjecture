module

public import AWC.DeckField
public import AWC.SphereExistence

/-! # The degree and Galois group of a regular analytic cover -/

@[expose] public section
noncomputable section
namespace AWC.Surface
open Function Module Set TauCeti RiemannSurface MeromorphicFunction AWC.Sphere
open scoped Manifold Topology
variable {X H : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X] [Group H]
local notation "M" => MeromorphicFunction X

theorem card_aut_bound (F L : Type) [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] :
    Nat.card Gal(L/F) ≤ finrank F L := by
  let A := (⊤ : Subgroup Gal(L/F))
  have h : Nat.card A = Nat.card Gal(L/F) := Nat.card_congr
    { toFun := fun g => g.val, invFun := fun g => ⟨g,Subgroup.mem_top g⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  rw [← h,← IntermediateField.finrank_fixedField_eq_card,
    ← finrank_mul_finrank F (IntermediateField.fixedField A) L]
  exact Nat.le_mul_of_pos_left _ finrank_pos

theorem full_action {F L : Type} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    (ρ : H →* Gal(L/F)) (hi : Injective ρ) (hd : finrank F L = Nat.card H) :
    IsGalois F L ∧ Bijective ρ := by
  have hc := le_antisymm (card_aut_bound F L) (hd.trans_le (Nat.card_le_card_of_injective ρ hi))
  exact ⟨IsGalois.of_card_aut_eq_finrank F L hc,
    (Nat.bijective_iff_injective_and_card ρ).mpr ⟨hi,(hc.trans hd).symm⟩⟩

theorem rank [Algebra Base (MeromorphicFunction X)] (b : FiniteHolomorphicMap X (OnePoint ℂ))
    (hb : algebraMap Base M = (pull b).toRingHom) :
    finrank Base M = degree b := by
  obtain ⟨v,hv⟩ := b.finite_branchValues.exists_notMem
  exact finrank_ratFunc_eq_degree_of_pairwise_separated_fiber b hb hv (fun _ _ _ _ h => separates h)

def Ordinary (b : FiniteHolomorphicMap X (OnePoint ℂ)) (a : Action b H) (z : ℂ) : Prop :=
  Nat.card (b ⁻¹' {(z : OnePoint ℂ)}) = Nat.card H ∧
    ∀ x, b x = z → Injective (fun g => a.d g x)

omit [T2Space X] [ConnectedSpace X] in
theorem generic_point (b : FiniteHolomorphicMap X (OnePoint ℂ)) (S : Finset (Place ℂ Base)) :
    ∃ z : ℂ, point (some z) ∉ S ∧ (z : OnePoint ℂ) ∉ b.branchValues := by
  have h := S.finite_toSet.preimage (point.injective.comp (Option.some_injective ℂ)).injOn
  have h' := b.finite_branchValues.preimage (OnePoint.coe_injective (X:=ℂ)).injOn
  obtain ⟨z,hz⟩ := (h.union h').exists_notMem
  exact ⟨z,fun e => hz (.inl e),fun e => hz (.inr e)⟩

omit [ConnectedSpace X] in
theorem degree_generic (b : FiniteHolomorphicMap X (OnePoint ℂ)) (a : Action b H)
    {z : ℂ} (h : Ordinary b a z) (hz : (z : OnePoint ℂ) ∉ b.branchValues) :
    degree b = Nat.card H := by
  rw [← (b.card_fiber_eq_degree_iff z).mpr hz,← Set.ncard_eq_toFinset_card _ (b.finite_fiber (z : OnePoint ℂ))]
  exact h.1

def Realized (S : Finset (Place ℂ Base)) (H : Type) [Group H] : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (_ : IsManifold 𝓘(ℂ) 1 X)
    (_ : T2Space X) (_ : CompactSpace X) (_ : ConnectedSpace X)
    (b : FiniteHolomorphicMap X (OnePoint ℂ)) (a : Action b H),
    ∀ z, point (some z) ∉ S → Ordinary b a z

end AWC.Surface
