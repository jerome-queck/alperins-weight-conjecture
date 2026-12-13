module

public import AWC.LimitRing
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic

/-! # Recognizing places of function fields from limits -/

@[expose] public section
noncomputable section
namespace AWC.Sphere
open Function Module TauCeti Polynomial Filter Topology
namespace Values
variable {V : Type} [Field V] [Algebra ℂ V] {l m : Filter ℂ}
    {b : Values V l} {P : Place ℂ V}

def AtPlace (b : Values V l) (P : Place ℂ V) : Prop :=
  ∀ x, P.valuation x ≤ 1 ↔ b.bounded x

theorem AtPlace.zero [l.NeBot] (h : b.AtPlace P) {x : V} :
    P.valuation x < 1 ↔ Tendsto (b.val x) l (𝓝 0) := by
  by_cases hx : x = 0
  · subst x
    exact iff_of_true (by rw [map_zero]; exact zero_lt_one) (tendsto_const_nhds.congr' b.zero.symm)
  have ht : P.valuation x < 1 ↔ ¬ b.bounded x⁻¹ := by
    have hp : 0 < P.valuation x := lt_of_le_of_ne zero_le (Ne.symm (mt (map_eq_zero _).mp hx))
    rw [← h,map_inv₀,not_le,one_lt_inv₀ hp]
  constructor
  · intro hl
    obtain ⟨c,hc⟩ := (h x).mp hl.le
    have hz : c = 0 := by_contra fun hn => (ht.mp hl) (b.bounded_inv hc hn)
    exact hz ▸ hc
  exact fun hb => ht.mpr (b.not_bounded_inv hx hb)

theorem exists_place [l.NeBot] (hf : IsFunctionField ℂ V) (hs : b.settled)
    (hk : ∀ c : ℂ, b.bounded (algebraMap ℂ V c)) {x : V}
    (hx : x ≠ 0) (ht : Tendsto (b.val x) l (𝓝 0)) :
    ∃ P : Place ℂ V, b.AtPlace P := by
  let A := b.ring hs
  have hk' : ∀ c : ℂ, algebraMap ℂ V c ∈ A := hk
  have ha : A ≠ ⊤ := b.proper hs hx ht
  refine ⟨Place.ofValuationSubring hf hk' ha,fun y => ?_⟩
  rw [← Place.mem_integers_iff,Place.integers_ofValuationSubring]
  exact Iff.rfl

theorem AtPlace.unique {Q : Place ℂ V} (h : b.AtPlace P) (h' : b.AtPlace Q) : P = Q := by
  apply Place.integers_injective
  ext x
  rw [Place.mem_integers_iff,Place.mem_integers_iff,h,h']

variable [Algebra Base V] [IsScalarTower ℂ Base V] [FiniteDimensional Base V]

theorem AtPlace.above [l.NeBot] (h : b.AtPlace P) {q : Option ℂ}
    (hp : Tendsto (b.val (algebraMap Base V (param q))) l (𝓝 0)) :
    P.restrict ℂ Base = point q := by
  rw [point_iff,Place.valuation_lt_one_iff_ord_pos _ (param_ne q),
    ← Place.ord_algebraMap_pos_iff]
  exact (P.valuation_lt_one_iff_ord_pos ((map_ne_zero (algebraMap Base V)).mpr (param_ne q))).mp (h.zero.mpr hp)

end Values
end AWC.Sphere
