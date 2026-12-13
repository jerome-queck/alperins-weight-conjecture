module

public import AWC.Weights
public import AWC.Mobius

/-! Express every subgroup's weight sum in the same ambient subgroup lattice. -/

@[expose] public section
noncomputable section
namespace AWC
open Subgroup
open scoped Classical

universe u
variable {G : Type u} [Group G] {Q H : Subgroup G}

/-- The relative normalizer in the ambient lattice. -/
abbrev relNorm (Q H : Subgroup G) := H ⊓ normalizer (Q : Set G)

instance relNormal (Q H : Subgroup G) : (Q.subgroupOf (relNorm Q H)).Normal :=
  normal_subgroupOf_of_le_normalizer inf_le_right

abbrev relLocal (Q H : Subgroup G) := (relNorm Q H) ⧸ Q.subgroupOf (relNorm Q H)

def normInclusion (h : Q ≤ H) :
    normalizer (Q.subgroupOf H : Set H) ≃* relNorm Q H where
  toFun x := ⟨x.val.val, x.val.property,
    (show x.val ∈ (normalizer (Q : Set G)).subgroupOf H by
      rw [subgroupOf_normalizer_eq h]; exact x.property)⟩
  invFun y := ⟨⟨y.val, y.property.1⟩, by rw [← subgroupOf_normalizer_eq h]; exact y.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

def relLocalEquiv (h : Q ≤ H) : Local (Q.subgroupOf H) ≃* relLocal Q H := by
  refine QuotientGroup.congr _ _ (normInclusion h) ?_
  ext y
  exact ⟨fun ⟨x, hx, he⟩ => he ▸ (show (normInclusion h x) ∈ Q.subgroupOf (relNorm Q H) from hx),
    fun hy => ⟨(normInclusion h).symm y, hy, rfl⟩⟩

variable [Finite G] (k : Type u) [Field k]

/-- Contribution at Q to the group-order-scaled weight count of H. -/
def term (Q H : Subgroup G) : ℤ :=
  if Q ≤ H then (Nat.card (relNorm Q H) : ℤ) * z k (relLocal Q H) else 0

theorem term_of_le (h : Q ≤ H) :
    term k Q H = (Nat.card (normalizer (Q.subgroupOf H : Set H)) : ℤ) *
      z k (Local (Q.subgroupOf H)) := by
  rw [term, ite_eq_left h, Nat.card_congr (normInclusion h).toEquiv, z_congr k (relLocalEquiv h)]

theorem term_inter (Q H : Subgroup G) :
    term k Q H = term k Q (relNorm Q H) := by
  have hNN : relNorm Q (relNorm Q H) = relNorm Q H := inf_right_idem _ _
  have he : Q ≤ relNorm Q H ↔ Q ≤ H := ⟨fun h => h.trans inf_le_left,
    fun h => le_inf h le_normalizer⟩
  have hz : z k (relLocal Q (relNorm Q H)) = z k (relLocal Q H) := by
    let f (N : Subgroup G) (hN : N ≤ normalizer (Q : Set G)) : ℕ :=
      let _ : (Q.subgroupOf N).Normal := normal_subgroupOf_of_le_normalizer hN
      z k (N ⧸ Q.subgroupOf N)
    have hc {M N : Subgroup G} (e : M = N) (hm : M ≤ normalizer (Q : Set G))
        (hn : N ≤ normalizer (Q : Set G)) : f M hm = f N hn := by subst M; rfl
    exact hc hNN inf_le_right inf_le_right
  unfold term
  rw [he, hz, hNN]

theorem term_bot (H : Subgroup G) :
    term k ⊥ H = (Nat.card H : ℤ) * z k H := by
  rw [term_of_le k bot_le]
  have h : (⊥ : Subgroup G).subgroupOf H = ⊥ := by
    ext x; change x.val = 1 ↔ x = 1; exact ⟨fun h => Subtype.ext h, fun h => h ▸ rfl⟩
  let t (A : Subgroup H) := (Nat.card (normalizer (A : Set H)) : ℤ) * z k (Local A)
  change t _ = _
  rw [h]
  dsimp only [t]
  rw [z_congr k localBotEquiv, normalizer_eq_top, card_top]

theorem mass_as_sum (p : ℕ) (H : Subgroup G) [Fintype (PSub p G)] :
    (mass p k H : ℤ) = ∑ Q : PSub p G, term k Q.val H := by
  let _ := Fintype.ofFinite (PSub p H)
  let j : PSub p H → PSub p G := fun R => ⟨R.val.map H.subtype, R.property.map H.subtype⟩
  have hi : Function.Injective j := fun _ _ h =>
    Subtype.ext (map_injective H.subtype_injective (congrArg Subtype.val h))
  unfold mass
  rw [Nat.cast_sum]
  apply Fintype.sum_of_injective j hi
  · intro Q hQ
    have hn : ¬ Q.val ≤ H := fun h => hQ
      ⟨⟨Q.val.subgroupOf H, Q.property.comap_subtype⟩,
        Subtype.ext ((subgroupOf_map_subtype _ _).trans (inf_eq_left.mpr h))⟩
    rw [term, ite_eq_right hn]
  · intro R
    have h := Subgroup.map_subtype_le R.val
    have hr : (j R).val.subgroupOf H = R.val := comap_map_eq_self_of_injective H.subtype_injective _
    rw [term_of_le k (show (j R).val ≤ H from h), Nat.cast_mul]
    exact congrArg (fun A : Subgroup H =>
      (Nat.card (normalizer (A : Set H)) : ℤ) * z k (Local A)) hr.symm

end AWC
