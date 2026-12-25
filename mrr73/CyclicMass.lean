import CyclicDouble
noncomputable section
namespace AWC.Cyclic
open Subgroup MulAction Function Block
open scoped Classical MonoidAlgebra
universe u
variable {p : ℕ} {G H A k : Type u} [Group G] [Group H] [Group A] [Field k] [Finite G]
variable {b : k[G]}

abbrev Fibre (b : k[G]) (Q : PSub p G) :=
  {X : ProjectiveClasses k (Local Q.val) // Selected (atSubgroup Q.val b) X.val}

def point (Q : PSub p G) (x : Fibre b Q) : Weight.Classes p k G :=
  Quotient.mk _ ⟨Q,x.val⟩

def weightedTerm (b : k[G]) (w : Weight.Classes p k G → ℕ) (Q : PSub p G) :=
  Nat.card (N Q.val) * total (fun x : Fibre b Q => w (point Q x))

theorem weightedTerm_smul (hc : Central b) (w : Weight.Classes p k G → ℕ)
    (Q : PSub p G) (g : G) : weightedTerm b w (g • Q) = weightedTerm b w Q := by
  unfold weightedTerm
  apply congrArg₂ Nat.mul
  · rw [N,val_smul,← map_equiv_normalizer_eq,card_map_of_injective (MulAut.conj g).injective]
  · let h : g • Q = g • Q := rfl
    let f := projectiveEmbedding k (Weight.transport h)
    let i := Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr
      ⟨f.injective,z_congr k (Weight.transport h).symm⟩)
    have hmem (x : ProjectiveClasses k (Local (g • Q).val)) :
        Selected (atSubgroup (g • Q).val b) x.val ↔ Selected (atSubgroup Q.val b) (i x).val := by
      symm
      exact (selected_inflate (Weight.transport h).toMonoidHom (Weight.transport h).surjective
        (atSubgroup Q.val b) x.val).trans (by rw [transport_element hc h])
    refine total_congr (i.subtypeEquiv hmem) _ _ fun x => congrArg w ?_
    symm
    exact Quotient.sound (s := Weight.conjugacy p k G)
      (show Weight.Conjugate ⟨Q,i x.val⟩ ⟨g • Q,x.val⟩ from ⟨g,h,rfl⟩)

theorem weighted_mass (hc : Central b) (w : Weight.Classes p k G → ℕ) :
    total (weightedTerm b w) =
      Nat.card G * total (fun x : WeightClasses p hc => w x.val) := by
  let _ := Fintype.ofFinite (PSub p G)
  let _ := Fintype.ofFinite (orbitRel.Quotient G (PSub p G))
  let _ (Q : PSub p G) := Fintype.ofFinite (Fibre b Q)
  let W (a : Block.Representatives p b) := w (point a.1.out a.2)
  rw [← total_congr (weightEquiv (p := p) hc) W _ (fun _ => rfl)]
  rw [total_eq, orbit_sum _ (weightedTerm_smul hc w)]
  change _ = Nat.card G * total (X := Σ o : orbitRel.Quotient G (PSub p G), Fibre b o.out) W
  rw [total_eq,Fintype.sum_sigma,Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  have h : Nat.card (orbit G o.out) * Nat.card (N o.out.val) = Nat.card G := by
    rw [N,← stabilizer_eq]
    exact orbit_card o.out
  rw [weightedTerm,← Nat.mul_assoc,h,total_eq]

omit [Finite G] in
theorem normalizer_card (Q : Subgroup G) :
    Nat.card (N Q) = Nat.card (Local Q) * Nat.card Q := by
  rw [(Q.subgroupOf (N Q)).card_eq_card_quotient_mul_card_subgroup,
    Nat.card_congr (subgroupOfEquivOfLe (show Q ≤ N Q from le_normalizer)).toEquiv]

end AWC.Cyclic
