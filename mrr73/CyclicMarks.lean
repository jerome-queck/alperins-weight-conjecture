import Mathlib

open MulAction
open scoped BigOperators Classical

namespace CyclicMarks

variable {A X Y : Type*} [Group A]

private noncomputable def generated (q : A × A) : Subgroup A :=
  Subgroup.closure {q.1, q.2}

private theorem generated_le (q : A × A) (H : Subgroup A) :
    generated q ≤ H ↔ q.1 ∈ H ∧ q.2 ∈ H := by
  simp [generated, Subgroup.closure_le, Set.insert_subset_iff]

private noncomputable def coefficient (H : Subgroup A) : ℕ :=
  Nat.card {q : A × A // generated q = H}

private theorem coefficient_pos [Finite A] [IsCyclic A] (H : Subgroup A) :
    0 < coefficient H := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_zpow_surjective (G := H)
  have he : generated ((g : A), 1) = H := by
    refine le_antisymm ((generated_le _ _).2 ⟨g.property, H.one_mem⟩) ?_
    intro a ha
    obtain ⟨n, hn⟩ := hg ⟨a, ha⟩
    have hm : (g : A) ∈ generated ((g : A), 1) := Subgroup.subset_closure (by simp)
    have hpow := (generated ((g : A), 1)).zpow_mem hm n
    simpa only [← Subgroup.coe_zpow, hn] using hpow
  have : Nonempty {q : A × A // generated q = H} := ⟨⟨_, he⟩⟩
  exact Nat.card_pos

private theorem card_as_indicator {B : Type*} [Fintype B] (p : B → Prop) [DecidablePred p] :
    Nat.card {b // p b} = ∑ b, if p b then 1 else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole, Nat.cast_id]

private noncomputable def fixedCount (X : Type*) [MulAction A X] (H : Subgroup A) : ℕ :=
  Nat.card {x : X // H ≤ stabilizer A x}

private noncomputable def exactCount (X : Type*) [MulAction A X] (H : Subgroup A) : ℕ :=
  Nat.card {x : X // stabilizer A x = H}

private noncomputable def orbitCount (X : Type*) [MulAction A X] (H : Subgroup A) : ℕ :=
  Nat.card {w : orbitRel.Quotient A X // stabilizer A w.out = H}

private theorem stabilizer_square [Fintype A] [MulAction A X] (D : Subgroup A) (x : X) :
    Nat.card (stabilizer D x) ^ 2 =
      ∑ q : A × A, if generated q ≤ D ∧ generated q ≤ stabilizer A x then 1 else 0 := by
  classical
  rw [← card_as_indicator, pow_two, ← Nat.card_prod]
  apply Nat.card_congr
  refine
    { toFun := fun q => ⟨((q.1 : D), (q.2 : D)), by
        constructor
        · exact (generated_le _ _).2 ⟨(q.1 : D).property, (q.2 : D).property⟩
        · exact (generated_le _ _).2 ⟨q.1.property, q.2.property⟩⟩
      invFun := fun q =>
        (⟨⟨q.1.1, ((generated_le _ _).1 q.2.1).1⟩, ((generated_le _ _).1 q.2.2).1⟩,
         ⟨⟨q.1.2, ((generated_le _ _).1 q.2.1).2⟩, ((generated_le _ _).1 q.2.2).2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Count ordered pairs of stabilizer elements and group them by the subgroup they generate. -/
private theorem moment [Fintype A] [Fintype (Subgroup A)] [Fintype X] [MulAction A X]
    (D : Subgroup A) :
    ∑ x : X, Nat.card (stabilizer D x) ^ 2 =
      ∑ H : Subgroup A, if H ≤ D then coefficient H * fixedCount X H else 0 := by
  classical
  simp_rw [stabilizer_square]
  rw [Finset.sum_comm, ← Fintype.sum_fiberwise' generated
    (fun H => ∑ x : X, if H ≤ D ∧ H ≤ stabilizer A x then (1 : ℕ) else 0)]
  apply Finset.sum_congr rfl
  intro H _
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  by_cases h : H ≤ D
  · simp only [h, true_and, ite_true, coefficient, fixedCount, ← card_as_indicator,
      Nat.card_eq_fintype_card, Nat.cast_id]
  · simp [h]

private theorem fixed_eq_sum_exact [Fintype (Subgroup A)] [Fintype X] [MulAction A X]
    (D : Subgroup A) :
    fixedCount X D = ∑ H : Subgroup A, if D ≤ H then exactCount X H else 0 := by
  classical
  unfold fixedCount
  rw [card_as_indicator, ← Fintype.sum_fiberwise' (stabilizer A)
    (fun H => if D ≤ H then (1 : ℕ) else 0)]
  apply Finset.sum_congr rfl
  intro H _
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, exactCount]
  by_cases hh : D ≤ H <;> simp [hh, Nat.card_eq_fintype_card]

/-- Recover the inputs of a triangular sum with positive diagonal. -/
private theorem triangular {I : Type*} [Fintype I] [PartialOrder I]
    (wf : WellFounded ((· < ·) : I → I → Prop))
    (c a b : I → ℕ) (hc : ∀ i, 0 < c i)
    (h : ∀ i, (∑ j : I, if j ≤ i then c j * a j else 0) =
      ∑ j : I, if j ≤ i then c j * b j else 0) :
    a = b := by
  classical
  funext i
  induction i using wf.induction with
  | h i ih =>
    have hr : (∑ j ∈ Finset.univ.erase i, if j ≤ i then c j * a j else 0) =
        ∑ j ∈ Finset.univ.erase i, if j ≤ i then c j * b j else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hji : j ≤ i
      · rw [ih j (lt_of_le_of_ne hji (Finset.mem_erase.mp hj).1)]
      · simp [hji]
    have hi := h i
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ i), hr] at hi
    simp only [le_refl, ite_true, Nat.add_left_cancel_iff] at hi
    exact Nat.eq_of_mul_eq_mul_left (hc i) hi

private theorem exact_eq [Finite A] [IsCyclic A] [Fintype X] [Fintype Y]
    [MulAction A X] [MulAction A Y]
    (h : ∀ D : Subgroup A, (∑ x : X, Nat.card (stabilizer D x)^2) =
      ∑ y : Y, Nat.card (stabilizer D y)^2) : exactCount (A := A) X = exactCount (A := A) Y := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype (Subgroup A) := Fintype.ofFinite (Subgroup A)
  let _ : Fintype (Subgroup A)ᵒᵈ := ‹Fintype (Subgroup A)›
  have hw : WellFounded ((· < ·) : Subgroup A → Subgroup A → Prop) :=
    (measure (fun H : Subgroup A => Nat.card H)).wf.mono fun _ _ h => Subgroup.card_lt_of_lt h
  have hf := triangular hw coefficient (fixedCount X) (fixedCount Y) coefficient_pos
    (fun D => (moment (X := X) D).symm.trans ((h D).trans (moment (X := Y) D)))
  have hbound (D : Subgroup A) : Nat.card D ≤ Nat.card A :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  have hrev : WellFounded ((· < ·) : (Subgroup A)ᵒᵈ → (Subgroup A)ᵒᵈ → Prop) :=
    (measure (fun D : (Subgroup A)ᵒᵈ => Nat.card A - Nat.card ↥(OrderDual.ofDual D : Subgroup A))).wf.mono
      fun D E hde => by
        have hs := Subgroup.card_lt_of_lt (show OrderDual.ofDual E < OrderDual.ofDual D from hde)
        have hd := hbound (OrderDual.ofDual D)
        show Nat.card A - Nat.card ↥(OrderDual.ofDual D : Subgroup A) < Nat.card A - Nat.card ↥(OrderDual.ofDual E : Subgroup A)
        omega
  apply triangular (I := (Subgroup A)ᵒᵈ) hrev (fun _ => 1) _ _ (by simp)
  intro D
  change (∑ H : Subgroup A, if OrderDual.ofDual D ≤ H then 1 * exactCount X H else 0) =
    ∑ H : Subgroup A, if OrderDual.ofDual D ≤ H then 1 * exactCount Y H else 0
  simpa only [one_mul] using (fixed_eq_sum_exact (X := X) (OrderDual.ofDual D)).symm.trans
    ((congrFun hf (OrderDual.ofDual D)).trans (fixed_eq_sum_exact (X := Y) (OrderDual.ofDual D)))

section Orbits

variable [MulAction A X]

private theorem stab_smul [IsCyclic A] (a : A) (x : X) : stabilizer A (a • x) = stabilizer A x := by
  let _ : CommGroup A := IsCyclic.commGroup
  let _ : SMulCommClass A A X := ⟨fun a b x => by simp only [← mul_smul, mul_comm a b]⟩
  exact stabilizer_smul_eq_right a x

private abbrev OrbitFiber (X : Type*) [MulAction A X] (H : Subgroup A) :=
  {w : orbitRel.Quotient A X // stabilizer A w.out = H}

private abbrev PointFiber (X : Type*) [MulAction A X] (H : Subgroup A) :=
  {x : X // stabilizer A x = H}

private noncomputable def coordinate {H : Subgroup A} (w : OrbitFiber X H) (q : A ⧸ H) :
    X :=
  ofQuotientStabilizer A w.1.out (w.2.symm ▸ q)

private theorem coordinate_mk {H : Subgroup A} (w : OrbitFiber X H) (a : A) :
    coordinate w (QuotientGroup.mk a) = a • w.1.out := by
  rcases w with ⟨w, hw⟩
  subst H
  rfl

private theorem coordinate_smul {H : Subgroup A} (w : OrbitFiber X H) (q : A ⧸ H) (a : A) :
    coordinate w (a • q) = a • coordinate w q := by
  rcases w with ⟨w, hw⟩
  subst H
  exact ofQuotientStabilizer_smul _ _ a q

private theorem coordinate_injective {H : Subgroup A} (w : OrbitFiber X H) :
    Function.Injective (coordinate w) := by
  rcases w with ⟨w, hw⟩
  subst H
  exact injective_ofQuotientStabilizer _ _

variable [IsCyclic A]

private noncomputable def piece {H : Subgroup A} (w : OrbitFiber X H) (q : A ⧸ H) :
    PointFiber X H :=
  ⟨coordinate w q, Quotient.inductionOn q fun a => by
    rw [show Quotient.mk _ a = (QuotientGroup.mk a : A ⧸ H) from rfl,
      coordinate_mk, stab_smul]
    exact w.property⟩

private theorem piece_quotient {H : Subgroup A} (w : OrbitFiber X H) (q : A ⧸ H) :
    (⟦(piece w q).val⟧ : orbitRel.Quotient A X) = w.val := by
  induction q using Quotient.inductionOn with
  | h a =>
    change (⟦coordinate w (QuotientGroup.mk a)⟧ : orbitRel.Quotient A X) = w.val
    rw [coordinate_mk, orbitRel.Quotient.quotient_smul_eq, Quotient.out_eq]

/-- The points with stabilizer H consist of one copy of A/H for each such orbit. -/
private noncomputable def pointEquiv (X : Type*) [MulAction A X] (H : Subgroup A) :
    OrbitFiber X H × (A ⧸ H) ≃ PointFiber X H :=
  Equiv.ofBijective (fun q => piece q.1 q.2) (by
    constructor
    · rintro ⟨u, q⟩ ⟨v, r⟩ he
      have hw : u = v := Subtype.ext (by
        have h := congrArg (fun x : PointFiber X H => (⟦x.val⟧ : orbitRel.Quotient A X)) he
        simpa only [piece_quotient] using h)
      subst v
      exact Prod.ext rfl (coordinate_injective u (congrArg Subtype.val he))
    · intro x
      let w : orbitRel.Quotient A X := ⟦x.val⟧
      have hw : (⟦x.val⟧ : orbitRel.Quotient A X) = ⟦w.out⟧ := (Quotient.out_eq w).symm
      obtain ⟨a, ha⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact hw))
      have hstab : stabilizer A w.out = H := by rw [← stab_smul a w.out, ha, x.property]
      refine ⟨(⟨w, hstab⟩, QuotientGroup.mk a), Subtype.ext ?_⟩
      change coordinate (⟨w, hstab⟩ : OrbitFiber X H) (QuotientGroup.mk a) = x.val
      rwa [coordinate_mk])

private theorem card_pointFiber [Finite A] [Finite X] (H : Subgroup A) :
    exactCount X H = orbitCount X H * Nat.card (A ⧸ H) := by
  unfold orbitCount
  rw [← Nat.card_prod]
  exact Nat.card_congr (pointEquiv X H).symm

private noncomputable def decomp (X : Type*) [MulAction A X] :
    (Σ H : Subgroup A, OrbitFiber X H × (A ⧸ H)) ≃ X :=
  (Equiv.sigmaCongrRight (pointEquiv X)).trans (Equiv.sigmaFiberEquiv (stabilizer A))

private theorem decomp_smul (H : Subgroup A) (w : OrbitFiber X H) (q : A ⧸ H) (a : A) :
    decomp X ⟨H, w, a • q⟩ = a • decomp X ⟨H, w, q⟩ :=
  coordinate_smul w q a

end Orbits

/-- Squares of subgroup stabilizer orders determine a finite cyclic action up to equivalence. -/
theorem cyclicMarks_equivariantEquiv [Finite A] [IsCyclic A] [Fintype X] [Fintype Y]
    [MulAction A X] [MulAction A Y]
    (h : ∀ D : Subgroup A, (∑ x : X, Nat.card (stabilizer D x)^2) =
      ∑ y : Y, Nat.card (stabilizer D y)^2) :
    ∃ e : X ≃ Y, ∀ (a : A) (x : X), e (a • x) = a • e x := by
  classical
  have hc (H : Subgroup A) : orbitCount X H = orbitCount Y H := by
    have he := congrFun (exact_eq h) H
    rw [card_pointFiber (X := X), card_pointFiber (X := Y)] at he
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos he
  let matchOrbit (H : Subgroup A) : OrbitFiber X H ≃ OrbitFiber Y H := by
    letI := Fintype.ofFinite (OrbitFiber X H)
    letI := Fintype.ofFinite (OrbitFiber Y H)
    apply Fintype.equivOfCardEq
    simpa only [orbitCount, Nat.card_eq_fintype_card] using hc H
  let em := Equiv.sigmaCongrRight
    (fun H : Subgroup A => Equiv.prodCongr (matchOrbit H) (Equiv.refl (A ⧸ H)))
  refine ⟨(decomp X).symm.trans (em.trans (decomp Y)), ?_⟩
  intro a x
  obtain ⟨⟨H, w, q⟩, rfl⟩ := (decomp (A := A) X).surjective x
  rw [← decomp_smul H w q a]
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  exact decomp_smul H (matchOrbit H w) q a

end CyclicMarks

#print axioms CyclicMarks.cyclicMarks_equivariantEquiv
