module

public import AWC.FaithfulResidue
public import AWC.SymPower

/-!
# The purely inseparable part of a residue extension

Lift a fixed element at one valuation and zero elsewhere. The reduced
orbit polynomial then has at most two distinct roots. A coefficient
recovers a Frobenius power of the element in the base field.
-/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module TauCeti TauCeti.AlgebraicGeometry WeilDivisor
open AWC.Valued
variable {K B Y S E C L Γ I : Type*}
    [Field K] [Field B] [Field Y] [Algebra K Y] [Algebra B Y]
    [FiniteDimensional B Y]
    [Field S] [Field E] [Field L]
    [Algebra S L] [Algebra E L]
    [FiniteDimensional E L]
    [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {u : Valuation B Γ} {w : I → Valuation Y Γ}


variable [IsGalois B Y] [Fintype I]
    {P : Places v w S (fun _ => L)} {r : Reduction u E}

open IntermediateField

abbrev fixedPart (E L : Type*) [Field E] [Field L] [Algebra E L] :=
  fixedField (⊤ : Subgroup Gal(L/E))

theorem fixed_galois : IsGalois (fixedPart E L) L := by
  apply IsGalois.of_card_aut_eq_finrank
  rw [fixedPart,finrank_fixedField_eq_card]
  exact Nat.card_congr (subgroupEquivAlgEquiv _).symm.toEquiv

variable {p : ℕ} [Fact p.Prime] [CharP E p] [Nonempty I]

include p in
omit [FiniteDimensional E L] in
theorem Compatible.fixed_pure (h : Compatible P r) (ho : Function.Surjective v)
    (hd : Function.Injective w) : IsPurelyInseparable E (fixedPart E L) := by
  classical
  let _ := Fintype.ofFinite Gal(Y/B)
  let i := Classical.arbitrary I
  apply (isPurelyInseparable_iff_pow_mem E p).mpr
  intro x
  obtain ⟨y,hy,hi,hj⟩ := lift_at P.over ho hd P.res i x.val
  have hv (g : Gal(Y/B)) : w i (conjugates B y g) ≤ 1 := by
    obtain ⟨j,hg⟩ := h.orbit i g
    exact (hg _).trans_le (hy j)
  have hs (k : ℕ) : sym ((P.res i).red ∘ conjugates B y) k ∈ (algebraMap E L).range := by
    obtain ⟨b,hb⟩ := conjugate_exists (E := B) y k
    have hu : u b ≤ 1 := by rw [← h.over i,hb]; exact sym_integral hv _
    exact ⟨r.red b,by rw [← h.restrict i b hu,hb,(P.res i).sym hv]⟩
  have hr (g : Gal(Y/B)) :
      (P.res i).red (conjugates B y g) = x.val ∨ (P.res i).red (conjugates B y g) = 0 := by
    obtain ⟨j,hg⟩ := h.orbit i g
    by_cases e : i = j
    · subst j
      left
      change (P.res i).red (g y) = _
      rw [← (h.prolong i).act_red (g := g) hg (hy i),hi]
      exact (mem_fixedField_iff _ _).mp x.property _ (Subgroup.mem_top _)
    · right
      exact ((P.res i).zero (hv g)).mpr ((hg y).trans_lt
        (((P.res j).zero (hy j)).mp (hj j e)))
  obtain ⟨m,b,hb⟩ := power_in_range (p := p) (x := x.val) ⟨1,hi⟩ hr hs
  exact ⟨m,b,Subtype.ext hb⟩

end AWC.Curve
