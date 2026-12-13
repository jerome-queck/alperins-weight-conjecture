module

public import AWC.MarkedConstants

/-! # Spanning by products of field elements -/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module IntermediateField Submodule
variable {k K L S I J T : Type*} [Field k] [Field K] [Field L] [Field S]
  [Algebra k L] [Algebra K L] [Algebra k S] [Algebra S L]
  {Q : ℕ}


theorem constant_basis (S K L : Type*) [Field S] [Field K] [Field L] [Algebra S L] [Algebra K L]
    [FiniteDimensional K L] :
    ∃ (n : ℕ) (e : Fin n → S),
      n = finrank K (span K (Set.range (algebraMap S L))) ∧
      span K (Set.range (algebraMap S L ∘ e)) = span K (Set.range (algebraMap S L)) := by
  classical
  obtain ⟨t,ht,hs,hi⟩ := exists_linearIndependent K (Set.range (algebraMap S L))
  let _ := hi.finite
  let _ := Fintype.ofFinite t
  let g := (Fintype.equivFin t).symm
  have h (a : Fin (Fintype.card t)) : ∃ x : S, algebraMap S L x = (g a).val := ht (g a).property
  choose e he using h
  have hr : Set.range (algebraMap S L ∘ e) = t := by
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      rw [Function.comp_apply,he]
      exact (g i).property
    · intro hy
      obtain ⟨i,hi⟩ := g.surjective ⟨y,hy⟩
      exact ⟨i,(he i).trans (congrArg Subtype.val hi)⟩
  refine ⟨_,e,?_,by rw [hr,hs]⟩
  have hl : LinearIndependent K (algebraMap S L ∘ e) := by
    rw [show algebraMap S L ∘ e = Subtype.val ∘ g from funext he]
    exact hi.comp _ g.injective
  have heq := linearIndependent_iff_card_eq_finrank_span.mp hl
  rw [Fintype.card_fin,Set.finrank,hr,hs] at heq
  exact heq

def combine (e : T → L) (b : J → L) (t : T × J) := e t.1 * b t.2

theorem mul_mem_window {e : T → L} {b : J → L} {x z : L}
    (t : T) (h : z ∈ window K Q b x) :
    e t * z ∈ window K Q (combine e b) x := by
  unfold window at h
  induction h using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨j,a⟩,rfl⟩ := hz
    exact subset_span ⟨((t,j),a),mul_assoc _ _ _⟩
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

theorem combine_le {e : T → L} {b : J → L} {x y : L} (h : window K Q b x ≤ window K Q b y) :
    window K Q (combine e b) x ≤ window K Q (combine e b) y := by
  apply span_le.mpr
  rintro _ ⟨⟨⟨t,j⟩,a⟩,rfl⟩
  change e t * b j * x ^ a.val ∈ window K Q (combine e b) y
  rw [mul_assoc]
  exact mul_mem_window t (h (subset_span ⟨(j,a),rfl⟩))

theorem combine_span {e : T → L} {b : J → L} {x : L} (H : IntermediateField K L)
    (h : ∀ z ∈ H, z ∈ window K Q b x) :
    (span H (Set.range e)).restrictScalars K ≤ window K Q (combine e b) x := by
  intro z hz
  change z ∈ span H (Set.range e) at hz
  suffices ∀ c : H, c.val * z ∈ window K Q (combine e b) x by simpa using this 1
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨t,rfl⟩ := hz
    intro c
    rw [mul_comm]
    exact mul_mem_window t (h _ c.property)
  | zero => intro c; rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => intro c; rw [mul_add]; exact add_mem (hx _) (hy _)
  | smul a x _ hx =>
    intro c
    rw [Algebra.smul_def,IntermediateField.algebraMap_apply,← mul_assoc]
    exact hx (c*a)

end AWC.Curve
