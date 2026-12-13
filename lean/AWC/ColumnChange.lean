module

public import AWC.PowerSections

/-! # Changing columns by constants and isolating a pole -/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module Submodule Function
variable {S k L I T : Type*} [Field S] [Field k] [Field L] [Algebra S L] [Algebra k L]

namespace Power
variable {P : Power S k L} [Fintype T] {b c : T → L}
  {D : T → Submodule S L} {R B : Submodule S L}

theorem change (h : ∀ t, b t ∈ span k (Set.range c)) (hd : ∀ t, D t ≤ R) :
    P.space b D ≤ P.space c (fun _ => R) := by
  apply space_le
  intro t x hx
  have ht := h t
  generalize b t = z at ht ⊢
  induction ht using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨j,rfl⟩ := hz
    exact P.term _ _ j (hd _ hx)
  | zero => rw [mul_zero]; exact zero_mem _
  | add z y _ _ hz hy => rw [mul_add]; exact add_mem hz hy
  | smul a z _ hz => rw [mul_smul_comm]; exact smul_mem _ a hz

theorem basic_le (h : ∀ t, b t ∈ span k (Set.range c)) (hb : ∀ t, B ≤ D t) :
    P.space b (fun _ => B) ≤ P.space c D := by
  apply le_trans (change (P := P) (R := B) h (fun _ => le_rfl))
  exact space_le fun t _ hx => P.term _ _ _ (hb t hx)

theorem meet_le (hi : LinearIndependent P.q.fieldRange b)
    (hd : ∀ t, D t ⊓ R ≤ B) :
    P.space b D ⊓ P.space b (fun _ => R) ≤ P.space b (fun _ => B) := by
  rintro _ ⟨⟨x,hx,rfl⟩,y,hy,he⟩
  obtain rfl := P.eval_inj hi he
  exact ⟨_,fun t => hd t ⟨hx t,hy t⟩,rfl⟩

end Power

/-- At label i, the coefficient spaces D i may have a pole at i.
All the other coefficient spaces lie in R i. -/
structure PoleData (P : Power S k L) (I T : Type*) [Fintype T] where
  col : I → T → L
  B : Submodule S L
  R : I → Submodule S L
  D : I → T → Submodule S L
  ind : ∀ i, LinearIndependent P.q.fieldRange (col i)
  change : ∀ i j t, col i t ∈ span k (Set.range (col j))
  le : ∀ i t, B ≤ D i t
  regular : ∀ i, B ≤ R i
  away : ∀ i j, i ≠ j → ∀ t, D i t ≤ R j
  meet : ∀ i t, D i t ⊓ R i ≤ B

namespace PoleData
variable {P : Power S k L} [Fintype T] (C : PoleData P I T)

def main (o : I) := P.space (C.col o) (fun _ => C.B)
def extra (i : I) := P.space (C.col i) (C.D i)
def total (o : I) (s : Finset I) := C.main o ⊔ s.sup C.extra

theorem overlap (o i : I) {s : Finset I} (hs : i ∉ s) :
    C.extra i ⊓ C.total o s = C.main o := by
  refine le_antisymm ?_ (le_inf (Power.basic_le (C.change o i) (C.le i)) le_sup_left)
  have h : C.total o s ≤ P.space (C.col i) (fun _ => C.R i) := by
    refine sup_le (Power.change (C.change o i) (fun _ => C.regular i)) (Finset.sup_le ?_)
    exact fun j hj => Power.change (C.change j i) (C.away j i (fun he => hs (he ▸ hj)))
  exact (inf_le_inf_left _ h).trans ((Power.meet_le (C.ind i) (C.meet i)).trans
    (Power.change (C.change i o) (fun _ => le_rfl)))

theorem total_le (o : I) (s : Finset I) {Z : Submodule k L} (h : ∀ i, C.extra i ≤ Z) :
    C.total o s ≤ Z :=
  sup_le ((Power.basic_le (C.change o o) (C.le o)).trans (h o)) (Finset.sup_le (fun i _ => h i))

end PoleData
end AWC.Curve
