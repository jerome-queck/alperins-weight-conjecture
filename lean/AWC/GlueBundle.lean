module

public import AWC.SphereGenerators
public import AWC.RegularCover

/-! # A bundle of sheets glued across the strips by left multiplication -/

@[expose] public section
noncomputable section
namespace AWC.Surface
open Function Set Filter Topology AWC.Sphere
open scoped Classical
variable {n : ℕ} {H : Type} [Group H]
local notation "B" => OnePoint ℂ
namespace Gluing
variable (s : Atlas n) (k : Fin (n+1) → H)
abbrev Domain := ↥(s.U ∪ s.D)
local notation "Ω₀" => Domain s

def patch : Bool → Set Ω₀
  | false => Subtype.val ⁻¹' s.U
  | true => Subtype.val ⁻¹' s.D

theorem open_patch (a : Bool) : IsOpen (patch s a) := by
  cases a
  · exact s.openU.preimage continuous_subtype_val
  · exact s.openD.preimage continuous_subtype_val

def idx (x : Ω₀) : Bool := if x.val ∈ s.U then false else true

theorem idx_mem (x : Ω₀) : x ∈ patch s (idx s x) := by
  unfold idx
  split
  · assumption
  · rename_i h
    exact (mem_union _ _ _ |>.mp x.property).resolve_left h

def level (x : Ω₀) : Fin (n+1) :=
  if h : x.val ∈ s.U ∩ s.D then ((s.overlap _).mp h).choose else 0

theorem level_eq {j : Fin (n+1)} {x : Ω₀} (hx : x.val ∈ s.strip j) : level s x = j := by
  rw [level,dite_eq_left (s.strip_le _ hx)]
  exact s.unique (((s.overlap _).mp (s.strip_le _ hx)).choose_spec) hx

theorem level_local {x : Ω₀} (hx : x.val ∈ s.U ∩ s.D) :
    ∀ᶠ y in 𝓝 x, level s y = level s x := by
  obtain ⟨i,hi⟩ := (s.overlap _).mp hx
  filter_upwards [((s.openStrip i).preimage continuous_subtype_val).mem_nhds hi] with y hy
  exact (level_eq s hy).trans (level_eq s hi).symm

def label (a : Bool) (x : Ω₀) : H := if a then k (level s x) else 1

def change (a b : Bool) (x : Ω₀) (h : H) : H :=
  (label s k b x)⁻¹ * (label s k a x * h)

theorem change_cont [TopologicalSpace H] [DiscreteTopology H] (a b : Bool) :
    ContinuousOn (fun p : Ω₀ × H => change s k a b p.1 p.2)
      ((patch s a ∩ patch s b) ×ˢ univ) := by
  rintro ⟨x,g⟩ ⟨hx,_⟩
  apply ContinuousAt.continuousWithinAt
  by_cases he : a = b
  · subst b
    simp only [change,inv_mul_cancel_left]
    exact continuous_snd.continuousAt
  have ht : x.val ∈ s.U ∩ s.D := by
    cases a <;> cases b <;> first | exact (he rfl).elim | exact hx | exact ⟨hx.2,hx.1⟩
  have h : Continuous (fun p : Ω₀ × H => change s k a b x p.2) :=
    (continuous_of_discreteTopology (f:=change s k a b x)).comp continuous_snd
  apply h.continuousAt.congr
  filter_upwards [continuous_fst.continuousAt.eventually (level_local s ht)] with y hy
  simp [change,label,hy]

def bundle [TopologicalSpace H] [DiscreteTopology H] : FiberBundleCore Bool Ω₀ H where
  baseSet := patch s
  isOpen_baseSet := open_patch s
  indexAt := idx s
  mem_baseSet_at := idx_mem s
  coordChange := change s k
  coordChange_self _ _ _ _ := inv_mul_cancel_left _ _
  continuousOn_coordChange := change_cont s k
  coordChange_comp _ _ _ _ _ _ := by simp [change]

end Gluing
end AWC.Surface
