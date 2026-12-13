module

public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Int.Cast.Lemmas

/-! # Summing weights on a permutation all of whose periods satisfy a divisibility -/

@[expose] public section
namespace AWC
open Function Finset
variable {α : Type*} {f : α → α} {s : Finset α}

theorem periodic_in_finset (hi : Injective f) (hs : ∀ x ∈ s, f x ∈ s)
    {x : α} (hx : x ∈ s) : x ∈ periodicPts f := by
  let g : s → s := fun i => ⟨f i,hs i i.property⟩
  have hg : Injective g := fun _ _ e => Subtype.ext (hi (congrArg Subtype.val e))
  obtain ⟨k,hk,he⟩ := hg.mem_periodicPts (⟨x,hx⟩ : s)
  have h : Semiconj (fun i : s => i.val) g f := fun _ => rfl
  exact ⟨k,hk,(h.iterate_right k ⟨x,hx⟩).symm.trans (congrArg Subtype.val he)⟩

theorem orbit_divides (hi : Injective f) (w : α → ℤ) (hw : ∀ x, w (f x) = w x)
    {m : ℤ} (hd : ∀ x n, f^[n] x = x → m ∣ (n:ℤ)*w x) (hs : ∀ x ∈ s, f x ∈ s) :
    m ∣ ∑ x ∈ s, w x := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
    · simp
    let k := minimalPeriod f x
    have hk : 0 < k := minimalPeriod_pos_of_mem_periodicPts (periodic_in_finset hi hs hx)
    have he : f^[k] x = x := isPeriodicPt_minimalPeriod f x
    let t := (range k).image (fun i => f^[i] x)
    have ht : t ⊆ s := by
      intro y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      exact Set.MapsTo.iterate (f := f) (s := (s : Set α)) (fun a ha => hs a ha) i hx
    have hxt : x ∈ t := mem_image.mpr ⟨0,mem_range.mpr hk,rfl⟩
    have hd' : m ∣ ∑ y ∈ t, w y := by
      unfold t
      rw [sum_image (fun i hi j hj =>
        iterate_injOn_Iio_minimalPeriod (x := x) (f := f) (mem_range.mp hi) (mem_range.mp hj))]
      have hf (n : ℕ) : w (f^[n] x) = w x := by
        induction n with
        | zero => rfl
        | succ n ih => rw [iterate_succ_apply',hw,ih]
      simp only [hf,sum_const,card_range,nsmul_eq_mul]
      exact hd x k he
    rw [← sum_sdiff ht]
    refine dvd_add (ih (s \ t) ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hx)).2 hxt⟩ ?_) hd'
    intro y hy
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
    refine mem_sdiff.mpr ⟨hs y hy,fun h => hn ?_⟩
    obtain ⟨i,hi',hi''⟩ := mem_image.mp h
    have hlt := mem_range.mp hi'
    cases i with
    | zero =>
      have h₁ : f (f^[k-1] x) = f y := by
        rw [← iterate_succ_apply' f (k-1) x,show (k-1).succ = k by omega,he]
        exact hi''
      exact mem_image.mpr ⟨k-1,mem_range.mpr (by omega),hi h₁⟩
    | succ i =>
      rw [iterate_succ_apply'] at hi''
      exact mem_image.mpr ⟨i,mem_range.mpr (by omega),hi hi''⟩

end AWC
