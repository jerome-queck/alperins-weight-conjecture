module

public import AWC.Cuts

/-! # Transition automorphisms and global generation -/

@[expose] public section
noncomputable section
namespace AWC.Sphere
open Function Module TauCeti Polynomial Filter Topology
open Set
variable {n : ℕ}
open Arithmetic IntermediateField Subgroup
namespace Cuts
variable {V : Type} [Field V] [Algebra Base V] [FiniteDimensional Base V]
    {s : Cuts n} {b : Model V (region s.U)} {d : Model V (region s.D)}
    {k : Fin (n+1) → Gal(V/Base)}

def Transitions (s : Cuts n) (b : Model V (region s.U)) (d : Model V (region s.D))
    (k : Fin (n+1) → Gal(V/Base)) : Prop :=
  ∀ i x, b.val (k i x) =ᶠ[region (s.strip i)] d.val x

theorem Transitions.fixed (h : s.Transitions b d k) (x : V)
    (hx : ∀ i, jump k i x = x) :
    ∃ r : Base, algebraMap Base V r = x := by
  have hh (i : Fin (n+1)) : k i x = k 0 x := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have he := hx i.castSucc
      rw [jump,advance_cast] at he
      exact ((k i.castSucc).symm_apply_eq.mp he).trans ih
  let _ := s.ne_region
  refine glue_rational (b:=b) (d:=d) (y:=k 0 x) s.openU s.openD s.cofinite ?_
  apply eventually_inf_principal.mpr
  have ht (i : Fin (n+1)) : ∀ᶠ z in Filter.cofinite, z ∈ s.strip i →
      b.val (k i x) z = d.val x z := eventually_inf_principal.mp (h i x)
  filter_upwards [eventually_all.mpr ht] with z hz hm
  obtain ⟨i,hi⟩ := (s.overlap z).mp hm
  rw [← hh i]
  exact hz i hi

theorem Transitions.generate (h : s.Transitions b d k) :
    Subgroup.closure (Set.range (jump k)) = ⊤ := by
  let H := Subgroup.closure (Set.range (jump k))
  have he : fixedField H = ⊥ := by
    refine eq_bot_iff.mpr ?_
    intro x hx
    exact IntermediateField.mem_bot.mpr (h.fixed x (fun i =>
      (mem_fixedField_iff H x).mp hx _ (Subgroup.subset_closure ⟨i,rfl⟩)))
  change H = ⊤
  rw [← fixingSubgroup_fixedField H,he,fixingSubgroup_bot]

omit [FiniteDimensional Base V]

theorem Transitions.edge (h : s.Transitions b d k) {i j : Fin (n+1)}
    (hn : (side (s.q i) (s.strip j)).NeBot) :
    Edge (b.restrict (side_region (s.q i) _)) (d.restrict (side_region (s.q i) _)) (k j) :=
  ⟨_,hn,side_mono _ ((s.strip_le _).trans inter_subset_left),
    side_mono _ ((s.strip_le _).trans inter_subset_right),
    fun x => ((h j x).filter_mono (side_region _ _)).symm⟩

theorem Transitions.agree (h : s.Transitions b d k) (i : Fin (n+1)) (x : V)
    (hx : k i x = k (advance i) x) :
    b.val (k i x) =ᶠ[side (s.q i) (s.U ∩ s.D)] d.val x := by
  have he (j : Fin (n+1)) : ∀ᶠ z in Filter.cofinite, z ∈ s.strip j →
      b.val (k j x) z = d.val x z := eventually_inf_principal.mp (h j x)
  have hm := (side_le (s.q i) (s.U ∩ s.D)).trans (around_le _)
  filter_upwards [s.near i,(he i).filter_mono hm,(he (advance i)).filter_mono hm]
    with z hz ha hb
  exact hz.elim ha fun hp => hx.symm ▸ hb hp

end Cuts
end AWC.Sphere
