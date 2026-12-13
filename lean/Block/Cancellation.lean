module

public import Block.Chain

/-! # Cancellation and the first term of a chain inversion -/

@[expose] public section
noncomputable section
namespace AWC.Block
open Function
open scoped Classical
universe u
open Subgroup
variable {p : ℕ} {G : Type u} [Group G] [Fintype (Subgroup G)] {R : Type*} [AddCommGroup R]
    {f g : Subgroup G → Subgroup G → R}

theorem Cancels.congr (h : Cancels p f) (e : ∀ P H, State p P H → f P H = g P H) :
    Cancels p g := by
  obtain ⟨d,h0,hd⟩ := h
  exact ⟨d,h0,fun P H hs => (e P H hs).symm.trans (hd P H hs)⟩

theorem cancel_zero : Cancels p (fun _ _ : Subgroup G => (0 : R)) := by
  exact ⟨fun _ _ => 0,rfl,fun _ _ _ => by simp [chainSum]⟩

theorem Cancels.sub (h : Cancels p f) (k : Cancels p g) :
    Cancels p (fun P H => f P H - g P H) := by
  obtain ⟨d,h0,hd⟩ := h
  obtain ⟨e,k0,he⟩ := k
  refine ⟨fun P H => d P H - e P H,by simp [h0,k0],?_⟩
  intro P H hs
  simp only [hd _ _ hs,he _ _ hs,chainSum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun Q _ => ?_
  split <;> simp

theorem cancel_sum {ι : Type*} [Fintype ι] (a : ι → Subgroup G → Subgroup G → R)
    (h : ∀ i, Cancels p (a i)) : Cancels p (fun P H => ∑ i, a i P H) := by
  unfold Cancels at h
  choose d hd he using h
  refine ⟨fun P H => ∑ i, d i P H,by simp [hd],?_⟩
  intro P H hs
  simp only [fun i => he i P H hs,chainSum,Finset.ite_sum_zero]
  rw [Finset.sum_comm]

theorem chain_congr (x y : Subgroup G → Subgroup G → R) {P H : Subgroup G}
    (h : State p P H) (e : chainSum p x P H = chainSum p y P H)
    (he : ∀ Q, P < Q → ∀ K, State p Q K → x Q K = y Q K) :
    x P H = y P H := by
  rw [chainSum,chainSum,← sub_eq_zero,← Finset.sum_sub_distrib] at e
  rw [Finset.sum_eq_single_of_mem P (Finset.mem_univ _)] at e
  · simpa only [ite_eq_left h.self,inf_eq_left.mpr h.upper,sub_eq_zero] using e
  intro Q _ hq
  rw [sub_eq_zero]
  split
  · next hb => exact he Q (lt_of_le_of_ne hb.1 hq.symm) _ (h.next hb)
  rfl

theorem Cancels.root (h : Cancels p f) (y : Subgroup G → Subgroup G → R) (hy : y ⊥ ⊤ = 0)
    (he : ∀ P H, State p P H → P ≠ ⊥ → f P H = chainSum p y P H) :
    f ⊥ ⊤ = chainSum p y ⊥ ⊤ := by
  obtain ⟨x,hx,h⟩ := h
  have hid (P H : Subgroup G) (hs : State p P H) (hp : P ≠ ⊥) : x P H = y P H := by
    induction P using (wellFounded_gt (α:=Subgroup G)).induction generalizing H with
    | h P ih =>
      apply chain_congr x y hs ((h P H hs).symm.trans (he P H hs hp))
      exact fun Q hq K hk => ih Q hq K hk (ne_bot_of_gt hq)
  rw [h _ _ root_state,chainSum,chainSum]
  apply Finset.sum_congr rfl
  intro Q _
  by_cases hQ : Q = ⊥
  · subst Q
    rw [N,normalizer_eq_top,inf_of_le_left le_top,hx,hy]
  split
  · next hb => exact hid _ _ (root_state.next hb) hQ
  rfl

variable [Fact p.Prime] [Finite G]

theorem cancels_core (w : Subgroup G → R) (hw : ∀ J : Subgroup G, CoreFree p J → w J = 0) :
    Cancels p (fun _ H => ∑ J, if J ≤ H then w J else 0) := by
  apply cancel_sum (fun J _ H => if J ≤ H then w J else 0)
  intro J
  by_cases hc : CoreFree p J
  · exact cancel_zero.congr fun _ _ _ => by simp [hw J hc]
  unfold CoreFree at hc
  push Not at hc
  obtain ⟨D,hD,hp,hd⟩ := hc
  have hn : J ≤ N (D.map J.subtype) := by
    refine le_trans ?_ (le_normalizer_map (H:=D) J.subtype)
    rw [normalizer_eq_top]
    exact fun x hx => ⟨⟨x,hx⟩,mem_top _,rfl⟩
  exact cancel_single (fun _ => w J) (hp.map J.subtype)
    (mt (D.map_eq_bot_iff_of_injective J.subtype_injective).mp hd) (map_subtype_le D) hn
    (fun _ _ => rfl)

end AWC.Block
