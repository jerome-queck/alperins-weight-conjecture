module

public import AWC.Definitions
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.FieldTheory.Finite.Basic

/-! The fixed-vector lemma over arbitrary fields of positive characteristic. -/

@[expose] public section
namespace AWC

universe u
variable {p : ℕ} [Fact p.Prime] {k G V : Type u} [Field k] [CharP k p] [Group G]
  [AddCommGroup V] [Module k V]

/-- The prime-field span of one orbit is finite, even for an infinite coefficient
field and an infinite-dimensional representation. -/
theorem exists_fixed_vector [Finite G] [Nontrivial V] (hG : IsPGroup p G)
    (ρ : Representation k G V) : ∃ v : V, v ≠ 0 ∧ ∀ g, ρ g v = v := by
  classical
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let : Module (ZMod p) V := Module.compHom V (ZMod.castHom (dvd_refl p) k)
  let s := Set.range fun g : G => ρ g v
  let W := Submodule.span (ZMod p) s
  have hvW : v ∈ W := Submodule.subset_span (show v ∈ s from ⟨1, by simp⟩)
  have : Nontrivial W := ⟨⟨⟨v, hvW⟩, 0, fun h => hv (congrArg Subtype.val h)⟩⟩
  have : Module.Finite (ZMod p) W := Module.Finite.span_of_finite _ (Set.finite_range _)
  have : Finite W := Module.finite_of_finite (ZMod p)
  have stable (g : G) (x : V) (hx : x ∈ W) : ρ g x ∈ W := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact Submodule.subset_span (show ρ g (ρ a v) ∈ s from ⟨g * a, by simp⟩)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact W.add_mem hx hy
    | smul a x _ hx => rw [ZMod.map_smul]; exact W.smul_mem a hx
  let : MulAction G W :=
    { smul := fun g x => ⟨ρ g x, stable g x x.property⟩
      one_smul := fun x => Subtype.ext (show ρ 1 x = x.val by simp)
      mul_smul := fun g h x => Subtype.ext (show ρ (g * h) x = ρ g (ρ h x) by simp) }
  have hcard : p ∣ Nat.card W := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_eq_fintype_card, ZMod.card]
    exact dvd_pow_self _ (ne_of_gt Module.finrank_pos)
  have h0 : (0 : W) ∈ MulAction.fixedPoints G W :=
    fun g => Subtype.ext (show ρ g 0 = 0 from map_zero _)
  obtain ⟨x, hx, hne⟩ :=
    hG.exists_fixed_point_of_prime_dvd_card_of_fixed_point W hcard h0
  exact ⟨x.val, fun h => hne (Subtype.ext h.symm), fun g => congrArg Subtype.val (hx g)⟩

/-- Normal p-subgroups act trivially on all simple modules in characteristic p. -/
theorem Irrep.trivial_on_normal [Finite G] (S : Irrep k G) (P : Subgroup G)
    [P.Normal] (hP : IsPGroup p P) : P ≤ S.ρ.ker := by
  let F : Subrepresentation S.ρ :=
    { toSubmodule :=
        { carrier := {v | ∀ a : P, S.ρ a.val v = v}
          zero_mem' := fun _ => map_zero _
          add_mem' := fun {x y} hx hy a => by rw [map_add, hx a, hy a]
          smul_mem' := fun c x hx a => by rw [map_smul, hx a] }
      apply_mem_toSubmodule := by
        intro g v hv a
        let b : P := ⟨g⁻¹ * a.val * g, by
          simpa using (inferInstance : P.Normal).conj_mem a.val a.property g⁻¹⟩
        have he : a.val * g = g * b.val := by simp [b, ← mul_assoc]
        rw [← mul_apply_eq_comp, ← map_mul, he, map_mul, mul_apply_eq_comp, hv b] }
  obtain ⟨v, hv, hfix⟩ := exists_fixed_vector hP (S.ρ.comp P.subtype)
  have hne : F ≠ ⊥ := by
    have hm : v ∈ F := hfix
    intro h
    rw [h] at hm
    exact hv hm
  have hall := (IsSimpleOrder.eq_bot_or_eq_top F).resolve_left hne
  intro a ha
  apply MonoidHom.mem_ker.mpr
  ext x
  have hx : x ∈ F := by rw [hall]; exact Submodule.mem_top
  exact (show ∀ b : P, S.ρ b.val x = x from hx) ⟨a, ha⟩

end AWC
