module

public import AWC.GermValues

/-! # The valuation ring of algebraic functions with finite limits -/

@[expose] public section
noncomputable section
namespace AWC.Sphere
open Function Module TauCeti Polynomial Filter Topology
namespace Values
variable {V : Type} [Field V] {l m : Filter ℂ} (b : Values V l)

theorem neg (x : V) : b.val (-x) =ᶠ[l] -b.val x :=
  Germ.coe_eq.mp (map_neg b.germ x)

theorem sub (x y : V) : b.val (x-y) =ᶠ[l] b.val x - b.val y :=
  Germ.coe_eq.mp (map_sub b.germ x y)

theorem pow (x : V) (n : ℕ) : b.val (x^n) =ᶠ[l] b.val x ^ n :=
  Germ.coe_eq.mp (map_pow b.germ x n)

theorem unit {x : V} (hx : x ≠ 0) : ∀ᶠ z in l, b.val x z * b.val x⁻¹ z = 1 := by
  have h := b.mul x x⁻¹
  rw [mul_inv_cancel₀ hx] at h
  exact h.symm.trans b.one

theorem eventual_ne {x : V} (hx : x ≠ 0) : ∀ᶠ z in l, b.val x z ≠ 0 := by
  filter_upwards [b.unit hx] with z hz
  exact left_ne_zero_of_mul_eq_one hz

theorem inv (x : V) : b.val x⁻¹ =ᶠ[l] (b.val x)⁻¹ := by
  by_cases hx : x = 0
  · subst x
    filter_upwards [b.zero] with z hz
    simp [show b.val 0 z = 0 from hz]
  filter_upwards [b.unit hx] with z hz
  exact (inv_eq_of_mul_eq_one_right hz).symm

theorem div (x y : V) : b.val (x/y) =ᶠ[l] b.val x / b.val y := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact (b.mul _ _).trans (EventuallyEq.rfl.mul (b.inv _))

def bounded (x : V) := ∃ a : ℂ, Tendsto (b.val x) l (𝓝 a)

def settled := ∀ x : V, b.bounded x ∨ b.bounded x⁻¹

def ring (hs : b.settled) : ValuationSubring V where
  carrier := {x | b.bounded x}
  zero_mem' := ⟨0,tendsto_const_nhds.congr' b.zero.symm⟩
  one_mem' := ⟨1,tendsto_const_nhds.congr' b.one.symm⟩
  add_mem' := by
    rintro x y ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u+v,(hu.add hv).congr' (b.add x y).symm⟩
  mul_mem' := by
    rintro x y ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u*v,(hu.mul hv).congr' (b.mul x y).symm⟩
  neg_mem' := by
    rintro x ⟨u,hu⟩
    exact ⟨-u,hu.neg.congr' (b.neg x).symm⟩
  mem_or_inv_mem' := hs

theorem bounded_inv {x : V} {c : ℂ} (h : Tendsto (b.val x) l (𝓝 c)) (hc : c ≠ 0) :
    b.bounded x⁻¹ := ⟨_,(h.inv₀ hc).congr' (b.inv x).symm⟩

theorem not_bounded_inv [l.NeBot] {x : V} (hx : x ≠ 0) (h : Tendsto (b.val x) l (𝓝 0)) :
    ¬b.bounded x⁻¹ := by
  rintro ⟨c,hc⟩
  have hh : Tendsto (fun _ : ℂ => (1:ℂ)) l (𝓝 (0*c)) := (h.mul hc).congr' (b.unit hx)
  exact zero_ne_one ((zero_mul c).symm.trans (tendsto_nhds_unique hh tendsto_const_nhds))

theorem proper [l.NeBot] {x : V} (hs : b.settled) (hx : x ≠ 0)
    (h : Tendsto (b.val x) l (𝓝 0)) : b.ring hs ≠ ⊤ := by
  intro he
  apply b.not_bounded_inv hx h
  change x⁻¹ ∈ b.ring hs
  rw [he]
  trivial

end Values
end AWC.Sphere
