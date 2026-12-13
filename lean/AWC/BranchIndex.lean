module

public import AWC.MovingConstants
public import AWC.ExcludeCover

/-! # Degrees on the generic fibre from periods of the branch points -/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module TauCeti TauCeti.AlgebraicGeometry Function
variable {C L : Type*} [Field C] [Field L] [Algebra C L]
    {τ : L ≃+* L} {σ : C ≃+* C}


theorem orbit_divides_on {α : Type*} {f : α → α} {s : Finset α}
    (hi : Injective f) (hs : ∀ x ∈ s, f x ∈ s)
    (w : α → ℤ) (hw : ∀ x, w (f x) = w x)
    {m : ℕ} (hd : ∀ x ∈ s, ∀ n : ℕ, f^[n] x = x → m ∣ n) :
    (m:ℤ) ∣ ∑ x ∈ s, w x := by
  let g : s → s := fun a => ⟨f a,hs a a.property⟩
  have hg : Injective g := fun _ _ e => Subtype.ext (hi (congrArg Subtype.val e))
  have h : Semiconj (fun i : s => i.val) g f := fun _ => rfl
  rw [← Finset.sum_attach]
  apply orbit_divides hg (fun i => w i.val) (fun i => hw _) _ (fun i _ => Finset.mem_attach _ _)
  intro i n hn
  have he := hd i i.property n ((h.iterate_right n i).symm.trans (congrArg Subtype.val hn))
  exact dvd_mul_of_dvd_left (by exact_mod_cast he) _

variable {E : Type*} [Field E] [Algebra C E] [Algebra E L] [IsScalarTower C E L]
    [FiniteDimensional E L] {ρ : E ≃+* E} {m : ℕ}

theorem restrict_move (h : Extends τ ρ) (hs : Extends ρ σ) (P : Place C L) :
    Place.restrict C E (Place.equivOfRingEquiv σ τ (h.trans hs) P) =
      Place.equivOfRingEquiv σ ρ hs (Place.restrict C E P) := by
  apply (Place.restrict_eq_iff_integers_le _ _ _ _).mpr
  intro x hx
  rw [Place.mem_integers_iff,Place.valuation_equivOfRingEquiv,h.symm,← Place.mem_integers_iff,
    ← Place.mem_integers_restrict_iff C E P]
  rwa [Place.mem_integers_iff,Place.valuation_equivOfRingEquiv,← Place.mem_integers_iff] at hx

def Cycles (hs : Extends ρ σ) (A : Finset (Place C E)) (m : ℕ) : Prop :=
  (∀ x ∈ A, Place.equivOfRingEquiv σ ρ hs x ∈ A) ∧
  ∀ x ∈ A, ∀ i : ℕ, FixesPlace (ρ^i) x → m ∣ i

omit [Algebra C L] [Algebra E L] [IsScalarTower C E L] [FiniteDimensional E L] in
theorem Cycles.degree {hs : Extends ρ σ} {A : Finset (Place C E)} (hc : Cycles hs A m) :
    (m:ℤ) ∣ reducedDegree C A := by
  rw [reducedDegree_self,WeilDivisor.ofFinset_eq_sum,map_sum]
  simp only [Divisor.degree_ofPoint]
  exact orbit_divides_on (Place.equivOfRingEquiv σ ρ hs).injective hc.1 _
    (fun P => by rw [Place.degree_equivOfRingEquiv]) fun P hp j hj =>
      hc.2 P hp j (fixes_of_period hs P j hj)

theorem Cycles.pull {hs : Extends ρ σ} {A : Finset (Place C E)}
    (hc : Cycles hs A m) (h : Extends τ ρ) : Cycles (h.trans hs) (fibre C L A) m := by
  constructor
  · intro P hp
    rw [mem_fibre,restrict_move h hs]
    exact hc.1 _ (mem_fibre.mp hp)
  · exact fun _ hp i hi => hc.2 _ (mem_fibre.mp hp) i (hi.restrict (h.pow i))

theorem generic_index [Algebra.IsSeparable E L] [CharZero C]
    (hL : IsFunctionField C L) (hl : IsIntegrallyClosedIn C L)
    (hE : IsFunctionField C E) (he : IsIntegrallyClosedIn C E) (hg : genus C E = 1)
    {hs : Extends ρ σ} {A : Finset (Place C E)}
    (hc : Cycles hs A m) (h : Extends τ ρ)
    (ha : ∀ Q : Place C L, Place.restrict C E Q ∉ A → Place.ramificationIdx E Q = 1) :
    (m:ℤ) ∣ nu C C L := by
  have ht := marked_charZero hE hL he hl A ha
  have hn : nu C C E = 0 := by rw [nu,hg]; norm_num
  rw [markedNu,markedNu,hn,zero_add] at ht
  rw [eq_sub_of_add_eq ht]
  exact dvd_sub (dvd_mul_of_dvd_right hc.degree _) (hc.pull h).degree

end AWC.Curve
