module

public import Block.Tally

/-! # The weighted comparison for an arbitrary presentation -/

@[expose] public section
noncomputable section
namespace AWC.Block.Marked
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
open AWC.Sheets AWC.Sheets.Side AWC.Sheets.Double
universe u
variable {G : Type u} [Group G] {J : Type*} [Group J] {p n r : ℕ}
variable {H : Type*} [Group H] {ι : H →* J} {χ : J →* Side} {t : J}

def items {d : Fin r → Profile} (x : ArrayOf p d G) (i : Fin r) : Double G :=
  (x.val i).val

theorem items_inj {d : Fin r → Profile} : Injective (items (p:=p) (G:=G) (d:=d)) :=
  fun _ _ e => Subtype.ext (funext fun i => Subtype.ext (congrFun e i))

structure Chart (s : Two ι χ t) (p n : ℕ) (g : Fin r → J) (d : Fin r → Profile)
    (P : (H →* G) → Prop) : Prop where
  turns : ∑ i, (d i).turns = 4
  marks : ∑ i, (d i).marks = n
  side : ∀ i, (d i).side = χ (g i)
  test : ∀ φ c, P φ ↔ ∀ i, allows p (d i) (s.induce φ c (g i))

variable {s : Two ι χ t} {g : Fin r → J} {d : Fin r → Profile} {P : (H →* G) → Prop}

namespace Chart

def assign (h : Chart s p n g d P) (a : Loops g) (y : G × Subtype P) : ArrayOf p d G :=
  ⟨fun i => ⟨_,(h.test _ y.1).mp y.2.property i⟩,a.prod_map (s.induce y.2.val y.1)⟩

theorem injective (h : Chart s p n g d P) (a : Loops g) : Injective (h.assign a) := by
  intro x y he
  have hh : s.induce x.2.val x.1 = s.induce y.2.val y.1 :=
    a.ext fun i => congrArg (fun z => items z i) he
  obtain ⟨hp,hc⟩ := s.induce_inj hh
  exact Prod.ext hc (Subtype.ext hp)

theorem surjective (h : Chart s p n g d P) (a : Loops g) (hf : Realizes g (Double G)) :
    Surjective (h.assign a) := by
  intro z
  obtain ⟨ψ,hψ⟩ := hf (items z) z.property
  have he : Double.sign.comp ψ = χ := by
    refine a.ext fun i => ?_
    rw [MonoidHom.comp_apply,hψ]
    exact (z.val i).property.1.trans (h.side i)
  obtain ⟨φ,c,rfl⟩ := s.induce_surj (ψ:=ψ) (fun g => DFunLike.congr_fun he g)
  have hh : P φ := (h.test _ c).mpr fun i => by
    rw [hψ]
    exact (z.val i).property
  exact ⟨(c,⟨φ,hh⟩),items_inj (funext hψ)⟩

variable [Finite G]

theorem bound (h : Chart s p n g d P) (a : Loops g) :
    Nat.card (G × Subtype P) ≤ Nat.card (ArrayOf p d G) := by
  let _ := Fintype.ofFinite G
  exact Nat.card_le_card_of_injective _ (h.injective a)

omit [Finite G] in
theorem exact_size (h : Chart s p n g d P) (a : Loops g) (hf : Realizes g (Double G)) :
    Nat.card (G × Subtype P) = Nat.card (ArrayOf p d G) :=
  Nat.card_congr (Equiv.ofBijective (h.assign a) ⟨h.injective a,h.surjective a hf⟩)

theorem formula {R : Type u} [CommRing R] [IsDomain R] [CharZero R] {w : R[G]}
    [Finite (Subtype P)] (hc : Central w) (hw : Supported p w)
    (h : Chart s p n g d P) (a : Loops g) (hf : Realizes g (Double G))
    (f : Subtype P → R)
    (he : ∀ φ : Subtype P, ∀ c : G, f φ = ∏ i, weight w (d i) (s.induce φ.val c (g i))) :
    tally f = moment n w := by
  let _ := Fintype.ofFinite G
  have hm := point_tally (p:=p) w d
  rw [four_turns hc hw d h.turns h.marks,reduces_to_moment] at hm
  apply mul_left_cancel₀ (show (Nat.card G : R) ≠ 0 from Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [hm,← tally_prod]
  exact tally_equiv (Equiv.ofBijective (h.assign a) ⟨h.injective a,h.surjective a hf⟩)
    _ _ fun x => he x.2 x.1

end Chart

end AWC.Block.Marked
