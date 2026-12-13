module

public import AWC.SheetCount
public import AWC.SheetEquivalence

/-! # Upper and lower bounds from generators for a cover of the sphere -/

@[expose] public section
noncomputable section
namespace AWC.Sheets
open Function
variable {G J : Type*} [Group G] [Group J] {p n r : ℕ}
open Side Double
variable {H : Type*} [Group H] {ι : H →* J} {χ : J →* Side} {t : J}

structure Loops (g : Fin r → J) : Prop where
  prod : (List.ofFn g).prod = 1
  gen : Subgroup.closure (Set.range g) = ⊤

def Realizes (g : Fin r → J) (W : Type*) [Group W] :=
  ∀ f : Fin r → W, (List.ofFn f).prod = 1 → ∃ ψ : J →* W, ∀ i, ψ (g i) = f i

structure Records (s : Two ι χ t) (p n : ℕ) (g : Fin r → J) (d : Fin r → Profile)
    (P : (H →* G) → Prop) : Prop where
  turns : ∑ i, (d i).turns = 4
  marks : ∑ i, (d i).marks = n
  side : ∀ i, (d i).side = χ (g i)
  test : ∀ φ c, P φ ↔ ∀ i, (d i).allows p (s.induce φ c (g i))

variable {s : Two ι χ t} {g : Fin r → J} {d : Fin r → Profile} {P : (H →* G) → Prop}

theorem Loops.ext (a : Loops g) {φ ψ : J →* G} (h : ∀ i, φ (g i) = ψ (g i)) :
    φ = ψ := MonoidHom.eq_of_eqOn_dense a.gen (by rintro _ ⟨i,rfl⟩;exact h i)

theorem Loops.prod_map (a : Loops g) (φ : J →* G) :
    (List.ofFn (fun i => φ (g i))).prod = 1 := by
  have he := congrArg φ a.prod
  rw [map_list_prod,List.map_ofFn,map_one] at he
  exact he

namespace Records

def assign (h : Records s p n g d P) (a : Loops g) (y : G × Subtype P) : Assignment p d G :=
  ⟨fun i => ⟨_,(h.test _ y.1).mp y.2.property i⟩,a.prod_map (s.induce y.2.val y.1)⟩

theorem injective (h : Records s p n g d P) (a : Loops g) : Injective (h.assign a) := by
  intro x y he
  have hh : s.induce x.2.val x.1 = s.induce y.2.val y.1 :=
    a.ext fun i => congrArg (fun z => values z i) he
  obtain ⟨hp,hc⟩ := s.induce_inj hh
  exact Prod.ext hc (Subtype.ext hp)

theorem surjective (h : Records s p n g d P) (a : Loops g) (hf : Realizes g (Double G)) :
    Surjective (h.assign a) := by
  intro z
  obtain ⟨ψ,hψ⟩ := hf (values z) z.property
  have he : Double.sign.comp ψ = χ := by
    refine a.ext fun i => ?_
    rw [MonoidHom.comp_apply,hψ]
    exact (z.val i).property.1.trans (h.side i)
  obtain ⟨φ,c,rfl⟩ := s.induce_surj (ψ:=ψ) (fun g => DFunLike.congr_fun he g)
  have hh : P φ := (h.test _ c).mpr fun i => by
    rw [hψ]
    exact (z.val i).property
  exact ⟨(c,⟨φ,hh⟩),values_inj (funext hψ)⟩

variable [Finite G]

theorem upper (h : Records s p n g d P) (a : Loops g) :
    Nat.card (Subtype P) ≤ allCount p n G := by
  let _ := Fintype.ofFinite G
  apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α:=G))
  rw [← Nat.card_prod,← assignment_count p d h.turns h.marks]
  exact Nat.card_le_card_of_injective _ (h.injective a)

theorem exact_count (h : Records s p n g d P) (a : Loops g) (hf : Realizes g (Double G)) :
    Nat.card (Subtype P) = allCount p n G := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α:=G))
  rw [← Nat.card_prod,← assignment_count p d h.turns h.marks]
  exact Nat.card_congr (Equiv.ofBijective (h.assign a) ⟨h.injective a,h.surjective a hf⟩)

end Records
end AWC.Sheets
