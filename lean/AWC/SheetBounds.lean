-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.Double
public import AWC.LocalLabels
public import AWC.LocalProduct

/-! # Counting assignments on two sheets -/

@[expose] public section
noncomputable section
namespace AWC.Sheets

/-! ## Recovering the subgroup map and the second-sheet choice -/

section
open Function
variable {G J : Type*} [Group G] [Group J] {p n r : ℕ}
open Side Double
variable {H : Type*} [Group H] {ι : H →* J} {χ : J →* Side} {t : J}

namespace Two
variable (s : Two ι χ t)
include s

theorem induce_inj {φ φ' : H →* G} {c c' : G} (e : s.induce φ c = s.induce φ' c') :
    φ = φ' ∧ c = c' := by
  constructor
  · apply MonoidHom.ext
    intro h
    rw [← s.induce_subgroup φ c,← s.induce_subgroup φ' c',e]
  rw [← s.induce_odd φ c,← s.induce_odd φ' c',e]

theorem induce_surj {ψ : J →* Double G} (hψ : ∀ g, (ψ g).s = χ g) :
    ∃ (φ : H →* G) (c : G), s.induce φ c = ψ := by
  let φ : H →* G :=
    { toFun := fun h => (ψ (ι h)).l
      map_one' := by simp
      map_mul' := fun h k => by rw [map_mul,map_mul,mul_l,hψ,s.on_subgroup,coord_plain] }
  let c := (ψ t).l
  have hrep (i : Side) : (ψ (rep t i)).l = rep c i := by
    cases i
    · simp
    rfl
  have hcoord (g : J) (i : Side) : (s.induce φ c g).coord i = (ψ g).coord i := by
    have he : ι (s.step g i) * rep t (i * χ g) = rep t i * g := by
      rw [s.step_eq,inv_mul_cancel_right]
    have h := congrArg (fun x => (ψ x).l) he
    rw [map_mul,mul_l,hψ,s.on_subgroup,coord_plain,hrep,map_mul,mul_l,hψ,
      s.on_rep,hrep] at h
    rw [s.induce_coord,label,mul_assoc]
    exact inv_mul_eq_iff_eq_mul.mpr h
  refine ⟨φ,c,MonoidHom.ext fun g => ?_⟩
  exact Double.ext (hcoord g plain) (hcoord g cross) (hψ g).symm

variable {L : G → Prop}

theorem split_coordinates (φ : H →* G) (c : G) {g : J} {x y : H}
    (hx : ι x = g) (hy : ι y = t*g*t⁻¹) :
    χ g = plain ∧ (s.induce φ c g).l = φ x ∧ (s.induce φ c g).r = c⁻¹ * φ y * c := by
  have hc : χ g = plain := (s.even g).mpr ⟨x,hx⟩
  have hl : (s.induce φ c g).l = φ x := by rw [← hx,s.induce_subgroup]
  have he : s.step g cross = y := by
    apply s.injective
    rw [s.step_eq,hc,mul_plain,rep_cross,hy]
  have hr : (s.induce φ c g).r = c⁻¹ * φ y * c := by
    change s.label φ c g cross = _
    rw [label,he,hc,mul_plain,rep_cross]
  exact ⟨hc,hl,hr⟩

theorem ramified_coordinate (φ : H →* G) (c : G) {g : J} {x : H}
    (hg : χ g = cross) (hx : ι x = g^2) :
    (s.induce φ c g).l * (s.induce φ c g).r = φ x := by
  have he := s.induce_subgroup φ c x
  rw [hx,pow_two,map_mul,mul_l,s.induce_side,hg,coord_cross] at he
  exact he

theorem allows_split (hL : ConjInvariant L) (φ : H →* G) (c : G) {g : J} {a b : Prop}
    {x y : H} (hx : ι x = g) (hy : ι y = t*g*t⁻¹) :
    Profile.allows L (.split a b) (s.induce φ c g) ↔
      allowed L a (φ x) ∧ allowed L b (φ y) := by
  obtain ⟨hc,hl,hr⟩ := s.split_coordinates φ c hx hy
  have hg : allowed L b (c⁻¹*φ y*c) ↔ allowed L b (φ y) := by
    simpa using (hL.allowed_conj b c⁻¹ (φ y))
  simp only [Profile.allows,Profile.side,s.induce_side,hc,hl,hr,hg,true_and]

theorem allows_ramified (φ : H →* G) (c : G) {g : J} {a : Prop} {x : H}
    (hg : χ g = cross) (hx : ι x = g^2) :
    Profile.allows L (.ramified a) (s.induce φ c g) ↔ allowed L a (φ x) := by
  have he := s.ramified_coordinate φ c hg hx
  simp only [Profile.allows,Profile.side,s.induce_side,hg,he,true_and]

end Two

end

/-! ## Counting the admissible labels on two sheets

The indicator of any union of conjugacy classes counts assignments with
multiplicity one. Off the marked points only the identity is allowed.
-/

section
section
open Function MonoidAlgebra
open scoped Classical MonoidAlgebra
variable {G : Type*} [Group G] {L : G → Prop} {n r : ℕ}

variable [Finite G]

theorem indicator_central (h : ConjInvariant L) : Central (indicator L) := by
  apply central_of_coeff
  intro x y he
  obtain ⟨c, rfl⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp he)
  simp only [indicator, coeff_fromCoeffs, h c x]

theorem indicator_value {a : Prop} {x : G} (h : allowed L a x) :
    value (indicator L) a x = 1 := by
  by_cases ha : a
  · rw [allowed, ite_eq_left ha] at h
    rw [value, ite_eq_left ha, indicator, coeff_fromCoeffs, ite_eq_left h]
  rw [value, ite_eq_right ha]

theorem indicator_weight {d : Profile} (x : Label L d) :
    weight (indicator L) d x.val = 1 := by
  cases d with
  | split a b =>
    rw [weight, indicator_value x.property.2.1, indicator_value x.property.2.2, one_mul]
  | ramified m => exact indicator_value x.property.2

theorem assignment_count (hl : ConjInvariant L) (d : Fin r → Profile)
    (h : ∑ i, (d i).turns = 4) (hn : ∑ i, (d i).marks = n) :
    Nat.card (ArrayOf L d) = Nat.card G * labelCount L n := by
  let _ := Fintype.ofFinite G
  have he := point_tally (L := L) (indicator L) d
  rw [four_turns (indicator_central hl) indicator_supported d h hn,
    reduces_to_moment, moment_indicator, tally_sum] at he
  simp only [score, indicator_weight, Finset.prod_const_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card] at he
  exact_mod_cast he.symm

end

/-! ## Upper and lower bounds from generators for a cover of the sphere -/

open Function
variable {G J : Type*} [Group G] [Group J] {p n r : ℕ}
open Side Double
open scoped MonoidAlgebra
variable {H : Type*} [Group H] {ι : H →* J} {χ : J →* Side} {t : J}

structure Loops (g : Fin r → J) : Prop where
  prod : (List.ofFn g).prod = 1
  gen : Subgroup.closure (Set.range g) = ⊤

def Realizes (g : Fin r → J) (W : Type*) [Group W] :=
  ∀ f : Fin r → W, (List.ofFn f).prod = 1 → ∃ ψ : J →* W, ∀ i, ψ (g i) = f i

structure Records (s : Two ι χ t) (L : G → Prop) (n : ℕ) (g : Fin r → J) (d : Fin r → Profile)
    (P : (H →* G) → Prop) : Prop where
  turns : ∑ i, (d i).turns = 4
  marks : ∑ i, (d i).marks = n
  side : ∀ i, (d i).side = χ (g i)
  test : ∀ φ c, P φ ↔ ∀ i, (d i).allows L (s.induce φ c (g i))

variable {s : Two ι χ t} {g : Fin r → J} {d : Fin r → Profile} {P : (H →* G) → Prop} {L : G → Prop}

theorem Loops.ext (a : Loops g) {φ ψ : J →* G} (h : ∀ i, φ (g i) = ψ (g i)) :
    φ = ψ := MonoidHom.eq_of_eqOn_dense a.gen (by rintro _ ⟨i,rfl⟩;exact h i)

theorem Loops.prod_map (a : Loops g) (φ : J →* G) :
    (List.ofFn (fun i => φ (g i))).prod = 1 := by
  have he := congrArg φ a.prod
  rw [map_list_prod,List.map_ofFn,map_one] at he
  exact he

namespace Records

def values {d : Fin r → Profile} (x : ArrayOf L d) (i : Fin r) : Double G :=
  (x.val i).val

theorem values_inj {d : Fin r → Profile} : Injective (values (L:=L) (G:=G) (d:=d)) :=
  fun _ _ e => Subtype.ext (funext fun i => Subtype.ext (congrFun e i))

def assign (h : Records s L n g d P) (a : Loops g) (y : G × Subtype P) : ArrayOf L d :=
  ⟨fun i => ⟨_,(h.test _ y.1).mp y.2.property i⟩,a.prod_map (s.induce y.2.val y.1)⟩

theorem injective (h : Records s L n g d P) (a : Loops g) : Injective (h.assign a) := by
  intro x y he
  have hh : s.induce x.2.val x.1 = s.induce y.2.val y.1 :=
    a.ext fun i => congrArg (fun z => values z i) he
  obtain ⟨hp,hc⟩ := s.induce_inj hh
  exact Prod.ext hc (Subtype.ext hp)

theorem surjective (h : Records s L n g d P) (a : Loops g) (hf : Realizes g (Double G)) :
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

theorem upper (h : Records s L n g d P) (hl : ConjInvariant L) (a : Loops g) :
    Nat.card (Subtype P) ≤ labelCount L n := by
  let _ := Fintype.ofFinite G
  apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α:=G))
  rw [← Nat.card_prod,← assignment_count hl d h.turns h.marks]
  exact Nat.card_le_card_of_injective _ (h.injective a)

theorem exact_count (h : Records s L n g d P) (hl : ConjInvariant L) (a : Loops g) (hf : Realizes g (Double G)) :
    Nat.card (Subtype P) = labelCount L n := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α:=G))
  rw [← Nat.card_prod,← assignment_count hl d h.turns h.marks]
  exact Nat.card_congr (Equiv.ofBijective (h.assign a) ⟨h.injective a,h.surjective a hf⟩)

theorem formula {R : Type*} [CommRing R] [IsDomain R] [CharZero R] {w : R[G]}
    [Finite (Subtype P)] (hc : Central w) (hw : ∀ x, ¬ L x → w.coeff x = 0)
    (h : Records s L n g d P) (a : Loops g) (hf : Realizes g (Double G))
    (f : Subtype P → R)
    (he : ∀ φ : Subtype P, ∀ c : G, f φ = ∏ i, weight w (d i) (s.induce φ.val c (g i))) :
    tally f = moment n w := by
  let _ := Fintype.ofFinite G
  have hm := point_tally (L:=L) w d
  rw [four_turns hc hw d h.turns h.marks,reduces_to_moment] at hm
  apply mul_left_cancel₀ (show (Nat.card G : R) ≠ 0 from Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [hm,← tally_prod]
  exact tally_equiv (Equiv.ofBijective (h.assign a) ⟨h.injective a,h.surjective a hf⟩)
    _ _ fun x => he x.2 x.1

end Records

end

/-! ## The same generating system works for subgroups of the chosen finite target -/

open Function
variable {G J H : Type*} [Group G] [Group J] [Group H] {r : ℕ} {a : Fin r → J}

theorem Realizes.smaller (h : Realizes a G) (ha : Loops a) (f : H →* G) (hf : Injective f) :
    Realizes a H := by
  intro b hb
  have hp := congrArg f hb
  rw [map_list_prod,List.map_ofFn,map_one] at hp
  obtain ⟨ψ,hψ⟩ := h _ hp
  have hr : ⊤ ≤ f.range.comap ψ := by
    rw [← ha.gen,Subgroup.closure_le]
    rintro _ ⟨i,rfl⟩
    exact ⟨b i,(hψ i).symm⟩
  let ρ := ψ.codRestrict f.range (fun x => hr (Subgroup.mem_top x))
  let e := MonoidHom.ofInjective hf
  refine ⟨e.symm.toMonoidHom.comp ρ,fun i => ?_⟩
  exact e.symm_apply_eq.mpr (Subtype.ext (hψ i))

def Double.embed (H : Subgroup G) : Double H →* Double G where
  toFun x := ⟨x.l,x.r,x.s⟩
  map_one' := rfl
  map_mul' x y := by
    obtain ⟨x,y,t⟩ := x
    cases t <;> rfl

theorem Double.embed_inj (H : Subgroup G) : Injective (embed H) :=
  fun _ _ e => Double.ext (Subtype.ext (congrArg l e)) (Subtype.ext (congrArg r e)) (congrArg (fun z : Double G => z.s) e)

theorem Realizes.subgroup (h : Realizes a (Double G)) (ha : Loops a) (H : Subgroup G) :
    Realizes a (Double H) :=
  h.smaller ha _ (Double.embed_inj H)

end AWC.Sheets
