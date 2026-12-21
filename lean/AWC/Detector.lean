-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.HigmanIdeal

/-! # Detecting projective simple modules -/

@[expose] public section
noncomputable section
namespace AWC
open scoped MonoidAlgebra
open MonoidAlgebra

/-!
## The sum of all p-elements

Its square belongs to the Higman ideal. For a group element x with centralizer
order divisible by p choose an element z of order p in that centralizer.
Conjugation by z reduces the coefficient of x to the commuting terms.
Translation by z cancels those remaining terms.
-/

section
variable {p : ℕ} {G R : Type*} [Group G] [CommRing R]

def PElem (p : ℕ) (x : G) : Prop := ∃ n : ℕ, x ^ (p^n) = 1

theorem pelem_coe (H : Subgroup G) (u : H) : PElem p u.val ↔ PElem p u := by
  simp only [PElem, ← orderOf_dvd_iff_pow_eq_one, Subgroup.orderOf_coe]

theorem pelem_one : PElem p (1 : G) := ⟨0, one_pow _⟩

theorem PElem.inv {x : G} (h : PElem p x) : PElem p x⁻¹ := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by rw [inv_pow, hn, inv_one]⟩

theorem PElem.mul {x y : G} (hx : PElem p x) (hy : PElem p y) (h : Commute x y) :
    PElem p (x*y) := by
  obtain ⟨m, hm⟩ := hx
  obtain ⟨n, hn⟩ := hy
  refine ⟨m+n, ?_⟩
  rw [h.mul_pow, pow_add, pow_mul, hm, one_pow, one_mul, Nat.mul_comm, pow_mul, hn, one_pow]

theorem PElem.mul_iff {x y : G} (hx : PElem p x) (h : Commute x y) :
    PElem p (x*y) ↔ PElem p y := by
  refine ⟨fun hxy => ?_, fun hy => hx.mul hy h⟩
  have hu := hx.inv.mul hxy ((Commute.refl x).mul_right h).inv_left
  rwa [inv_mul_cancel_left] at hu

theorem pelem_congr {x y : G} (h : ConjClasses.mk x = ConjClasses.mk y) :
    PElem p x ↔ PElem p y := by
  simp only [PElem, ← orderOf_dvd_iff_pow_eq_one, order_congr h]

theorem PElem.eq_one {x : G} [hp : Fact p.Prime] (h : PElem p x) (hr : ¬ p ∣ orderOf x) :
    x = 1 := by
  obtain ⟨n, hn⟩ := h
  have hc := ((hp.out.coprime_iff_not_dvd.mpr hr).pow_left n).symm
  exact orderOf_eq_one_iff.mp (hc.eq_one_of_dvd (orderOf_dvd_of_pow_eq_one hn))

variable [Finite G]
def fromCoeffs (v : G → R) : R[G] := by
  let _ := Fintype.ofFinite G
  exact ⟨Finsupp.equivFunOnFinite.symm v⟩

omit [Group G] in
@[simp] theorem coeff_fromCoeffs (v : G → R) (x : G) : (fromCoeffs v).coeff x = v x :=
  congrFun (Finsupp.equivFunOnFinite.apply_symm_apply v) x

def pSum (p : ℕ) (R G : Type*) [CommRing R] [Group G] [Finite G] : R[G] := by
  classical
  exact fromCoeffs (fun x => if PElem p x then 1 else 0)

theorem pSum_yes {x : G} (h : PElem p x) : (pSum p R G).coeff x = 1 := by
  classical
  rw [pSum, coeff_fromCoeffs, ite_eq_left h]

theorem pSum_no {x : G} (h : ¬ PElem p x) : (pSum p R G).coeff x = 0 := by
  classical
  rw [pSum, coeff_fromCoeffs, ite_eq_right h]

theorem pSum_central : Central (pSum p R G) := by
  apply central_of_coeff
  intro x y h
  classical
  rw [pSum, coeff_fromCoeffs, coeff_fromCoeffs, pelem_congr (p := p) h]

theorem pSum_mul {x y : G} (hx : PElem p x) (h : Commute x y) :
    (pSum p R G).coeff (x*y) = (pSum p R G).coeff y := by
  classical
  rw [pSum, coeff_fromCoeffs, coeff_fromCoeffs, hx.mul_iff h]

theorem cent_witness [Fact p.Prime] {x : G} (h : p ∣ centSize x) :
    ∃ z : G, PElem p z ∧ z ≠ 1 ∧ Commute z x := by
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p
    (G := Subgroup.centralizer ({x} : Set G)) h
  rw [← Subgroup.orderOf_coe] at hz
  refine ⟨z, ⟨1, by rw [pow_one, ← hz, pow_orderOf_eq_one]⟩, ?_,
    Subgroup.mem_centralizer_singleton_iff.mp z.property⟩
  exact fun he => (Fact.out : p.Prime).ne_one (hz.symm.trans (orderOf_eq_one_iff.mpr he))

variable {k : Type*} [Field k] [hp : Fact p.Prime] [CharP k p]

omit [Finite G] in
theorem conjugation_cancel [Fintype G] (f : G → k) (z : G) (hz : PElem p z) (hne : z ≠ 1)
    (hc : ∀ y, f (z*y*z⁻¹) = f y) (ht : ∀ y, Commute z y → f (z*y) = f y) :
    ∑ y, f y = 0 := by
  classical
  obtain ⟨n, hn⟩ := hz
  let σ := MulAut.toPerm G (MulAut.conj z)
  have hσ : σ ^ (p^n) = 1 := by
    rw [show σ = MulAut.toPerm G (MulAut.conj z) from rfl, ← map_pow, ← map_pow, hn,
      map_one, map_one]
  let τ := MulAction.toPermHom G G z
  have hτ : τ ^ (p^n) = 1 := by unfold τ; rw [← map_pow, hn, map_one]
  let w (y : G) := if σ y = y then f y else 0
  have hw (y : G) : w (τ y) = w y := by
    have he (a : G) : σ a = a ↔ Commute z a := mul_inv_eq_iff_eq_mul
    have he' : Commute z (z*y) ↔ Commute z y := by
      change z * (z*y) = z*y*z ↔ z*y = y*z
      rw [mul_assoc z y z, mul_right_inj]
    change (if σ (z*y) = z*y then f (z*y) else 0) = _
    simp only [w, he, he']
    split
    · exact ht _ (by assumption)
    · rfl
  rw [perm_sum_fixed σ hσ f hc, perm_sum_fixed τ hτ w hw]
  refine Finset.sum_eq_zero fun y _ => ite_eq_right fun h => hne ?_
  exact mul_right_cancel (show z * y = 1 * y by rw [one_mul]; exact h)

theorem pSum_square_support (x : G) (h : p ∣ centSize x) :
    ((pSum p k G)^2).coeff x = 0 := by
  let _ := Fintype.ofFinite G
  obtain ⟨z, hz, hne, hc⟩ := cent_witness h
  rw [sq, coeff_mul_apply_left, Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
  refine conjugation_cancel _ z hz hne (fun y => ?_) (fun y hy => ?_)
  · have he (u : G) : (pSum p k G).coeff (z*u*z⁻¹) = (pSum p k G).coeff u :=
      pSum_central.coeff (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨z,rfl⟩)).symm
    have h' : (z*y*z⁻¹)⁻¹ * x = z * (y⁻¹*x) * z⁻¹ := by
      rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc, mul_assoc, mul_assoc, mul_assoc, hc.inv_left.eq]
    rw [h', he, he]
  · rw [pSum_mul hz hy, mul_inv_rev, hy.inv_left.inv_right.symm.eq, mul_assoc,
      pSum_mul hz.inv (hy.inv_right.mul_right hc).inv_left]

theorem pSum_square : ∃ a, transfer a = (pSum p k G)^2 :=
  mem_higman (pSum_central.pow _) pSum_square_support

end

/-!
## A single detector for projective simple modules

Write C for the sum of all p-elements, including the identity. The square
of C lies in the image of transfer and so kills every nonprojective simple.
If d is any transfer element, a sufficiently high p-power of d annihilates
C-1. Hence C acts as the identity on every projective simple.
-/

universe u
variable {R G : Type*} [CommRing R] [Group G]

def atOne : R[G] →ₗ[R] R := (LinearMap.proj (1 : G)).comp coordinates

theorem atOne_cyclic (a b : R[G]) : atOne (a*b) = atOne (b*a) := by
  classical
  refine cyclic_of_basis _ (fun x y => ?_) _ _
  change (of R G _).coeff 1 = (of R G _).coeff 1
  simp only [of_apply, coeff_single, Finsupp.single_apply, @eq_comm G 1, mul_eq_one_comm]

def pairing (d : R[G]) : R[G] →ₗ[R] R := atOne.comp (LinearMap.mulLeft R d)

theorem pairing_cyclic {d : R[G]} (hd : Central d) (a b : R[G]) :
    pairing d (a*b) = pairing d (b*a) := by
  change atOne (d * (a*b)) = atOne (d * (b*a))
  rw [← mul_assoc, hd a, mul_assoc, atOne_cyclic, mul_assoc]

theorem pairing_of (d : R[G]) (x : G) : pairing d (of R G x) = d.coeff x⁻¹ := by
  change (d * of R G x).coeff 1 = _
  rw [of_apply, coeff_mul_single_apply, one_mul, mul_one]

variable {k : Type*} [Field k] {p : ℕ} [hp : Fact p.Prime] [Finite G]

theorem pSum_regular {x : G} (hx : ¬ p ∣ orderOf x) :
    (pSum p k G - 1).coeff x = 0 := by
  classical
  rw [coeff_sub, _root_.sub_apply, sub_eq_zero]
  by_cases h : PElem p x
  · rw [pSum_yes h, h.eq_one hx, coeff_one_one]
  rw [pSum_no h, one_def, coeff_single, Finsupp.single_apply, ite_eq_right]
  exact fun he => h (he ▸ pelem_one)

variable [CharP k p]

omit [Finite G] in
/-- After a large p-power, a cyclic functional only sees regular group elements. -/
theorem cyclic_power_zero {s : ℕ} (hs : Extracts p G s) (f : k[G] →ₗ[k] k)
    (hf : ∀ a b, f (a*b) = f (b*a)) (hz : ∀ x, ¬ p ∣ orderOf x → f (of k G x) = 0)
    (a : k[G]) : f (a ^ (p^s)) = 0 := by
  let F := cyclicPower (p := p) f hf s
  induction a using MonoidAlgebra.induction_on with
  | add a b ha hb =>
    exact (map_add F a b).trans (by rw [show F a = 0 from ha, show F b = 0 from hb, add_zero])
  | smul r a ha => rw [smul_pow, map_smul, ha, smul_zero]
  | of x => rw [← map_pow]; exact hz _ (hs.regular x)

variable {d : k[G]}

omit [Finite G] in
theorem singular_mul_pow {s : ℕ} (hs : Extracts p G s) (hd : Central d)
    (hz : ∀ {y}, ¬ p ∣ orderOf y → d.coeff y = 0) {a : k[G]} (ha : Central a)
    {x : G} (hx : ¬ p ∣ orderOf x) : (d * a ^ (p^s)).coeff x = 0 := by
  have h := cyclic_power_zero hs (pairing d) (pairing_cyclic hd)
    (fun y hy => by rw [pairing_of]; exact hz (by rwa [orderOf_inv])) (a * of k G x⁻¹)
  rw [(show Commute a (of k G x⁻¹) from ha _).mul_pow, ← map_pow (of k G),
    hs.fixes _ (by rwa [orderOf_inv])] at h
  change atOne (d * (a ^ (p^s) * of k G x⁻¹)) = 0 at h
  rw [← mul_assoc] at h
  simpa only [pairing_of, inv_inv] using
    (show pairing (d * a ^ (p^s)) (of k G x⁻¹) = 0 from h)

theorem transfer_power (a : R[G]) {n : ℕ} (hn : n ≠ 0) : ∃ b, transfer b = transfer a ^ n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact ⟨transfer a ^ m * a, by rw [transfer_mul ((transfer_central a).pow _), pow_succ]⟩

theorem singular_mul_transfer {s : ℕ} (hs : Extracts p G s) (hd : Central d)
    (hz : ∀ {y}, ¬ p ∣ orderOf y → d.coeff y = 0) (a : k[G]) :
    d * (transfer a) ^ (p^s) = 0 := by
  ext x
  change (d * (transfer a) ^ (p^s)).coeff x = 0
  by_cases h : p ∣ centSize x
  · obtain ⟨b, hb⟩ := transfer_power a (pow_pos hp.out.pos s).ne'
    rw [← hb, ← transfer_mul hd]
    exact transfer_support _ _ h
  exact singular_mul_pow hs hd hz (transfer_central a)
    (fun hx => h (hx.trans (order_dvd_cent (Commute.refl _))))

section Simple
variable {k G : Type u} [Field k] [Group G] [Finite G] [IsAlgClosed k] [CharP k p]

theorem projective_regular (X : SimpleClass k G) (h : X ∈ ProjectiveClasses k G)
    {z : k[G]} (hc : Central z) (hz : ∀ {y}, ¬ p ∣ orderOf y → (z - 1).coeff y = 0) :
    act X z = 1 := by
  obtain ⟨s, _, hs⟩ := exists_extracts p G 0
  obtain ⟨a, ha⟩ := transfer_of_projective X h
  have he := congrArg (act X) (singular_mul_transfer hs (hc.sub central_one) hz a)
  rw [map_mul, map_pow, ha, one_pow, mul_one, map_sub, map_one, map_zero, sub_eq_zero] at he
  exact he

theorem pSum_projective (X : SimpleClass k G) (h : X ∈ ProjectiveClasses k G) :
    act X (pSum p k G) = 1 :=
  projective_regular X h pSum_central pSum_regular

theorem pSum_nonprojective (X : SimpleClass k G) (h : X ∉ ProjectiveClasses k G) :
    act X (pSum p k G ^ 2) = 0 := by
  obtain ⟨a, ha⟩ := pSum_square (p := p) (k := k) (G := G)
  rw [← ha, transfer_on_nonprojective X h]

theorem pSum_detects (X : SimpleClass k G) :
    X ∈ ProjectiveClasses k G ↔ act X (pSum p k G ^ 2) = 1 := by
  constructor
  · intro h; rw [map_pow, pSum_projective X h, one_pow]
  · obtain ⟨a, ha⟩ := pSum_square (p := p) (k := k) (G := G)
    rw [← ha]; exact projective_of_transfer X a

end Simple

end AWC
