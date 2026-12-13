module

public import AWC.PElements

/-!
# A single detector for projective simple modules

Write C for the sum of all p-elements, including the identity. The square
of C lies in the image of transfer and so kills every nonprojective simple.
If d is any transfer element, a sufficiently high p-power of d annihilates
C-1. Hence C acts as the identity on every projective simple.
-/

@[expose] public section
noncomputable section
namespace AWC
open scoped MonoidAlgebra
open MonoidAlgebra
universe u
variable {R G : Type*} [CommRing R] [Group G]

def atOne : R[G] →ₗ[R] R := (LinearMap.proj (1 : G)).comp coordinates

theorem atOne_cyclic (a b : R[G]) : atOne (a*b) = atOne (b*a) := by
  classical
  refine cyclic_of_basis _ (fun x y => ?_) _ _
  change (of R G _).coeff 1 = (of R G _).coeff 1
  rw [of_apply, of_apply, coeff_single, coeff_single, Finsupp.single_apply,
    Finsupp.single_apply, mul_eq_one_comm]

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
  rw [coeff_sub, Finsupp.sub_apply, sub_eq_zero]
  by_cases h : PElem p x
  · rw [pSum_yes h, h.eq_one hx, coeff_one_one]
  rw [pSum_no h, one_def, coeff_single, Finsupp.single_apply, ite_eq_right]
  exact fun he => h (he ▸ pelem_one)

variable [CharP k p]

theorem singular_power {s : ℕ} (hs : Extracts p G s) (a : k[G]) :
    pairing (pSum p k G - 1) (a ^ (p^s)) = 0 := by
  let f := pairing (pSum p k G - 1)
  let F := cyclicPower (p := p) f.toAddMonoidHom
    (pairing_cyclic (pSum_central.sub central_one)) s
  induction a using on_basis with
  | z => exact map_zero F
  | add a b ha hb => exact (map_add F a b).trans (by rw [show F a = 0 from ha,
      show F b = 0 from hb, add_zero])
  | smul r a ha => rw [smul_pow, map_smul, ha, smul_zero]
  | basis x =>
    rw [← map_pow, pairing_of]
    exact pSum_regular (by rw [orderOf_inv]; exact hs.regular x)

theorem transfer_power (a : R[G]) {n : ℕ} (hn : n ≠ 0) : ∃ b, transfer b = transfer a ^ n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact ⟨transfer a ^ m * a, by rw [transfer_mul ((transfer_central a).pow _), pow_succ]⟩

theorem detector_identity {s : ℕ} (hs : Extracts p G s) (a : k[G]) :
    (pSum p k G - 1) * (transfer a) ^ (p^s) = 0 := by
  obtain ⟨b, hb⟩ := transfer_power a (pow_pos hp.out.pos s).ne'
  ext x
  change ((pSum p k G - 1) * (transfer a) ^ (p^s)).coeff x = 0
  by_cases h : p ∣ centSize x
  · rw [← hb, ← transfer_mul (pSum_central.sub central_one)]
    exact transfer_support _ _ h
  have hx : ¬ p ∣ orderOf x⁻¹ := by
    rw [orderOf_inv]
    exact fun hd => h (hd.trans (order_dvd_cent (Commute.refl _)))
  have he := singular_power hs (transfer a * of k G x⁻¹)
  have hc : Commute (transfer a) (of k G x⁻¹) := transfer_central a _
  rw [hc.mul_pow, ← map_pow (of k G), hs.fixes _ hx] at he
  change ((pSum p k G - 1) * (transfer a ^ (p^s) * of k G x⁻¹)).coeff 1 = 0 at he
  rw [← mul_assoc, of_apply, coeff_mul_single_apply, inv_inv, one_mul, mul_one] at he
  exact he

section Simple
variable {k G : Type u} [Field k] [Group G] [Finite G] [IsAlgClosed k] [CharP k p]

theorem pSum_projective (X : SimpleClass k G) (h : X ∈ ProjectiveClasses k G) :
    act X (pSum p k G) = 1 := by
  obtain ⟨s, _, hs⟩ := exists_extracts p G 0
  obtain ⟨a, ha⟩ := transfer_of_projective X h
  have he := congrArg (act X) (detector_identity hs a)
  rw [map_mul, map_pow, ha, one_pow, mul_one, map_sub, map_one, map_zero, sub_eq_zero] at he
  exact he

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
