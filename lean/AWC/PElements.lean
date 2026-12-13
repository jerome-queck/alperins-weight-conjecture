module

public import AWC.HigmanIdeal

/-!
# The sum of all p-elements

Its square belongs to the Higman ideal. For a group element x with centralizer
order divisible by p choose an element z of order p in that centralizer.
Conjugation by z reduces the coefficient of x to the commuting terms.
Translation by z cancels those remaining terms.
-/

@[expose] public section
noncomputable section
namespace AWC
open scoped MonoidAlgebra
open MonoidAlgebra

variable {p : ℕ} {G R : Type*} [Group G] [CommRing R]

def PElem (p : ℕ) (x : G) : Prop := ∃ n : ℕ, x ^ (p^n) = 1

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

end AWC
