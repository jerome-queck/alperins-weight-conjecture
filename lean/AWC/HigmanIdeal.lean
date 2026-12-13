module

public import AWC.Transfer
public import AWC.Brauer
public import AWC.Projective

/-!
# The Higman ideal

Transfer detects only the classes with centralizer of order prime to p.
On such classes taking a sufficiently large p-power on representatives
does not fuse any new classes. This lets the transfer factor through the
joint trace. Its image acts precisely on the projective simple modules.
-/

@[expose] public section
noncomputable section
namespace AWC
open scoped MonoidAlgebra
open MonoidAlgebra
universe u
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
theorem order_dvd_cent {x y : G} (h : Commute x y) : orderOf x ∣ centSize y := by
  rw [← Nat.card_zpowers]
  exact Subgroup.card_dvd_of_le (Subgroup.zpowers_le.mpr
    (Subgroup.mem_centralizer_singleton_iff.mpr h))

theorem classes_transfer {R : Type*} [CommRing R] (a b : R[G]) :
    classes (transfer a * b) = classes (a * transfer b) := by
  let _ := Fintype.ofFinite G
  rw [transfer_apply, transfer_apply, Finset.sum_mul, Finset.mul_sum, map_sum, map_sum]
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g => ?_
  rw [Equiv.inv_apply, inv_inv]
  simp only [mul_assoc]
  rw [classes_cyclic, mul_assoc, mul_assoc]

variable {p : ℕ} [hp : Fact p.Prime] {k : Type*} [Field k] [CharP k p]

omit hp in
theorem transfer_support (a : k[G]) (x : G) (h : p ∣ centSize x) :
    (transfer a).coeff x = 0 := by
  rw [transfer_coeff, (CharP.cast_eq_zero_iff k p _).mpr h, zero_mul]

omit hp in
theorem mem_higman {d : k[G]} (hc : Central d)
    (hs : ∀ x : G, p ∣ centSize x → d.coeff x = 0) : ∃ a, transfer a = d := by
  let f (i : ConjClasses G) := d.coeff (rep i) / (centSize (rep i) : k)
  refine ⟨liftClasses f, ?_⟩
  ext x
  rw [transfer_coeff, classes_lift]
  dsimp only [f]
  rw [hc.coeff (mk_rep _), centSize_eq (mk_rep _)]
  by_cases h : p ∣ centSize x
  · rw [hs x h, zero_div, mul_zero]
  exact mul_div_cancel₀ _ ((CharP.cast_eq_zero_iff k p _).not.mpr h)

theorem good_class_power {k G : Type u} [Field k] [Group G] [Finite G] [CharP k p] {x : G} (hx : ¬ p ∣ centSize x) {s : ℕ} (hs : Extracts p G s)
    (a : k[G]) : classCoord (ConjClasses.mk x) (a ^ (p^s)) =
      iterateFrobenius k p s (classCoord (ConjClasses.mk x) a) := by
  let f := classCoord (k := k) (ConjClasses.mk x)
  let F := cyclicPower (p := p) f.toAddMonoidHom (classCoord_cyclic _) s
  induction a using on_basis with
  | z => change F 0 = _; rw [map_zero, map_zero, map_zero]
  | add a b ha hb =>
    change F (a+b) = _
    rw [map_add, map_add, map_add]
    exact congrArg₂ (· + ·) ha hb
  | smul r a ha =>
    rw [smul_pow, map_smul, map_smul, ha, smul_eq_mul, smul_eq_mul,
      map_mul (iterateFrobenius k p s), iterateFrobenius_def _ _ r]
  | basis y =>
    rw [← map_pow]
    change classes _ _ = iterateFrobenius k p s (classes _ _)
    rw [classes_of, classes_of]
    by_cases h : ConjClasses.mk x = ConjClasses.mk y
    · have hy : ¬ p ∣ orderOf y := by
        rw [← order_congr h]; exact fun hd => hx (hd.trans (order_dvd_cent (Commute.refl _)))
      rw [hs.fixes _ hy, h, basisVec_self, map_one]
    · have h' : ConjClasses.mk x ≠ ConjClasses.mk (y ^ (p^s)) := by
        intro he
        have hy : ¬ p ∣ orderOf y := by
          rw [centSize_eq he] at hx
          exact fun hd => hx (hd.trans (order_dvd_cent (Commute.self_pow _ _)))
        rw [hs.fixes y hy] at he
        exact h he
      rw [basisVec_ne h', basisVec_ne h, map_zero]

section Simple
variable {k G : Type u} [Field k] [Group G] [Finite G]

theorem projective_iff (X : SimpleClass k G) :
    X ∈ ProjectiveClasses k G ↔ Module.Projective k[G] (M X) := by
  constructor
  · rintro ⟨S, hS, hP⟩
    obtain ⟨e⟩ := Irrep.moduleEquiv (S := S) (T := X.out) (hS.trans (Quotient.out_eq X).symm)
    exact Module.Projective.of_equiv' e
  · exact fun h => ⟨X.out, Quotient.out_eq X, h⟩

theorem transfer_action [Fintype G] (X : SimpleClass k G) (a : k[G]) (v : M X) :
    act X (transfer a) v =
      ∑ g : G, single g (1 : k) • (act X a) (single g⁻¹ (1 : k) • v) := by
  rw [transfer_apply, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun g _ => by rw [map_mul, map_mul]; rfl

theorem projective_of_transfer (X : SimpleClass k G) (a : k[G]) (h : act X (transfer a) = 1) :
    X ∈ ProjectiveClasses k G := by
  let _ := Fintype.ofFinite G
  rw [projective_iff, higman (k := k) (G := G)]
  exact ⟨act X a, fun v => by rw [← transfer_action, h]; rfl⟩

variable [IsAlgClosed k]

theorem transfer_of_projective (X : SimpleClass k G) (h : X ∈ ProjectiveClasses k G) :
    ∃ a : k[G], act X (transfer a) = 1 := by
  classical
  let _ := Fintype.ofFinite G
  rw [projective_iff, higman (k := k) (G := G)] at h
  obtain ⟨t, ht⟩ := h
  obtain ⟨a, ha⟩ := simultaneous_density (k := k) (G := G) (Pi.single X t)
  refine ⟨a, ?_⟩
  ext v
  rw [transfer_action, ha X, Pi.single_eq_same]
  exact ht v

theorem transfer_on_nonprojective (X : SimpleClass k G) (h : X ∉ ProjectiveClasses k G)
    (a : k[G]) : act X (transfer a) = 0 := by
  let e : Module.End k[G] (M X) :=
    { toFun := act X (transfer a)
      map_add' := map_add _
      map_smul' := fun b v => by
        simp only [act_apply, RingHom.id_apply, ← mul_smul, transfer_central a b] }
  obtain ⟨c, hc⟩ := schur X e
  change ∀ v, act X (transfer a) v = c • v at hc
  by_cases hz : c = 0
  · ext v; rw [hc, hz, zero_smul]; rfl
  exfalso
  apply h
  refine projective_of_transfer X (c⁻¹ • a) ?_
  ext v
  rw [map_smul, map_smul, LinearMap.smul_apply, hc, inv_smul_smul₀ hz]
  rfl

variable [CharP k p]

theorem transfer_kill (p : ℕ) [hp : Fact p.Prime] [CharP k p] {a : k[G]} (ha : traces a = 0) : transfer a = 0 := by
  obtain ⟨n, hn⟩ := radical_nilpotence k G
  obtain ⟨s, hs, he⟩ := exists_extracts p G n
  have hb : n ≤ p^s := hs.trans (Nat.lt_pow_self hp.out.one_lt).le
  ext x
  change (transfer a).coeff x = 0
  by_cases hx : p ∣ centSize x
  · exact transfer_support a x hx
  have h : classCoord (ConjClasses.mk x) (a ^ (p^s)) = 0 :=
    high_power_vanish (classCoord _).toAddMonoidHom (classCoord_cyclic _) hb hn ha
  rw [good_class_power hx he, ← map_zero (iterateFrobenius k p s), (iterateFrobenius_inj k p s).eq_iff] at h
  change classes a (ConjClasses.mk x) = 0 at h
  rw [transfer_coeff, h, mul_zero]

end Simple
end AWC
