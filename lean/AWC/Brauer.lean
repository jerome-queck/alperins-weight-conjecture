module

public import AWC.Trace
public import AWC.Classes

/-!
# Brauer's counting theorem

The trace matrix with rows the distinct simple modules and columns the
p-regular conjugacy classes is invertible in characteristic p. The proof
uses only the radical of the group algebra and cyclic sums.
-/

@[expose] public section
noncomputable section
namespace AWC
open scoped MonoidAlgebra
open MonoidAlgebra
universe u
variable {p : ℕ} [hp : Fact p.Prime] {k G : Type u} [Field k] [CharP k p] [Group G] [Finite G]

def liftRegular (p : ℕ) : (Regular p G → k) →ₗ[k] k[G] :=
  extend (fun c => of k G (rep c.val))

def table (p : ℕ) : (Regular p G → k) →ₗ[k] (SimpleClass k G → k) :=
  traces.comp (liftRegular p)

theorem traces_regular {s : ℕ} (hs : Extracts p G s) (x : G) :
    traces (of k G x) = traces (of k G (x ^ (p^s))) := by
  funext X
  apply iterateFrobenius_inj k p s
  have he (y : G) : traces (of k G y) X ^ (p^s) = traces (of k G (y ^ (p^s))) X := by
    rw [map_pow, traces_pow, Pi.pow_apply]
  rw [iterateFrobenius_def, iterateFrobenius_def, he, he, hs.fixes _ (hs.regular x)]

variable [IsAlgClosed k]

theorem table_surjective : Function.Surjective (table (k := k) (G := G) p) := by
  intro t
  obtain ⟨a, rfl⟩ := traces_surjective t
  obtain ⟨s, _, hs⟩ := exists_extracts p G 0
  change traces a ∈ LinearMap.range (table p)
  induction a using on_basis with
  | z => rw [map_zero]; exact Submodule.zero_mem _
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul r a ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha
  | basis x =>
    let i := regularMk _ (hs.regular x)
    refine ⟨basisVec k i, ?_⟩
    rw [table, LinearMap.comp_apply, liftRegular, extend_basisVec, traces_regular hs x]
    exact congr_of_cyclic traces traces_cyclic (mk_rep i.val)

def classCoord (C : ConjClasses G) : k[G] →ₗ[k] k :=
  (LinearMap.proj C).comp classes

omit [IsAlgClosed k] in
theorem classCoord_cyclic (C : ConjClasses G) (a b : k[G]) :
    classCoord C (a*b) = classCoord C (b*a) := congrFun (classes_cyclic a b) C

omit [IsAlgClosed k] in
theorem liftRegular_power {s : ℕ} (hs : Extracts p G s) (v : Regular p G → k) (i : Regular p G) :
    classCoord i.val ((liftRegular p v) ^ (p^s)) = v i ^ (p^s) := by
  let _ := Fintype.ofFinite (Regular p G)
  rw [liftRegular, extend_apply]
  change (classCoord i.val).toAddMonoidHom _ = _
  rw [cyclic_pow_sum (p := p) (classCoord (k := k) i.val).toAddMonoidHom (classCoord_cyclic i.val) _ s]
  have he (j : Regular p G) :
      classCoord i.val ((v j • of k G (rep j.val)) ^ (p^s)) =
        (v j ^ (p^s)) * basisVec k j.val i.val := by
    rw [smul_pow, ← map_pow, hs.fixes _ j.property, map_smul, smul_eq_mul]
    change _ * classes _ _ = _
    rw [classes_of, mk_rep]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · exact (he i).trans (by rw [basisVec_self, mul_one])
  · intro j _ hji
    exact (he j).trans (by rw [basisVec_ne (mt Subtype.ext (Ne.symm hji)), mul_zero])

theorem table_injective : Function.Injective (table (k := k) (G := G) p) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  obtain ⟨n, hn⟩ := radical_nilpotence k G
  obtain ⟨s, hs, he⟩ := exists_extracts p G n
  have hb : n ≤ p^s := hs.trans (Nat.lt_pow_self hp.out.one_lt).le
  ext i
  apply iterateFrobenius_inj k p s
  rw [iterateFrobenius_def, Pi.zero_apply, map_zero, ← liftRegular_power he]
  exact high_power_vanish (classCoord i.val).toAddMonoidHom (classCoord_cyclic i.val) hb hn
    (a := liftRegular p v) hv

def traceEquiv (p : ℕ) [Fact p.Prime] [CharP k p] :
    (Regular p G → k) ≃ₗ[k] (SimpleClass k G → k) :=
  LinearEquiv.ofBijective (table p) ⟨table_injective, table_surjective⟩

/-- Brauer's counting theorem, for any splitting field supplied as an
algebraically closed field of characteristic p. -/
theorem brauer (p : ℕ) [Fact p.Prime] (k G : Type u) [Field k] [CharP k p] [IsAlgClosed k]
    [Group G] [Finite G] : l k G = Nat.card (Regular p G) := by
  let _ := Fintype.ofFinite (Regular p G)
  let _ := Fintype.ofFinite (SimpleClass k G)
  have h := (traceEquiv (k := k) (G := G) p).finrank_eq
  rw [Module.finrank_pi, Module.finrank_pi] at h
  rw [l, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, h]

end AWC
