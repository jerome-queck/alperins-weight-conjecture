import CyclicLocal
import Block.Local
import AWC.Detector

noncomputable section
open Subgroup Function MonoidAlgebra
open scoped MonoidAlgebra
namespace AWC.Cyclic.Over
open AWC.Block
universe u
variable {G H A k : Type u} [Group G] [Group H] [Group A] [Field k] {p : ℕ}
variable (e : Over G H A)

theorem local_push (Q : Subgroup G) (b : k[G]) :
    push (e.onLocal Q) (atSubgroup Q b) = atSubgroup (Q.map e.inc) (push e.inc b) := by
  induction b using MonoidAlgebra.induction_on with
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | smul r a ha => rw [map_smul,map_smul,map_smul,map_smul,ha]
  | of x =>
    rw [push_of]
    by_cases hx : x ∈ N Q
    · rw [atSubgroup_mem _ hx, atSubgroup_mem _ ((e.normalizes Q x).mpr hx),push_of]
      rfl
    · rw [atSubgroup_out _ hx, atSubgroup_out _ (mt (e.normalizes Q x).mp hx),map_zero]

theorem pSum_push [Finite A] [Finite G] [Finite H] [Fact p.Prime] (hp : ¬ p ∣ Nat.card A) :
    push e.inc (pSum p k G) = pSum p k H := by
  classical
  ext y
  change Finsupp.mapDomain e.inc (pSum p k G).coeff y = _
  by_cases h : y ∈ Set.range e.inc
  · obtain ⟨x,rfl⟩ := h
    have hiff : PElem p (e.inc x) ↔ PElem p x := by
      simp only [PElem, ← map_pow, ← map_one e.inc, e.inj.eq_iff]
    rw [Finsupp.mapDomain_apply_of_injective e.inj]
    simp only [pSum,coeff_fromCoeffs,hiff]
  · rw [Finsupp.mapDomain_of_notMem_range _ _ h]
    symm
    apply pSum_no
    rintro ⟨n,hn⟩
    apply h
    change y ∈ e.inc.range
    rw [e.exact, MonoidHom.mem_ker, ← orderOf_eq_one_iff]
    exact Nat.eq_one_of_dvd_coprimes
      (((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hp).pow_left n)
      (orderOf_dvd_iff_pow_eq_one.mpr (by rw [← map_pow,hn,map_one]))
      (orderOf_dvd_natCard _)

variable [Finite G] [Finite H] [IsAlgClosed k]
def Above (X : SimpleClass k G) (Y : SimpleClass k H) : Prop :=
  ∃ f : M X →ₗ[k] M Y, f ≠ 0 ∧ ∀ g : G, ∀ v : M X,
    f (act X (of k G g) v) = act Y (of k H (e.inc g)) (f v)

theorem selection {X : SimpleClass k G} {Y : SimpleClass k H} (h : e.Above X Y)
    {b : k[G]} (hc : Central b) (hd : Central (push e.inc b)) :
    Selected b X ↔ Selected (push e.inc b) Y := by
  obtain ⟨f,hf,ht⟩ := h
  obtain ⟨r,hr⟩ := Ordinary.central_scalar X hc
  obtain ⟨s,hs⟩ := Ordinary.central_scalar Y hd
  have he (a : k[G]) (v : M X) : f (act X a v) = act Y (push e.inc a) (f v) := by
    induction a using MonoidAlgebra.induction_on with
    | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
    | smul c a ha => simp only [map_smul,LinearMap.smul_apply,ha]
    | of x => rw [push_of]; exact ht x v
  obtain ⟨v,hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra! hzero
    exact hf (LinearMap.ext hzero)
  have heq := he b v
  rw [hr,hs,LinearMap.smul_apply,LinearMap.smul_apply,one_apply_eq_self,
    one_apply_eq_self,map_smul] at heq
  have hrs := smul_left_injective k hv heq
  unfold Selected
  rw [hr,hs,hrs]
  constructor
  · intro hx
    have h1 : s = 1 := smul_left_injective k (one_ne_zero : (1 : Module.End k (M X)) ≠ 0)
      (hx.trans (one_smul k _).symm)
    rw [h1,one_smul]
  · intro hx
    have h1 : s = 1 := smul_left_injective k (one_ne_zero : (1 : Module.End k (M Y)) ≠ 0)
      (hx.trans (one_smul k _).symm)
    rw [h1,one_smul]

theorem projective [Finite A] [Fact p.Prime] [CharP k p] (hp : ¬ p ∣ Nat.card A)
    {X : SimpleClass k G} {Y : SimpleClass k H} (h : e.Above X Y) :
    X ∈ ProjectiveClasses k G ↔ Y ∈ ProjectiveClasses k H := by
  have hsum := e.pSum_push (k := k) hp
  have ht : Central (push e.inc (pSum p k G ^ 2)) := by
    rw [map_pow,hsum]
    exact pSum_central.pow _
  have hs := e.selection h (pSum_central.pow _) ht
  rw [map_pow,hsum] at hs
  rw [pSum_detects (p := p),pSum_detects (p := p)]
  exact hs
end AWC.Cyclic.Over
