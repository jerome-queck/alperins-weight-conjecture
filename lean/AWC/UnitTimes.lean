module

public import AWC.LiftEquation

/-! # Factoring a scalar and a unit of specified residue -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Polynomial Function
variable {K S Γ : Type*} [Field K] [Field S] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ}

variable {L T : Type*} [Field L] [Field T] [Algebra K L] [Algebra S T]
    {w : Valuation L Γ} {r : Reduction v S} {s : Reduction w T}

variable {H : Subfield T}

theorem Reduction.unit {u : L} (hu : w u ≤ 1) (hn : s.red u ≠ 0) : w u = 1 :=
  le_antisymm hu (not_lt.mp fun e => hn ((s.zero hu).mpr e))

theorem Reduction.div_unit (s : Reduction w T) {x y : L} (hx : w x ≤ 1) (hy : w y = 1) :
    s.red (x/y) = s.red x / s.red y := by
  have hn : s.red y ≠ 0 := fun e => hy.not_lt ((s.zero hy.le).mp e)
  have hy' : y ≠ 0 := w.ne_zero_iff.mp (hy.trans_ne one_ne_zero)
  apply (eq_div_iff hn).mpr
  rw [← s.mul (by rw [map_div₀,hy,div_one];exact hx) hy.le,div_mul_cancel₀ _ hy']

def UnitTimes (K : Type*) [Field K] [Algebra K L] (s : Reduction w T)
    (H : Subfield T) (x : L) : Prop :=
  ∃ (b : K) (u : L), w u = 1 ∧ s.red u ∈ H ∧ x = algebraMap K L b * u

theorem UnitTimes.div {x y : L} (hx : UnitTimes K s H x) (hy : UnitTimes K s H y) :
    UnitTimes K s H (x/y) := by
  obtain ⟨b,u,hu,hu',rfl⟩ := hx
  obtain ⟨c,z,hz,hz',rfl⟩ := hy
  refine ⟨b/c,u/z,by rw [map_div₀,hu,hz,div_one],?_,?_⟩
  · rw [s.div_unit hu.le hz]
    exact H.div_mem hu' hz'
  · rw [map_div₀,mul_div_mul_comm]

theorem eval_mem (hs : ∀ b : S, algebraMap S T b ∈ H) {a : T} (ha : a ∈ H)
    (g : S[X]) : aeval a g ∈ H := by
  rw [aeval_eq_sum_range]
  apply H.sum_mem
  intro i _
  rw [Algebra.smul_def]
  exact H.mul_mem (hs _) (H.pow_mem ha _)

namespace Prolongation
variable (P : Prolongation r s)
include P

theorem factor_eval (hs : ∀ b : S, algebraMap S T b ∈ H) {a : T} (ha : a ∈ H)
    {x : w.valuationSubring} (hx : s.hom x = a)
    {g : K[X]} (hg : g ≠ 0) (h : Short S a g.natDegree) : UnitTimes K s H (aeval x.val g) := by
  obtain ⟨b,f,_,he,hd,hn⟩ := r.normalize hg
  let u := (f.map P.inclusion).eval x
  have hr : s.red u.val = aeval a (f.map r.hom) :=
    (P.eval_res f x).trans (by rw [hx])
  refine ⟨b,u.val,Reduction.unit u.property (hr.trans_ne
    (h _ hn (natDegree_map_le.trans_eq hd))),hr.symm ▸ eval_mem hs ha _,?_⟩
  rw [he,map_mul,aeval_C,← P.eval_val]
  rfl

theorem factor_extension [IsAlgClosed L] (hs : ∀ b : S, algebraMap S T b ∈ H)
    {a : T} (ha : a ∈ H) :
    ∃ x : w.valuationSubring, s.hom x = a ∧
      ∀ z ∈ IntermediateField.adjoin K ({x.val} : Set L), z ≠ 0 → UnitTimes K s H z := by
  obtain ⟨x,hx,he⟩ := P.representative a
  have h (g : K[X]) (hg : aeval x.val g ≠ 0) : UnitTimes K s H (aeval x.val g) := by
    obtain ⟨q,hq,hshort⟩ := he g hg
    rw [← hq]
    exact P.factor_eval hs ha hx (fun e => hg (hq.symm.trans (by rw [e,map_zero]))) hshort
  refine ⟨x,hx,fun z hz hn => ?_⟩
  obtain ⟨f,g,rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K z).mp hz
  exact (h f (fun e => hn (by rw [e,zero_div]))).div (h g (fun e => hn (by rw [e,div_zero])))

end Prolongation
end AWC.Valued
