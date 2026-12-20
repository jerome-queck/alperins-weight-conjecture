-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.Inertia
public import AWC.PrimitivePolynomial

/-! # A lift with all its functions represented by polynomials of controlled degree -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Polynomial Function
variable {K S Γ : Type*} [Field K] [Field S] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ}

variable {L T : Type*} [Field L] [Field T] [Algebra K L] [Algebra S T]
    {w : Valuation L Γ} {r : Reduction v S} {s : Reduction w T}

section
namespace Prolongation
variable (P : Prolongation r s)

def inclusion : v.valuationSubring →+* w.valuationSubring :=
  ((algebraMap K L).comp v.valuationSubring.subtype).codRestrict w.valuationSubring.toSubring
    fun a => by
      change w (algebraMap K L a.val) ≤ 1
      rw [P.over]
      exact a.property

theorem incl_res : s.hom.comp P.inclusion = (algebraMap S T).comp r.hom :=
  RingHom.ext fun a => P.restrict _ a.property

theorem incl_val : w.valuationSubring.subtype.comp P.inclusion =
    (algebraMap K L).comp v.valuationSubring.subtype := rfl

theorem eval_res (f : (v.valuationSubring)[X]) (z : w.valuationSubring) :
    s.hom ((f.map P.inclusion).eval z) = aeval (s.hom z) (f.map r.hom) := by
  rw [← eval_map_apply,← eval_map_algebraMap,map_map,map_map,P.incl_res]

theorem eval_val (f : (v.valuationSubring)[X]) (z : w.valuationSubring) :
    w.valuationSubring.subtype ((f.map P.inclusion).eval z) =
      aeval z.val (f.map v.valuationSubring.subtype) := by
  rw [← eval_map_apply,← eval_map_algebraMap,map_map,map_map,P.incl_val]
  rfl

include P in
theorem lift_equation [IsAlgClosed L] {f : S[X]} (hf : f.Monic) {a : T} (ha : aeval a f = 0) :
    ∃ (g : K[X]) (x : w.valuationSubring), g.Monic ∧ g.natDegree = f.natDegree ∧
      s.hom x = a ∧ aeval x.val g = 0 := by
  obtain ⟨q,hq,hd,hm⟩ := r.lift_monic hf
  have hr : ((q.map P.inclusion).map s.hom).IsRoot a := by
    rw [map_map,P.incl_res,← map_map,hq,IsRoot.def,eval_map_algebraMap]; exact ha
  obtain ⟨x,hx,hx'⟩ := s.lift_root (hm.map P.inclusion) hr
  refine ⟨q.map v.valuationSubring.subtype,x,hm.map _,
    (hm.natDegree_map _).trans hd,hx',?_⟩
  rw [← P.eval_val,show (q.map P.inclusion).eval x = 0 from hx,map_zero]

def Short (S : Type*) [Field S] [Algebra S T] (a : T) (n : ℕ) : Prop :=
  ∀ f : S[X], f ≠ 0 → f.natDegree ≤ n → aeval a f ≠ 0

include P in
theorem representative [IsAlgClosed L] (a : T) :
    ∃ x : w.valuationSubring, s.hom x = a ∧ ∀ g : K[X], aeval x.val g ≠ 0 →
      ∃ q : K[X], aeval x.val q = aeval x.val g ∧ Short S a q.natDegree := by
  by_cases he : IsAlgebraic S a
  · obtain ⟨f,x,hf,hd,hx,hz⟩ := P.lift_equation (minpoly.monic he.isIntegral) (minpoly.aeval S a)
    refine ⟨x,hx,fun g hg => ?_⟩
    have hm : aeval x.val (g%f) = aeval x.val g := by
      simpa only [map_add,map_mul,hz,zero_mul,add_zero] using
        congrArg (aeval x.val) (EuclideanDomain.mod_add_div g f)
    have hn : g%f ≠ 0 := fun e => hg (hm.symm.trans (by rw [e,map_zero]))
    refine ⟨_,hm,fun q hq hle h₀ => ?_⟩
    have hh := natDegree_lt_natDegree hn (degree_mod_lt g hf.ne_zero)
    rw [hd] at hh
    exact hh.not_ge ((natDegree_le_of_dvd (minpoly.dvd S a h₀) hq).trans hle)
  obtain ⟨x,hx⟩ := s.hom_surjective a
  exact ⟨x,hx,fun g _ => ⟨g,rfl,fun q hq _ h₀ => he ⟨q,hq,h₀⟩⟩⟩

end Prolongation

end

/-! ## Factoring a scalar and a unit of specified residue -/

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
