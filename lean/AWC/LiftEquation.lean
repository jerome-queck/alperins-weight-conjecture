module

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
end AWC.Valued
