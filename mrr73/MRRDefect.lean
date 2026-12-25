import MRRCharacters
import TauCeti.RepresentationTheory.GroupAlgebra.DefectGroup.Basic
noncomputable section
namespace AWC.Cyclic.Over
open Subgroup Function Block Block.Character TauCeti MonoidAlgebra
open scoped Classical MonoidAlgebra
universe u
variable {G k : Type u} [Group G] [Field k] [IsAlgClosed k] [Finite G]
  {p : ℕ} [hp : Fact p.Prime] [CharP k p] {b : k[G]}

theorem block_detector_nil (hb : IsBlock b) (X : SimpleClass k G) (hx : Selected b X)
    (h : X ∈ ProjectiveClasses k G) : IsNilpotent (detector p b) := by
  obtain ⟨n,hn⟩ := radical_nilpotence k G
  refine ⟨n,hn _ fun Y => ?_⟩
  obtain ⟨φ,hφ⟩ := scalarCharacter X
  obtain ⟨ψ,hψ⟩ := scalarCharacter Y
  let B := inCenter hb.central
  have hi : IsIdempotentElem (ψ B) := by
    rw [IsIdempotentElem,← map_mul,show B * B = B from Subtype.ext hb.idempotent.eq]
  rw [detector,map_mul,map_sub,map_one]
  rcases hi.eq_zero_or_one with hz | ho
  · have hy := hψ B
    rw [hz,zero_smul] at hy
    rw [show act Y b = 0 from hy,zero_mul]
  · have he := (isBlock_iff B).mp hb
    have eq : φ = ψ := he.algHom_ext ((selected_iff_scalar hφ B).mp hx) ho
    have hv := (hψ (inCenter (pSum_central (p := p)))).trans
      (by
        rw [← eq,show φ (inCenter (pSum_central (p := p))) = 1 from
          (selected_iff_scalar hφ _).mp (pSum_projective X h),one_smul] :
        ψ (inCenter (pSum_central (p := p))) • (1 : Module.End k (M Y)) = 1)
    rw [show act Y (pSum p k G) = 1 from hv,sub_self,mul_zero]

theorem projective_defect (hb : IsBlock b) (X : SimpleClass k G) (hx : Selected b X) :
    X ∈ ProjectiveClasses k G ↔ IsDefectGroup k p b ⊥ := by
  rw [isDefectGroup_iff]
  constructor
  · intro h
    refine ⟨IsPGroup.of_card (n := 0) (by simp),?_,fun Q hQ hne _ => ?_⟩
    · intro hz
      apply hb.nonzero
      ext g
      let c : C (⊥ : Subgroup G) := ⟨g,by rw [C_bot]; trivial⟩
      exact (coeff_brauerProjection ⊥ b c).symm.trans (by rw [hz]; rfl)
    by_contra hq
    obtain ⟨n,hn⟩ := block_detector_nil (p := p) hb X hx h
    obtain ⟨s,hs⟩ := pow_unbounded_of_one_lt (max 2 n) hp.out.one_lt
    have hd := detector_central (p := p) hb.central
    have hm (r : ℕ) : mark Q (C Q) (detector p b ^ (r+1)) =
        mark Q (C Q) (detector p b) ^ (r+1) := by
      induction r with
      | zero => simp
      | succ r ih => rw [pow_succ _ (r+1),mark_mul hQ le_rfl (hd.pow _) hd,ih,← pow_succ]
    have hz := hm (p^s-1)
    rw [Nat.sub_add_cancel (pow_pos hp.out.pos s),pow_eq_zero_of_le ((le_max_right 2 n).trans hs.le) hn,
      mark_detector_pow hQ hq le_rfl (centralizer_le_normalizer _) hb.central hb.idempotent
        ((le_max_left 2 n).trans hs.le)] at hz
    apply hne
    ext c
    rw [coeff_brauerProjection]
    have hc := congrArg (fun a : k[C Q] => a.coeff c) hz
    rw [mark_coeff,mark_coeff,ite_eq_left c.property,ite_eq_left c.property] at hc
    exact hc.symm
  · rintro ⟨_,_,h⟩
    suffices ∀ x : G, p ∣ centSize x → b.coeff x = 0 by
      obtain ⟨a,ha⟩ := mem_higman hb.central this
      exact projective_of_transfer X a (by rw [ha]; exact hx)
    intro x hd
    obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' (G := Z x) p hd
    let Q := zpowers g.val
    have hcard : Nat.card Q = p := (Nat.card_zpowers g.val).trans
      ((orderOf_injective (Z x).subtype (Z x).subtype_injective g).trans hg)
    have hq : IsPGroup p Q := IsPGroup.of_card (n := 1) (by rw [hcard,pow_one])
    have hz : brauerProjection Q b = 0 := by
      by_contra hn
      exact hp.out.ne_one (hcard.symm.trans (card_eq_one.mpr (h Q hq hn bot_le)))
    let c : C Q := ⟨x,by
      rw [C_zpowers,mem_centralizer_singleton_iff]
      exact (mem_centralizer_singleton_iff.mp g.property).symm⟩
    exact (coeff_brauerProjection Q b c).symm.trans (by rw [hz]; rfl)
end AWC.Cyclic.Over

namespace AWC.Cyclic.Over
open Subgroup Function Block Block.Character TauCeti
open scoped Classical MonoidAlgebra
universe v
variable {G H A k F : Type v} [Group G] [Group H] [Group A] [Field k] [Field F]
  [CharZero F] [IsAlgClosed k] [IsAlgClosed F] [Finite G] [Finite H]
  {p : ℕ} [hp : Fact p.Prime] [CharP k p] {m : ℕ} [NeZero m] [NeZero (m : k)]
  (τ : rootsOfUnity m k ≃* rootsOfUnity m F) (σ : Integers F →+* k)
  {b : k[G]}

/-- Irreducible Brauer characters in blocks whose defect group is trivial. -/
def zeroBlocks (p : ℕ) (G : Type v) [Group G] [Finite G] : Set (Values p F G) :=
  {φ | ∃ c : k[G], IsBlock c ∧ IsDefectGroup k p c ⊥ ∧
    ∃ X : SimpleClass k G, Selected c X ∧ value p τ X = φ}

omit [NeZero (m : k)] in
theorem zero_eq : zeroBlocks τ p G = defectValues τ σ p G := by
  ext φ
  constructor
  · rintro ⟨c,hc,hd,X,hx,rfl⟩
    let S : ProjectiveClasses k G := ⟨X,(projective_defect hc X hx).mpr hd⟩
    exact ⟨X,correspondence p σ S,(matches_iff σ S _).mpr rfl,rfl⟩
  · rintro ⟨X,χ,hχ,rfl⟩
    obtain ⟨c,⟨hc,hx⟩,_⟩ := simple_unique_block X
    exact ⟨c,hc,(projective_defect hc X hx).mp
      ((hχ.defect (p := p)).mpr ((Ordinary.characterEquiv p).symm χ).property),X,hx,rfl⟩

/-- On the radical index set, Q equals O_p(N_G(Q)). Intersect the union
of inducing blocks with the inflation from the quotient by Q. -/
def dzCircle (hc : Central b) (Q : PSub p G) : Set (Values p F (N Q.val)) :=
  (value p τ '' {X | BQ hc Q X}) ∩
    (restrictValue p (π Q.val) '' zeroBlocks τ p (Local Q.val))

variable [Finite A] [IsCyclic A]
local instance : NeZero (regularPart p H) := ⟨(Nat.ordCompl_pos p Nat.card_pos.ne').ne'⟩
local instance : NeZero (regularPart p H : k) :=
  ⟨(CharP.cast_eq_zero_iff k p _).not.mpr (Nat.not_dvd_ordCompl hp.out Nat.card_pos.ne')⟩

/-- Martínez–Rizo–Rossi Conjecture 7.3, cyclic prime-to-p case.
No stability of the block or splitting of the extension is assumed. -/
theorem mrr73 (e : Over G H A) (sur : Surjective e.proj)
    (h : ¬ p ∣ Nat.card A) (hb : IsBlock b) :
    let t := liftRoots σ (regularPart p H)
    Nat.card (e.characterExtensions t p (value p t '' {x | Selected b x})) =
      total (fun o : e.Index p => Nat.card ((e.normalOver o.val.out.val).characterExtensions t p
        (dzCircle t hb.central o.val.out))) := by
  refine (e.conjecture73_characters σ sur h hb).trans ?_
  refine total_congr (Equiv.refl _) _ _ fun o => ?_
  dsimp only [Equiv.refl_apply,dzCircle,localValues]
  rw [zero_eq (liftRoots σ (regularPart p H)) σ]

def normalInclusion (L : Subgroup H) [L.Normal] : Over L H (H ⧸ L) :=
  ⟨L.subtype,L.subtype_injective,QuotientGroup.mk' L,by rw [L.range_subtype,QuotientGroup.ker_mk']⟩

/-- Direct normal-subgroup statement with a fixed reduction. -/
theorem normal_mrr73 (L : Subgroup H) [L.Normal] [IsCyclic (H ⧸ L)]
    (h : ¬ p ∣ Nat.card (H ⧸ L)) {B : k[L]} (hb : IsBlock B) :
    let e := normalInclusion L
    let t := liftRoots σ (regularPart p H)
    Nat.card (e.characterExtensions t p (value p t '' {x | Selected B x})) =
      total (fun o : e.Index p => Nat.card ((e.normalOver o.val.out.val).characterExtensions t p
        (dzCircle t hb.central o.val.out))) :=
  (normalInclusion L).mrr73 σ (QuotientGroup.mk'_surjective L) h hb
end AWC.Cyclic.Over
#print axioms AWC.Cyclic.Over.normal_mrr73
