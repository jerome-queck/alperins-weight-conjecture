import MRRCount
import CyclicOuter
noncomputable section
namespace AWC.Cyclic.Over
open Subgroup Function MulAction Block
open scoped Classical MonoidAlgebra
universe u
variable {G H A k : Type u} [Group G] [Group H] [Group A] [Field k] {p : ℕ}
variable (e : Over G H A) {b : k[G]}

abbrev Index (p : ℕ) := {o : orbitRel.Quotient G (PSub p G) // e.Eligible o.out}

variable [Finite G] [Fact p.Prime] [CharP k p]

def fixedDecomp (sur : Surjective e.proj) (hc : Central b) :
    e.WFix p hc ≃ Σ o : e.Index p, e.LocalFix b o.val.out := by
  let := weightAction (k := k) (p := p) e.conj
  let V := {z : Representatives p b // e.Full (point z.1.out z.2)}
  let i : V ≃ e.WFix p hc := (weightEquiv (p := p) hc).subtypeEquiv (fun _ => Iff.rfl)
  refine i.symm.trans
    ⟨fun z => ⟨⟨z.val.1,e.eligible_of_fixed sur z.val.1.out (b := b) ⟨z.val.2,z.property⟩⟩,
      ⟨z.val.2,z.property⟩⟩,
      fun z => ⟨⟨z.1.val,z.2.val⟩,z.2.property⟩,fun _ => rfl,fun _ => rfl⟩

variable [Finite H] [Finite A] [IsCyclic A] [IsAlgClosed k]

/-- Martínez–Rizo–Rossi 7.3 for cyclic prime-to-p quotient, in simple-module language.
The index uses G-orbits satisfying H = G N_H(Q), hence also H-orbits. -/
theorem conjecture73 (hp : ¬ p ∣ Nat.card A) (sur : Surjective e.proj) (hb : IsBlock b) :
    Nat.card (e.EBr (Selected b)) =
      total (fun o : e.Index p =>
        Nat.card ((e.normalOver o.val.out.val).EBr (dz hb.central o.val.out))) := by
  let _ := Fintype.ofFinite (e.Index p)
  let _ (a : e.Index p) : Finite (e.LocalFix b a.val.out) := by unfold LocalFix; infer_instance
  have hs : Nat.card (e.EBr (Selected b)) = Nat.card A * Nat.card (e.SFix b) :=
    e.ebr_card hp sur _
  rw [hs,e.fixed_count hp sur hb,Nat.card_congr (e.fixedDecomp (p := p) sur hb.central),
    Nat.card_sigma,Finset.mul_sum,total_eq]
  exact Finset.sum_congr rfl fun o _ => (e.local_ebr hp sur hb _ o.property).symm
end AWC.Cyclic.Over
#print axioms AWC.Cyclic.Over.conjecture73

namespace AWC.Cyclic.Over
open Subgroup MulAction Block
universe v
variable {G H A : Type v} [Group G] [Group H] [Group A] {p : ℕ}
variable (e : Over G H A)

theorem conj_map (Q : PSub p G) (g : G) :
    (g • Q).val.map e.inc = (Q.val.map e.inc).map (MulAut.conj (e.inc g)).toMonoidHom := by
  rw [val_smul,map_map,map_map]
  congr 1
  ext x
  exact (e.conj_inc g ▸ e.conj_spec (e.inc g) x : e.inc (MulAut.conj g x) = _)

theorem orbit_iff (Q R : PSub p G) (hc : e.Covers Q.val) :
    (∃ h : H, (Q.val.map e.inc).map (MulAut.conj h).toMonoidHom = R.val.map e.inc) ↔
      R ∈ orbit G Q := by
  constructor
  · rintro ⟨h,hh⟩
    obtain ⟨g,n,rfl⟩ := hc h
    refine ⟨g,Subtype.ext (map_injective e.inj ?_)⟩
    rw [e.conj_map,← hh]
    have hn := mem_normalizer_iff_map_conj_eq.mp n.property
    rw [show (MulAut.conj (e.inc g * n.val)).toMonoidHom =
      (MulAut.conj (e.inc g)).toMonoidHom.comp (MulAut.conj n.val).toMonoidHom by
        rw [map_mul]; rfl,← map_map]
    exact congrArg (Subgroup.map (MulAut.conj (e.inc g)).toMonoidHom) hn.symm
  · rintro ⟨g,rfl⟩
    exact ⟨e.inc g,(e.conj_map Q g).symm⟩
end AWC.Cyclic.Over
