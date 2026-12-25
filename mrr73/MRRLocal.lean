import MRRExt
import Block.NormalizerBlock
noncomputable section
namespace AWC.Cyclic
open Subgroup Function MulAction Block Block.Character Ordinary TauCeti MonoidAlgebra
open scoped Classical MonoidAlgebra
universe u
variable {G H A k F : Type u} [Group G] [Group H] [Group A] [Field k] {p : ℕ}
namespace Over
variable (e : Over G H A)

def normalOver (Q : Subgroup G) : Over (N Q) (N (Q.map e.inc)) A where
  inc := e.norm Q
  inj := fun _ _ h => Subtype.ext (e.inj (congrArg Subtype.val h))
  proj := e.proj.comp (N (Q.map e.inc)).subtype
  exact := by
    ext n
    constructor
    · rintro ⟨x,rfl⟩
      exact e.zero x.val
    · intro h
      obtain ⟨x,hx⟩ : n.val ∈ e.inc.range := by rw [e.exact]; exact h
      exact ⟨⟨x,(e.normalizes Q x).mp (hx.symm ▸ n.property)⟩,Subtype.ext hx⟩

theorem norm_range (Q : Subgroup G) : (e.normalOver Q).proj.range = (N (Q.map e.inc)).map e.proj :=
  by simp [normalOver,MonoidHom.range_comp]

def infl (Q : Subgroup G) : SimpleClass k (Local Q) → SimpleClass k (N Q) :=
  inflate (π Q) (QuotientGroup.mk'_surjective _)

theorem norm_twist (Q : Subgroup G) (n : N (Q.map e.inc)) (S : SimpleClass k (Local Q)) :
    simplePull ((e.normalOver Q).conj n) (infl Q S) =
    infl Q (simplePull ((e.localOver Q).conj (π _ n)) S) := by
  have he : (π Q).comp ((e.normalOver Q).conj n).toMonoidHom =
      ((e.localOver Q).conj (π _ n)).toMonoidHom.comp (π Q) := by
    ext x
    apply (e.localOver Q).inj
    change π _ ((e.normalOver Q).inc ((e.normalOver Q).conj n x)) =
      (e.localOver Q).inc ((e.localOver Q).conj (π _ n) (π Q x))
    rw [conj_spec,conj_spec,map_mul,map_mul,map_inv]
    rfl
  induction S using Quotient.inductionOn with
  | _ S =>
    exact (Irrep.cls_eq_iff _ _).mpr ⟨Representation.Equiv.mk (LinearEquiv.refl k S.V)
      (fun x => LinearMap.ext fun v => congrArg (fun g => S.ρ g v) (DFunLike.congr_fun he x))⟩

theorem infl_image (Q : Subgroup G) (S : SimpleClass k (Local Q)) :
    letI := simpleAction (k := k) (e.normalOver Q).conj
    letI := simpleAction (k := k) (e.localOver Q).conj
    (stabilizer (N (Q.map e.inc)) (infl Q S)).map (e.normalOver Q).proj =
      (stabilizer (Local (Q.map e.inc)) S).map (e.localOver Q).proj := by
  let := simpleAction (k := k) (e.normalOver Q).conj
  let := simpleAction (k := k) (e.localOver Q).conj
  have hh (n : N (Q.map e.inc)) : n • infl Q S = infl Q S ↔ (π _ n) • S = S := by
    change simplePull ((e.normalOver Q).conj n⁻¹) (infl Q S) = _ ↔
      simplePull ((e.localOver Q).conj (π _ n)⁻¹) S = S
    rw [e.norm_twist,map_inv]
    exact (inflate_injective _ _).eq_iff
  ext a
  constructor
  · rintro ⟨n,hn,rfl⟩
    exact ⟨π _ n,(hh n).mp hn,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨n,rfl⟩ := QuotientGroup.mk'_surjective _ x
    exact ⟨n,(hh n).mpr hx,rfl⟩

variable [Finite G] [Fact p.Prime] [CharP k p] [IsAlgClosed k]
variable [Field F] [CharZero F] [IsAlgClosed F] (σ : Integers F →+* k)
variable {b : k[G]}

/-- Membership in the union of normalizer blocks inducing the given block. -/
def BQ (hc : Central b) (Q : PSub p G) (X : SimpleClass k (N Q.val)) : Prop :=
  ∃ c : Center k (N Q.val), IsBlockIdempotent c ∧ Selected c.val X ∧
    IsInducedBlock k (N Q.val).subtype Subtype.val_injective c (inCenter hc)

def dz (hc : Central b) (Q : PSub p G) (X : SimpleClass k (N Q.val)) : Prop :=
  BQ hc Q X ∧ ∃ S : ProjectiveClasses k (Local Q.val), infl Q.val S.val = X

include σ in
theorem bq_iff (hb : IsBlock b) (Q : PSub p G) (S : ProjectiveClasses k (Local Q.val)) :
    BQ hb.central Q (infl Q.val S.val) ↔ Selected (atSubgroup Q.val b) S.val := by
  let W : Ordinary.Pair p F G := ⟨Q,correspondence p σ S⟩
  have m := (matches_iff σ S (correspondence p σ S)).mpr rfl
  have hs (c : Center k (N Q.val)) :
      NormalizerBlock σ W c ↔ IsBlockIdempotent c ∧ Selected c.val (infl Q.val S.val) :=
    and_congr_right fun _ => ((m.inflate (π Q.val) (QuotientGroup.mk'_surjective _)).selected
      (central_val c)).symm
  have hi := (isBlock_iff (inCenter hb.central)).mp hb
  have ht : Selected (atSubgroup Q.val b) S.val ↔ Induces σ b W :=
    (assignment_iff (Q := Q) (Y := S) hb.central m).symm.trans (assigned_iff_induces σ hb W)
  rw [ht]
  constructor
  · rintro ⟨c,hc,hx,hi'⟩
    exact (induces_iff_brauer σ W hi ((hs c).mpr ⟨hc,hx⟩)).mpr hi'
  · intro hw
    obtain ⟨c,hc,_⟩ := normalizer_unique_block σ W
    exact ⟨c,((hs c).mp hc).1,((hs c).mp hc).2,(induces_iff_brauer σ W hi hc).mp hw⟩
end Over
end AWC.Cyclic
