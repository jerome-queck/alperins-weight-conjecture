import MRRFixed
import Block.ReductionPlace
noncomputable section
namespace AWC.Cyclic.Over
open Subgroup Function MulAction Block Block.Character
open scoped Classical MonoidAlgebra
universe u
variable {G H A k : Type u} [Group G] [Group H] [Group A] [Field k] {p : ℕ}
variable (e : Over G H A) {b : k[G]}

def Covers (Q : Subgroup G) := ∀ h : H, ∃ g : G, ∃ n : N (Q.map e.inc), e.inc g * n.val = h
def Eligible (Q : PSub p G) :=
  pCore p (N Q.val) = Q.val.subgroupOf (N Q.val) ∧ e.Covers Q.val

theorem covers_iff (sur : Surjective e.proj) (Q : Subgroup G) :
    e.Covers Q ↔ Surjective (e.normalOver Q).proj := by
  constructor
  · intro h a
    obtain ⟨r,rfl⟩ := sur a
    obtain ⟨g,n,rfl⟩ := h r
    exact ⟨n,by rw [map_mul,e.zero,one_mul]; rfl⟩
  · intro h r
    obtain ⟨n,hn⟩ := h (e.proj r)
    change e.proj n.val = e.proj r at hn
    obtain ⟨g,hg⟩ : r * n.val⁻¹ ∈ e.inc.range := by
      rw [e.exact,MonoidHom.mem_ker,map_mul,map_inv,hn,mul_inv_cancel]
    exact ⟨g,n,by rw [hg,inv_mul_cancel_right]⟩

variable [Finite G]
def LocalFix (b : k[G]) (Q : PSub p G) :=
  letI := weightAction (k := k) (p := p) e.conj
  {x : Fibre b Q // e.Full (point Q x)}

theorem local_full (Q : PSub p G) (x : Fibre b Q) :
    letI := weightAction (k := k) (p := p) e.conj
    letI := simpleAction (k := k) (e.normalOver Q.val).conj
    e.Full (point Q x) ↔ (e.normalOver Q.val).Full (infl Q.val x.val.val) := by
  let := simpleAction (k := k) (e.localOver Q.val).conj
  unfold Full
  rw [e.infl_image,e.local_stabilizer_image Q x.val]
  rfl

variable [Fact p.Prime] [CharP k p]
theorem eligible_of_fixed (sur : Surjective e.proj) (Q : PSub p G)
    (x : e.LocalFix b Q) : e.Eligible Q := by
  refine ⟨(radical_iff Q).mp (coreFree_of_projective x.val.val),(e.covers_iff sur _).mpr ?_⟩
  let := simpleAction (k := k) (e.normalOver Q.val).conj
  have ht := (e.local_full Q x.val).mp x.property
  apply MonoidHom.range_eq_top.mp
  apply top_unique
  rw [← show (stabilizer _ (infl Q.val x.val.val.val)).map (e.normalOver Q.val).proj = ⊤ from ht]
  exact map_le_range _ _

variable [IsAlgClosed k]
theorem local_bijection (hb : IsBlock b) (Q : PSub p G) :
    letI := simpleAction (k := k) (e.normalOver Q.val).conj
    Nonempty (e.LocalFix b Q ≃ {X : SimpleClass k (N Q.val) //
      dz hb.central Q X ∧ (e.normalOver Q.val).Full X}) := by
  let := simpleAction (k := k) (e.normalOver Q.val).conj
  let F := AlgebraicClosure (ULift.{u} ℚ)
  let i := algebraMap (ULift.{u} ℚ) F
  let _ : CharZero (ULift.{u} ℚ) := ⟨fun m n h => Nat.cast_injective (R := ℚ) (by simpa using congrArg ULift.down h)⟩
  let _ : CharZero F := ⟨fun m n h => Nat.cast_injective (R := ULift.{u} ℚ) (i.injective (by simpa only [map_natCast] using h))⟩
  obtain ⟨σ⟩ := reduction_exists F k
  let f : e.LocalFix b Q → {X : SimpleClass k (N Q.val) //
      dz hb.central Q X ∧ (e.normalOver Q.val).Full X} := fun x =>
    ⟨infl Q.val x.val.val.val,⟨(bq_iff σ hb Q x.val.val).mpr x.val.property,⟨x.val.val,rfl⟩⟩,
      (e.local_full Q x.val).mp x.property⟩
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩⟩
  · exact fun _ _ h => Subtype.ext (Subtype.ext (Subtype.ext
      (inflate_injective (π Q.val) (QuotientGroup.mk'_surjective _) (congrArg Subtype.val h))))
  · rintro ⟨_,⟨hbq,S,rfl⟩,hx⟩
    let x : Fibre b Q := ⟨S,(bq_iff σ hb Q S).mp hbq⟩
    exact ⟨⟨x,(e.local_full Q x).mpr hx⟩,rfl⟩

variable [Finite H] [Finite A] [IsCyclic A]
theorem local_ebr (hp : ¬ p ∣ Nat.card A) (sur : Surjective e.proj)
    (hb : IsBlock b) (Q : PSub p G) (h : e.Eligible Q) :
    Nat.card ((e.normalOver Q.val).EBr (dz hb.central Q)) =
      Nat.card A * Nat.card (e.LocalFix b Q) := by
  rw [(e.normalOver Q.val).ebr_card hp ((e.covers_iff sur _).mp h.2),
    Nat.card_congr (e.local_bijection hb Q).some]
end AWC.Cyclic.Over
