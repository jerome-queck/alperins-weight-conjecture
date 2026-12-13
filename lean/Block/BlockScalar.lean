module

public import Block.CentralSummand

/-! # Local scalars determined by a single block idempotent -/

@[expose] public section
noncomputable section
namespace AWC.Block
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] {E a : k[G]} {X : SimpleClass k G}

theorem IsBlock.simple [IsAlgClosed k] (h : IsBlock E) :
    ∃ X : SimpleClass k G, Selected E X := by
  by_contra! he
  obtain ⟨n,hn⟩ := radical_nilpotence k G
  exact h.nonzero (h.idempotent.eq_zero_of_isNilpotent ⟨n,hn E
    (fun X => (selected_or_zero h.central h.idempotent X).resolve_left (he X))⟩)

theorem IsBlock.nilpotent (h : IsBlock E) (hx : Selected E X) (ha : Central a)
    (hz : act X a = 0) : ∃ n : ℕ, a^n * E = 0 := by
  obtain ⟨n,y,hn,c,i,e⟩ := projection_power ha
  have hsub : a^n * y * E * E = a^n * y * E := by rw [mul_assoc,h.idempotent.eq]
  have hi := IsIdempotentElem.mul_of_commute (show Commute (a^n*y) E from c E) i h.idempotent
  rcases h.primitive _ (c.mul h.central) hi hsub with he|he
  · exact ⟨n,by rw [← e, mul_assoc (a^n) (a^n*y) E,he,mul_zero]⟩
  · have hh := congrArg (act X) he
    unfold Selected at hx
    rw [map_mul,map_mul,map_pow,hz,zero_pow hn.ne',zero_mul,zero_mul,hx] at hh
    exact (zero_ne_one hh).elim

variable {p : ℕ} [Fact p.Prime] [CharP k p] {Q : Subgroup G}

theorem atSubgroup_mul (hq : IsPGroup p Q) (ha : Central a) (he : Central E) :
    atSubgroup Q (a*E) = atSubgroup Q a * atSubgroup Q E := by
  rw [atSubgroup_eq hq (ha.mul he),atSubgroup_eq hq ha,atSubgroup_eq hq he,
    mark_mul hq (centralizer_le_normalizer _) ha he,map_mul]

theorem atSubgroup_pow_mul (hq : IsPGroup p Q) (ha : Central a) (he : Central E) (n : ℕ) :
    atSubgroup Q (a^n*E) = atSubgroup Q a ^ n * atSubgroup Q E := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc,atSubgroup_mul hq ha ((ha.pow n).mul he),ih,pow_succ',mul_assoc]

theorem IsBlock.local_scalar [IsAlgClosed k] (h : IsBlock E) (hx : Selected E X)
    (hq : IsPGroup p Q) {Y : SimpleClass k (Local Q)} (hy : Selected (atSubgroup Q E) Y)
    (ha : Central a) {r : k} (hr : act X a = r • 1) : act Y (atSubgroup Q a) = r • 1 := by
  unfold Selected at hx hy
  have hc : Central (r • E) := fun b => by rw [smul_mul_assoc,mul_smul_comm,h.central b]
  have hz : act X (a - r • E) = 0 := by rw [map_sub,map_smul,hx,hr,sub_self]
  obtain ⟨n,hn⟩ := h.nilpotent hx (ha.sub hc) hz
  obtain ⟨s,hs⟩ := Ordinary.central_scalar Y (atSubgroup_central hq (ha.sub hc))
  have he := congrArg (fun b => act Y (atSubgroup Q b)) hn
  change act Y (atSubgroup Q ((a - r • E)^n*E)) = act Y (atSubgroup Q 0) at he
  rw [atSubgroup_pow_mul hq (ha.sub hc) h.central,map_zero,map_zero,map_mul,hy,mul_one,
    map_pow,hs,smul_pow,one_pow] at he
  have ht : s = 0 := IsNilpotent.eq_zero ⟨n,(smul_eq_zero.mp he).resolve_right one_ne_zero⟩
  rw [ht,zero_smul,map_sub,map_smul,map_sub,map_smul,hy,sub_eq_zero] at hs
  exact hs

end AWC.Block
