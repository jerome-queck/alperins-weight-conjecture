import CyclicAction
import CyclicConj

noncomputable section

namespace AWC.Cyclic.Over

open Subgroup MulAction

universe u
variable {G H A k : Type u} [Group G] [Group H] [Group A] [Field k]
variable (e : Over G H A) {p : ℕ} (Q : PSub p G)

private theorem normalizes_iff (h : H) :
    h ∈ normalizer (Q.val.map e.inc : Set H) ↔
      Q.val = Q.val.comap (e.conj h).toMonoidHom := by
  rw [mem_normalizer_iff_map_conj_eq]
  have he : (MulAut.conj h).toMonoidHom.comp e.inc = e.inc.comp (e.conj h).toMonoidHom := by
    ext g
    exact (e.conj_spec h g).symm
  rw [map_map]
  change Q.val.map ((MulAut.conj h).toMonoidHom.comp e.inc) = Q.val.map e.inc ↔ _
  rw [he, ← map_map, (map_injective e.inj).eq_iff]
  constructor
  · intro hq
    calc
      Q.val = (Q.val.map (e.conj h).toMonoidHom).comap (e.conj h).toMonoidHom :=
        (comap_map_eq_self_of_injective (e.conj h).injective _).symm
      _ = _ := congrArg (comap (e.conj h).toMonoidHom) hq
  · intro hq
    have hh := congrArg (map (e.conj h).toMonoidHom) hq
    rwa [map_comap_eq_self (show Q.val ≤ (e.conj h).toMonoidHom.range from
      (MonoidHom.range_eq_top (f := (e.conj h).toMonoidHom) |>.mpr (e.conj h).surjective).symm ▸ le_top)] at hh

private theorem local_conj_eq (n : normalizer (Q.val.map e.inc : Set H)) :
    (e.localOver Q.val).conj (QuotientGroup.mk' _ n) =
      localIso (e.conj n.val) ((e.normalizes_iff Q n.val).mp n.property) := by
  apply localIso_ext
  intro x
  obtain ⟨y,hy,hy'⟩ := localIso_rep (e.conj n.val)
    ((e.normalizes_iff Q n.val).mp n.property) x
  refine ⟨y,hy,?_⟩
  apply e.local_injective Q.val
  change (e.localOver Q.val).inc ((e.localOver Q.val).conj _ _) = _
  rw [(e.localOver Q.val).conj_spec]
  change QuotientGroup.mk' _ n * QuotientGroup.mk' _ (e.norm Q.val x) *
      (QuotientGroup.mk' _ n)⁻¹ = QuotientGroup.mk' _ (e.norm Q.val y)
  rw [← map_inv, ← map_mul, ← map_mul]
  congr 1
  apply Subtype.ext
  change n.val * e.inc x.val * n.val⁻¹ = e.inc y.val
  rw [hy, e.conj_spec]

variable [Finite G]

private theorem map_pair_eq_iff (S : ProjectiveClasses k (Local Q.val))
    (n : normalizer (Q.val.map e.inc : Set H)) :
    prePair (e.conj n.val) ⟨Q,S⟩ = ⟨Q,S⟩ ↔
      simplePull ((e.localOver Q.val).conj (QuotientGroup.mk' _ n)) S.val = S.val := by
  let f := e.conj n.val
  have hQ : Q.val = Q.val.comap f.toMonoidHom := (e.normalizes_iff Q n.val).mp n.property
  have hsub : Q = preSub f Q := Subtype.ext hQ
  have hf : (e.localOver Q.val).conj (QuotientGroup.mk' _ n) = localIso f hQ :=
    e.local_conj_eq Q n
  rw [hf]
  have P (R Q : PSub p G) (h : R = preSub f Q)
      (S : ProjectiveClasses k (Local Q.val)) (T : ProjectiveClasses k (Local R.val)) :
      prePair f ⟨Q,S⟩ = ⟨R,T⟩ ↔
        inflate (localIso f (congrArg Subtype.val h)).toMonoidHom
          (localIso f (congrArg Subtype.val h)).surjective S.val = T.val := by
    subst R
    change (⟨preSub f Q, projectiveEmbedding k (localIso f rfl) S⟩ : Weight.Pair p k G) =
      ⟨preSub f Q, T⟩ ↔ _
    simp only [Sigma.mk.inj_iff, heq_eq_eq, eq_self, true_and]
    exact Subtype.ext_iff
  exact P Q Q hsub S S

private theorem mem_stab_weight_iff (W : Weight.Classes p k G) (h : H) :
    let _ := weightAction (k := k) (p := p) e.conj
    h ∈ stabilizer H W ↔ preWeight (e.conj h) W = W := by
  let _ := weightAction (k := k) (p := p) e.conj
  dsimp only
  rw [← inv_mem_iff]
  change preWeight (e.conj h⁻¹⁻¹) W = W ↔ _
  rw [inv_inv]

private theorem mem_stab_simple_iff {G H : Type u} [Group G] [Group H]
    (β : H →* MulAut G) (S : SimpleClass k G) (h : H) :
    let _ := simpleAction (k := k) β
    h ∈ stabilizer H S ↔ simplePull (β h) S = S := by
  let _ := simpleAction (k := k) β
  dsimp only
  rw [← inv_mem_iff]
  change simplePull (β h⁻¹⁻¹) S = S ↔ _
  rw [inv_inv]

/-- The inertia image on the local class is the stabilizer image on its weight class. -/
theorem local_stabilizer_image (S : ProjectiveClasses k (Local Q.val)) :
    let _ := simpleAction (k := k) (e.localOver Q.val).conj
    let _ := weightAction (k := k) (p := p) e.conj
    (stabilizer (Local (Q.val.map e.inc)) S.val).map (e.localOver Q.val).proj =
      (stabilizer H (Quotient.mk _ ⟨Q,S⟩ : Weight.Classes p k G)).map e.proj := by
  let _ := simpleAction (k := k) (e.localOver Q.val).conj
  let _ := weightAction (k := k) (p := p) e.conj
  let X : Weight.Pair p k G := ⟨Q,S⟩
  let W : Weight.Classes p k G := Quotient.mk _ X
  ext a
  constructor
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨n, rfl⟩ := QuotientGroup.mk'_surjective _ m
    refine ⟨n.val, (e.mem_stab_weight_iff W n.val).2 ?_, rfl⟩
    have hh := (e.map_pair_eq_iff Q S n).2
      ((mem_stab_simple_iff (e.localOver Q.val).conj S.val (QuotientGroup.mk' _ n)).1 hm)
    exact congrArg (Quotient.mk _) hh
  · rintro ⟨h, hh, rfl⟩
    obtain ⟨g,hg,hs⟩ := Quotient.exact ((e.mem_stab_weight_iff W h).1 hh)
    have hf : prePair (e.conj h) X = prePair (MulAut.conj g) X :=
      pair_eq_prePair_conj hg hs
    let t := h * e.inc g⁻¹
    have ht : prePair (e.conj t) X = X := by
      change prePair (e.conj (h * e.inc g⁻¹)) X = X
      rw [map_mul, e.conj_inc, ← prePair_comp, hf, prePair_comp, ← map_mul, mul_inv_cancel,
        map_one, prePair_one]
    have hQ := congrArg (fun Y : Weight.Pair p k G => Y.1.val) ht
    let n : normalizer (Q.val.map e.inc : Set H) := ⟨t, (e.normalizes_iff Q t).2 hQ.symm⟩
    refine ⟨QuotientGroup.mk' _ n,
      (mem_stab_simple_iff (e.localOver Q.val).conj S.val _).2
        ((e.map_pair_eq_iff Q S n).1 ht), ?_⟩
    change e.proj (h * e.inc g⁻¹) = e.proj h
    rw [map_mul, e.zero, mul_one]

end AWC.Cyclic.Over

#print axioms AWC.Cyclic.Over.local_stabilizer_image
