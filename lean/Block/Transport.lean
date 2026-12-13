module

public import Block.Rank

/-! # Transporting central elements and selected simples -/

@[expose] public section
noncomputable section
namespace AWC.Block
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
universe u
variable {p : ℕ} {k G H : Type u} [Field k] [Group G] [Group H] [Finite G] [Finite H]

theorem push_coeff (e : G ≃* H) (a : k[G]) (b : k[H])
    (h : ∀ x, a.coeff x = b.coeff (e x)) : push e.toMonoidHom a = b := by
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite H
  conv => lhs; rw [← expansion a,map_sum]
  conv => rhs; rw [← expansion b]
  refine Fintype.sum_equiv e.toEquiv _ _ fun x => ?_
  rw [map_smul,push_of,h x]
  rfl

theorem simpleCount_coeff (p : ℕ) [Fact p.Prime] [CharP k p] (e : G ≃* H) (a : k[G]) (b : k[H])
    (h : ∀ x, a.coeff x = b.coeff (e x)) : simpleCount a = simpleCount b := by
  have hk : IsPGroup p e.toMonoidHom.ker := by
    rw [MonoidHom.ker_eq_bot _ e.injective]
    exact IsPGroup.of_bot
  rw [simpleCount_push e.toMonoidHom e.surjective hk,push_coeff e a b h]

def centEquiv {x y : G} (g : G) (h : g*x*g⁻¹ = y) : Z x ≃* Z y :=
  (MulAut.conj g).subgroupMap (Z x) |>.trans (MulEquiv.subgroupCongr (by
    ext t
    rw [mem_map]
    constructor
    · rintro ⟨u,hu,rfl⟩
      rw [← h]
      exact mem_centralizer_singleton_iff.mpr ((Commute.conj_iff _).mpr
        (mem_centralizer_singleton_iff.mp hu))
    · intro ht
      obtain ⟨w,rfl⟩ := (MulAut.conj g).surjective t
      rw [← h] at ht
      exact ⟨w,mem_centralizer_singleton_iff.mpr
        ((Commute.conj_iff g).mp (mem_centralizer_singleton_iff.mp ht)),rfl⟩))

theorem simpleCount_conjugate (p : ℕ) [Fact p.Prime] [CharP k p] {E : k[G]} (he : Central E)
    {x y : G} (h : ConjClasses.mk x = ConjClasses.mk y) :
    simpleCount (cut (Z x) E) = simpleCount (cut (Z y) E) := by
  obtain ⟨g,hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  apply simpleCount_coeff p (centEquiv g hg)
  intro t
  rw [cut_coeff,cut_coeff]
  exact (conj_coeff he g t.val).symm

theorem simpleCount_top (p : ℕ) [Fact p.Prime] [CharP k p] (E : k[G]) :
    simpleCount (cut ⊤ E) = simpleCount E := by
  exact simpleCount_coeff p Subgroup.topEquiv _ _ fun x => cut_coeff _ _ _

theorem sum_restrict {ι R : Type*} [Fintype ι] [AddCommMonoid R] (P : ι → Prop) [DecidablePred P]
    [Fintype {x // P x}] (f : ι → R) :
    ∑ x : {x // P x}, f x.val = ∑ x : ι, if P x then f x else 0 := by
  apply Fintype.sum_of_injective _ (Subtype.val_injective (p:=P))
  · exact fun x h => ite_eq_right fun hx => h ⟨⟨x,hx⟩,rfl⟩
  · exact fun x => (ite_eq_left x.property).symm

end AWC.Block
