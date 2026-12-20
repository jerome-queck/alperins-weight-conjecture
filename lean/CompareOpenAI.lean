-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
import OAI.RepresentationTheory.AlperinWeights.Brauer
import CharacterSums

/-!
# The count in OpenAI's definitions

Run `python3 -B check.py --openai`. Only this file uses OpenAI's Lean source.
The comparison identifies simple modules in coordinates, then compares
defect zero, simultaneous conjugation and assignment to a block. The last
step uses both central characters on the whole centre.
-/

noncomputable section
namespace OAI.BlockwiseAW.Comparison
open AWC AWC.Block AWC.Block.Character
open scoped MonoidAlgebra Classical
variable {p : ℕ} [hp : Fact p.Prime] {G k : Type} [Group G] [Finite G] [Field k]

private theorem count_quotient {A B : Type*} (s : Setoid A) (f : A → B)
    (ker : ∀ x y, s.r x y ↔ f x = f y) (hf : Function.Surjective f) :
    Nat.card (Quotient s) = Nat.card B :=
  Nat.card_congr ((Quotient.congrRight (r := s) (r' := Setoid.ker f) ker).trans
    (Setoid.quotientKerEquivOfSurjective f hf))

/-! ## The simple modules, in coordinates -/

def simple (V : SimpleRepresentation k G) : Irrep k G where
  V := Fin V.dim → k
  ρ := V.representation
  irr := V.irreducible

theorem coordinate (X : SimpleClass k G) :
    ∃ V : SimpleRepresentation k G, (simple V).cls = X := by
  obtain ⟨V,hV⟩ := exists_coordinate_simple X.out.ρ
  exact ⟨V, ((Irrep.cls_eq_iff X.out (simple V)).mpr hV).symm.trans (Quotient.out_eq X)⟩

theorem simple_count (B : Block k G) :
    l B = Nat.card {X : SimpleClass k G // Selected B.idempotent.val X} := by
  refine count_quotient (simpleModuleSetoid B)
    (fun V => ⟨(simple V.val).cls,(selected_cls _ _).mpr V.property⟩) ?_ ?_
  · intro V W
    rw [Subtype.ext_iff]
    exact (Irrep.cls_eq_iff (simple V.val) (simple W.val)).symm
  · rintro ⟨X,hX⟩
    obtain ⟨V,rfl⟩ := coordinate X
    exact ⟨⟨V,(selected_cls _ (simple V)).mp hX⟩,rfl⟩

/-! ## Ordinary pairs and simultaneous conjugacy -/

private theorem part_iff (m n : ℕ) :
    pPart p m = pPart p n ↔ multiplicity p m = multiplicity p n := by
  simp only [pPart, Nat.factorization_def _ hp.out, Nat.pow_right_inj hp.out.one_lt]

def pair (w : Weight p G) : Ordinary.Pair p ℂ G :=
  ⟨⟨w.subgroup,w.isPSubgroup⟩,w.character.val,
    ⟨{ V := Fin w.character.degree → ℂ, ρ := w.character.affording },
      w.character.affording_character⟩,
    w.character.degree, w.character.degree_spec, (part_iff _ _).mp w.defectZero⟩

theorem all_pairs : Function.Surjective (pair (p:=p) (G:=G)) := by
  rintro ⟨Q,χ,⟨S,hS⟩,d,hd,he⟩
  obtain ⟨V,hV⟩ := exists_coordinate_simple S.ρ
  let θ : OrdinaryCharacter (NormalizerQuotient Q.val) :=
    ⟨χ,V.dim,V.representation,V.irreducible, (Representation.char_iso hV.some).symm.trans hS⟩
  have e : θ.degree = d := Nat.cast_injective (R:=ℂ) (θ.degree_spec.symm.trans hd)
  exact ⟨⟨Q.val,Q.property,θ,(part_iff _ _).mpr (e.symm ▸ he)⟩, rfl⟩

private theorem extended (w : Weight p G) (x : Normalizer w.subgroup) :
    w.extendedCharacter x.val = (pair w).2.val (AWC.Weight.quotient (pair w).1 x) := by
  rw [Weight.extendedCharacter, dite_eq_left x.property]
  rfl

theorem conjugate (w v : Weight p G) :
    w.IsConjugate v ↔ Ordinary.Conjugate (pair w) (pair v) := by
  constructor
  · rintro ⟨g,hQ,hχ⟩
    have e : g • (pair w).1 = (pair v).1 := by
      apply eq_inv_smul_iff.mp
      apply Subtype.ext
      rw [val_smul,map_inv]
      exact (show (pair w).1.val = (pair v).1.val.comap (MulAut.conj g).toMonoidHom from
        SetLike.ext hQ).trans (Subgroup.map_equiv_eq_comap_symm (MulAut.conj g).symm _).symm
    refine ⟨g,e,Subtype.ext (funext fun z => ?_)⟩
    obtain ⟨x,rfl⟩ := AWC.Weight.quotient_surj (pair w).1 z
    obtain ⟨y,hy,hy'⟩ := AWC.Weight.transport_rep e x
    have h := hχ x.val
    rw [← hy, extended w x, extended v y, ← hy'] at h
    exact h.symm
  · rintro ⟨g,e,he⟩
    refine ⟨g,fun x => SetLike.ext_iff.mp (AWC.Weight.comap_conj e) x,fun x => ?_⟩
    by_cases hx : x ∈ Normalizer w.subgroup
    · let u : Normalizer w.subgroup := ⟨x,hx⟩
      obtain ⟨y,hy,hy'⟩ := AWC.Weight.transport_rep e u
      change w.extendedCharacter u.val = v.extendedCharacter (g * u.val * g⁻¹)
      rw [← hy, extended w u, extended v y, ← hy', ← he]
      rfl
    · have hn : g * x * g⁻¹ ∉ Normalizer v.subgroup := by
        intro h
        obtain ⟨y,hy,_⟩ := AWC.Weight.transport_rep
          (show g⁻¹ • (pair v).1 = (pair w).1 by rw [← e, inv_smul_smul]) ⟨_,h⟩
        have eq : y.val = x := by simpa [mul_assoc] using hy
        exact hx (eq ▸ y.property)
      rw [Weight.extendedCharacter, Weight.extendedCharacter, dite_eq_right hx, dite_eq_right hn]

/-! ## Primitive central idempotents and their central characters -/

omit [Finite G] in
theorem primitive (B : Block k G) : IsBlock B.idempotent.val := by
  apply (isBlock_iff _).mpr
  rw [TauCeti.IsBlockIdempotent, TauCeti.isPrimitiveIdempotent_iff_eq_zero_or_eq]
  exact ⟨B.isIdempotent,B.nonzero,fun c hc _ => B.primitive c hc⟩

def toBlock (b : k[G]) (h : IsBlock b) : Block k G where
  idempotent := inCenter h.central
  isIdempotent := Subtype.ext h.idempotent.eq
  nonzero e := h.nonzero (congrArg Subtype.val e)
  primitive c hc e := (h.primitive c.val (central_val c) (congrArg Subtype.val hc)
    (congrArg Subtype.val e)).imp Subtype.ext Subtype.ext

variable [IsAlgClosed k]

theorem central_iff (B : Block k G) (φ : Center k G →ₐ[k] k) :
    IsCentralCharacter B φ ↔ φ B.idempotent = 1 := by
  constructor
  · intro h
    obtain ⟨X,hX⟩ := (primitive B).simple
    obtain ⟨V,rfl⟩ := coordinate X
    have e (z : Center k G) : act (simple V).cls z.val = φ z • 1 := by
      apply (CharacterSums.scalar_cls (simple V) z.val _).mpr
      rw [← Algebra.algebraMap_eq_smul_one]
      exact h V ((selected_cls _ (simple V)).mp hX) z
    exact (selected_iff_scalar e B.idempotent).mp hX
  · intro h V hV z
    obtain ⟨ψ,hψ⟩ := scalarCharacter (simple V).cls
    have hv : ψ B.idempotent = 1 :=
      (selected_iff_scalar hψ _).mp ((selected_cls _ (simple V)).mpr hV)
    rw [((isBlock_iff _).mp (primitive B)).algHom_ext h hv,
      Algebra.algebraMap_eq_smul_one]
    exact (CharacterSums.scalar_cls (simple V) z.val _).mp (hψ z)

/-! ## Reduction of an ordinary character on full class sums -/

open AWC.Ordinary MonoidAlgebra
local notation "classZ" => AWC.Block.Character.classSum

omit [IsAlgClosed k] in
private theorem cast_class (g : G) :
    (classSum (R:=k) g).val = fromInt k (classZ (ConjClasses.mk g)) := by
  ext x
  change (if IsConj g x then (1 : k) else 0) = _
  have h : ConjClasses.mk x = ConjClasses.mk g ↔ IsConj g x :=
    eq_comm.trans ConjClasses.mk_eq_mk_iff_isConj
  simp only [fromInt, coeff_mapRingHom, AWC.Block.Character.classSum, coeff_fromCoeffs, h,
    apply_ite (Int.castRingHom k), map_one, map_zero]

private theorem class_value (X : SimpleClass ℂ G) (g : G) :
    (value X (ConjClasses.mk g) : ℂ) =
      Nat.card {x : G // IsConj g x} * character X g / character X 1 := by
  let _ := Fintype.ofFinite G
  let c := ConjClasses.mk g
  have hn : character X 1 ≠ 0 := by
    rw [character_one]; exact Nat.cast_ne_zero.mpr (degree_pos X).ne'
  apply (eq_div_iff hn).mpr
  have ht : traces (fromInt ℂ (classZ c)) X = (value X c : ℂ) * character X 1 := by
    rw [traces_apply, value_spec, map_smul, LinearMap.trace_one, smul_eq_mul, character_one]
    rfl
  rw [← ht, ← expansion (fromInt ℂ (classZ c)), map_sum, Finset.sum_apply]
  calc
    _ = ∑ x : G, if IsConj g x then character X g else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_smul, Pi.smul_apply, trace_character]
      by_cases h : IsConj g x
      · have he := ConjClasses.mk_eq_mk_iff_isConj.mpr h
        obtain ⟨s,hs⟩ := isConj_iff.mp h
        have hx : character X x = character X g := hs ▸ Representation.char_conj X.out.ρ g s
        rw [ite_eq_left h]
        simp [fromInt, AWC.Block.Character.classSum,c,he,hx]
      · have he : ConjClasses.mk x ≠ c := fun e => h (ConjClasses.mk_eq_mk_iff_isConj.mp e.symm)
        rw [ite_eq_right h]
        simp [fromInt, AWC.Block.Character.classSum,he]
    _ = _ := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card,
        Fintype.card_subtype]

omit [IsAlgClosed k] in
theorem ordinary_reduction (σ : AlgebraicIntegers →+* k) (X : SimpleClass ℂ G)
    (φ : Center k G →ₐ[k] k) :
    IsOrdinaryReduction σ (character X) φ ↔ ∀ z, φ z = residue σ X z.val := by
  constructor
  · intro h z
    let _ := Fintype.ofFinite (ConjClasses G)
    have hsum : ∑ c : ConjClasses G, z.val.coeff (rep c) • classSum (rep c) = z := by
      apply Subtype.ext
      change (Center k G).val (∑ c : ConjClasses G, z.val.coeff (rep c) • classSum (rep c)) = z.val
      rw [map_sum]
      refine Eq.trans ?_ (central_expansion (central_val z))
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_smul]
      change _ • (classSum (R:=k) (rep c)).val = _
      rw [cast_class, mk_rep]
    conv => lhs; rw [← hsum, map_sum]
    apply Finset.sum_congr rfl
    intro c _
    obtain ⟨a,ha,he⟩ := h (rep c)
    have ea : a = value X c := Subtype.ext (by rw [← class_value, mk_rep] at ha; exact ha)
    rw [map_smul, he, ea, smul_eq_mul]
  · intro h g
    refine ⟨value X (ConjClasses.mk g), class_value X g, ?_⟩
    rw [h,cast_class]
    let _ := Fintype.ofFinite (ConjClasses G)
    rw [residue, Finset.sum_eq_single_of_mem (ConjClasses.mk g) (Finset.mem_univ _) ?_]
    · simp [fromInt, AWC.Block.Character.classSum]
    · intro c _ hc
      simp [fromInt, AWC.Block.Character.classSum,hc]

/-! ## Comparing the two normalizer tests -/

variable [CharP k p]

theorem assigned_iff (σ : AlgebraicIntegers →+* k) (B : Block k G) (w : Weight p G) :
    AssignedTo σ w B ↔ assigned σ (primitive B).central (Quotient.mk _ (pair w)) := by
  let W := pair w
  let T := inflate (π W.1.val) (QuotientGroup.mk'_surjective _) (ordinaryClass W.2)
  have ht : character T = w.inflatedCharacter := by
    unfold T
    rw [character_inflate, ordinaryClass_char]
    rfl
  constructor
  · rintro ⟨b,φ,ψ,_,hψ,r,h⟩
    rw [← ht] at r
    have e := (h B.idempotent).trans ((central_iff B ψ).mp hψ)
    have hφ := (ordinary_reduction σ T φ).mp r (centerRestriction (Normalizer w.subgroup) B.idempotent)
    exact hφ.symm.trans e
  · intro a
    obtain ⟨Y,m⟩ := normalizer_match σ W
    obtain ⟨b,⟨hb,hy⟩,_⟩ := simple_unique_block Y
    obtain ⟨X,hx⟩ := (primitive B).simple
    obtain ⟨φ,hφ⟩ := scalarCharacter Y
    obtain ⟨ψ,hψ⟩ := scalarCharacter X
    have r (z : Center k (Normalizer w.subgroup)) : φ z = residue σ T z.val := by
      apply smul_left_injective k (one_ne_zero : (1 : Module.End k (M Y)) ≠ 0)
      exact (hφ z).symm.trans (m.action (central_val z))
    refine ⟨toBlock b hb,φ,ψ,(central_iff _ _).mpr ((selected_iff_scalar hφ _).mp hy),
      (central_iff _ _).mpr ((selected_iff_scalar hψ _).mp hx),?_,fun z => ?_⟩
    · rw [← ht]
      exact (ordinary_reduction σ T φ).mpr r
    refine (r (centerRestriction (Normalizer w.subgroup) z)).trans ?_
    apply smul_left_injective k (one_ne_zero : (1 : Module.End k (M X)) ≠ 0)
    exact ((weight_induction σ (primitive B) W).mp a z.val (central_val z) X hx).symm.trans (hψ z)

theorem weight_count (B : Block k G) :
    Nat.card (W p B) =
      Nat.card {c : Ordinary.Classes p ℂ G // assigned (integerReduction p k) (primitive B).central c} := by
  let σ := integerReduction p k
  refine count_quotient ((Weight.conjugacySetoid p G).comap
    (fun w : {w : Weight p G // AssignedTo σ w B} => w.val))
    (fun w => ⟨Quotient.mk _ (pair w.val),(assigned_iff σ B w.val).mp w.property⟩) ?_ ?_
  · intro w v
    rw [Subtype.ext_iff]
    exact ⟨fun h => Quotient.sound ((conjugate w.val v.val).mp h),
      fun h => (conjugate w.val v.val).mpr (Quotient.exact h)⟩
  · rintro ⟨X,hX⟩
    induction X using Quotient.inductionOn with
    | _ x =>
      obtain ⟨w,rfl⟩ := all_pairs x
      exact ⟨⟨w,(assigned_iff σ B w).mpr hX⟩,rfl⟩

end OAI.BlockwiseAW.Comparison

namespace AWC
open OAI.BlockwiseAW.Comparison

/-- The numerical equality using OpenAI's own counts and choice of reduction. -/
theorem openai_blockwise (p : ℕ) [Fact p.Prime] (k G : Type) [Field k] [IsAlgClosed k]
    [CharP k p] [Group G] [Finite G] (B : OAI.BlockwiseAW.Block k G) :
    0 < OAI.BlockwiseAW.l B ∧ OAI.BlockwiseAW.l B = Nat.card (OAI.BlockwiseAW.W p B) := by
  rw [simple_count, weight_count]
  obtain ⟨X,hX⟩ := (primitive B).simple
  exact ⟨Nat.card_pos_iff.mpr ⟨⟨⟨X,hX⟩⟩,inferInstance⟩,
    AWC.blockwise_alperin_weight_characters p k ℂ G (OAI.BlockwiseAW.integerReduction p k) _ (primitive B)⟩

end AWC

#print axioms AWC.openai_blockwise
