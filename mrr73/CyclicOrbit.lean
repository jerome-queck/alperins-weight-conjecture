import CyclicBridge
import CyclicConj
import CyclicAction
import CyclicInduction

noncomputable section

open CategoryTheory
open Representation (IntertwiningMap)

namespace AWC.Cyclic.Over

universe u
variable {k G H A : Type u} [Field k] [Group G] [Group H] [Group A]
  [Finite G] [Finite H] [IsAlgClosed k]

variable (e : Over G H A)

omit [Finite G] [Finite H] [IsAlgClosed k] in
private theorem above_rep (S : Irrep k G) (Y : SimpleClass k H) :
    e.Above S.cls Y ↔ ∃ f : IntertwiningMap S.ρ (Y.out.ρ.comp e.inc), f ≠ 0 := by
  have h : Nonempty (S.cls.out.ρ.Equiv S.ρ) :=
    (Irrep.cls_eq_iff _ _).mp (Quotient.out_eq S.cls)
  obtain ⟨j⟩ := h
  constructor
  · rintro ⟨f, hf, hcomm⟩
    simp only [act_of] at hcomm
    let f' : IntertwiningMap S.cls.out.ρ (Y.out.ρ.comp e.inc) :=
      LinearMap.intertwiningMap_of_isIntertwiningMap _ _ f hcomm
    refine ⟨f'.comp j.symm.toIntertwiningMap, ?_⟩
    intro hz
    apply hf
    ext x
    have hx := DFunLike.congr_fun hz (j x)
    change f (j.symm (j x)) = 0 at hx
    rw [show j.symm (j x) = x from j.toLinearEquiv.symm_apply_apply x] at hx
    exact hx
  · rintro ⟨f, hf⟩
    let g := f.comp j.toIntertwiningMap
    refine ⟨g.toLinearMap, ?_, ?_⟩
    · intro hz
      apply hf
      ext x
      have hx := LinearMap.congr_fun hz (j.symm x)
      change f (j (j.symm x)) = 0 at hx
      simpa using hx
    · simp only [act_of]
      exact IntertwiningMap.isIntertwining _ _ g

private def twist (Y : SimpleClass k H) (X : Irrep k G) (h : H)
    (f : IntertwiningMap X.ρ (Y.out.ρ.comp e.inc)) :
    IntertwiningMap (X.ρ.comp (e.conj h⁻¹).toMonoidHom) (Y.out.ρ.comp e.inc) :=
  LinearMap.intertwiningMap_of_isIntertwiningMap _ _ (Y.out.ρ h ∘ₗ f.toLinearMap)
    (fun g v => by
      simp only [MonoidHom.comp_apply, LinearMap.comp_apply, IntertwiningMap.coe_toLinearMap]
      rw [IntertwiningMap.isIntertwining]
      change Y.out.ρ h (Y.out.ρ (e.inc (e.conj h⁻¹ g)) (f v)) =
        Y.out.ρ (e.inc g) (Y.out.ρ h (f v))
      rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, e.conj_spec]
      simp [mul_assoc])

omit [Finite G] [Finite H] [IsAlgClosed k] in
private theorem above_smul (X : Irrep k G) (Y : SimpleClass k H) (h : H)
    (hX : e.Above X.cls Y) :
    letI := simpleAction (k := k) e.conj
    e.Above (h • X.cls) Y := by
  obtain ⟨f, hf⟩ := (e.above_rep X Y).mp hX
  change e.Above (X.inflate (e.conj h⁻¹).toMonoidHom (e.conj h⁻¹).surjective).cls Y
  refine (e.above_rep _ Y).mpr ⟨e.twist Y X h f, ?_⟩
  intro hz
  apply hf
  ext v
  exact (Y.out.ρ.apply_bijective h).injective (by
    have hv := DFunLike.congr_fun hz v
    change Y.out.ρ h (f v) = 0 at hv
    simpa using hv)

omit [Finite G] [IsAlgClosed k] in
private theorem above_same_orbit (X Z : Irrep k G) (Y : SimpleClass k H)
    (hX : e.Above X.cls Y) (hZ : e.Above Z.cls Y) :
    letI := simpleAction (k := k) e.conj
    Z.cls ∈ MulAction.orbit H X.cls := by
  let _ := simpleAction (k := k) e.conj
  let T := Y.out.ρ
  let R := T.comp e.inc
  let : e.inc.range.Normal := e.exact ▸ inferInstance
  let : Representation.IsSemisimpleRepresentation R :=
    Representation.isSemisimpleRepresentation_comp_of_normal_range T e.inc
  obtain ⟨f, hf⟩ := (e.above_rep X Y).mp hX
  obtain ⟨g, hg⟩ := (e.above_rep Z Y).mp hZ
  obtain ⟨p, hp⟩ := FDRep.retract_of_injective_of_semisimple g
    ((Representation.IsIrreducible.injective_or_eq_zero g).resolve_right hg)
  set J := ⨆ h : H, LinearMap.range (T h ∘ₗ f.toLinearMap)
  have hmap (h : H) : J.map (T h) ≤ J := by
    change (⨆ s : H, LinearMap.range (T s ∘ₗ f.toLinearMap)).map (T h) ≤ J
    rw [Submodule.map_iSup]
    refine iSup_le fun s => ?_
    rw [LinearMap.range_comp, ← Submodule.map_comp, ← Module.End.mul_eq_comp, ← map_mul,
      ← LinearMap.range_comp]
    exact le_iSup (fun s : H => LinearMap.range (T s ∘ₗ f.toLinearMap)) (h * s)
  let C : Subrepresentation T := ⟨J, fun h _ hx => hmap h ⟨_, hx, rfl⟩⟩
  have htop : J = ⊤ := by
    rcases Y.out.irr.eq_bot_or_eq_top C with h | h
    · exfalso
      apply hf
      ext v
      have hv : f v ∈ C.toSubmodule := Submodule.mem_iSup_of_mem 1
        (by simp)
      rw [h, Subrepresentation.toSubmodule_bot] at hv
      exact hv
    · exact congrArg Subrepresentation.toSubmodule h
  obtain ⟨h, hh⟩ : ∃ h : H, p.comp (e.twist Y X h f) ≠ 0 := by
    by_contra! hn
    have hz : J ≤ LinearMap.ker p.toLinearMap := by
      refine iSup_le fun h => ?_
      rintro _ ⟨x, rfl⟩
      exact DFunLike.congr_fun (hn h) x
    rw [htop, top_le_iff] at hz
    have hzero : p = 0 := IntertwiningMap.ext (LinearMap.ker_eq_top.mp hz)
    obtain ⟨v, hv⟩ := exists_ne (0 : Z.V)
    exact hv (by simpa [hzero] using (DFunLike.congr_fun hp v).symm)
  let X' := X.inflate (e.conj h⁻¹).toMonoidHom (e.conj h⁻¹).surjective
  let t : IntertwiningMap X'.ρ Z.ρ := p.comp (e.twist Y X h f)
  let E : X'.ρ.Equiv Z.ρ := Representation.Equiv.mk
    (LinearEquiv.ofBijective t.toLinearMap
      ⟨(Representation.IsIrreducible.injective_or_eq_zero t).resolve_right hh,
       (Representation.IsIrreducible.surjective_or_eq_zero t).resolve_right hh⟩)
    (fun a => t.isIntertwining' a)
  exact MulAction.mem_orbit_iff.mpr ⟨h, (Irrep.cls_eq_iff _ _).mpr ⟨E⟩⟩

omit [Finite G] [IsAlgClosed k] in
/-- The simple constituents of restriction form one ambient conjugacy orbit. -/
theorem above_iff_mem_orbit (Y : SimpleClass k H) :
    letI := simpleAction (k := k) e.conj
    ∃ X : SimpleClass k G, ∀ Z, e.Above Z Y ↔ Z ∈ MulAction.orbit H X := by
  let _ := simpleAction (k := k) e.conj
  let T := Y.out.ρ.comp e.inc
  obtain ⟨S, hS⟩ := Representation.exists_isAtom T
  let X : Irrep k G :=
    { V := S.toSubmodule
      ρ := S.toRepresentation
      irr := Representation.isIrreducible_toRepresentation_of_isAtom hS }
  let f : IntertwiningMap X.ρ T :=
    LinearMap.intertwiningMap_of_isIntertwiningMap _ _ S.toSubmodule.subtype fun _ _ => rfl
  have hf : f ≠ 0 := by
    intro h
    apply hS.1
    apply Subrepresentation.toSubmodule_injective
    rw [Subrepresentation.toSubmodule_bot, eq_bot_iff]
    intro v hv
    exact DFunLike.congr_fun h (⟨v, hv⟩ : X.V)
  have hX := (e.above_rep X Y).mpr ⟨f, hf⟩
  refine ⟨X.cls, fun Z => ?_⟩
  have hz : Z.out.cls = Z := Quotient.out_eq Z
  rw [← hz]
  refine ⟨fun hZ => e.above_same_orbit X Z.out Y hX hZ, ?_⟩
  rintro ⟨h, hh⟩
  rw [← hh]
  exact e.above_smul X Y h hX

end AWC.Cyclic.Over

#print axioms AWC.Cyclic.Over.above_iff_mem_orbit
