import CyclicSelection
import TauCeti.RepresentationTheory.Simple.FDRepClassesOver
import TauCeti.RepresentationTheory.AsModule
noncomputable section
open CategoryTheory Function MonoidAlgebra
namespace AWC.Cyclic
universe u
variable {G H A k : Type u} [Group G] [Group H] [Group A] [Field k]
variable [Finite G] [Finite H]

def fd (X : SimpleClass k G) : FDRep k G := FDRep.of X.out.ρ

instance fdSimple (X : SimpleClass k G) : Simple (fd X) :=
  (FDRep.simple_iff_isIrreducible _).mpr X.out.irr

theorem fd_eq {X Y : SimpleClass k G} : Nonempty (fd X ≅ fd Y) ↔ X = Y := by
  rw [TauCeti.nonempty_fdRepIso_iff]
  change Nonempty (X.out.ρ.Equiv Y.out.ρ) ↔ _
  rw [← Irrep.cls_eq_iff]
  rw [show X.out.cls = X from Quotient.out_eq X,show Y.out.cls = Y from Quotient.out_eq Y]

omit [Finite G] in
theorem act_of (X : SimpleClass k G) (g : G) (v : M X) :
    act X (of k G g) v = X.out.ρ g v := by
  change X.out.ρ.asAlgebraHom (of k G g) v = _
  rw [Representation.asAlgebraHom_of]

def ofFD (X : FDRep k G) [Simple X] : Irrep k G :=
  { V := X, ρ := X.ρ, irr := (FDRep.simple_iff_isIrreducible _).mp inferInstance }

theorem fd_surj (X : FDRep k G) [Simple X] : Nonempty (fd (ofFD X).cls ≅ X) := by
  apply TauCeti.nonempty_fdRepIso_iff.mpr
  exact (Irrep.cls_eq_iff _ (ofFD X)).mp (Quotient.out_eq (ofFD X).cls)

namespace Over
variable (e : Over G H A) {X : SimpleClass k G} {Y : SimpleClass k H}
theorem above_iff : e.Above X Y ↔ (fd Y).LiesOver e.inc (fd X) := by
  constructor
  · rintro ⟨f,hf,ht⟩
    simp only [act_of] at ht
    let t : X.out.ρ.IntertwiningMap ((fd Y).ρ.comp e.inc) :=
      ⟨f, fun g => LinearMap.ext fun v => ht g v⟩
    exact FDRep.liesOver_of_intertwiningMap _ _ t fun h => hf (congrArg Representation.IntertwiningMap.toLinearMap h)
  · rintro ⟨f,hf⟩
    refine ⟨f.hom.hom.hom, ?_, ?_⟩
    · intro h
      apply hf
      apply Action.Hom.ext
      ext v
      exact LinearMap.congr_fun h v
    · intro g v
      rw [act_of,act_of]
      exact ConcreteCategory.congr_hom (f.comm g) v

def aboveEquiv (X : SimpleClass k G) :
    {Y : SimpleClass k H // e.Above X Y} ≃ TauCeti.SimpleFDRepClassesOver e.inc (fd X) := by
  let f : {Y : SimpleClass k H // e.Above X Y} → TauCeti.SimpleFDRepClassesOver e.inc (fd X) :=
    fun y => TauCeti.SimpleFDRepClassesOver.mk (fd y.val) (e.above_iff.mp y.property)
  apply Equiv.ofBijective f
  constructor
  · intro y z h
    exact Subtype.ext (fd_eq.mp ((TauCeti.SimpleFDRepClassesOver.mk_eq_mk_iff _ _ _ _).mp h))
  · intro c
    induction c using TauCeti.SimpleFDRepClassesOver.ind with
    | h U hU hu =>
      obtain ⟨i⟩ := fd_surj U
      exact ⟨⟨(ofFD U).cls,e.above_iff.mpr (hu.of_iso_left i.symm)⟩,
        (TauCeti.SimpleFDRepClassesOver.mk_eq_mk_iff _ _ _ _).mpr ⟨i⟩⟩
end Over
end AWC.Cyclic
