import CyclicConj
import AWC.Transfer
import Block.MassChain

open scoped MonoidAlgebra

namespace AWC.Cyclic.Over

open AWC.Block

universe u
variable {G H A k : Type u} [Group G] [Group H] [Group A] [Field k]

/-- Ambient conjugation preserves the pushed element, by compatibility of the
embedding with the transported conjugation action. -/
theorem push_conj_eq (e : Over G H A) {b : k[G]}
    (stable : ∀ h : H, push (e.conj h).toMonoidHom b = b) (h : H) :
    push (MulAut.conj h).toMonoidHom (push e.inc b) = push e.inc b := by
  have hcomp : (MulAut.conj h).toMonoidHom.comp e.inc =
      e.inc.comp (e.conj h).toMonoidHom := MonoidHom.ext fun g => (e.conj_spec h g).symm
  rw [push_comp, hcomp, ← push_comp, stable h]

/-- An ambient-conjugation-stable group algebra element embeds centrally. -/
theorem central_push (e : Over G H A) {b : k[G]}
    (stable : ∀ h : H, push (e.conj h).toMonoidHom b = b) :
    Central (push e.inc b) := by
  apply central_of_coeff
  intro x y h
  obtain ⟨g, rfl⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  have he := congrArg (fun a : k[H] => a.coeff (g * x * g⁻¹)) (e.push_conj_eq stable g)
  change (MonoidAlgebra.domCongr k k (MulAut.conj g) (push e.inc b)).coeff _ = _ at he
  rwa [MonoidAlgebra.coeff_domCongr, show g * x * g⁻¹ = MulAut.conj g x from rfl,
    MulEquiv.symm_apply_apply] at he

end AWC.Cyclic.Over

#print axioms AWC.Cyclic.Over.central_push
