import CyclicLocal

noncomputable section

namespace AWC.Cyclic.Over

universe u
variable {G H A : Type u} [Group G] [Group H] [Group A]

private theorem normalRange (e : Over G H A) : e.inc.range.Normal := by
  rw [e.exact]
  infer_instance

/-- Conjugation by the ambient group, transported to the embedded kernel. -/
def conj (e : Over G H A) : H →* MulAut G :=
  let _ := normalRange e
  (MulAut.congr (MonoidHom.ofInjective e.inj).symm).toMonoidHom.comp MulAut.conjNormal

theorem conj_spec (e : Over G H A) (h : H) (g : G) :
    e.inc (e.conj h g) = h * e.inc g * h⁻¹ := by
  let _ := normalRange e
  let i := MonoidHom.ofInjective e.inj
  change ((i (i.symm (MulAut.conjNormal h (i g)))) : H) = _
  rw [i.apply_symm_apply]
  rfl

theorem conj_inc (e : Over G H A) (g : G) :
    e.conj (e.inc g) = MulAut.conj g := by
  ext x
  apply e.inj
  rw [e.conj_spec, MulAut.conj_apply, map_mul, map_mul, map_inv]

end AWC.Cyclic.Over

#print axioms AWC.Cyclic.Over.conj_spec
