module

public import AWC.Fixed

/-! Inflation along epimorphisms is fully faithful. It is essentially surjective
on simple representations if the kernel is a p-group. -/

@[expose] public section

noncomputable section
namespace AWC
universe u
variable {p : ℕ} {k G H : Type u} [Field k] [Group G] [Group H]
  {V : Type u} [AddCommGroup V] [Module k V]

theorem irreducible_comp_iff (f : G →* H) (hf : Function.Surjective f)
    (ρ : Representation k H V) :
    Representation.IsIrreducible (ρ.comp f) ↔ Representation.IsIrreducible ρ := by
  let e : Subrepresentation (ρ.comp f) ≃o Subrepresentation ρ :=
    { toFun := fun W => ⟨W.toSubmodule, by
        intro h
        obtain ⟨g, rfl⟩ := hf h
        exact W.apply_mem_toSubmodule g⟩
      invFun := fun W => ⟨W.toSubmodule, fun g => W.apply_mem_toSubmodule (f g)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  exact e.isSimpleOrder_iff

def Irrep.inflate (f : G →* H) (hf : Function.Surjective f) (S : Irrep k H) : Irrep k G where
  V := S.V
  ρ := S.ρ.comp f
  irr := (irreducible_comp_iff f hf _).mpr S.irr

theorem Irrep.inflate_iso_iff (f : G →* H) (hf : Function.Surjective f) (S T : Irrep k H) :
    Nonempty ((S.inflate f hf).ρ.Equiv (T.inflate f hf).ρ) ↔ Nonempty (S.ρ.Equiv T.ρ) := by
  constructor
  · rintro ⟨e⟩
    refine ⟨.mk e.toLinearEquiv ?_⟩
    intro h
    obtain ⟨g, rfl⟩ := hf h
    exact e.isIntertwining' g
  · rintro ⟨e⟩
    exact ⟨.mk e.toLinearEquiv fun g => e.isIntertwining' (f g)⟩

def inflate (f : G →* H) (hf : Function.Surjective f) : SimpleClass k H → SimpleClass k G :=
  Quotient.map (Irrep.inflate f hf) (fun {S T} => (Irrep.inflate_iso_iff f hf S T).mpr)

theorem inflate_injective (f : G →* H) (hf : Function.Surjective f) :
    Function.Injective (inflate (k := k) f hf) := by
  intro x y
  induction x using Quotient.inductionOn with
  | _ S =>
    induction y using Quotient.inductionOn with
    | _ T =>
      exact fun h => Quotient.sound ((Irrep.inflate_iso_iff f hf S T).mp (Quotient.exact h))

theorem Irrep.inflated_of_factors (f : G →* H) (hf : Function.Surjective f)
    (S : Irrep k G) (σ : Representation k H S.V) (hσ : σ.comp f = S.ρ) :
    ∃ T : Irrep k H, (T.inflate f hf).cls = S.cls := by
  let T : Irrep k H :=
    { V := S.V, ρ := σ
      irr := (irreducible_comp_iff f hf σ).mp (by rw [hσ]; exact S.irr) }
  refine ⟨T, (Irrep.cls_eq_iff _ _).mpr ⟨.mk (LinearEquiv.refl k S.V) ?_⟩⟩
  intro g
  change (σ.comp f) g = S.ρ g
  rw [hσ]

theorem inflate_surjective_of_pKernel [Fact p.Prime] [CharP k p] [Finite G]
    (f : G →* H) (hf : Function.Surjective f) (hker : IsPGroup p f.ker) :
    Function.Surjective (inflate (k := k) f hf) := by
  intro x
  induction x using Quotient.inductionOn with
  | _ S =>
    let e := QuotientGroup.quotientKerEquivOfSurjective f hf
    let τ := QuotientGroup.lift f.ker S.ρ (S.trivial_on_normal f.ker hker)
    have he (g : G) : e.symm (f g) = (g : G ⧸ f.ker) := by
      apply e.injective
      rw [e.apply_symm_apply]
      rfl
    obtain ⟨T, hT⟩ := S.inflated_of_factors f hf (τ.comp e.symm.toMonoidHom) (by
      apply MonoidHom.ext
      intro g
      change τ (e.symm (f g)) = S.ρ g
      rw [he]
      rfl)
    exact ⟨T.cls, hT⟩

theorem l_of_pKernel [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [Finite G]
    (f : G →* H) (hf : Function.Surjective f) (hker : IsPGroup p f.ker) :
    l k G = l k H :=
  Nat.card_congr (Equiv.ofBijective (inflate (k := k) f hf)
    ⟨inflate_injective f hf, inflate_surjective_of_pKernel f hf hker⟩).symm

theorem l_quotient [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [Finite G]
    (P : Subgroup G) [P.Normal] (hP : IsPGroup p P) :
    l k G = l k (G ⧸ P) :=
  l_of_pKernel (p := p) k (QuotientGroup.mk' P) (QuotientGroup.mk'_surjective P)
    (by rw [QuotientGroup.ker_mk']; exact hP)

theorem inflate_surjective_of_equiv (e : G ≃* H) :
    Function.Surjective (inflate (k := k) e.toMonoidHom e.surjective) := by
  intro x
  induction x using Quotient.inductionOn with
  | _ S =>
    obtain ⟨T, hT⟩ := S.inflated_of_factors e.toMonoidHom e.surjective
      (S.ρ.comp e.symm.toMonoidHom) (by ext g; simp)
    exact ⟨T.cls, hT⟩

theorem l_congr (k : Type u) [Field k] (e : G ≃* H) : l k G = l k H :=
  Nat.card_congr (Equiv.ofBijective (inflate (k := k) e.toMonoidHom e.surjective)
    ⟨inflate_injective _ _, inflate_surjective_of_equiv e⟩).symm

end AWC
