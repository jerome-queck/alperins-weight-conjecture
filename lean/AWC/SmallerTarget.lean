module

public import AWC.SheetBounds

/-! # The same generating system works for subgroups of the chosen finite target -/

@[expose] public section
noncomputable section
namespace AWC.Sheets
open Function
variable {G J H : Type*} [Group G] [Group J] [Group H] {r : ℕ} {a : Fin r → J}

theorem Realizes.smaller (h : Realizes a G) (ha : Loops a) (f : H →* G) (hf : Injective f) :
    Realizes a H := by
  intro b hb
  have hp := congrArg f hb
  rw [map_list_prod,List.map_ofFn,map_one] at hp
  obtain ⟨ψ,hψ⟩ := h _ hp
  have hr : ⊤ ≤ f.range.comap ψ := by
    rw [← ha.gen,Subgroup.closure_le]
    rintro _ ⟨i,rfl⟩
    exact ⟨b i,(hψ i).symm⟩
  let ρ := ψ.codRestrict f.range (fun x => hr (Subgroup.mem_top x))
  let e := MonoidHom.ofInjective hf
  refine ⟨e.symm.toMonoidHom.comp ρ,fun i => ?_⟩
  exact e.symm_apply_eq.mpr (Subtype.ext (hψ i))

def Double.embed (H : Subgroup G) : Double H →* Double G where
  toFun x := ⟨x.l,x.r,x.s⟩
  map_one' := rfl
  map_mul' x y := by
    obtain ⟨x,y,t⟩ := x
    cases t <;> rfl

theorem Double.embed_inj (H : Subgroup G) : Injective (embed H) :=
  fun _ _ e => same (Subtype.ext (congrArg l e)) (Subtype.ext (congrArg r e)) (congrArg (fun z : Double G => z.s) e)

theorem Realizes.subgroup (h : Realizes a (Double G)) (ha : Loops a) (H : Subgroup G) :
    Realizes a (Double H) :=
  h.smaller ha _ (Double.embed_inj H)

end AWC.Sheets
