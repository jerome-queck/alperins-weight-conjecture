module

public import Block.Tuning

/-! # The product relation synchronizes all inertia generators -/

@[expose] public section
noncomputable section
namespace AWC.Block.Marked
open Function Module IntermediateField TauCeti Subgroup AWC.Arithmetic AWC.Curve
open scoped Classical
universe u
open AWC.Sheets
variable {C F V : Type} [Field C] [Field F] [Field V]
    [Algebra C F] [Algebra C V] [Algebra F V] [IsScalarTower C F V]
    [FiniteDimensional F V] [IsGalois F V]
    {m r : ℕ} {g : Gal(V/F)} {P : Place C V} {z : C} {x : V}
variable {S : Finset (Place C F)} {v : Fin r → Place C V} {a : Fin r → Gal(V/F)}
    {i j : Fin r}

omit [Algebra C F] [Algebra C V] [IsScalarTower C F V] [FiniteDimensional F V]
    [IsGalois F V] in
theorem pair_character (hr : Realizes a (rootsOfUnity m C)) (h : i ≠ j)
    (ζ : rootsOfUnity m C) :
    ∃ χ : Gal(V/F) →* rootsOfUnity m C, χ (a i) = ζ ∧ χ (a j) = ζ⁻¹ ∧
      ∀ k, k ≠ i → k ≠ j → χ (a k) = 1 := by
  let u (k : Fin r) := (if k = i then ζ else 1) * (if k = j then ζ⁻¹ else 1)
  have hp : (List.ofFn u).prod = 1 := by
    rw [List.prod_ofFn]
    unfold u
    rw [Finset.prod_mul_distrib,Fintype.prod_ite_eq',Fintype.prod_ite_eq',mul_inv_cancel]
  obtain ⟨χ,hχ⟩ := hr _ hp
  exact ⟨χ,by rw [hχ]; simp [u,h],by rw [hχ];simp [u,h.symm],
    fun k hk hl => by rw [hχ];simp [u,hk,hl]⟩

theorem off_pair (hf : IsFunctionField C F) (hs : SphereData S v a)
    (hfix : ∀ k, k ≠ i → k ≠ j → a k x = x)
    {b : F} (hb : algebraMap F V b = x^m) (W : Place C F)
    (hi : W ≠ (v i).restrict C F) (hj : W ≠ (v j).restrict C F) :
    (m : ℤ) ∣ W.ord b := by
  by_cases hw : W ∈ points F v
  · obtain ⟨k,hk⟩ := mem_labels.mp hw
    have h : a k x = x := hfix k (by rintro rfl; exact hi hk.symm)
      (by rintro rfl;exact hj hk.symm)
    rw [← hk]
    exact order_dvd hb (fixed_at (hs.cyclic k) h)
  obtain ⟨P,rfl⟩ := Place.restrict_surjective (k:=C) (F:=F) (hf.finite_extension (E:=V)) W
  change (m : ℤ) ∣ (P.restrict C F).ord b
  apply order_dvd hb
  apply fixed_dvd
  intro g hg
  rw [hs.away P hw,Subgroup.mem_bot] at hg
  rw [hg]
  rfl

variable [IsAlgClosed C]

theorem tune_pair (hf : IsFunctionField C F) (hs : SphereData S v a)
    (hr : Realizes a (rootsOfUnity m C)) (h : i ≠ j) (ζ : rootsOfUnity m C) :
    ∃ c : ℤ, Tuned (v i) (a i) m (ζ.val : C) c ∧ Tuned (v j) (a j) m (ζ.val : C) c := by
  obtain ⟨χ,hi,hj,hk⟩ := pair_character hr h ζ
  obtain ⟨x,b,hx,hb,he⟩ := root_eigen χ
  have hn : b ≠ 0 := fun e => pow_ne_zero m hx (by rw [← hb,e,map_zero])
  have hfix (k : Fin r) (h1 : k ≠ i) (h2 : k ≠ j) : a k x = x := by
    rw [he,hk k h1 h2];simp
  have hd := balance hf (hs.distinct.ne h) hn (off_pair hf hs hfix hb)
  refine ⟨((v i).restrict C F).ord b,⟨x,hx,by rw [he,hi],order_formula hb _⟩,?_⟩
  apply Tuned.adjust (c := -((v j).restrict C F).ord b) _ (by rw [sub_neg_eq_add]; exact hd)
  refine ⟨x⁻¹,inv_ne_zero hx,?_,?_⟩
  · rw [map_inv₀,he,hj]
    change (algebraMap C V ((ζ.val⁻¹ : Cˣ) : C) * x)⁻¹ = _
    rw [Units.val_inv_eq_inv_val,map_inv₀,mul_inv_rev,inv_inv,mul_comm]
  rw [Place.ord_inv,mul_neg,order_formula hb,mul_neg]

theorem tune_all (hf : IsFunctionField C F) (hs : SphereData S v a)
    (hr : Realizes a (rootsOfUnity m C)) (h : i ≠ j) (ζ : rootsOfUnity m C) :
    ∃ c : ℤ, ∀ k, Tuned (v k) (a k) m (ζ.val : C) c := by
  obtain ⟨c,hc,_⟩ := tune_pair hf hs hr h ζ
  refine ⟨c,fun k => ?_⟩
  by_cases he : i = k
  · exact he ▸ hc
  obtain ⟨d,hd,ht⟩ := tune_pair hf hs hr he ζ
  exact ht.adjust (hc.congr hd (hs.cyclic i))

end AWC.Block.Marked
