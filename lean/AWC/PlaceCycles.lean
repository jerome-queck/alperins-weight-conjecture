module

public import AWC.CurveMotion
public import AWC.BranchIndex

/-! # Turning a cyclic list of places into a period condition on its support -/

@[expose] public section
noncomputable section
namespace AWC.Ell
open WeierstrassCurve AWC.Valued AWC.Curve TauCeti
open scoped WeierstrassCurve
variable {κ T : Type} [Field κ] [Field T] [Algebra κ T] 
    [DecidableEq κ] [DecidableEq T] {W : WeierstrassCurve κ} [W.IsElliptic]
    {n : ℕ} {δ : Gal(T/κ)} {P : W.toAffine.Point}

open Function
variable {S E : Type} [Field S] [Field E] [Algebra S E]
    {σ : S ≃+* S} {ρ : E ≃+* E} {j m : ℕ}

theorem periodic_mod {X : Type*} {f : ℕ → X} (hp : ∀ i, f (i+n) = f i) (i : ℕ) :
    f (i%n) = f i := by
  have h (a k : ℕ) : f (a+n*k) = f a := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,← add_assoc,hp,ih]
  exact (h (i%n) (i/n)).symm.trans (congrArg _ (Nat.mod_add_div i n))

theorem place_cycles (he : Extends ρ σ) (hn : 0 < n) (f : ℕ → Place S E)
    (hp : ∀ i, f (i+n) = f i) (hi : Injective fun i : Fin n => f i.val)
    (hs : ∀ i, Place.equivOfRingEquiv σ ρ he (f i) = f (i+j))
    (hm : ∀ i, n ∣ j*i → m ∣ i) :
    Cycles he (labels (fun i : Fin n => f i.val)) m := by
  have hv (a i : ℕ) (x : E) : (f (a+j*i)).valuation ((ρ^i) x) = (f a).valuation x := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.mul_succ,← add_assoc,← hs,Place.valuation_equivOfRingEquiv,pow_succ',
        RingAut.mul_apply,ρ.symm_apply_apply,ih]
  constructor
  · intro V hV
    obtain ⟨a,rfl⟩ := mem_labels.mp hV
    rw [hs,mem_labels]
    exact ⟨⟨_,Nat.mod_lt _ hn⟩,periodic_mod hp _⟩
  intro V hV i he'
  obtain ⟨a,rfl⟩ := mem_labels.mp hV
  have eq : f (a.val+j*i) = f a.val := by
    ext z
    obtain ⟨x,rfl⟩ := (ρ^i).surjective z
    rw [hv,he']
  have hf : (⟨_,Nat.mod_lt (a.val+j*i) hn⟩ : Fin n) = a := hi ((periodic_mod hp _).trans eq)
  have h : a.val + j*i ≡ a.val + 0 [MOD n] := by
    rw [Nat.ModEq,add_zero,Nat.mod_eq_of_lt a.isLt]
    exact congrArg Fin.val hf
  exact hm _ (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' _ h))

omit [W.IsElliptic] in
theorem mark_add (P : W.toAffine.Point) (δ : Gal(T/κ)) (Q : (W⁄T).toAffine.Point) (i j : ℕ) :
    act (δ^j) (mark P δ Q i) + base T (j • P) = mark P δ Q (i+j) := by
  rw [mark,mark,map_add,map_nsmul,act_base,map_nsmul,add_assoc,← add_nsmul,← act_mul,
    ← pow_add,add_comm j i]

theorem cycles_by_shift (δ : Gal(T/κ)) (P : W.toAffine.Point)
    (hn : 0 < n) (f : ℕ → (W⁄T).toAffine.Point)
    (hp : ∀ i, f (i+n) = f i) (hi : Injective fun i : Fin n => f i.val)
    (hs : ∀ i, act δ (f i) + base T P = f (i+j))
    (hm : ∀ i, n ∣ j*i → m ∣ i) :
    Cycles (shift_over δ P) (labels (fun i : Fin n => place (f i.val))) m :=
  place_cycles _ hn (fun i => place (f i)) (fun i => congrArg _ (hp i))
    (place_inj.comp hi) (fun i => (shift_place _ _ _).trans (congrArg _ (hs i))) hm

end AWC.Ell
