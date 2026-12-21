-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.SectionComparison
public import AWC.SeparateValuations
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.PGroup

/-! # Independent residue lifts and the inertia group -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Module Function

section
variable {K Γ E I : Type*} [Field K] [Field E] [Algebra K E]
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ} {w : I → Valuation E Γ}

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

section
variable [Fintype I] (hw : Over v w) (ho : Surjective v) (hd : Injective w)
    (r : ∀ i, Reduction (w i) L)
include hw ho hd

theorem lift_at (i : I) (a : L) :
    ∃ z : E, Bounded w z ∧ (r i).red z = a ∧ ∀ j, i ≠ j → (r j).red z = 0 := by
  obtain ⟨b,hb,hi,hj⟩ := separate hw ho hd i Finset.univ
  have hn : (r i).red b ≠ 0 := fun h =>
    (lt_irrefl _ ((hi.symm.trans_lt (((r i).zero (hb _)).mp h))))
  obtain ⟨x,hx,hax⟩ := (r i).onto (a / (r i).red b)
  obtain ⟨y,hy,hc,_⟩ := bounded_lift hw ho x
  have he := ((r i).eq hx (hy _)).mpr (hc i hx)
  refine ⟨y*b,fun j => ?_,?_,?_⟩
  · rw [map_mul]; exact (mul_le_of_le_one_right zero_le (hb _)).trans (hy _)
  · rw [(r i).mul (hy _) (hb _),← he,hax,div_mul_cancel₀ _ hn]
  · intro j h
    rw [(r j).mul (hy _) (hb _),((r j).zero (hb _)).mpr (hj _ (Finset.mem_univ _) h),mul_zero]

theorem simultaneous (a : I → L) : ∃ z : E, Bounded w z ∧ ∀ i, (r i).red z = a i := by
  classical
  choose x hx hs ht using fun i => lift_at hw ho hd r i (a i)
  refine ⟨∑ i, x i,fun j => (w j).map_sum_le fun i _ => hx i j,fun j => ?_⟩
  rw [(r j).sum (fun i _ => hx i j),Finset.sum_eq_single j]
  · exact hs _
  · exact fun i _ h => ht _ _ h
  · simp

end

/-! ## The sum of degrees of the residue fields is bounded by the extension degree -/

namespace Places
variable (P : Places v w k (fun _ => L))

theorem lift_independent {J : Type*} {f : J → I → L} (h : LinearIndependent k f)
    (x : J → E) (hx : ∀ j, Bounded w (x j)) (hf : ∀ j i, (P.res i).red (x j) = f j i) :
    LinearIndependent K x := by
  apply linearIndependent_iff'.mpr
  intro t a ha j hj
  by_contra hn
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image t (fun r => v (a r)) ⟨j,hj⟩
  have hp : 0 < v (a m) := (pos_of_ne_zero (mt (v.zero_iff.mp) hn)).trans_le (hmax j hj)
  let b := fun i => (a m)⁻¹ * a i
  have hb (l) (hl : l ∈ t) : v (b l) ≤ 1 := by
    rw [show b l = (a m)⁻¹ * a l from rfl,map_mul,map_inv₀,inv_mul_le_one₀ hp]; exact hmax l hl
  have hz : (∑ l ∈ t, b l • x l) = 0 := by
    simp only [b,mul_smul,← Finset.smul_sum,ha,smul_zero]
  have he : (∑ l ∈ t, P.base.red (b l) • f l) = 0 := by
    funext i
    rw [Finset.sum_apply,Pi.zero_apply]
    have hred := congrArg (P.res i).red hz
    rw [(P.res i).sum (fun l hl => by
      rw [P.over.smul]
      exact (mul_le_of_le_one_right zero_le (hx l i)).trans (hb _ hl)),
      Reduction.at_zero] at hred
    refine Eq.trans (Finset.sum_congr rfl ?_) hred
    intro l hl
    rw [Pi.smul_apply,Algebra.smul_def,Algebra.smul_def,
      (P.res i).mul (by rw [P.over i]; exact hb _ hl) (hx l _),P.compat _ (hb _ hl),hf]
  have hem := linearIndependent_iff'.mp h t (fun j => P.base.red (b j)) he m hm
  have hm₀ : a m ≠ 0 := fun ha => hp.ne' (by rw [ha,map_zero])
  rw [show b m = 1 from inv_mul_cancel₀ hm₀,P.base.one] at hem
  exact one_ne_zero hem

variable [Fintype I] [FiniteDimensional K E]

include P in
theorem upper (ho : Surjective v) (hd : Injective w) :
    finrank k (I → L) ≤ finrank K E ∧ FiniteDimensional k (I → L) := by
  classical
  let b := Module.Basis.ofVectorSpace k (I → L)
  choose x hx hf using fun i => simultaneous P.over ho hd P.res (b i)
  have hi := P.lift_independent b.linearIndependent x hx hf
  let _ := hi.finite
  let _ := Fintype.ofFinite (Module.Basis.ofVectorSpaceIndex k (I → L))
  exact ⟨(finrank_eq_card_basis b).trans_le hi.fintype_card_le_finrank,Module.Finite.of_basis b⟩

include P in
theorem finite [Nonempty I] (ho : Surjective v) (hd : Injective w) :
    FiniteDimensional k L := by
  let _ := (P.upper ho hd).2
  exact FiniteDimensional.of_injective (LinearMap.const (R := k) (ι := I))
    fun _ _ h => congrFun h (Classical.arbitrary I)

include P in
theorem sum_le [FiniteDimensional k L] (ho : Surjective v) (hd : Injective w) :
    Fintype.card I * finrank k L ≤ finrank K E := by
  simpa only [finrank_pi_fintype,Finset.sum_const,Finset.card_univ,smul_eq_mul] using
    (P.upper ho hd).1

end Places

end

/-! ## Residue maps of isometries -/

section
open Function
variable {B Y E L Γ : Type*} [Field B] [Field Y] [Field E] [Field L]
    [LinearOrderedCommGroupWithZero Γ] {u : Valuation B Γ} {w : Valuation Y Γ}
    {r : Reduction u E} {s : Reduction w L}

theorem reduce_map (r : Reduction u E) (s : Reduction w L)
    (f : B →+* Y) (h : ∀ x, w (f x) = u x) :
    ∃ g : E →+* L, ∀ x, u x ≤ 1 → g (r.red x) = s.red (f x) := by
  choose a ha he using r.onto
  let g := fun b => s.red (f (a b))
  have hg (x : B) (hx : u x ≤ 1) : g (r.red x) = s.red (f x) := by
    apply (s.eq (by rw [h];exact ha _) (by rw [h];exact hx)).mpr
    rw [← map_sub,h]
    exact (r.eq (ha _) hx).mp (he _)
  refine ⟨{ toFun := g
            map_one' := by simpa only [r.one,map_one,s.one] using hg 1 (map_one u).le
            map_zero' := by simpa only [r.at_zero,map_zero,s.at_zero] using hg 0 (by simp)
            map_add' := ?_
            map_mul' := ?_ },hg⟩
  swap
  · intro b c
    obtain ⟨x,hx,rfl⟩ := r.onto b
    obtain ⟨y,hy,rfl⟩ := r.onto c
    rw [← r.add hx hy,hg _ (u.map_add_le hx hy),map_add,s.add
      (by rw [h];exact hx) (by rw [h];exact hy),hg _ hx,hg _ hy]
  · intro b c
    obtain ⟨x,hx,rfl⟩ := r.onto b
    obtain ⟨y,hy,rfl⟩ := r.onto c
    have ht : u (x*y) ≤ 1 := by
      rw [map_mul]; exact (mul_le_of_le_one_right zero_le hy).trans hx
    rw [← r.mul hx hy,hg _ ht,map_mul,s.mul
      (by rw [h];exact hx) (by rw [h];exact hy),hg _ hx,hg _ hy]

structure Lifts (r : Reduction u E) (τ : B ≃+* B) (ρ : E ≃+* E) : Prop where
  val : ∀ x, u (τ x) = u x
  red : ∀ x, u x ≤ 1 → ρ (r.red x) = r.red (τ x)

theorem reduce_motion (r : Reduction u E) (τ : B ≃+* B) (h : ∀ x, u (τ x) = u x) :
    ∃ ρ : E ≃+* E, Lifts r τ ρ := by
  obtain ⟨g,hg⟩ := reduce_map r r τ.toRingHom h
  have hs : Surjective g := by
    intro a
    obtain ⟨x,hx,rfl⟩ := r.onto a
    have he : u (τ.symm x) ≤ 1 := by rw [← h (τ.symm _),τ.apply_symm_apply]; exact hx
    exact ⟨r.red (τ.symm x),(hg _ he).trans (congrArg r.red (τ.apply_symm_apply x))⟩
  exact ⟨RingEquiv.ofBijective g ⟨g.injective,hs⟩,h,hg⟩

end

/-! ## The action of valuation-preserving automorphisms on the residue field -/

section
variable {K E k L Γ : Type*} [Field K] [Field E] [Algebra K E]
    [Field k] [Field L] [Algebra k L]
    [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ} {u : Valuation E Γ}

structure Prolongation (r : Reduction v k) (s : Reduction u L) : Prop where
  over : ∀ a, u (algebraMap K E a) = v a
  restrict : ∀ a, v a ≤ 1 → s.red (algebraMap K E a) = algebraMap k L (r.red a)

def Preserves (u : Valuation E Γ) (g : Gal(E/K)) : Prop := ∀ x, u (g x) = u x

namespace Prolongation
variable {r : Reduction v k} {s : Reduction u L} (P : Prolongation r s)
    {g : Gal(E/K)} (h : Preserves u g)
include P h

theorem exists_action :
    ∃ σ : Gal(L/k), ∀ x, u x ≤ 1 → σ (s.red x) = s.red (g x) := by
  obtain ⟨σ,hσ⟩ := reduce_motion s g.toRingEquiv h
  refine ⟨AlgEquiv.ofCommutes σ ?_,hσ.red⟩
  intro b
  obtain ⟨x,hx,rfl⟩ := r.onto b
  rw [← P.restrict _ hx,hσ.red _ (by rw [P.over];exact hx)]
  exact congrArg s.red (g.commutes _)

def act := (P.exists_action h).choose

theorem act_red {x : E} (hx : u x ≤ 1) :
    P.act h (s.red x) = s.red (g x) := (P.exists_action h).choose_spec _ hx

omit h in
def action (hall : ∀ g : Gal(E/K), Preserves u g) : Gal(E/K) →* Gal(L/k) where
  toFun g := P.act (hall g)
  map_one' := by
    apply AlgEquiv.ext
    intro b
    obtain ⟨x,hx,rfl⟩ := s.onto b
    rw [P.act_red _ hx]
    rfl
  map_mul' g j := by
    apply AlgEquiv.ext
    intro b
    obtain ⟨x,hx,rfl⟩ := s.onto b
    rw [AlgEquiv.mul_apply,P.act_red _ hx,P.act_red _ hx,
      P.act_red _ (by rw [hall j]; exact hx)]
    rfl

end Prolongation

end

/-! ## The kernel of a residue action in residue characteristic p -/

variable {K E k L Γ : Type*} [Field K] [Field E] [Algebra K E]
    [Field k] [Field L] [Algebra k L]
    [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ} {u : Valuation E Γ}

theorem trace_difference (g : Gal(E/K)) (x : E) {m : ℕ} (hg : g^m = 1) (c : K) :
    ∑ i ∈ Finset.range m, (g^i) (c • (g x - x)) = 0 := by
  have h (i : ℕ) : (g^i) (c • (g x - x)) = c • ((g^(i+1)) x - (g^i) x) := by
    rw [map_smul,map_sub,pow_succ,AlgEquiv.mul_apply]
  simp only [h,← Finset.smul_sum]
  rw [Finset.sum_range_sub (fun j => (g^j) x),hg,pow_zero,sub_self,smul_zero]

namespace Prolongation
variable {r : Reduction v k} {s : Reduction u L} (P : Prolongation r s)
    (hall : ∀ g : Gal(E/K), Preserves u g) (ho : Surjective v) {p : ℕ} [CharP L p]
include ho

theorem prime_to_char {g : Gal(E/K)} (h : g ∈ (P.action hall).ker)
    {m : ℕ} (hm : ¬ p ∣ m) (hg : g^m = 1) : g = 1 := by
  apply AlgEquiv.ext
  intro x
  change g x = x
  by_contra hx
  have hn : u (g x - x) ≠ 0 := fun he => hx (sub_eq_zero.mp (u.zero_iff.mp he))
  obtain ⟨c,hc⟩ := ho (u (g x - x))⁻¹
  let y := c • (g x - x)
  have hy : u y = 1 := by
    rw [show y = c • (g x - x) from rfl,Algebra.smul_def,map_mul,P.over,hc,inv_mul_cancel₀ hn]
  have hred (i : ℕ) : s.red ((g^i) y) = s.red y := by
    have he : (P.action hall) (g^i) = 1 := by
      rw [map_pow,MonoidHom.mem_ker.mp h,one_pow]
    rw [← P.act_red (hall (g^i)) hy.le]
    change (P.action hall) (g^i) _ = _
    rw [he]; rfl
  have hs : s.red (∑ i ∈ Finset.range m, (g^i) y) = 0 := by
    rw [trace_difference _ _ hg,s.at_zero]
  rw [s.sum (fun i _ => by rw [hall (g^i),hy])] at hs
  simp only [hred,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hs
  have hn' : s.red y ≠ 0 := fun hh => hy.not_lt ((s.zero hy.le).mp hh)
  exact hm ((CharP.cast_eq_zero_iff L p _).mp ((mul_eq_zero.mp hs).resolve_right hn'))

theorem p_kernel [Fact p.Prime] [FiniteDimensional K E] :
    IsPGroup p (P.action hall).ker := by
  intro g
  obtain ⟨e,m,hm,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos g.val).ne' p
    (Fact.out : p.Prime).ne_one
  refine ⟨e,Subtype.ext ?_⟩
  change g.val ^ (p^e) = 1
  exact P.prime_to_char hall ho ((P.action hall).ker.pow_mem g.property _) hm
    (by rw [← pow_mul,← he,pow_orderOf_eq_one])

end Prolongation

end AWC.Valued
