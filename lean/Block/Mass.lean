module

public import Block.Local

/-! # Blockwise counts under quotient by a normal p-subgroup -/

@[expose] public section
noncomputable section
namespace AWC.Block
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
universe u
variable {p : ℕ} {k G H : Type u} [Field k] [Group G] [Group H] [Finite G] [Finite H]

def term (E : k[G]) (Q : Subgroup G) : ℕ :=
  Nat.card (N Q) * projCount (atSubgroup Q E)

def mass (p : ℕ) (E : k[G]) : ℕ :=
  letI := Fintype.ofFinite (PSub p G)
  ∑ Q : PSub p G, term E Q.val

def Holds (p : ℕ) (E : k[G]) : Prop := Nat.card G * simpleCount E = mass p E

theorem term_bot (E : k[G]) : term E ⊥ = Nat.card G * projCount E := by
  rw [term,projCount_push localBotEquiv,atSubgroup_bot,N,normalizer_eq_top,card_top]

variable [Fact p.Prime] [CharP k p]

theorem mass_of_pKernel (f : G →* H) (hf : Surjective f) (hker : IsPGroup p f.ker) (E : k[G]) :
    mass p E = Nat.card f.ker * mass p (push f E) := by
  let e : PSub p H → PSub p G := fun Q =>
    ⟨Q.val.comap f, Q.property.comap_of_ker_isPGroup f hker⟩
  have hinj : Injective e := fun _ _ h =>
    Subtype.ext (comap_injective hf (congrArg Subtype.val h))
  let _ := Fintype.ofFinite (PSub p G)
  let _ := Fintype.ofFinite (PSub p H)
  unfold mass
  rw [Finset.mul_sum]
  symm
  apply Fintype.sum_of_injective e hinj
  · intro Q hQ
    have hn : ¬ f.ker ≤ Q.val := fun h => hQ
      ⟨⟨Q.val.map f, Q.property.map f⟩, Subtype.ext (comap_map_eq_self h)⟩
    rw [term,projCount_zero _ (local_z_zero k Q.property hker hn),mul_zero]
  · intro Q
    dsimp only [e,term,N]
    rw [card_normalizer_preimage f hf, projCount_push (localComapEquiv f hf _),
      atSubgroup_push,Nat.mul_assoc]

theorem holds_iff_of_pKernel (f : G →* H) (hf : Surjective f)
    (hker : IsPGroup p f.ker) (E : k[G]) : Holds p E ↔ Holds p (push f E) := by
  rw [Holds,Holds,mass_of_pKernel f hf hker,card_source f hf,simpleCount_push f hf hker,
    Nat.mul_assoc,Nat.mul_right_inj (Nat.card_pos (α := f.ker)).ne']

theorem holds_of_coprime (hp : ¬ p ∣ Nat.card G) (E : k[G]) : Holds p E := by
  let Q₀ : PSub p G := ⟨⊥,IsPGroup.of_bot⟩
  let _ := Fintype.ofFinite (PSub p G)
  unfold Holds mass
  rw [Finset.sum_eq_single_of_mem Q₀ (Finset.mem_univ _)]
  · change _ = term E ⊥
    rw [term_bot,projCount_eq_of_all]
    have : NeZero (Nat.card G : k) := ⟨fun h => hp ((CharP.cast_eq_zero_iff k p _).mp h)⟩
    intro X
    induction X using Quotient.inductionOn with
    | _ S => exact ⟨S,rfl,Module.projective_of_isSemisimpleRing ..⟩
  · exact fun Q _ hn => (hn (Subtype.ext (only_bot_of_coprime hp Q))).elim

theorem holds_of_normal_sylow (P : Sylow p G) [P.Normal] (E : k[G]) : Holds p E := by
  let f := QuotientGroup.mk' (P : Subgroup G)
  have hk : IsPGroup p f.ker := by
    dsimp only [f]
    rw [QuotientGroup.ker_mk']
    exact P.isPGroup
  rw [holds_iff_of_pKernel f (QuotientGroup.mk'_surjective _) hk]
  apply holds_of_coprime
  rw [← Subgroup.index_eq_card]
  exact P.not_dvd_index

end AWC.Block
