module

public import AWC.WeightOrbits
public import AWC.TransferScalar

/-! # Simple modules selected by a central element -/

@[expose] public section
noncomputable section
namespace AWC.Block
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra
universe u
variable {p : ℕ} {k G H : Type u} [Field k] [Group G] [Group H]

def Selected (E : k[G]) (X : SimpleClass k G) : Prop := act X E = 1

def simpleCount (E : k[G]) : ℕ := Nat.card {X : SimpleClass k G // Selected E X}

def projCount [Finite G] (E : k[G]) : ℕ :=
  Nat.card {X : ProjectiveClasses k G // Selected E X.val}

theorem selected_iff (E : k[G]) (X : SimpleClass k G) :
    Selected E X ↔ ∀ v : M X, E • v = v := by
  constructor
  · exact fun h v => LinearMap.congr_fun h v
  · exact fun h => LinearMap.ext h

theorem selected_cls (E : k[G]) (S : Irrep k G) :
    Selected E S.cls ↔ S.ρ.asAlgebraHom E = 1 := by
  obtain ⟨e⟩ := Irrep.moduleEquiv (S := S.cls.out) (T := S) (Quotient.out_eq S.cls)
  rw [selected_iff]
  constructor
  · intro h
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := (S.ρ.asModuleEquiv.surjective.comp e.surjective) x
    change S.ρ.asAlgebraHom E (S.ρ.asModuleEquiv (e v)) = S.ρ.asModuleEquiv (e v)
    rw [← Representation.asModuleEquiv_map_smul, ← map_smul, h]
  · intro h v
    apply e.injective
    apply S.ρ.asModuleEquiv.injective
    rw [map_smul, Representation.asModuleEquiv_map_smul, h, one_apply_eq_self]

abbrev push (f : G →* H) := mapDomainAlgHom k k f

theorem push_of (f : G →* H) (x : G) :
    push f (of k G x) = of k H (f x) := by
  simp only [push, of_apply, mapDomainAlgHom_apply, mapDomain_single]

theorem selected_inflate (f : G →* H) (hf : Surjective f) (E : k[G]) (X : SimpleClass k H) :
    Selected E (inflate f hf X) ↔ Selected (push f E) X := by
  induction X using Quotient.inductionOn with
  | _ S =>
    change Selected E (S.inflate f hf).cls ↔ Selected (push f E) S.cls
    rw [selected_cls, selected_cls]
    have he : (S.inflate f hf).ρ.asAlgebraHom E = S.ρ.asAlgebraHom (push f E) := by
      induction E using on_basis with
      | z => simp; rfl
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]; rfl
      | smul r a ha => rw [map_smul, map_smul, map_smul, ha]; rfl
      | basis x => rw [push_of, Representation.asAlgebraHom_of, Representation.asAlgebraHom_of]; rfl
    rw [he]; rfl

theorem push_central (f : G →* H) (hf : Surjective f) {E : k[G]} (h : Central E) :
    Central (push f E) := by
  have hs : Surjective (push (k:=k) f) := by
    intro b
    induction b using on_basis with
    | z => exact ⟨0, map_zero _⟩
    | add a b ha hb =>
      obtain ⟨x,rfl⟩ := ha
      obtain ⟨y,rfl⟩ := hb
      exact ⟨x+y,map_add _ _ _⟩
    | smul r a ha =>
      obtain ⟨x,rfl⟩ := ha
      exact ⟨r • x,map_smul _ _ _⟩
    | basis y =>
      obtain ⟨x,rfl⟩ := hf y
      exact ⟨_,push_of _ _⟩
  intro b
  obtain ⟨a,rfl⟩ := hs b
  rw [← map_mul,← map_mul,h a]

theorem simpleCount_push [Finite G] [Fact p.Prime] [CharP k p] (f : G →* H)
    (hf : Surjective f) (hp : IsPGroup p f.ker) (E : k[G]) :
    simpleCount E = simpleCount (push f E) := by
  let e : SimpleClass k H ≃ SimpleClass k G := Equiv.ofBijective (inflate f hf)
    ⟨inflate_injective f hf, inflate_surjective_of_pKernel f hf hp⟩
  exact (Nat.card_congr (e.subtypeEquiv (fun X => (selected_inflate f hf E X).symm))).symm

variable [Finite G] [Finite H]

theorem projCount_push (e : G ≃* H) (E : k[G]) :
    projCount E = projCount (push e.toMonoidHom E) := by
  let i := projectiveEmbedding k e
  have hb : Bijective i := (Nat.bijective_iff_injective_and_card i).mpr
    ⟨i.injective, z_congr k e.symm⟩
  let f := Equiv.ofBijective i hb
  exact (Nat.card_congr (f.subtypeEquiv (fun X =>
    (selected_inflate e.toMonoidHom e.surjective E X.val).symm))).symm

theorem projCount_zero (E : k[G]) (h : z k G = 0) : projCount E = 0 := by
  have hi : IsEmpty (ProjectiveClasses k G) := by
    refine ⟨fun X => ?_⟩
    let _ := Nonempty.intro X
    exact (Nat.card_pos (α := ProjectiveClasses k G)).ne' h
  simp [projCount]

theorem projCount_eq_of_all (E : k[G])
    (h : ∀ X : SimpleClass k G, X ∈ ProjectiveClasses k G) : projCount E = simpleCount E := by
  let e : ProjectiveClasses k G ≃ SimpleClass k G :=
    ⟨Subtype.val, fun X => ⟨X,h X⟩, fun _ => rfl, fun _ => rfl⟩
  exact Nat.card_congr (e.subtypeEquiv fun _ => Iff.rfl)

theorem selected_or_zero [IsAlgClosed k] {E : k[G]} (he : Central E)
    (hi : IsIdempotentElem E) (X : SimpleClass k G) : Selected E X ∨ act X E = 0 := by
  obtain ⟨a,h⟩ := Ordinary.central_scalar X he
  have h' := congrArg (act X) hi.eq
  rw [map_mul,h,smul_mul_assoc,mul_smul_comm,one_mul,smul_smul] at h'
  have ha : a * a = a := (smul_left_inj (one_ne_zero (α := Module.End k (M X)))).mp h'
  rw [← sub_eq_zero, ← mul_sub_one, mul_eq_zero, sub_eq_zero] at ha
  unfold Selected
  rw [h]
  rcases ha with rfl|rfl
  · exact Or.inr (zero_smul _ _)
  · exact Or.inl (one_smul _ _)

end AWC.Block
