module

public import AWC.LocalShape
public import AWC.MarkedHurwitz

/-! # A generating system of inertia elements for a Galois function field -/

@[expose] public section
noncomputable section
namespace AWC.Arithmetic
open Function Module IntermediateField TauCeti Subgroup AWC.Sheets AWC.Sheets.Side
variable {C F V : Type} [Field C] [Field F] [Field V]
    [Algebra C F] [Algebra C V] [Algebra F V] [IsScalarTower C F V]
    [FiniteDimensional F V]
open AWC.Curve
variable {r : ℕ} {v : Fin r → Place C V} {a : Fin r → Gal(V/F)} {S : Finset (Place C F)}

def points (F : Type) [Field F] [Algebra C F] [Algebra F V] [IsScalarTower C F V]
    [FiniteDimensional F V] (v : Fin r → Place C V) : Finset (Place C F) :=
  labels (fun i => (v i).restrict C F)

structure SphereData (S : Finset (Place C F)) (v : Fin r → Place C V)
    (a : Fin r → Gal(V/F)) : Prop extends Loops a where
  distinct : Injective (fun i => (v i).restrict C F)
  contains : S ⊆ points F v
  cyclic : ∀ i, inertia F (v i) = zpowers (a i)
  away : ∀ Q : Place C V, Q.restrict C F ∉ points F v → inertia F Q = ⊥

theorem SphereData.size (h : SphereData S v a) : (points F v).card = r := by
  classical
  rw [points,labels,Finset.card_image_of_injective _ h.distinct,Finset.card_univ,Fintype.card_fin]

theorem marked_closed [IsAlgClosed C] (hf : IsFunctionField C F) (A : Finset (Place C F)) :
    markedNu C A = 2 * (genus C F : ℤ) - 2 + A.card := by
  simp [markedNu,nu,Module.finrank_self,reducedDegree_sum,Marks.f,
    fun Q : Place C F => Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hf]

variable {E : Type} [Field E] [Algebra C E] [Algebra F E] [IsScalarTower C F E]
    [FiniteDimensional F E]

structure DoubleCover (C F E : Type) [Field C] [Field F] [Field E] [Algebra C F]
    [Algebra C E] [Algebra F E] : Prop where
  base : IsFunctionField C F
  top : IsFunctionField C E
  base_exact : IsIntegrallyClosedIn C F
  top_exact : IsIntegrallyClosedIn C E
  sphere : genus C F = 0
  torus : genus C E = 1
  two : finrank F E = 2

theorem DoubleCover.fibres [IsAlgClosed C] [CharZero C] [IsGalois F E]
    (d : DoubleCover C F E) (A : Finset (Place C F))
    (ha : ∀ Q : Place C E, Q.restrict C F ∉ A → Place.ramificationIdx F Q = 1) :
    (fibre C E A).card + 4 = 2 * A.card := by
  have h := marked_charZero d.base d.top d.base_exact d.top_exact A ha
  rw [marked_closed d.top,marked_closed d.base,d.sphere,d.torus,d.two] at h
  omega

def project (F : Type) [Field F] [Algebra C F] [Algebra F E] [IsScalarTower C F E]
    [FiniteDimensional F E] (D : Finset (Place C E)) : Finset (Place C F) := by
  classical
  exact D.image (fun P => P.restrict C F)

theorem project_mem {P : Place C E} {D : Finset (Place C E)} (hp : P ∈ D) :
    P.restrict C F ∈ project F D := by
  classical
  unfold project
  exact Finset.mem_image_of_mem _ hp

end AWC.Arithmetic
