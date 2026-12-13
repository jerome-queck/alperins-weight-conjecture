module

public import AWC.OrbitSections

/-!
# Specialization of sections on a Galois cover

All residue fields in the orbit are identified with one field L over E.
On the base we need only upper bounds for poles and preservation of zeros.
No hypotheses on the reduction of the total cover are used.
-/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module TauCeti TauCeti.AlgebraicGeometry WeilDivisor
open AWC.Valued
variable {K B Y S E C L Γ I : Type*}
    [Field K] [Field B] [Field Y] [Algebra K B] [Algebra K Y] [Algebra B Y]
    [IsScalarTower K B Y] [FiniteDimensional B Y]
    [Field S] [Field E] [Field C] [Field L]
    [Algebra S E] [Algebra S C] [Algebra C L] [Algebra S L] [Algebra E L]
    [IsScalarTower S C L] [IsScalarTower S E L]
    [FiniteDimensional E L] [FiniteDimensional S C]
    [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {u : Valuation B Γ} {w : I → Valuation Y Γ}


structure Compatible (P : Places v w S (fun _ => L)) (r : Reduction u E) : Prop where
  over : ∀ i b, w i (algebraMap B Y b) = u b
  restrict : ∀ i b, u b ≤ 1 → (P.res i).red (algebraMap B Y b) = algebraMap E L (r.red b)
  orbit : ∀ i (g : Gal(Y/B)), ∃ j, ∀ y, w i (g y) = w j y

def BaseFits (r : Reduction u E) (D : Divisor K B) (d : Divisor S E)
    (A : Finset (Place K B)) (a : Finset (Place S E)) : Prop :=
  ∀ n : ℕ, n ≠ 0 → ∀ b ∈ riemannRochSpace (n • D - ofFinset A), u b ≤ 1 →
    r.red b ∈ riemannRochSpace (n • d - ofFinset a)

variable {P : Places v w S (fun _ => L)} {r : Reduction u E}
    {D : Divisor K B} {d : Divisor S E}
    {A : Finset (Place K B)} {a : Finset (Place S E)}
    [IsGalois B Y]

theorem Compatible.specialize (hr : Compatible P r)
    (hY : IsFunctionField K Y) (hL : IsFunctionField C L) (hb : BaseFits r D d A a) :
    P.InSpace (riemannRochSpace (pull K Y D A)) (fun _ => sections S (pull C L d a)) := by
  classical
  let _ := Fintype.ofFinite Gal(Y/B)
  intro y hy i
  let f := conjugates B y.val
  have hi (g : Gal(Y/B)) : w i (f g) ≤ 1 := by
    obtain ⟨j,hj⟩ := hr.orbit i g
    exact (hj _).trans_le (hy j)
  apply root_space (Divisor.conorm C L d) (fibre C L a)
    (z := (P.res i).red ∘ f) ⟨1,rfl⟩
  intro k hk
  have hk' := (Finset.mem_erase.mp hk).1
  obtain ⟨b,he,hs⟩ := orbit_section hY D A y.property hk'
  have hv : u b ≤ 1 := by rw [← hr.over i,he]; exact sym_integral hi k
  have hm := (pull_mem hL _ _ _).mpr (hb k hk' b hs hv)
  rw [pull,map_nsmul] at hm
  rw [← (P.res i).sym hi k,← he,hr.restrict i b hv]
  exact hm

end AWC.Curve
