module

public import AWC.PlaneLayout
public import AWC.PlaneContraction

/-! # Two contractible regions in the complement of finitely many points -/

@[expose] public section
noncomputable section
namespace AWC.Sphere
open Function Filter Topology Set
variable {n : ℕ}
namespace Layout
variable (L : Layout n) {z : ℂ} {i k : Fin (n+1)}

def U : Set ℂ := {z | -L.M < L.y z ∧ ∀ i, L.x z = L.x (L.c i) → L.y (L.c i) < L.y z}

def D : Set ℂ := L.flip.U

theorem memU : z ∈ L.U ↔ -L.M < L.y z ∧ ∀ i, L.x z = L.x (L.c i) → L.y (L.c i) < L.y z :=
  Iff.rfl

theorem memD : z ∈ L.D ↔ L.y z < L.M ∧ ∀ i, L.x z = L.x (L.c i) → L.y z < L.y (L.c i) := by
  change (-L.M < -L.y z ∧ ∀ i, L.x z = L.x (L.c i) → -L.y (L.c i) < -L.y z) ↔ _
  simp

theorem openU : IsOpen L.U := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have h (j : Fin n) : ∀ᶠ w in 𝓝 z, L.x w = L.x (L.c j) → L.y (L.c j) < L.y w := by
    by_cases e : L.x z = L.x (L.c j)
    · filter_upwards [L.cont_y.continuousAt.eventually (lt_mem_nhds (hz.2 j e))] with _ h _
      exact h
    · filter_upwards [L.cont_x.continuousAt.eventually_ne e] with _ h h'
      exact (h h').elim
  exact (L.cont_y.continuousAt.eventually (lt_mem_nhds hz.1)).and (eventually_all.mpr h)

theorem openD : IsOpen L.D := L.flip.openU

theorem above (h : L.M ≤ L.y z) : z ∈ L.U :=
  ⟨(neg_lt_self L.pos).trans_le h,fun j _ => (L.bounds j).2.trans_le h⟩

theorem contractible : ContractibleSpace L.U := by
  apply contract_level L.p L.U 0 L.M
  · exact L.above (by simp [y])
  · intro z hz a b ha hb e
    change L.mkPoint (L.x z) (a*L.y z+b*L.M) ∈ L.U
    rw [memU,y_point,x_point]
    exact ⟨blend_gt ha hb e hz.1 (neg_lt_self L.pos),fun j hj =>
      blend_gt ha hb e (hz.2 j hj) (L.bounds j).2⟩
  · intro z hz a b ha hb e
    exact L.above (by simp [y])

theorem scU : SimplyConnectedSpace L.U := by
  let _ := L.contractible
  infer_instance

theorem scD : SimplyConnectedSpace L.D := L.flip.scU

theorem union : z ∈ L.U ∪ L.D ↔ z ∉ range L.c := by
  rw [mem_union,memU,memD]
  constructor
  · rintro (h|h) ⟨j,rfl⟩ <;> exact lt_irrefl _ (h.2 j rfl)
  intro h
  by_cases hx : ∃ j, L.x z = L.x (L.c j)
  · obtain ⟨j,hj⟩ := hx
    have hne : L.y z ≠ L.y (L.c j) := fun hy => h ⟨j,(L.xy hj hy).symm⟩
    rcases hne.lt_or_gt with hu|hu
    · right
      exact ⟨hu.trans (L.bounds j).2,fun k hk => L.mono.injective (hk.symm.trans hj) ▸ hu⟩
    · left
      exact ⟨(L.bounds j).1.trans hu,fun k hk => L.mono.injective (hk.symm.trans hj) ▸ hu⟩
  rcases lt_or_ge (-L.M) (L.y z) with hy|hy
  · exact .inl ⟨hy,fun j hj => (hx ⟨_,hj⟩).elim⟩
  · exact .inr ⟨hy.trans_lt (neg_lt_self L.pos),fun j hj => (hx ⟨_,hj⟩).elim⟩

theorem inter : z ∈ L.U ∩ L.D ↔ |L.y z| < L.M ∧ ∀ j, L.x z ≠ L.x (L.c j) := by
  rw [mem_inter_iff,memU,memD,abs_lt]
  exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,fun j e => (h.1.2 j e).not_ge (h.2.2 j e).le⟩,
    fun h => ⟨⟨h.1.1,fun j e => (h.2 j e).elim⟩,⟨h.1.2,fun j e => (h.2 j e).elim⟩⟩⟩

end Layout
end AWC.Sphere
