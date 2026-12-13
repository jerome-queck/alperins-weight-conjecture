module

public import AWC.GlueProjection

/-! # A free right action commutes with all the gluing maps -/

@[expose] public section
noncomputable section
namespace AWC.Surface
open Function Set Filter Topology AWC.Sphere
open scoped Classical
variable {n : ℕ} {H : Type} [Group H]
local notation "B" => OnePoint ℂ
namespace Gluing
variable (s : Atlas n) (k : Fin (n+1) → H)
local notation "Ω₀" => Domain s
variable [TopologicalSpace H] [DiscreteTopology H]
local notation "Y" => FiberBundleCore.TotalSpace (bundle s k)

def coord (x : Y) : H := x.2

def act (g : H) (x : Y) : Y := ⟨x.1,coord s k x * g⟩

theorem chart_act (a : Bool) (g : H) :
    ((bundle s k).localTriv a) ∘ act s k g =
    (fun p : Ω₀ × H => (p.1,p.2 * g)) ∘ ((bundle s k).localTriv a) := by
  funext x
  change (x.1,change s k (idx s x.1) a x.1 (coord s k x * g)) =
    (x.1,change s k (idx s x.1) a x.1 (coord s k x) * g)
  simp only [change,mul_assoc]

theorem act_cont (g : H) : Continuous (act s k g) := by
  rw [continuous_iff_continuousAt]
  intro x
  let a := idx s x.1
  let e := ((bundle s k).localTriv a).toOpenPartialHomeomorph
  have hx : x ∈ e.source := idx_mem s _
  have he : act s k g ⁻¹' e.source ∈ 𝓝 x := e.open_source.mem_nhds hx
  apply (e.continuousAt_iff_continuousAt_comp_left he).mpr
  change ContinuousAt (⇑((bundle s k).localTriv a) ∘ act s k g) x
  rw [chart_act]
  have hc : Continuous (fun p : Ω₀ × H => (p.1,p.2 * g)) :=
    continuous_fst.prodMk ((continuous_of_discreteTopology (f:=fun h : H => h*g)).comp continuous_snd)
  exact hc.continuousAt.comp (e.continuousAt hx)

def deck : Deck (project s k) H where
  d := act s k
  smooth := act_cont s k
  one x := by
    unfold act
    rw [mul_one]
    rfl
  mul g h x := by
    change (⟨x.1,coord s k x * (g*h)⟩ : Y) = ⟨x.1,coord s k x * g * h⟩
    rw [mul_assoc]
  over _ _ := rfl
  free x := by
    intro g h he
    exact mul_left_cancel (a:=coord s k x) (congrArg (coord s k) he)

end Gluing
end AWC.Surface
