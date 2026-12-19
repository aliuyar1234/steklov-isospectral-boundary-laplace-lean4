module

public import Steklov.Finite

/-! Pass from invariant solutions to functions on both ends. A nonzero
solution has a nonzero trace by the normalization lemma. -/

@[expose] public noncomputable section
open Real Module
namespace Steklov

abbrev EndPoint := {y : ℝ × ℝ // y.1 ∈ ends}

def traceMap (p : Problem) (e : Edge) (j : Bool) :
    fixed (metricSpace p e) (tau p.X j) →ₗ[ℝ] FieldOn EndPoint where
  toFun u y := u.val ⟨y.val, p.has_ends y.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem trace_injective (p : Problem) (e : Edge) (j : Bool) :
    Function.Injective (traceMap p e j) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨_,⟨⟨f,hf,rfl⟩,he⟩⟩ hzero
  apply Subtype.ext
  change restrictWave p f = 0
  by_contra hn
  obtain ⟨c,t,ht,x,_,θ,_,z,_,h,_⟩ := hf.normalize hn
  have hz : f (t,x) θ z = 0 := congrFun (congrFun (congrFun hzero ⟨(t,x),ht⟩) θ) z
  norm_num [hz] at h

def traceSpace (p : Problem) (e : Edge) (j : Bool) := LinearMap.range (traceMap p e j)

theorem trace_dim (p : Problem) (e : Edge) (j : Bool) :
    finrank ℝ (traceSpace p e j) = multiplicity (metricSpace p e) p.X j :=
  LinearMap.finrank_range_of_inj (trace_injective p e j)

theorem trace_finite (p : Problem) (e : Edge) (j : Bool) :
    FiniteDimensional ℝ (traceSpace p e j) := by
  have := finite_metric p e
  have := Submodule.finiteDimensional_of_le
    (show fixed (metricSpace p e) (tau p.X j) ≤ metricSpace p e from inf_le_left)
  exact (LinearEquiv.ofInjective _ (trace_injective p e j)).finiteDimensional

theorem mem_trace (p : Problem) (e : Edge) (j : Bool) (v : FieldOn EndPoint) :
    v ∈ traceSpace p e j ↔ ∃ f, MetricSol p e f ∧
      (∀ t ∈ p.times, ∀ x θ z, f (t,x+π) (angle j - θ) (-z) = f (t,x) θ z) ∧
      (∀ y : EndPoint, ∀ θ z, f y.val θ z = v y θ z) := by
  constructor
  · rintro ⟨⟨u,hu⟩,rfl⟩
    obtain ⟨⟨f,hf,rfl⟩,he⟩ := mem_fixed.mp hu
    exact ⟨f,hf,fun t ht x θ z => congrFun (congrFun (congrFun he ⟨(t,x),ht⟩) θ) z,
      fun _ _ _ => rfl⟩
  · rintro ⟨f,hf,he,hv⟩
    refine ⟨⟨restrictWave p f,mem_fixed.mpr ⟨⟨f,hf,rfl⟩,?_⟩⟩,?_⟩
    · funext ⟨⟨t,x⟩,ht⟩ θ z; exact he t ht x θ z
    · funext y θ z; exact hv y θ z

end Steklov
