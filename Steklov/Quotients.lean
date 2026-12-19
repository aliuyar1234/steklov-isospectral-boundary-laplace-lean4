module

public import Steklov.Conjugation
public import Steklov.Count

/-! Dimensions for the actual divergence equations and the free quotients. -/

@[expose] public noncomputable section
open Real Module
namespace Steklov

variable {p : Problem} {e : Edge} {f : Wave}

def gauge (p : Problem) (e : Edge) : FieldOn p.Domain ≃ₗ[ℝ] FieldOn p.Domain where
  toFun u y θ z := e.H y.val.1 * h e.r θ * u y θ z
  invFun u y θ z := u y θ z / (e.H y.val.1 * h e.r θ)
  left_inv u := by
    funext y θ z
    exact mul_div_cancel_left₀ _ (mul_pos (e.H_pos _) (h_pos e.r_ge _)).ne'
  right_inv u := by
    funext y θ z
    exact mul_div_cancel₀ _ (mul_pos (e.H_pos _) (h_pos e.r_ge _)).ne'
  map_add' u v := by funext y θ z; exact mul_add _ _ _
  map_smul' c u := by funext y θ z; exact mul_left_comm _ _ _

theorem gauge_iff (p : Problem) (e : Edge) (u : FieldOn p.Domain) :
    (∃ f, MetricSol p e f ∧ restrictWave p f = u) ↔ gauge p e u ∈ solutionSpace p e := by
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact ⟨weigh e f, (metric_iff _ _ _).mp hf,rfl⟩
  · rintro ⟨v,hv,he⟩
    let f : Wave := fun y θ z => v y θ z / (e.H y.1 * h e.r θ)
    have eq : weigh e f = v := by
      funext y θ z
      exact mul_div_cancel₀ _ (mul_pos (e.H_pos _) (h_pos e.r_ge _)).ne'
    refine ⟨f,(metric_iff _ _ _).mpr (eq.symm ▸ hv), (gauge p e).injective ?_⟩
    change restrictWave p (weigh e f) = _
    rw [eq, he]

def metricSpace (p : Problem) (e : Edge) : Space p.Domain where
  carrier := {u | ∃ f, MetricSol p e f ∧ restrictWave p f = u}
  zero_mem' := (gauge_iff _ _ _).mpr (by rw [map_zero]; exact Submodule.zero_mem _)
  add_mem' := by
    intro a b ha hb
    apply (gauge_iff _ _ _).mpr
    rw [map_add]
    exact Submodule.add_mem _ ((gauge_iff _ _ _).mp ha) ((gauge_iff _ _ _).mp hb)
  smul_mem' := by
    intro c a ha
    apply (gauge_iff _ _ _).mpr
    rw [map_smul]
    exact Submodule.smul_mem _ c ((gauge_iff _ _ _).mp ha)

theorem MetricSol.scale (hf : MetricSol p e f) (c : ℝ) : MetricSol p e (c • f) := by
  have hv := (metric_iff _ _ _).mp hf
  have he : weigh e (c • f) = c • weigh e f := by
    funext y θ z; exact mul_left_comm _ _ _
  rw [metric_iff, he]
  refine ⟨contDiff_const.mul hv.reg, fun t θ z x => congrArg (c * ·) (hv.perX t θ z x),
    fun y z θ => congrArg (c * ·) (hv.perθ y z θ), fun y θ z => congrArg (c * ·) (hv.perZ y θ z),
    ?_,?_⟩
  · intro t ht x θ z; rw [eq_scale, hv.eq _ ht, mul_zero]
  · intro t ht x θ z
    change robin p (c • slice (weigh e f) θ z) t x = 0
    rw [robin_scale, hv.endEq _ ht, mul_zero]

theorem gauge_cover (p : Problem) (e : Edge) :
    (metricSpace p e).map (gauge p e).toLinearMap = solutionSpace p e := by
  ext v
  obtain ⟨u,rfl⟩ := (gauge p e).surjective v
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
  exact gauge_iff p e u

private theorem gauge_tau (p : Problem) (e : Edge) (j : Bool) (u : FieldOn p.Domain) :
    tau p.X j (gauge p e u) = gauge p e (tau p.X j u) := by
  funext y θ z
  change e.H y.val.1 * h e.r (angle j-θ) * u (p.X y) (angle j-θ) (-z) =
    e.H y.val.1 * h e.r θ * u (p.X y) (angle j-θ) (-z)
  cases j <;> simp [angle, show π-θ = -θ+π by ring]

theorem gauge_fixed (p : Problem) (e : Edge) (j : Bool) :
    multiplicity (metricSpace p e) p.X j = multiplicity (solutionSpace p e) p.X j := by
  refine LinearEquiv.finrank_eq ((gauge p e).ofSubmodules _ _ ?_)
  ext v
  obtain ⟨u,rfl⟩ := (gauge p e).surjective v
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, mem_fixed, mem_fixed,
    gauge_tau, (gauge p e).injective.eq_iff]
  exact and_congr_left' (gauge_iff p e u)

/-- Sum over the three components, with the sign reversed on the last one.
`false` is M and `true` is N. -/
def metricCount (p : Problem) (j : Bool) :=
  multiplicity (metricSpace p .e12) p.X j + multiplicity (metricSpace p .e23) p.X j +
  multiplicity (metricSpace p .e13) p.X (!j)

theorem metricCount_eq (p : Problem) (j : Bool) : metricCount p j = count p j := by
  simp only [metricCount, gauge_fixed, count]

end Steklov
