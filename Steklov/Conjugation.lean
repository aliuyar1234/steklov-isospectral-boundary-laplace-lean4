module

public import Steklov.Divergence
public import Steklov.Actions
public import Mathlib.Algebra.Module.Submodule.Equiv

/-! Multiplication by H h identifies the divergence-form solution spaces
with the transformed ones, on the covers and on each fixed space. -/

@[expose] public noncomputable section
open Real
open scoped ContDiff
namespace Steklov

variable {e : Edge} {f : Wave} {p : Problem}

def weigh (e : Edge) (f : Wave) : Wave := fun y θ z => e.H y.1 * h e.r θ * f y θ z

private theorem product {u v : ℝ → ℝ} (hu : Smooth u) (hv : Smooth v) (x : ℝ) :
    dd (fun s => u s * v s) x = dd u x * v x + 2 * deriv u x * deriv v x + u x * dd v x := by
  have eq := funext fun s => ((hu.has s).fun_mul (hv.has s)).deriv
  rw [dd, eq, (((hu.d.has x).fun_mul (hv.has x)).fun_add
    ((hu.has x).fun_mul (hv.d.has x))).deriv]
  unfold dd
  ring

private theorem angular_product {u : ℝ → ℝ} (hu : Smooth u) (e : Edge) (t θ : ℝ) :
    L e.r (fun s => e.H t * h e.r s * u s) θ =
    -(e.H t * h e.r θ) * (h e.r θ ^ 2 * dd u θ + 3 * b θ * deriv u θ) := by
  have hh := smooth_h e.r_ge
  have hp := h_pos e.r_ge θ
  rw [show (fun s => e.H t * h e.r s * u s) = fun s => e.H t * (h e.r s * u s) from
    funext fun s => mul_assoc _ _ _, L]
  simp only [deriv_const_mul_field']
  rw [((hh.has θ).fun_mul (hu.has θ)).deriv,
    show deriv (deriv (fun s => h e.r s * u s)) θ = _ from product hh hu θ]
  rw [show dd (h e.r) θ = _ from ddh e.r_ge θ, (dh e.r_ge θ).deriv]
  field_simp
  ring

private theorem weighted_regular (e : Edge) (f : Wave) : Regular (weigh e f) ↔ Regular f := by
  let m := fun y : TX × ℝ × ℝ => e.H y.1.1 * h e.r y.2.1
  have smooth : ContDiff ℝ ∞ m := ((show ContDiff ℝ ∞ e.H from e.smooth_H).comp
    contDiff_fst.fst).mul ((show ContDiff ℝ ∞ (h e.r) from smooth_h e.r_ge).comp contDiff_snd.fst)
  have nz (y) : m y ≠ 0 := (mul_pos (e.H_pos _) (h_pos e.r_ge _)).ne'
  constructor
  · intro hf
    have eq : flat f = fun y => flat (weigh e f) y / m y := by
      funext y
      exact (mul_div_cancel_left₀ _ (nz y)).symm
    unfold Regular
    rw [eq]
    exact ContDiff.div hf smooth nz
  · intro hf; exact smooth.mul hf

theorem conjugate (hf : Regular f) (p : Problem) (e : Edge) (t x θ z : ℝ) :
    equation p e (weigh e f) t x θ z =
    e.H t * h e.r θ * (laplacian p e f t x θ z - p.eigen * f (t,x) θ z) := by
  have dt : Smooth (fun s => f (s,x) θ z) := smooth_t (hf.base θ z) x
  have hm (s) := show e.H s * h e.r θ * f (s,x) θ z =
    h e.r θ * (e.H s * f (s,x) θ z) by ring
  have hq : p.potential e 0 t = p.normal * e.Q t := by
    cases p <;> simp [Problem.potential, Problem.normal, Edge.W, Edge.V]
  have hp := e.H_pos t
  rw [laplace_expand hf, equation, scalarEq, hq]
  simp only [weigh, slice]
  rw [funext hm, show weigh e f (t,x) θ = fun s => e.H t * h e.r θ * f (t,x) θ s from rfl]
  simp only [dd_scale]
  rw [product e.smooth_H dt _, angular_product ((hf.pair (t,x)).left z) e t θ]
  unfold timeOp xOp thetaOp zOp Edge.drift Edge.Q dd
  field_simp
  ring

private theorem weighted_robin (hf : Regular f) (e : Edge) (t : ℝ) (ht : t ∈ ends)
    (σ x θ z : ℝ) : robin (.steklov σ) (slice (weigh e f) θ z) t x = 0 ↔
    outward f t x θ z = σ * f (t,x) θ z := by
  have hzero : deriv e.H t = 0 := by
    rcases (show t = 0 ∨ t = π from ht) with rfl|rfl
    · exact e.neumann.1
    · exact e.neumann.2
  have hp := mul_pos (e.H_pos t) (h_pos e.r_ge θ)
  have du : Smooth (fun s => f (s,x) θ z) := smooth_t (hf.base θ z) x
  have de := (((e.smooth_H.has t).mul_const (h e.r θ)).fun_mul (du.has t)).deriv
  simp only [robin, Problem.normal, Problem.robinCoeff, slice, weigh, de, hzero, outward,
    zero_mul, zero_add, one_mul]
  conv_rhs => rw [← mul_right_inj' hp.ne']
  split <;> constructor <;> intro h <;> linarith

theorem metric_iff (p : Problem) (e : Edge) (f : Wave) :
    MetricSol p e f ↔ Sol p e (weigh e f) := by
  have nz (t θ) := (mul_pos (e.H_pos t) (h_pos e.r_ge θ)).ne'
  have per (θ) : h e.r (θ+2*π) = h e.r θ := by simp [h, cos_periodic θ]
  constructor
  · intro hf
    refine ⟨(weighted_regular e f).mpr hf.reg, ?_, ?_, ?_, ?_, ?_⟩
    · intro t θ z x; exact congrArg (_ * ·) (hf.perX t θ z x)
    · intro y z θ; simp only [weigh, per, hf.perθ y z θ]
    · intro y θ z; exact congrArg (_ * ·) (hf.perZ y θ z)
    · intro t ht x θ z; rw [conjugate hf.reg, hf.eq _ ht, sub_self, mul_zero]
    · intro t ht x θ z
      cases p with
      | boundary => simp [robin, Problem.normal, Problem.robinCoeff]
      | steklov σ => exact (weighted_robin hf.reg e t ht σ x θ z).mpr (hf.endEq σ rfl t ht x θ z)
  · intro hf
    have hr := (weighted_regular e f).mp hf.reg
    refine ⟨hr, ?_, ?_, ?_, ?_, ?_⟩
    · intro t θ z x; exact mul_left_cancel₀ (nz t θ) (hf.perX t θ z x)
    · intro y z θ
      have hθ := hf.perθ y z θ
      simp only [weigh, per] at hθ
      exact mul_left_cancel₀ (nz _ _) hθ
    · intro y θ z; exact mul_left_cancel₀ (nz _ _) (hf.perZ y θ z)
    · intro t ht x θ z
      have h₀ := hf.eq t ht x θ z
      rw [conjugate hr] at h₀
      exact sub_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_left (nz _ _))
    · rintro σ rfl t ht x θ z
      exact (weighted_robin hr e t ht σ x θ z).mp (hf.endEq t ht x θ z)

theorem MetricSol.vertical (hf : MetricSol p e f) : MetricSol p e (Z f) := by
  have he : weigh e (Z f) = Z (weigh e f) := by
    funext y θ z
    exact (deriv_const_mul_field _ (v := f y θ)).symm
  rw [metric_iff, he]
  exact ((metric_iff _ _ _).mp hf).vertical

end Steklov
