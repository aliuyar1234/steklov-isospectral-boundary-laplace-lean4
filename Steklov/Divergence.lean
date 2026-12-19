module

public import Steklov.Equations

/-! Start with the diagonal metric diag(1,1,gθ,gz) and the coordinate
divergence formula for the nonnegative Laplace-Beltrami operator. For the
induced metric only the first term is dropped; the density stays the same. -/

@[expose] public noncomputable section
open Real
open scoped ContDiff
namespace Steklov

def density (e : Edge) (t θ : ℝ) := √(e.gθ t θ * e.gz t θ)

def flux (w u : ℝ → ℝ) (x : ℝ) := deriv (fun s => w s * deriv u s) x

def laplacian (p : Problem) (e : Edge) (f : Wave) (t x θ z : ℝ) :=
  -(p.normal * flux (fun s => density e s θ) (fun s => f (s,x) θ z) t +
    flux (fun _ => density e t θ) (fun s => f (t,s) θ z) x +
    flux (fun s => density e t s * (e.gθ t s)⁻¹) (fun s => f (t,x) s z) θ +
    flux (fun _ => density e t θ * (e.gz t θ)⁻¹) (f (t,x) θ) z) / density e t θ

def outward (f : Wave) (t x θ z : ℝ) :=
  (if t = 0 then (-1 : ℝ) else 1) * deriv (fun s => f (s,x) θ z) t

structure MetricSol (p : Problem) (e : Edge) (f : Wave) : Prop where
  reg : Regular f
  perX : ∀ t θ z, Function.Periodic (fun x => f (t,x) θ z) (2*π)
  perθ : ∀ y z, Function.Periodic (fun θ => f y θ z) (2*π)
  perZ : ∀ y θ, Function.Periodic (f y θ) (2*π)
  eq : ∀ t ∈ p.times, ∀ x θ z, laplacian p e f t x θ z = p.eigen * f (t,x) θ z
  endEq : ∀ σ, p = .steklov σ → ∀ t ∈ ends, ∀ x θ z, outward f t x θ z = σ * f (t,x) θ z

theorem Edge.smooth_H (e : Edge) : Smooth e.H := by
  apply ContDiff.exp
  cases e with
  | e12 => exact contDiff_cos
  | e23 => exact contDiff_cos.neg
  | e13 => exact (contDiff_const.mul contDiff_id).cos.div_const _

theorem Edge.smooth_a (e : Edge) : Smooth e.a := by
  have ha : ContDiff ℝ ∞ A := contDiff_const.sub
    (((contDiff_const.mul contDiff_id).sin.pow 2).div_const 8)
  have hb : ContDiff ℝ ∞ B := ((contDiff_const.mul ha).sub
    (contDiff_const.mul contDiff_cos)).div_const 2
  cases e with
  | e12 => exact ha
  | e23 => exact hb
  | e13 => exact ha.add hb

theorem Edge.smooth_metric (e : Edge) :
    ContDiff ℝ ∞ (Function.uncurry e.gθ) ∧ ContDiff ℝ ∞ (Function.uncurry e.gz) := by
  have a := (show ContDiff ℝ ∞ e.a from e.smooth_a).comp (contDiff_fst (F := ℝ))
  have H := (show ContDiff ℝ ∞ e.H from e.smooth_H).comp (contDiff_fst (F := ℝ))
  have s := (show ContDiff ℝ ∞ (h e.r) from smooth_h e.r_ge).comp (contDiff_snd (E := ℝ))
  exact ⟨contDiff_const.div (a.mul (s.pow 2)) (fun y => mul_ne_zero (e.a_pos y.1).ne'
    (pow_ne_zero 2 (h_pos e.r_ge y.2).ne')), (a.mul (H.pow 4)).mul (s.pow 4)⟩

def timeOp (e : Edge) (f : Wave) (t x θ z : ℝ) :=
  dd (fun s => f (s,x) θ z) t + e.drift t * deriv (fun s => f (s,x) θ z) t

def xOp (f : Wave) (t x θ z : ℝ) := dd (fun s => f (t,s) θ z) x

def thetaOp (e : Edge) (f : Wave) (t x θ z : ℝ) :=
  h e.r θ ^ 2 * dd (fun s => f (t,x) s z) θ + 3 * b θ * deriv (fun s => f (t,x) s z) θ

def zOp (f : Wave) (t x θ z : ℝ) := dd (f (t,x) θ) z

private theorem flux_const (w : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    flux (fun _ => w) u x = w * dd u x := deriv_const_mul_field w

private theorem flux_time (e : Edge) {u : ℝ → ℝ} (hu : Smooth u) (t θ : ℝ) :
    flux (fun s => density e s θ) u t =
    density e t θ * (dd u t + e.drift t * deriv u t) := by
  have de (s) : density e s θ = e.H s ^ 2 * h e.r θ := (e.metric s θ).2.2
  simp only [flux, de, Edge.drift, dd]
  rw [((((e.smooth_H.has t).fun_pow 2).mul_const (h e.r θ)).fun_mul (hu.d.has t)).deriv]
  have := e.H_pos t
  norm_num
  field_simp
  ring

private theorem flux_angle (e : Edge) {u : ℝ → ℝ} (hu : Smooth u) (t θ : ℝ) :
    flux (fun s => density e t s * (e.gθ t s)⁻¹) u θ =
    density e t θ * (e.a t * (h e.r θ ^ 2 * dd u θ + 3 * b θ * deriv u θ)) := by
  have de (s) : density e t s * (e.gθ t s)⁻¹ = e.H t ^ 2 * e.a t * h e.r s ^ 3 := by
    rw [density, (e.metric t s).2.2, Edge.gθ, one_div, inv_inv]; ring
  simp only [flux, de, dd]
  rw [(((dh₃ e.r_ge θ).const_mul (e.H t ^ 2 * e.a t)).fun_mul (hu.d.has θ)).deriv,
    density, (e.metric t θ).2.2]
  ring

theorem laplace_expand {f : Wave} (hf : Regular f) (p : Problem) (e : Edge) (t x θ z : ℝ) :
    laplacian p e f t x θ z = -(p.normal * timeOp e f t x θ z + xOp f t x θ z +
      e.a t * thetaOp e f t x θ z + (e.gz t θ)⁻¹ * zOp f t x θ z) := by
  have hp : 0 < density e t θ := by
    rw [density, (e.metric t θ).2.2]
    exact mul_pos (pow_pos (e.H_pos _) _) (h_pos e.r_ge _)
  have du : Smooth (fun s => f (s,x) θ z) := smooth_t (hf.base θ z) x
  rw [laplacian, flux_const, flux_const, flux_time e du, flux_angle e ((hf.pair _).left z)]
  apply div_eq_of_eq_mul hp.ne'
  unfold timeOp xOp thetaOp zOp
  ring

theorem MetricSol.expanded {p : Problem} {e : Edge} {f : Wave} (hf : MetricSol p e f)
    (t : ℝ) (ht : t ∈ p.times) (x θ z : ℝ) :
    p.normal * timeOp e f t x θ z + xOp f t x θ z + e.a t * thetaOp e f t x θ z +
    (e.gz t θ)⁻¹ * zOp f t x θ z + p.eigen * f (t,x) θ z = 0 := by
  have he := hf.eq _ ht x θ z
  rw [laplace_expand hf.reg] at he
  rw [← he, add_neg_cancel]

end Steklov
