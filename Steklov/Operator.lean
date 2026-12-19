module

public import Steklov.Angular
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-! The angular operator L and its commuting, parity-reversing derivative J.
Functions on a circle are represented by their periodic lifts. -/

@[expose] public noncomputable section
open Real
open scoped ContDiff
namespace Steklov

def Smooth (f : ℝ → ℝ) := ContDiff ℝ ∞ f

variable {f g : ℝ → ℝ} {r : ℝ}

theorem Smooth.d (hf : Smooth f) : Smooth (deriv f) := (contDiff_infty_iff_deriv.mp hf).2

theorem Smooth.diff (hf : Smooth f) : Differentiable ℝ f := (contDiff_infty_iff_deriv.mp hf).1

theorem Smooth.has (hf : Smooth f) (x : ℝ) : HasDerivAt f (deriv f x) x :=
  (hf.diff x).hasDerivAt

theorem per_d {t : ℝ} (hf : Function.Periodic f t) : Function.Periodic (deriv f) t := by
  intro x
  rw [← deriv_comp_add_const, show (fun u => f (u+t)) = f from funext hf]

def b (x : ℝ) := -sin x * cos x

theorem smooth_h (hr : 1 ≤ r) : Smooth (h r) := by
  apply (contDiff_const.add (contDiff_cos.pow 2)).sqrt
  intro x
  linarith [sq_nonneg (cos x)]

theorem db (x : ℝ) : HasDerivAt b (q x) x := by
  apply ((hasDerivAt_sin x).fun_neg.fun_mul (hasDerivAt_cos x)).congr_deriv
  unfold q
  ring

theorem dq (x : ℝ) : HasDerivAt q (-4 * b x) x := by
  apply (((hasDerivAt_sin x).fun_pow 2).fun_sub ((hasDerivAt_cos x).fun_pow 2)).congr_deriv
  unfold b
  ring

theorem dh (hr : 1 ≤ r) (x : ℝ) : HasDerivAt (h r) (b x / h r x) x := by
  have hx : r + cos x ^ 2 ≠ 0 := by linarith [sq_nonneg (cos x)]
  apply (((hasDerivAt_cos x).pow 2).const_add r |>.sqrt hx).congr_deriv
  simp only [h, b, Pi.pow_apply]
  ring

theorem dh₂ (hr : 1 ≤ r) (x : ℝ) : HasDerivAt (fun y => h r y ^ 2) (2 * b x) x := by
  apply ((dh hr x).fun_pow 2).congr_deriv
  have hp := h_pos hr x
  norm_num
  field_simp

theorem dh₃ (hr : 1 ≤ r) (x : ℝ) :
    HasDerivAt (fun y => h r y ^ 3) (3 * h r x * b x) x := by
  apply ((dh hr x).fun_pow 3).congr_deriv
  have hp := h_pos hr x
  norm_num
  field_simp

theorem ddh (hr : 1 ≤ r) (x : ℝ) :
    deriv (deriv (h r)) x = (q x * h r x ^ 2 - b x ^ 2) / h r x ^ 3 := by
  have hp := h_pos hr x
  rw [show deriv (h r) = fun y => b y / h r y from funext fun y => (dh hr y).deriv]
  apply ((db x).fun_div (dh hr x) hp.ne').deriv.trans
  field_simp

def L (r : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  -(h r x ^ 2 * deriv (deriv f) x) - b x * deriv f x + q x * f x

def R (r : ℝ) (f : ℝ → ℝ) (x : ℝ) := h r x ^ 3 * (deriv (deriv f) x + f x)

def J (r : ℝ) (f : ℝ → ℝ) := deriv (R r f)

private def T (r : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  -(h r x ^ 2 * deriv (deriv f) x) + b x * deriv f x

theorem smooth_R (hr : 1 ≤ r) (hf : Smooth f) : Smooth (R r f) :=
  ((smooth_h hr).pow 3).mul (hf.d.d.add hf)

theorem J_eq (hr : 1 ≤ r) (hf : Smooth f) (x : ℝ) :
    J r f x = 3 * h r x * b x * (deriv (deriv f) x + f x) +
      h r x ^ 3 * (deriv (deriv (deriv f)) x + deriv f x) :=
  ((dh₃ hr x).fun_mul ((hf.d.d.has x).fun_add (hf.has x))).deriv

private theorem dL (hr : 1 ≤ r) (hf : Smooth f) : deriv (L r f) = fun x =>
    -(h r x ^ 2 * deriv (deriv (deriv f)) x) - 3 * b x * deriv (deriv f) x - 4 * b x * f x := by
  funext x
  apply ((((dh₂ hr x).fun_mul (hf.d.d.has x)).fun_neg.fun_sub
    ((db x).fun_mul (hf.d.has x))).fun_add ((dq x).fun_mul (hf.has x))).deriv.trans
  ring

private theorem ddL (hr : 1 ≤ r) (hf : Smooth f) (x : ℝ) :
    deriv (deriv (L r f)) x = -(h r x ^ 2 * deriv (deriv (deriv (deriv f))) x) -
    5 * b x * deriv (deriv (deriv f)) x - 3 * q x * deriv (deriv f) x -
    4 * b x * deriv f x - 4 * q x * f x := by
  rw [dL hr hf]
  apply ((((dh₂ hr x).fun_mul (hf.d.d.d.has x)).fun_neg.fun_sub
    (((db x).const_mul 3).fun_mul (hf.d.d.has x))).fun_sub
    (((db x).const_mul 4).fun_mul (hf.has x))).deriv.trans
  ring

private theorem RL (hr : 1 ≤ r) (hf : Smooth f) : R r (L r f) = T r (R r f) := by
  funext x
  have hp := h_pos hr x
  have e : deriv (R r f) = _ := funext (J_eq hr hf)
  have dd := (((((dh hr x).const_mul 3).fun_mul (db x)).fun_mul
    ((hf.d.d.has x).fun_add (hf.has x))).fun_add
    ((dh₃ hr x).fun_mul ((hf.d.d.d.has x).fun_add (hf.d.has x)))).deriv
  rw [T, e, dd]
  unfold R
  rw [ddL hr hf, L]
  field_simp
  ring

private theorem dT (hr : 1 ≤ r) (hf : Smooth f) : deriv (T r f) = L r (deriv f) := by
  funext x
  apply (((dh₂ hr x).fun_mul (hf.d.d.has x)).fun_neg.fun_add
    ((db x).fun_mul (hf.d.has x))).deriv.trans
  unfold L
  ring

/-- No spectral expansion: the identity holds for every smooth function. -/
theorem commute (hr : 1 ≤ r) (hf : Smooth f) : J r (L r f) = L r (J r f) := by
  unfold J
  rw [RL hr hf, dT hr (smooth_R hr hf)]

theorem J_add (hr : 1 ≤ r) (hf : Smooth f) (hg : Smooth g) :
    J r (fun x => f x + g x) = fun x => J r f x + J r g x := by
  have e : R r (fun x => f x + g x) = fun x => R r f x + R r g x := by
    funext x
    unfold R
    rw [show deriv (fun x => f x + g x) = _ from
      funext fun x => deriv_fun_add (hf.diff x) (hg.diff x), deriv_fun_add (hf.d.diff x) (hg.d.diff x)]
    ring
  unfold J
  rw [e]
  exact funext fun x => deriv_fun_add ((smooth_R hr hf).diff x) ((smooth_R hr hg).diff x)

theorem J_scale (r a : ℝ) (f : ℝ → ℝ) :
    J r (fun x => a * f x) = fun x => a * J r f x := by
  have e : R r (fun x => a * f x) = fun x => a * R r f x := by
    funext x
    unfold R
    rw [deriv_const_mul_field', deriv_const_mul_field]
    ring
  unfold J
  rw [e, deriv_const_mul_field']

theorem J_reflect (r a : ℝ) (ha : ∀ x, h r (a-x) = h r x) (f : ℝ → ℝ) :
    J r (fun x => f (a-x)) = fun x => -J r f (a-x) := by
  have e : R r (fun x => f (a-x)) = fun x => R r f (a-x) := by
    funext x
    unfold R
    rw [funext (deriv_comp_const_sub f a), deriv.fun_neg, deriv_comp_const_sub, neg_neg, ha]
  unfold J
  rw [e]
  exact funext (deriv_comp_const_sub _ _)

end Steklov
