module

public import Steklov.Angular

/-! The three metrics, positivity, the normal terms computed with actual
derivatives, and the identities of functions on the whole t interval. -/

@[expose] public noncomputable section
open Real
namespace Steklov

inductive Edge | e12 | e23 | e13

namespace Edge

def r : Edge → ℝ
  | e12 | e23 => 2
  | e13 => 1

def A (t : ℝ) := 1 - sin (2*t) ^ 2 / 8
def B (t : ℝ) := (3 * A t - 2 * cos t) / 2

def a : Edge → ℝ → ℝ
  | e12 => A
  | e23 => B
  | e13 => fun t => A t + B t

def exponent : Edge → ℝ → ℝ
  | e12 => cos
  | e23 => fun t => -cos t
  | e13 => fun t => cos (2*t) / 8

def H (e : Edge) (t : ℝ) := exp (e.exponent t)

theorem r_ge (e : Edge) : 1 ≤ e.r := by cases e <;> norm_num [r]

theorem a_pos (e : Edge) (t : ℝ) : 0 < e.a t := by
  have ha : 7/8 ≤ A t := by unfold A; linarith [sin_sq_le_one (2*t)]
  have hb : 5/16 ≤ B t := by unfold B; linarith [cos_le_one t]
  cases e <;> simp only [a] <;> linarith

theorem H_pos (e : Edge) (t : ℝ) : 0 < e.H t := exp_pos _

def gθ (e : Edge) (t x : ℝ) := 1 / (e.a t * h e.r x ^ 2)
def gz (e : Edge) (t x : ℝ) := e.a t * e.H t ^ 4 * h e.r x ^ 4

theorem metric (e : Edge) (t x : ℝ) :
    0 < e.gθ t x ∧ 0 < e.gz t x ∧ √(e.gθ t x * e.gz t x) = e.H t ^ 2 * h e.r x := by
  have ha := e.a_pos t
  have hh := h_pos e.r_ge x
  have hH := e.H_pos t
  unfold gθ gz
  refine ⟨by positivity, by positivity, ?_⟩
  rw [sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
  field_simp

theorem reflection (e : Edge) (t x : ℝ) :
    e.gθ t (-x) = e.gθ t x ∧ e.gz t (-x) = e.gz t x ∧
    e.gθ t (π-x) = e.gθ t x ∧ e.gz t (π-x) = e.gz t x := by
  simp [gθ, gz, show π-x = -x + π by ring]

private def first : Edge → ℝ → ℝ
  | e12 => fun t => -sin t
  | e23 => sin
  | e13 => fun t => -sin (2*t) / 4

private def second : Edge → ℝ → ℝ
  | e12 => fun t => -cos t
  | e23 => cos
  | e13 => fun t => -cos (2*t) / 2

private lemma d_exponent (e : Edge) (t : ℝ) : HasDerivAt e.exponent (e.first t) t := by
  cases e with
  | e12 => exact hasDerivAt_cos t
  | e23 => simpa [exponent, first] using (hasDerivAt_cos t).fun_neg
  | e13 =>
    apply ((((hasDerivAt_id' t).const_mul 2).cos).div_const 8).congr_deriv
    dsimp [first]
    ring

private lemma d_first (e : Edge) (t : ℝ) : HasDerivAt e.first (e.second t) t := by
  cases e with
  | e12 => exact (hasDerivAt_sin t).fun_neg
  | e23 => exact hasDerivAt_sin t
  | e13 =>
    apply (((hasDerivAt_id' t).const_mul 2).sin.fun_neg.div_const 4).congr_deriv
    dsimp [second]
    ring

private lemma dH (e : Edge) : deriv e.H = fun t => e.H t * e.first t :=
  funext fun t => (d_exponent e t).exp.deriv

theorem neumann (e : Edge) : deriv e.H 0 = 0 ∧ deriv e.H π = 0 := by
  rw [dH]
  cases e <;> simp [first]

def drift (e : Edge) (t : ℝ) := 2 * deriv e.H t / e.H t

theorem abs_drift (e : Edge) (t : ℝ) : |e.drift t| ≤ 2 := by
  have hd : e.drift t = 2 * e.first t := by
    have := e.H_pos t
    rw [drift, dH]
    field_simp
  rw [hd, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  cases e <;> simp [first, abs_div] <;> linarith [abs_sin_le_one t, abs_sin_le_one (2*t)]

def Q (e : Edge) (t : ℝ) := deriv (deriv e.H) t / e.H t

private lemma Q_eq (e : Edge) (t : ℝ) : e.Q t = e.first t ^ 2 + e.second t := by
  unfold Q
  rw [e.dH]
  unfold H
  rw [((e.d_exponent t).exp.fun_mul (e.d_first t)).deriv]
  apply div_eq_of_eq_mul (exp_pos _).ne'
  ring

theorem Q12 (t : ℝ) : e12.Q t = sin t ^ 2 - cos t := by
  simp [Q_eq, first, second, sub_eq_add_neg]

theorem Q23 (t : ℝ) : e23.Q t = sin t ^ 2 + cos t := Q_eq e23 t

theorem Q13 (t : ℝ) : e13.Q t = sin t ^ 2 - A t / 2 := by
  rw [Q_eq, sin_sq_eq_half_sub t]
  dsimp [first, second, A]
  ring

/-- Interior and intrinsic boundary potentials for angular eigenvalue l. -/
def W (e : Edge) (l t : ℝ) := e.Q t + l * e.a t
def V (e : Edge) (l t : ℝ) := l * e.a t

theorem matching :
    e12.W 2 = e13.W 1 ∧ e12.W 3 = e23.W 2 ∧ e23.W 3 = e13.W 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> funext t <;> simp only [W, Q12, Q23, Q13, a, B] <;> ring

end Edge

end Steklov
