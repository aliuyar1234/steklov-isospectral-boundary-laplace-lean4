module

public import Steklov.Box

/-! Divide a difference of solutions at two tangential points by k(t).
The logarithmic outward derivative of k exceeds σ at both ends. Thus a
positive maximum of the ratio is interior for the Steklov problem. -/

@[expose] public noncomputable section
open Real Set Filter Topology
namespace Steklov

namespace Problem

def margin : Problem → ℝ
  | steklov σ => |σ| + 1
  | boundary _ => 1

def rate (p : Problem) := p.margin / π
def k (p : Problem) (t : ℝ) := exp (p.rate * (t - π/2)^2)
def slope (p : Problem) (t : ℝ) := p.rate * (2*t - π)
def timeLimit (p : Problem) := 2*p.rate + p.margin^2 + 2*p.margin

theorem margin_pos (p : Problem) : 0 < p.margin := by cases p <;> simp only [margin] <;> positivity

theorem rate_pos (p : Problem) : 0 < p.rate := div_pos p.margin_pos pi_pos

theorem k_ge (p : Problem) (t : ℝ) : 1 ≤ p.k t :=
  one_le_exp_iff.mpr (mul_nonneg p.rate_pos.le (sq_nonneg _))

theorem k_pos (p : Problem) (t : ℝ) : 0 < p.k t := exp_pos _

theorem timeLimit_pos (p : Problem) : 0 < p.timeLimit := by
  have := p.rate_pos
  have := p.margin_pos
  unfold timeLimit
  positivity

theorem k_smooth (p : Problem) : Smooth p.k :=
  (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2)).exp

theorem k_ends (p : Problem) (t : ℝ) (ht : t ∈ ends) : p.k t = p.k 0 := by
  rcases (show t = 0 ∨ t = π from ht) with rfl|rfl
  · rfl
  · rw [k,k,show (π - π/2)^2 = (0 - π/2)^2 by ring]

private theorem dk (p : Problem) (t : ℝ) : HasDerivAt p.k (p.k t * p.slope t) t := by
  apply (((((hasDerivAt_id' t).sub_const (π/2)).fun_pow 2).const_mul p.rate).exp).congr_deriv
  unfold k slope
  ring

private theorem k_bound (p : Problem) (e : Edge) {t : ℝ} (ht : t ∈ Icc 0 π) :
    dd p.k t + e.drift t * deriv p.k t ≤ p.timeLimit * p.k t := by
  have ds : HasDerivAt p.slope (2*p.rate) t := by
    apply ((((hasDerivAt_id' t).const_mul 2).sub_const π).const_mul p.rate).congr_deriv
    ring
  have d := ((p.dk t).fun_mul ds).deriv
  have hs : |p.slope t| ≤ p.margin := by
    rw [slope, abs_mul, abs_of_pos p.rate_pos]
    have h : |2*t-π| ≤ π := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact (mul_le_mul_of_nonneg_left h p.rate_pos.le).trans_eq (div_mul_cancel₀ _ pi_pos.ne')
  have hb : e.drift t * p.slope t ≤ 2*p.margin := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul (e.abs_drift t) hs (abs_nonneg _) (by norm_num)
  have hsq := sq_le_sq' (abs_le.mp hs).1 (abs_le.mp hs).2
  rw [dd, funext fun s => (p.dk s).deriv, d, timeLimit]
  linarith [mul_le_mul_of_nonneg_right hsq (p.k_pos t).le,
    mul_le_mul_of_nonneg_right hb (p.k_pos t).le]

private theorem support {σ : ℝ} {u : ℝ → ℝ} (hu : Smooth u)
    (h₀ : deriv u 0 = -σ * u 0) (hπ : deriv u π = σ * u π)
    (e : Edge) {t : ℝ} (ht : t ∈ Icc 0 π) (hp : 0 < u t)
    (hm : ∀ s ∈ Icc 0 π, u s / (steklov σ).k s ≤ u t / (steklov σ).k t) :
    dd u t + e.drift t * deriv u t ≤ (steklov σ).timeLimit * u t := by
  let p := steklov σ
  let C := u t / p.k t
  have hc : 0 < C := div_pos hp (p.k_pos t)
  have eq : C * p.k t = u t := div_mul_cancel₀ _ (p.k_pos t).ne'
  have mx (s) (hs : s ∈ Icc 0 π) : u s - C * p.k s ≤ u t - C * p.k t := by
    rw [eq, sub_self]
    exact sub_nonpos.mpr ((div_le_iff₀ (p.k_pos s)).mp (hm s hs))
  have hσ : σ < p.margin := lt_of_le_of_lt (le_abs_self σ) (lt_add_one _)
  have d (s) := (hu.has s).fun_sub ((p.dk s).const_mul C)
  have hl : 0 < t := by
    refine lt_of_le_of_ne ht.1 fun h => ?_
    subst t
    have ha : p.slope 0 = -p.margin := by simp [slope, rate, pi_pos.ne']
    have h := left_test pi_pos (d 0) mx
    rw [ha,h₀,← mul_assoc,eq] at h
    linarith [mul_lt_mul_of_pos_right hσ hp]
  have hr : t < π := by
    refine lt_of_le_of_ne ht.2 fun h => ?_
    subst t
    have ha : p.slope π = p.margin := by
      rw [slope, show 2*π-π = π by ring, rate, div_mul_cancel₀ _ pi_pos.ne']
    have h := right_test pi_pos (d π) mx
    rw [ha,hπ,← mul_assoc,eq] at h
    linarith [mul_lt_mul_of_pos_right hσ hp]
  have h := contact hu (p.k_smooth.scale C) (x := t) (by
    filter_upwards [Icc_mem_nhds hl hr] with s hs; exact mx s hs)
  simp only [dd_scale, deriv_const_mul_field] at h
  have hk := mul_le_mul_of_nonneg_left (p.k_bound e ht) hc.le
  change _ ≤ p.timeLimit * u t
  rw [h.1]
  linarith [h.2, congrArg (p.timeLimit * ·) eq]

end Problem

def Bounded (p : Problem) (f : Wave) (M : ℝ) :=
  ∀ t ∈ p.times, ∀ x θ z, |f (t,x) θ z| ≤ M * p.k t

theorem MetricSol.normal_estimate {p : Problem} {e : Edge} {f : Wave} (hf : MetricSol p e f)
    {t x θ z X A Z : ℝ} (ht : t ∈ p.times) (hp : 0 < f (t,X) A Z - f (t,x) θ z)
    (hm : ∀ s ∈ p.times, (f (s,X) A Z - f (s,x) θ z) / p.k s ≤
      (f (t,X) A Z - f (t,x) θ z) / p.k t) :
    p.normal * timeOp e f t X A Z - p.normal * timeOp e f t x θ z ≤
      p.timeLimit * (f (t,X) A Z - f (t,x) θ z) := by
  cases p with
  | boundary μ =>
    simp only [Problem.normal, zero_mul, sub_zero]
    exact (mul_pos (Problem.boundary μ).timeLimit_pos hp).le
  | steklov σ =>
    let u := fun s => f (s,X) A Z - f (s,x) θ z
    have a : Smooth (fun s => f (s,X) A Z) := smooth_t (hf.reg.base A Z) X
    have b : Smooth (fun s => f (s,x) θ z) := smooth_t (hf.reg.base θ z) x
    have hu : Smooth u := ContDiff.sub a b
    have du : deriv u = _ := funext fun s => ((a.has s).fun_sub (b.has s)).deriv
    have ddu : dd u t = dd (fun s => f (s,X) A Z) t - dd (fun s => f (s,x) θ z) t := by
      rw [dd, du]; exact ((a.d.has t).fun_sub (b.d.has t)).deriv
    have h₀ : deriv u 0 = -σ * u 0 := by
      have eq := hf.endEq σ rfl 0 (Or.inl rfl)
      simp [outward] at eq
      rw [du]; unfold u; linarith [eq X A Z, eq x θ z]
    have hπ : deriv u π = σ * u π := by
      have eq := hf.endEq σ rfl π (Or.inr rfl)
      simp [outward, pi_pos.ne'] at eq
      rw [du]; unfold u; linarith [eq X A Z, eq x θ z]
    have h := Problem.support hu h₀ hπ e ht hp hm
    rw [ddu,du] at h
    unfold u at h
    simp only [timeOp, Problem.normal, one_mul]
    linarith

end Steklov
