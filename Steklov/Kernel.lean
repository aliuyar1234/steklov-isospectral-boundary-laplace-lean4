module

public import Steklov.Operator

/-! The kernel of J is exactly the span of h, cosine and sine. No nonzero
periodic function in this kernel lies in the periodic image. -/

@[expose] public noncomputable section
open Real
open scoped ContDiff
namespace Steklov

variable {r : ℝ} {f g : ℝ → ℝ}

def combo (r u v w x : ℝ) := u * h r x + v * cos x + w * sin x

theorem combo_inj (hr : 1 ≤ r) {u v w a c d : ℝ}
    (e : ∀ x, combo r u v w x = combo r a c d x) : u = a ∧ v = c ∧ w = d := by
  have h₀ := e 0
  have hπ := e π
  have hm := e (π/2)
  have he : h r π = h r 0 := by simpa using h_shift r 0
  simp [combo, he] at h₀ hπ hm
  have ua := mul_right_cancel₀ (h_pos hr 0).ne' (show u * h r 0 = a * h r 0 by linarith)
  subst a
  exact ⟨rfl, by linarith, by linarith⟩

theorem R_h (hr : 1 ≤ r) (x : ℝ) : R r (h r) x = r * (r + 1) := by
  have hp := h_pos hr x
  rw [R, ddh hr, mul_add, mul_div_cancel₀ _ (pow_ne_zero _ hp.ne'), ← pow_succ]
  rw [show h r x ^ 4 = (h r x ^ 2) ^ 2 by ring, h_sq hr]
  simp only [q, b, neg_mul, neg_sq, mul_pow, sin_sq]
  ring

theorem L_h (hr : 1 ≤ r) (x : ℝ) : L r (h r) x = 0 := by
  have hp := h_pos hr x
  rw [L, ddh hr, (dh hr _).deriv]
  field_simp
  ring

theorem d_combo (hr : 1 ≤ r) (u v w : ℝ) : deriv (combo r u v w) = fun x =>
    u * deriv (h r) x + v * -sin x + w * cos x := by
  funext x
  exact ((((smooth_h hr).has x |>.const_mul u).fun_add
    ((hasDerivAt_cos x).const_mul v)).fun_add ((hasDerivAt_sin x).const_mul w)).deriv

theorem dd_combo (hr : 1 ≤ r) (u v w x : ℝ) : deriv (deriv (combo r u v w)) x =
    u * deriv (deriv (h r)) x + v * -cos x + w * -sin x := by
  rw [d_combo hr]
  exact ((((smooth_h hr).d.has x |>.const_mul u).fun_add
    ((hasDerivAt_sin x).fun_neg.const_mul v)).fun_add ((hasDerivAt_cos x).const_mul w)).deriv

theorem L_combo (hr : 1 ≤ r) (u v w : ℝ) :
    L r (combo r u v w) = combo r 0 (r*v) ((r+1)*w) := by
  funext x
  rw [L, dd_combo hr, d_combo hr]
  have ground := L_h hr x
  unfold L at ground
  simp only [combo, h_sq hr, b, q] at ground ⊢
  linear_combination u * ground + w * sin x * sin_sq_add_cos_sq x

theorem J_combo (hr : 1 ≤ r) (u v w : ℝ) : J r (combo r u v w) = 0 := by
  have he : R r (combo r u v w) = fun _ => u * (r * (r+1)) := by
    funext x
    rw [← R_h hr x, R, dd_combo hr, combo, R]
    ring
  rw [J, he, deriv_const']
  rfl

private theorem oscillator (hf : Smooth f) (e : ∀ x, deriv (deriv f) x = -f x) :
    ∀ x, f x = f 0 * cos x + deriv f 0 * sin x := by
  have h₁ (x) : HasDerivAt (fun t => f t * cos t - deriv f t * sin t) 0 x := by
    apply (((hf.has x).fun_mul (hasDerivAt_cos x)).fun_sub
      ((hf.d.has x).fun_mul (hasDerivAt_sin x))).congr_deriv
    rw [e]; ring
  have h₂ (x) : HasDerivAt (fun t => f t * sin t + deriv f t * cos t) 0 x := by
    apply (((hf.has x).fun_mul (hasDerivAt_sin x)).fun_add
      ((hf.d.has x).fun_mul (hasDerivAt_cos x))).congr_deriv
    rw [e]; ring
  intro x
  have h₃ := is_const_of_deriv_eq_zero (fun t => (h₁ t).differentiableAt)
    (fun t => (h₁ t).deriv) x 0
  have h₄ := is_const_of_deriv_eq_zero (fun t => (h₂ t).differentiableAt)
    (fun t => (h₂ t).deriv) x 0
  simp at h₃ h₄
  linear_combination cos x * h₃ + sin x * h₄ - f x * sin_sq_add_cos_sq x

theorem kernel_J (hr : 1 ≤ r) (hf : Smooth f) (hz : J r f = 0) :
    ∃ u v w, f = combo r u v w := by
  let u := R r f 0 / (r * (r+1))
  let g := fun x => f x - u * h r x
  have hg : Smooth g := ContDiff.sub hf (contDiff_const.mul (smooth_h hr))
  have dg : deriv g = fun x => deriv f x - u * deriv (h r) x :=
    funext fun x => ((hf.has x).fun_sub (((smooth_h hr).has x).const_mul u)).deriv
  have hg₂ (x : ℝ) : deriv (deriv g) x = -g x := by
    have hx : R r f x = u * R r (h r) x := by
      rw [R_h hr]
      have hp : r * (r+1) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
      rw [show u * (r * (r + 1)) = R r f 0 from div_mul_cancel₀ _ hp]
      exact is_const_of_deriv_eq_zero (smooth_R hr hf).diff (congrFun hz) x 0
    unfold R at hx
    rw [mul_left_comm u] at hx
    have eq := mul_left_cancel₀ (pow_ne_zero 3 (h_pos hr x).ne') hx
    rw [dg, ((hf.d.has x).fun_sub (((smooth_h hr).d.has x).const_mul u)).deriv]
    unfold g
    linarith
  refine ⟨u,g 0,deriv g 0,funext fun x => ?_⟩
  have e := oscillator hg hg₂ x
  unfold combo
  change f x - u * h r x = _ at e
  linarith

private def form (r : ℝ) (f g : ℝ → ℝ) (x : ℝ) :=
  h r x ^ 2 * (deriv (deriv f) x * g x - deriv f x * deriv g x + f x * deriv (deriv g) x) +
  b x * (deriv f x * g x + f x * deriv g x) + (h r x ^ 2 - q x) * (f x * g x)

private theorem dform (hr : 1 ≤ r) (hf : Smooth f) (hg : Smooth g) (x : ℝ) :
    HasDerivAt (form r f g) ((J r f x * g x + f x * J r g x) / h r x) x := by
  have d₁ := (((hf.d.d.has x).fun_mul (hg.has x)).fun_sub
    ((hf.d.has x).fun_mul (hg.d.has x))).fun_add ((hf.has x).fun_mul (hg.d.d.has x))
  have d₂ := ((hf.d.has x).fun_mul (hg.has x)).fun_add ((hf.has x).fun_mul (hg.d.has x))
  apply ((((dh₂ hr x).fun_mul d₁).fun_add ((db x).fun_mul d₂)).fun_add
    (((dh₂ hr x).fun_sub (dq x)).fun_mul ((hf.has x).fun_mul (hg.has x)))).congr_deriv
  rw [J_eq hr hf, J_eq hr hg]
  have hp := h_pos hr x
  field_simp
  ring

theorem J_disjoint (hr : 1 ≤ r) (hf : Smooth f) (hp : Function.Periodic f (2*π))
    (hz : J r (J r f) = 0) : J r f = 0 := by
  let g := J r f
  have hg : Smooth g := (smooth_R hr hf).d
  have pg : Function.Periodic g (2*π) := by
    apply per_d (f := R r f)
    intro x
    simp [R, h, cos_periodic x, hp x, per_d (per_d hp) x]
  have per : Function.Periodic (form r f g) (2*π) := by
    intro x
    simp [form, h, b, q, hp x, pg x, per_d hp x, per_d pg x,
      per_d (per_d hp) x, per_d (per_d pg) x, sin_periodic x, cos_periodic x]
  have df (x) : HasDerivAt (form r f g) (g x ^ 2 / h r x) x := by
    apply (dform hr hf hg x).congr_deriv
    rw [show J r g = 0 from hz]
    simp [g, sq]
  funext x
  have z := derivative_zero_of_periodic (by positivity : 0 < 2*π) per df
    (fun y => div_nonneg (sq_nonneg _) (h_pos hr y).le) x
  exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp z).resolve_right (h_pos hr x).ne')

end Steklov
