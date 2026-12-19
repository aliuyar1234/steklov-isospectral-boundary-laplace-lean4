module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Elementary identities for the angular coefficients and a periodicity test. -/

@[expose] public noncomputable section
open Real
namespace Steklov

def h (r x : ℝ) := √(r + cos x ^ 2)
def q (x : ℝ) := sin x ^ 2 - cos x ^ 2

variable {r : ℝ}

lemma h_pos (hr : 1 ≤ r) (x : ℝ) : 0 < h r x :=
  sqrt_pos_of_pos (by linarith [sq_nonneg (cos x)])

lemma h_sq (hr : 1 ≤ r) (x : ℝ) : h r x ^ 2 = r + cos x ^ 2 :=
  sq_sqrt (by linarith [sq_nonneg (cos x)])

@[simp] lemma h_neg (r x : ℝ) : h r (-x) = h r x := by simp [h]
@[simp] lemma h_shift (r x : ℝ) : h r (x + π) = h r x := by simp [h, cos_add_pi]

lemma derivative_zero_of_periodic {f g : ℝ → ℝ} {T : ℝ} (ht : 0 < T)
    (hp : Function.Periodic f T) (hg : ∀ x, HasDerivAt f (g x) x) (hn : ∀ x, 0 ≤ g x) :
    ∀ x, g x = 0 := by
  have mono := monotone_of_hasDerivAt_nonneg hg hn
  have le (x y : ℝ) : f x ≤ f y := by
    obtain ⟨n,hn⟩ := exists_nat_ge ((x-y) / T)
    have bound := (div_le_iff₀ ht).mp hn
    exact (mono (show x ≤ y + n * T by linarith)).trans_eq (hp.nat_mul n y)
  have c : f = fun _ => f 0 := funext fun x => le_antisymm (le x 0) (le 0 x)
  exact fun x => (hg x).unique (by rw [c]; exact hasDerivAt_const _ _)

end Steklov
