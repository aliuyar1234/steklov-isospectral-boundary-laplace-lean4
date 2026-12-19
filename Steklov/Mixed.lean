module

public import Steklov.Operator
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Commuting the two tangential operators past a derivative in any other
coordinate. The mixed derivative identity uses symmetry of the Hessian. -/

@[expose] public noncomputable section
open scoped ContDiff
namespace Steklov

theorem Smooth.add {f g : ℝ → ℝ} (hf : Smooth f) (hg : Smooth g) :
    Smooth (fun x => f x + g x) := ContDiff.add hf hg

theorem Smooth.scale {f : ℝ → ℝ} (hf : Smooth f) (a : ℝ) :
    Smooth (fun x => a * f x) := contDiff_const.mul hf

theorem smooth_partial {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {f : U → ℝ → ℝ} (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (Function.uncurry (fun x => deriv (f x))) := by
  have h : ContDiff ℝ ∞ (Function.uncurry (fun p : U × ℝ => f p.1)) :=
    hf.comp ((contDiff_fst.fst).prodMk contDiff_snd)
  exact h.fderiv_apply contDiff_snd (contDiff_const (c := (1 : ℝ))) (by simp)

def Joint (f : ℝ → ℝ → ℝ) := ContDiff ℝ ∞ (Function.uncurry f)

namespace Joint
variable {f : ℝ → ℝ → ℝ} (hf : Joint f)
include hf

theorem flip : Joint (fun y x => f x y) :=
  ContDiff.comp hf (contDiff_snd.prodMk contDiff_fst)

theorem right (x : ℝ) : Smooth (f x) :=
  ContDiff.comp (g := Function.uncurry f) hf ((contDiff_const (c := x)).prodMk contDiff_id)

theorem left (y : ℝ) : Smooth (fun x => f x y) := hf.flip.right y

theorem dy : Joint (fun x => deriv (f x)) := smooth_partial hf

theorem dx : Joint (fun x y => deriv (fun s => f s y) x) := hf.flip.dy.flip

theorem mixed (x y : ℝ) :
    deriv (fun s => deriv (fun t => f t s) x) y = deriv (fun t => deriv (f t) y) x := by
  let F := Function.uncurry f
  have smooth : ContDiff ℝ ∞ F := hf
  have d := smooth.differentiable (by simp)
  have dF := (smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have u (s : ℝ) := (hasDerivAt_id' x).prodMk (hasDerivAt_const x s)
  have v (t : ℝ) := (hasDerivAt_const y t).prodMk (hasDerivAt_id' y)
  have he (s) : deriv (fun t => f t s) x = fderiv ℝ F (x,s) (1,0) :=
    (HasFDerivAt.comp_hasDerivAt (f := fun t => (t,s)) (l := F) x
      (d (x,s)).hasFDerivAt (u s)).deriv
  have he' (t) : deriv (f t) y = fderiv ℝ F (t,y) (0,1) :=
    (HasFDerivAt.comp_hasDerivAt (f := fun s => (t,s)) (l := F) y
      (d (t,y)).hasFDerivAt (v t)).deriv
  have a := HasFDerivAt.comp_hasDerivAt (f := fun s => (x,s)) (l := fderiv ℝ F) y
    (dF (x,y)).hasFDerivAt (v x)
  have c := HasFDerivAt.comp_hasDerivAt (f := fun t => (t,y)) (l := fderiv ℝ F) x
    (dF (x,y)).hasFDerivAt (u y)
  have h₁ := (a.clm_apply (hasDerivAt_const y ((1,0) : ℝ × ℝ))).deriv
  have h₂ := (c.clm_apply (hasDerivAt_const x ((0,1) : ℝ × ℝ))).deriv
  have sym := (smooth.contDiffAt (x := (x,y))).isSymmSndFDerivAt
    (by simp [minSmoothness_of_isRCLikeNormedField])
  rw [funext he, funext he']
  simp only [map_zero, add_zero] at h₁ h₂
  exact h₁.trans ((sym (0,1) (1,0)).trans h₂.symm)

end Joint

structure Tangential (O : (ℝ → ℝ) → ℝ → ℝ) : Prop where
  add : ∀ {f g}, Smooth f → Smooth g → O (fun x => f x + g x) = fun x => O f x + O g x
  scale : ∀ (a : ℝ) f, O (fun x => a * f x) = fun x => a * O f x
  cross : ∀ {f}, Joint f → ∀ x y,
    O (fun s => deriv (fun t => f t s) x) y = deriv (fun t => O (f t) y) x

theorem deriv_tangential : Tangential deriv where
  add hf hg := funext fun x => deriv_fun_add (hf.diff x) (hg.diff x)
  scale a _ := deriv_const_mul_field' a
  cross hf := hf.mixed

theorem Tangential.cross₂ {O} (h : Tangential O) {f} (hf : Joint f) (x y : ℝ) :
    O (fun s => deriv (deriv (fun t => f t s)) x) y = deriv (deriv (fun t => O (f t) y)) x := by
  exact (h.cross hf.dx x y).trans (congrArg (fun g : ℝ → ℝ => deriv g x)
    (funext fun t => h.cross hf t y))

theorem J_tangential {r : ℝ} (hr : 1 ≤ r) : Tangential (J r) where
  add := J_add hr
  scale := J_scale r
  cross {f} hf x y := by
    have reg : Joint (fun t => R r (f t)) := by
      have hh : ContDiff ℝ ∞ (h r) := smooth_h hr
      exact ((hh.comp contDiff_snd).pow 3).mul (ContDiff.add hf.dy.dy hf)
    have eq (s : ℝ) : R r (fun s => deriv (fun t => f t s) x) s =
        deriv (fun t => R r (f t) s) x := by
      unfold R
      rw [deriv_const_mul_field, deriv_fun_add ((hf.dy.dy.left s).diff x) ((hf.left s).diff x)]
      rw [funext (hf.mixed x), hf.dy.mixed]
    exact (congrArg (fun g : ℝ → ℝ => deriv g y) (funext eq)).trans (reg.mixed x y)

end Steklov
