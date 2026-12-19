module

public import Steklov.Equations

/-! Smooth parameter families in (t,x). Both ∂z and J commute with the
base equation and the endpoint conditions; ∂z also commutes with L. -/

@[expose] public noncomputable section
open Real
open scoped ContDiff
namespace Steklov

structure Family (u : TX → ℝ → ℝ) : Prop where
  time : ∀ x, Joint (fun t => u (t,x))
  space : ∀ t, Joint (fun x => u (t,x))

variable {f : Wave} {u : TX → ℝ → ℝ} {O : (ℝ → ℝ) → ℝ → ℝ} {r : ℝ}

theorem Regular.zFamily (hf : Regular f) (θ : ℝ) : Family (fun y => f y θ) where
  time x := hf.eval (contDiff_fst.prodMk (contDiff_const (c := x)))
    (contDiff_const (c := θ)) contDiff_snd
  space t := hf.eval ((contDiff_const (c := t)).prodMk contDiff_fst)
    (contDiff_const (c := θ)) contDiff_snd

theorem Regular.θFamily (hf : Regular f) (z : ℝ) : Family (fun y θ => f y θ z) where
  time x := hf.eval (contDiff_fst.prodMk (contDiff_const (c := x)))
    contDiff_snd (contDiff_const (c := z))
  space t := hf.eval ((contDiff_const (c := t)).prodMk contDiff_fst)
    contDiff_snd (contDiff_const (c := z))

theorem Regular.Z (hf : Regular f) : Regular (Steklov.Z f) := by
  have m : ContDiff ℝ ∞ (Function.uncurry (fun y : TX × ℝ => f y.1 y.2)) :=
    hf.eval contDiff_fst.fst contDiff_fst.snd contDiff_snd
  exact (smooth_partial m).comp ((contDiff_fst.prodMk contDiff_snd.fst).prodMk contDiff_snd.snd)

theorem Regular.angular (hr : 1 ≤ r) (hf : Regular f) : Regular (Steklov.angular r f) := by
  have m : ContDiff ℝ ∞ (Function.uncurry (fun y θ => f y θ 0)) :=
    hf.eval contDiff_fst contDiff_snd (contDiff_const (c := 0))
  have hh : ContDiff ℝ ∞ (h r) := smooth_h hr
  have reg : ContDiff ℝ ∞ (Function.uncurry (fun y => R r (fun θ => f y θ 0))) :=
    ((hh.comp contDiff_snd).pow 3).mul ((smooth_partial (smooth_partial m)).add m)
  exact (smooth_partial reg).comp (contDiff_fst.prodMk contDiff_snd.fst)

theorem Family.smooth (hu : Family u) (p : Problem) (P : Potential) (t x : ℝ) :
    Smooth (fun s => scalarEq p P (fun y => u y s) t x) :=
  ((((hu.time x).dx.dx.right t).scale _).add (((hu.space t).dx.dx.right x).scale _)).add
    (((hu.time x).right t).scale _)

theorem Family.comm_scalar (hu : Family u) (hO : Tangential O) (p : Problem) (P : Potential)
    (t x : ℝ) : O (fun s => scalarEq p P (fun y => u y s) t x) =
    fun s => scalarEq p P (fun y => O (u y) s) t x := by
  have a := ((hu.time x).dx.dx.right t).scale (-p.normal)
  have c := ((hu.space t).dx.dx.right x).scale (-1)
  have d := ((hu.time x).right t).scale (P t - p.eigen)
  unfold scalarEq dd
  rw [hO.add (a.add c) d, hO.add a c, hO.scale, hO.scale, hO.scale]
  funext s
  dsimp only
  rw [hO.cross₂ (hu.time x), hO.cross₂ (hu.space t)]

theorem Family.comm_robin (hu : Family u) (hO : Tangential O) (p : Problem) (t x : ℝ) :
    O (fun s => robin p (fun y => u y s) t x) = fun s => robin p (fun y => O (u y) s) t x := by
  have a := ((hu.time x).dx.right t).scale p.normal
  have c := ((hu.time x).right t).scale (p.robinCoeff t)
  unfold robin
  rw [hO.add a c, hO.scale, hO.scale]
  funext s
  dsimp only
  rw [hO.cross (hu.time x)]

theorem smooth_L (hr : 1 ≤ r) {g} (hg : Smooth g) : Smooth (L r g) := by
  have hh : ContDiff ℝ ∞ (h r) := smooth_h hr
  have hb : ContDiff ℝ ∞ b := contDiff_sin.neg.mul contDiff_cos
  have hq : ContDiff ℝ ∞ q := (contDiff_sin.pow 2).sub (contDiff_cos.pow 2)
  exact ((((hh.pow 2).mul hg.d.d).neg).sub (hb.mul hg.d)).add (hq.mul hg)

theorem Joint.Lz {g} (hg : Joint g) (r θ : ℝ) :
    Smooth (fun z => L r (fun s => g s z) θ) ∧
    deriv (fun z => L r (fun s => g s z) θ) = fun z => L r (fun s => deriv (g s) z) θ := by
  have a := (hg.dx.dx.right θ).scale (-(h r θ ^ 2))
  have c := (hg.dx.right θ).scale (-b θ)
  have d := (hg.right θ).scale (q θ)
  simp only [L, sub_eq_add_neg, ← neg_mul]
  refine ⟨(a.add c).add d, ?_⟩
  rw [deriv_tangential.add (a.add c) d, deriv_tangential.add a c,
    deriv_const_mul_field', deriv_const_mul_field', deriv_const_mul_field']
  funext z
  dsimp only
  rw [deriv_tangential.cross₂ hg, hg.mixed]

theorem J_zero (r : ℝ) : J r 0 = 0 := by
  simpa using! (J_scale r 0 0)

end Steklov
