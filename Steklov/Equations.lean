module

public import Steklov.Comparison
public import Steklov.Metric
public import Steklov.Mixed

/-! Coordinate equations on the actual four-dimensional covers, in the
unknown v = H h u. Use smooth extensions to the whole line in t, but count
only restrictions to the closed interval (respectively the two endpoints). -/

@[expose] public noncomputable section
open Real
open scoped ContDiff
namespace Steklov

abbrev TX := ℝ × ℝ
abbrev Scalar := TX → ℝ
abbrev Wave := FieldOn TX
abbrev Potential := ℝ → ℝ

abbrev ends : Set ℝ := {0,π}

inductive Problem
  | steklov (σ : ℝ)
  | boundary (μ : ℝ)

namespace Problem

def times : Problem → Set ℝ
  | steklov _ => Set.Icc 0 π
  | boundary _ => ends

abbrev Domain (p : Problem) := {y : TX // y.1 ∈ p.times}

def X (p : Problem) (y : p.Domain) : p.Domain := ⟨(y.val.1,y.val.2+π),y.property⟩

def normal : Problem → ℝ
  | steklov _ => 1
  | boundary _ => 0

def eigen : Problem → ℝ
  | steklov _ => 0
  | boundary μ => μ

def robinCoeff : Problem → ℝ → ℝ
  | steklov σ => fun t => if t = 0 then σ else -σ
  | boundary _ => fun _ => 0

def potential : Problem → Edge → ℝ → Potential
  | steklov _ => Edge.W
  | boundary _ => Edge.V

end Problem

def slice (f : Wave) (θ z : ℝ) : Scalar := fun y => f y θ z

def flat (f : Wave) (w : TX × ℝ × ℝ) := f w.1 w.2.1 w.2.2
def Regular (f : Wave) := ContDiff ℝ ∞ (flat f)

abbrev dd (f : ℝ → ℝ) := deriv (deriv f)

def scalarEq (p : Problem) (P : Potential) (u : Scalar) (t x : ℝ) :=
  (-p.normal) * dd (fun s => u (s,x)) t + (-1) * dd (fun s => u (t,s)) x +
  (P t - p.eigen) * u (t,x)

def robin (p : Problem) (u : Scalar) (t x : ℝ) :=
  p.normal * deriv (fun s => u (s,x)) t + p.robinCoeff t * u (t,x)

def equation (p : Problem) (e : Edge) (f : Wave) (t x θ z : ℝ) :=
  scalarEq p (p.potential e 0) (slice f θ z) t x +
  e.a t * L e.r (fun s => f (t,x) s z) θ + (-(e.gz t θ)⁻¹) * dd (f (t,x) θ) z

structure ScalarSol (p : Problem) (P : Potential) (u : Scalar) : Prop where
  reg : ContDiff ℝ ∞ u
  per : ∀ t, Function.Periodic (fun x => u (t,x)) (2*π)
  eq : ∀ t ∈ p.times, ∀ x, scalarEq p P u t x = 0
  endEq : ∀ t ∈ ends, ∀ x, robin p u t x = 0

structure Sol (p : Problem) (e : Edge) (f : Wave) : Prop where
  reg : Regular f
  perX : ∀ t θ z, Function.Periodic (fun x => f (t,x) θ z) (2*π)
  perθ : ∀ y z, Function.Periodic (fun θ => f y θ z) (2*π)
  perZ : ∀ y θ, Function.Periodic (f y θ) (2*π)
  eq : ∀ t ∈ p.times, ∀ x θ z, equation p e f t x θ z = 0
  endEq : ∀ t ∈ ends, ∀ x θ z, robin p (slice f θ z) t x = 0

variable {f g : Wave} {u v : Scalar} {p : Problem} {P : Potential} {e : Edge}

theorem Regular.eval {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (hf : Regular f) {y : U → TX} {θ z : U → ℝ} (hy : ContDiff ℝ ∞ y)
    (hθ : ContDiff ℝ ∞ θ) (hz : ContDiff ℝ ∞ z) :
    ContDiff ℝ ∞ (fun s => f (y s) (θ s) (z s)) :=
  ContDiff.comp (g := flat f) hf (hy.prodMk (hθ.prodMk hz))

theorem Regular.base (hf : Regular f) (θ z : ℝ) : ContDiff ℝ ∞ (slice f θ z) :=
  hf.eval contDiff_id (contDiff_const (c := θ)) (contDiff_const (c := z))

theorem Regular.pair (hf : Regular f) (y : TX) : Joint (f y) :=
  hf.eval (contDiff_const (c := y)) contDiff_fst contDiff_snd

theorem smooth_t (hu : ContDiff ℝ ∞ u) (x : ℝ) : Smooth (fun t => u (t,x)) :=
  hu.comp (contDiff_id.prodMk (contDiff_const (c := x)))

theorem smooth_x (hu : ContDiff ℝ ∞ u) (t : ℝ) : Smooth (fun x => u (t,x)) :=
  hu.comp ((contDiff_const (c := t)).prodMk contDiff_id)

theorem dd_add {a b : ℝ → ℝ} (ha : Smooth a) (hb : Smooth b) :
    dd (fun x => a x + b x) = fun x => dd a x + dd b x := by
  unfold dd
  rw [deriv_tangential.add ha hb, deriv_tangential.add ha.d hb.d]

theorem dd_scale (a : ℝ) (b : ℝ → ℝ) : dd (fun x => a * b x) = fun x => a * dd b x := by
  unfold dd
  rw [deriv_const_mul_field', deriv_const_mul_field']

theorem scalar_add (p : Problem) (P : Potential) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (t x : ℝ) : scalarEq p P (u+v) t x = scalarEq p P u t x + scalarEq p P v t x := by
  simp only [scalarEq, Pi.add_apply, dd_add (smooth_t hu x) (smooth_t hv x),
    dd_add (smooth_x hu t) (smooth_x hv t)]
  ring

theorem robin_add (p : Problem) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (t x : ℝ) :
    robin p (u+v) t x = robin p u t x + robin p v t x := by
  simp only [robin, Pi.add_apply, deriv_tangential.add (smooth_t hu x) (smooth_t hv x)]
  ring

theorem scalar_scale (p : Problem) (P : Potential) (u : Scalar) (c t x : ℝ) :
    scalarEq p P (c • u) t x = c * scalarEq p P u t x := by
  simp only [scalarEq, Pi.smul_apply, smul_eq_mul, dd_scale]
  ring

theorem robin_scale (p : Problem) (u : Scalar) (c t x : ℝ) :
    robin p (c • u) t x = c * robin p u t x := by
  simp only [robin, Pi.smul_apply, smul_eq_mul, deriv_const_mul_field]
  ring

theorem eq_add (p : Problem) (e : Edge) (hf : Regular f) (hg : Regular g) (t x θ z : ℝ) :
    equation p e (f+g) t x θ z = equation p e f t x θ z + equation p e g t x θ z := by
  have a := hf.pair (t,x)
  have c := hg.pair (t,x)
  simp only [equation, show slice (f+g) θ z = slice f θ z + slice g θ z from rfl,
    scalar_add _ _ (hf.base θ z) (hg.base θ z), L, Pi.add_apply, dd,
    deriv_tangential.add (a.left z) (c.left z), deriv_tangential.add (a.left z).d (c.left z).d]
  rw [show deriv (deriv (f (t,x) θ + g (t,x) θ)) = _ from dd_add (a.right θ) (c.right θ)]
  ring

theorem eq_scale (p : Problem) (e : Edge) (f : Wave) (c t x θ z : ℝ) :
    equation p e (c • f) t x θ z = c * equation p e f t x θ z := by
  simp only [equation, show slice (c • f) θ z = c • slice f θ z from rfl, scalar_scale,
    L, Pi.smul_apply, smul_eq_mul, deriv_const_mul_field']
  rw [show dd (c • f (t,x) θ) = _ from dd_scale c (f (t,x) θ)]
  ring

def restrictBase (p : Problem) (u : Scalar) : p.Domain → ℝ := fun y => u y.val
def restrictWave (p : Problem) (u : Wave) : FieldOn p.Domain := fun y => u y.val

def scalarSpace (p : Problem) (P : Potential) : Base p.Domain where
  carrier := {v | ∃ u, ScalarSol p P u ∧ restrictBase p u = v}
  zero_mem' := by
    refine ⟨0, ⟨contDiff_const, fun _ _ => rfl, ?_, ?_⟩, rfl⟩
    all_goals intros; simp [scalarEq, robin, dd, deriv_const']
  add_mem' := by
    rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    refine ⟨u+v, ⟨hu.reg.add hv.reg, fun t => (hu.per t).add (hv.per t), ?_, ?_⟩, rfl⟩
    · intro t ht x; rw [scalar_add _ _ hu.reg hv.reg, hu.eq _ ht, hv.eq _ ht, add_zero]
    · intro t ht x; rw [robin_add _ hu.reg hv.reg, hu.endEq _ ht, hv.endEq _ ht, add_zero]
  smul_mem' := by
    rintro c _ ⟨u,hu,rfl⟩
    refine ⟨c • u, ⟨contDiff_const.mul hu.reg, fun t x => congrArg (c * ·) (hu.per t x), ?_, ?_⟩, rfl⟩
    · intro t ht x; rw [scalar_scale, hu.eq _ ht, mul_zero]
    · intro t ht x; rw [robin_scale, hu.endEq _ ht, mul_zero]

def solutionSpace (p : Problem) (e : Edge) : Space p.Domain where
  carrier := {v | ∃ f, Sol p e f ∧ restrictWave p f = v}
  zero_mem' := by
    refine ⟨0, ⟨contDiff_const, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_, ?_⟩, rfl⟩
    all_goals intros; simp [equation, scalarEq, robin, L, slice, dd, deriv_const']
  add_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    refine ⟨f+g, ⟨ContDiff.add hf.reg hg.reg, fun t θ z => (hf.perX t θ z).add (hg.perX t θ z),
      fun y z => (hf.perθ y z).add (hg.perθ y z), fun y θ => (hf.perZ y θ).add (hg.perZ y θ),
      ?_, ?_⟩, rfl⟩
    · intro t ht x θ z; rw [eq_add _ _ hf.reg hg.reg, hf.eq _ ht, hg.eq _ ht, add_zero]
    · intro t ht x θ z
      change robin p (slice f θ z + slice g θ z) t x = 0
      rw [robin_add _ (hf.reg.base _ _) (hg.reg.base _ _), hf.endEq _ ht, hg.endEq _ ht, add_zero]
  smul_mem' := by
    rintro c _ ⟨f,hf,rfl⟩
    refine ⟨c • f, ⟨contDiff_const.mul hf.reg, fun t θ z x => congrArg (c * ·) (hf.perX t θ z x),
      fun y z θ => congrArg (c * ·) (hf.perθ y z θ), fun y θ z => congrArg (c * ·) (hf.perZ y θ z),
      ?_, ?_⟩, rfl⟩
    · intro t ht x θ z; rw [eq_scale, hf.eq _ ht, mul_zero]
    · intro t ht x θ z
      change robin p (c • slice f θ z) t x = 0
      rw [robin_scale, hf.endEq _ ht, mul_zero]

end Steklov
