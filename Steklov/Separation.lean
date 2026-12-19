module

public import Steklov.Actions
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! On ker J the PDE splits into three scalar equations. In the reverse
direction the coefficients must have smooth extensions. Recover them by
sampling the given solution, without imposing any equation outside the domain. -/

@[expose] public noncomputable section
open Real
open scoped ContDiff
namespace Steklov

variable {u v w : Scalar} {p : Problem} {e : Edge} {f g : Wave}

private theorem d_interval {a c : ℝ → ℝ} (ha : Smooth a) (hc : Smooth c)
    (he : Set.EqOn a c (Set.Icc 0 π)) : Set.EqOn (deriv a) (deriv c) (Set.Icc 0 π) := by
  intro t ht
  have h := uniqueDiffOn_Icc pi_pos t ht
  rw [← (ha.diff t).derivWithin h, ← (hc.diff t).derivWithin h]
  exact derivWithin_congr he (he ht)

private theorem Sol.transfer (hf : Sol p e f) (hg : Regular g)
    (hx : ∀ t θ z, Function.Periodic (fun x => g (t,x) θ z) (2*π))
    (hθ : ∀ y z, Function.Periodic (fun θ => g y θ z) (2*π))
    (hz : ∀ y θ, Function.Periodic (g y θ) (2*π))
    (he : restrictWave p f = restrictWave p g) : Sol p e g := by
  have h (t) (ht : t ∈ p.times) x : f (t,x) = g (t,x) := congrFun he ⟨(t,x),ht⟩
  refine ⟨hg,hx,hθ,hz,?_,?_⟩
  · intro t ht x θ z
    have eq := hf.eq t ht x θ z
    have dx : (fun s => f (t,s) θ z) = fun s => g (t,s) θ z := by
      funext s; rw [h t ht]
    simp only [equation, scalarEq, slice, dx, h t ht x] at eq ⊢
    cases p with
    | boundary => simpa only [Problem.normal, neg_zero, zero_mul] using eq
    | steklov =>
      have a := smooth_t (hf.reg.base θ z) x
      have c := smooth_t (hg.base θ z) x
      have d := d_interval a c (fun {s} hs => congrFun (congrFun (h s hs x) θ) z)
      have dd' := d_interval a.d c.d d ht
      change dd (fun s => f (s,x) θ z) t = dd (fun s => g (s,x) θ z) t at dd'
      rw [dd'] at eq
      exact eq
  · intro t ht x θ z
    cases p with
    | boundary => simp [robin, Problem.normal, Problem.robinCoeff]
    | steklov =>
      have hi : t ∈ Set.Icc 0 π := by
        rcases (show t = 0 ∨ t = π from ht) with rfl|rfl <;> simp [pi_pos.le]
      have d := d_interval (smooth_t (hf.reg.base θ z) x) (smooth_t (hg.base θ z) x)
        (fun {s} hs => congrFun (congrFun (h s hs x) θ) z) hi
      have eq := hf.endEq t ht x θ z
      rw [robin, d, show slice f θ z (t,x) = slice g θ z (t,x) from
        congrFun (congrFun (h t hi x) θ) z] at eq
      exact eq

private structure Nice (u : Scalar) : Prop where
  reg : ContDiff ℝ ∞ u
  per : ∀ t, Function.Periodic (fun x => u (t,x)) (2*π)

private theorem Nice.scale (hu : Nice u) (a : ℝ) : ContDiff ℝ ∞ (a • u) :=
  contDiff_const.mul hu.reg

private theorem recover {a c d : p.Domain → ℝ} (hf : Sol p e f)
    (he : restrictWave p f = three e.r (a,c,d)) :
    ∃ u v w, Nice u ∧ Nice v ∧ Nice w ∧ restrictBase p u = a ∧
      restrictBase p v = c ∧ restrictBase p w = d := by
  let U : Scalar := fun y => (f y 0 0 + f y π 0) / (2*h e.r 0)
  let V : Scalar := fun y => f y 0 0 - U y * h e.r 0
  let W : Scalar := fun y => f y (π/2) 0 - U y * h e.r (π/2)
  have hu : Nice U := ⟨((hf.reg.base 0 0).add (hf.reg.base π 0)).div_const _, by
    intro t x; simp only [U, hf.perX t 0 0 x, hf.perX t π 0 x]⟩
  have hv : Nice V := ⟨(hf.reg.base 0 0).sub (hu.reg.mul contDiff_const), by
    intro t x; simp only [V, hf.perX t 0 0 x, hu.per t x]⟩
  have hw : Nice W := ⟨(hf.reg.base (π/2) 0).sub (hu.reg.mul contDiff_const), by
    intro t x; simp only [W, hf.perX t (π/2) 0 x, hu.per t x]⟩
  have eval (y : p.Domain) (θ : ℝ) : f y.val θ 0 = combo e.r (a y) (c y) (d y) θ :=
    congrFun (congrFun (congrFun he y) θ) 0
  have eq (y : p.Domain) : U y.val = a y := by
    have hp := h_pos e.r_ge 0
    have heπ : h e.r π = h e.r 0 := by simpa using h_shift e.r 0
    simp [U, eval, combo, heπ]
    field_simp
    ring
  refine ⟨U,V,W,hu,hv,hw,funext eq,?_,?_⟩
  · funext y; simp [restrictBase, V, eval, combo, eq]
  · funext y; simp [restrictBase, W, eval, combo, eq]

private theorem three_reg (r : ℝ) (hr : 1 ≤ r) (hu : Nice u) (hv : Nice v) (hw : Nice w) :
    Regular (three r (u,v,w)) := by
  have hh : ContDiff ℝ ∞ (h r) := smooth_h hr
  exact (((hu.reg.comp contDiff_fst).mul (hh.comp contDiff_snd.fst)).add
    ((hv.reg.comp contDiff_fst).mul contDiff_snd.fst.cos)).add
    ((hw.reg.comp contDiff_fst).mul contDiff_snd.fst.sin)

private theorem three_x (r : ℝ) (hu : Nice u) (hv : Nice v) (hw : Nice w) (t θ z : ℝ) :
    Function.Periodic (fun x => three r (u,v,w) (t,x) θ z) (2*π) := by
  intro x
  simp [three, hu.per t x, hv.per t x, hw.per t x]

private theorem three_θ (r : ℝ) (u v w : Scalar) (y : TX) (z : ℝ) :
    Function.Periodic (fun θ => three r (u,v,w) y θ z) (2*π) := by
  intro θ
  simp [three, combo, h, cos_periodic θ, sin_periodic θ]

private theorem three_slice (r : ℝ) (u v w : Scalar) (θ z : ℝ) :
    slice (three r (u,v,w)) θ z = h r θ • u + cos θ • v + sin θ • w := by
  funext y
  simp [slice, three, combo, mul_comm]

private theorem three_eq (p : Problem) (e : Edge) (hu : Nice u) (hv : Nice v) (hw : Nice w)
    (t x θ z : ℝ) : equation p e (three e.r (u,v,w)) t x θ z =
    combo e.r (scalarEq p (p.potential e 0) u t x) (scalarEq p (p.potential e e.r) v t x)
      (scalarEq p (p.potential e (e.r+1)) w t x) θ := by
  have reg : ContDiff ℝ ∞ (h e.r θ • u + cos θ • v) := (hu.scale _).add (hv.scale _)
  have dz : dd (three e.r (u,v,w) (t,x) θ) z = 0 := by
    change dd (fun _ => combo e.r (u (t,x)) (v (t,x)) (w (t,x)) θ) z = 0
    simp [dd, deriv_const']
  rw [equation, dz, three_slice, scalar_add _ _ reg (hw.scale _),
    scalar_add _ _ (hu.scale _) (hv.scale _),
    scalar_scale, scalar_scale, scalar_scale,
    show (fun s => three e.r (u,v,w) (t,x) s z) =
      combo e.r (u (t,x)) (v (t,x)) (w (t,x)) from rfl, L_combo e.r_ge]
  cases p <;> simp only [scalarEq, combo, Problem.potential, Edge.W, Edge.V] <;> ring

private theorem three_end (p : Problem) (r : ℝ) (hu : Nice u) (hv : Nice v) (hw : Nice w)
    (t x θ z : ℝ) : robin p (slice (three r (u,v,w)) θ z) t x =
    combo r (robin p u t x) (robin p v t x) (robin p w t x) θ := by
  have reg : ContDiff ℝ ∞ (h r θ • u + cos θ • v) := (hu.scale _).add (hv.scale _)
  rw [three_slice, robin_add _ reg (hw.scale _), robin_add _ (hu.scale _) (hv.scale _),
    robin_scale, robin_scale, robin_scale, combo]
  ring

private theorem zero_coeffs {r a c d : ℝ} (hr : 1 ≤ r) (he : ∀ θ, combo r a c d θ = 0) :
    a = 0 ∧ c = 0 ∧ d = 0 := combo_inj hr fun θ => by rw [he]; simp [combo]

theorem separated (p : Problem) (e : Edge) :
    Separated (solutionSpace p e) e.r (fun l => scalarSpace p (p.potential e l)) := by
  intro a c d
  constructor
  · rintro ⟨f,hf,he⟩
    obtain ⟨u,v,w,hu,hv,hw,rfl,rfl,rfl⟩ := recover hf he
    have hg := hf.transfer (three_reg e.r e.r_ge hu hv hw) (three_x e.r hu hv hw)
      (three_θ e.r u v w) (fun _ _ _ => rfl) he
    have eq (t) (ht : t ∈ p.times) (x) := zero_coeffs e.r_ge fun θ =>
      (three_eq p e hu hv hw t x θ 0).symm.trans (hg.eq t ht x θ 0)
    have bd (t) (ht : t ∈ ends) (x) := zero_coeffs e.r_ge fun θ =>
      (three_end p e.r hu hv hw t x θ 0).symm.trans (hg.endEq t ht x θ 0)
    exact ⟨⟨u,⟨hu.reg, hu.per, fun t h x => (eq t h x).1, fun t h x => (bd t h x).1⟩,rfl⟩,
      ⟨v,⟨hv.reg, hv.per, fun t h x => (eq t h x).2.1, fun t h x => (bd t h x).2.1⟩,rfl⟩,
      ⟨w,⟨hw.reg, hw.per, fun t h x => (eq t h x).2.2, fun t h x => (bd t h x).2.2⟩,rfl⟩⟩
  · rintro ⟨⟨u,U,rfl⟩,⟨v,V,rfl⟩,⟨w,W,rfl⟩⟩
    have hu : Nice u := ⟨U.reg,U.per⟩
    have hv : Nice v := ⟨V.reg,V.per⟩
    have hw : Nice w := ⟨W.reg,W.per⟩
    refine ⟨three e.r (u,v,w), ⟨three_reg _ e.r_ge hu hv hw, three_x _ hu hv hw,
      three_θ _ _ _ _, fun _ _ _ => rfl, ?_, ?_⟩, rfl⟩
    · intro t ht x θ z
      rw [three_eq p e hu hv hw, U.eq _ ht, V.eq _ ht, W.eq _ ht]
      simp [combo]
    · intro t ht x θ z
      rw [three_end p e.r hu hv hw, U.endEq _ ht, V.endEq _ ht, W.endEq _ ht]
      simp [combo]

end Steklov
