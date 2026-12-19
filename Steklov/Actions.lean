module

public import Steklov.Tangential

/-! The full PDE and both end conditions are stable under the two isometries,
under ∂z and, in the z-independent sector, under J. -/

@[expose] public noncomputable section
open Real
namespace Steklov

variable {f : Wave} {p : Problem} {e : Edge}

def half (y : TX) : TX := (y.1,y.2+π)

private theorem L_reflect (j : Bool) (r : ℝ) (u : ℝ → ℝ) (θ : ℝ) :
    L r (fun w => u (angle j - w)) θ = L r u (angle j - θ) := by
  unfold L
  rw [funext (deriv_comp_const_sub u _), deriv.fun_neg, deriv_comp_const_sub, neg_neg]
  cases j <;> simp [angle, b, q, show π-θ = -θ+π by ring, sin_add_pi, cos_add_pi]

private theorem eq_tau (j : Bool) (t x θ z : ℝ) :
    equation p e (tau half j f) t x θ z = equation p e f t (x+π) (angle j-θ) (-z) := by
  have dₓ (u : ℝ → ℝ) : dd (fun w => u (w+π)) x = dd u (x+π) := by
    rw [dd, funext (deriv_comp_add_const u π), deriv_comp_add_const]
  have dz (u : ℝ → ℝ) : dd (fun w => u (-w)) z = dd u (-z) := by
    rw [dd, funext (deriv_comp_neg u), deriv.fun_neg, deriv_comp_neg, neg_neg]
  have gz : e.gz t (angle j - θ) = e.gz t θ := by
    cases j
    · simpa [angle] using (e.reflection t θ).2.1
    · exact (e.reflection t θ).2.2.2
  rw [show tau half j f = fun y w s => f (half y) (angle j-w) (-s) from rfl]
  dsimp only [equation, scalarEq, slice, half]
  rw [gz, dₓ (fun s => f (t,s) (angle j - θ) (-z)), dz,
    L_reflect j e.r (fun w => f (t,x+π) w (-z))]

theorem Sol.reflect (hf : Sol p e f) (j : Bool) : Sol p e (tau half j f) where
  reg := hf.reg.eval (contDiff_fst.fst.prodMk (contDiff_fst.snd.add (contDiff_const (c := π))))
    ((contDiff_const (c := angle j)).sub contDiff_snd.fst) contDiff_snd.snd.neg
  perX t θ z x := by
    change f (t,x+2*π+π) (angle j-θ) (-z) = _
    rw [show x+2*π+π = x+π+2*π by ring]
    exact hf.perX t _ _ (x+π)
  perθ y z θ := by
    change f (half y) (angle j-(θ+2*π)) (-z) = _
    rw [show angle j-(θ+2*π) = angle j-θ + -(2*π) by ring]
    exact (hf.perθ _ _).neg _
  perZ y θ z := by
    change f (half y) (angle j-θ) (-(z+2*π)) = _
    rw [neg_add]
    exact (hf.perZ _ _).neg _
  eq t ht x θ z := (eq_tau j t x θ z).trans (hf.eq _ ht _ _ _)
  endEq t ht x θ z := hf.endEq t ht (x+π) (angle j-θ) (-z)

private theorem eq_Z (hf : Regular f) (p : Problem) (e : Edge) (t x θ : ℝ) :
    deriv (equation p e f t x θ) = equation p e (Z f) t x θ := by
  have m := hf.zFamily θ
  have n := hf.pair (t,x)
  have a := m.smooth p (p.potential e 0) t x
  have c := (n.Lz e.r θ).1.scale (e.a t)
  have d := (n.right θ).d.d.scale (-(e.gz t θ)⁻¹)
  unfold equation slice
  rw [deriv_tangential.add (a.add c) d, deriv_tangential.add a c,
    deriv_const_mul_field', deriv_const_mul_field', m.comm_scalar deriv_tangential, (n.Lz _ _).2]
  rfl

theorem Sol.vertical (hf : Sol p e f) : Sol p e (Z f) where
  reg := hf.reg.Z
  perX t θ z x := congrFun (congrArg deriv (funext fun s => hf.perX t θ s x)) z
  perθ y z θ := congrFun (congrArg deriv (funext fun s => hf.perθ y s θ)) z
  perZ y θ := per_d (hf.perZ y θ)
  eq t ht x θ z := by
    rw [← eq_Z hf.reg, show equation p e f t x θ = fun _ => 0 from funext (hf.eq _ ht x θ),
      deriv_const]
  endEq t ht x θ z := by
    have h := (hf.reg.zFamily θ).comm_robin deriv_tangential p t x
    rw [show (fun s => robin p (fun y => f y θ s) t x) = fun _ => 0 from
      funext (hf.endEq _ ht x θ), deriv_const'] at h
    exact congrFun h.symm z

private theorem per_J {g : ℝ → ℝ} (r : ℝ) (hg : Function.Periodic g (2*π)) :
    Function.Periodic (J r g) (2*π) := by
  apply per_d (f := R r g)
  intro x
  simp [R, h, cos_periodic x, hg x, per_d (per_d hg) x]

theorem Sol.angular (hf : Sol p e f)
    (hz : ∀ t ∈ p.times, ∀ x θ z, f (t,x) θ z = f (t,x) θ 0) :
    Sol p e (Steklov.angular e.r f) where
  reg := hf.reg.angular e.r_ge
  perX t θ z x := congrFun (congrArg (J e.r) (funext fun s => hf.perX t s 0 x)) θ
  perθ y z := per_J e.r (hf.perθ y 0)
  perZ _ _ _ := rfl
  eq t ht x θ z := by
    let u := fun s => f (t,x) s 0
    have hu : Smooth u := (hf.reg.pair _).left _
    have eq : (fun s => scalarEq p (p.potential e 0) (fun y => f y s 0) t x +
        e.a t * L e.r u s) = 0 := by
      funext s
      have h₀ := hf.eq _ ht x s 0
      have hd : dd (f (t,x) s) 0 = 0 := by
        rw [show f (t,x) s = _ from funext (hz t ht x s)]
        simp [dd, deriv_const']
      rw [equation, hd, mul_zero, add_zero] at h₀
      exact h₀
    have fam := hf.reg.θFamily 0
    have hJ := congrArg (J e.r) eq
    rw [J_zero, J_add e.r_ge (fam.smooth p (p.potential e 0) t x)
      ((smooth_L e.r_ge hu).scale _), J_scale, commute e.r_ge hu,
      fam.comm_scalar (J_tangential e.r_ge)] at hJ
    have dz : dd (Steklov.angular e.r f (t,x) θ) z = 0 := by
      change dd (fun _ => J e.r u θ) z = 0
      simp [dd, deriv_const']
    rw [equation, dz, mul_zero, add_zero]
    exact congrFun hJ θ
  endEq t ht x θ z := by
    have h := (hf.reg.θFamily 0).comm_robin (J_tangential e.r_ge) p t x
    rw [show (fun s => robin p (fun y => f y s 0) t x) = 0 from
      funext fun s => hf.endEq _ ht x s 0, J_zero] at h
    exact congrFun h.symm θ

theorem cover (fin : FiniteDimensional ℝ (solutionSpace p e)) :
    Cover (solutionSpace p e) p.X e.r where
  finite := fin
  periodic := by
    rintro _ ⟨f,hf,rfl⟩ ⟨⟨t,x⟩,ht⟩
    funext θ z
    change f (t,x+π+π) θ z = f (t,x) θ z
    rw [show x+π+π = x+2*π by ring]
    exact hf.perX t θ z x
  invariant := by
    rintro j _ ⟨f,hf,rfl⟩
    exact ⟨tau half j f, hf.reflect j, rfl⟩
  vertical := by
    rintro _ ⟨f,hf,rfl⟩ y θ
    exact ⟨((hf.reg.pair y.val).right θ).diff, hf.perZ y.val θ⟩
  z_closed := by
    rintro _ ⟨f,hf,rfl⟩
    exact ⟨Z f, hf.vertical, rfl⟩
  circle := by
    rintro _ ⟨⟨f,hf,rfl⟩,_⟩ y
    exact ⟨(hf.reg.pair y.val).left 0, hf.perθ y.val 0⟩
  j_closed := by
    rintro _ ⟨⟨f,hf,rfl⟩,hz⟩
    exact ⟨angular e.r f, hf.angular fun t ht x => hz ⟨(t,x),ht⟩, rfl⟩

end Steklov
