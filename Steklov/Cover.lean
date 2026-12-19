module

public import Steklov.Fixed
public import Steklov.Kernel
import Mathlib.Tactic.Choose

/-! Use ∂z, then J, on a finite-dimensional space of solutions on a cover.
Y holds the remaining coordinates. X is the half-turn in x. -/

@[expose] public noncomputable section
open Real Module
namespace Steklov

abbrev FieldOn (Y : Type) := Y → ℝ → ℝ → ℝ
abbrev Space (Y : Type) := Submodule ℝ (FieldOn Y)
variable {Y : Type} {X : Y → Y} {E : Space Y} {r : ℝ}

def angle (j : Bool) := if j then π else 0

def tau (X : Y → Y) (j : Bool) : FieldOn Y →ₗ[ℝ] FieldOn Y where
  toFun f y x z := f (X y) (angle j - x) (-z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Z (f : FieldOn Y) : FieldOn Y := fun y x => deriv (f y x)

def zFree (E : Space Y) : Space Y where
  carrier := {f | f ∈ E ∧ ∀ y x z, f y x z = f y x 0}
  zero_mem' := ⟨E.zero_mem, fun _ _ _ => rfl⟩
  add_mem' hf hg := ⟨E.add_mem hf.1 hg.1, fun y x z =>
    congrArg₂ (· + ·) (hf.2 y x z) (hg.2 y x z)⟩
  smul_mem' a _ hf := ⟨E.smul_mem a hf.1, fun y x z => congrArg (a * ·) (hf.2 y x z)⟩

def angular (r : ℝ) (f : FieldOn Y) : FieldOn Y :=
  fun y x _ => J r (fun s => f y s 0) x

def three (r : ℝ) : ((Y → ℝ) × (Y → ℝ) × (Y → ℝ)) →ₗ[ℝ] FieldOn Y where
  toFun u y x _ := combo r (u.1 y) (u.2.1 y) (u.2.2 y) x
  map_add' u v := by funext y x z; simp [combo]; ring
  map_smul' a u := by funext y x z; simp [combo]; ring

theorem three_inj (hr : 1 ≤ r) : Function.Injective (three (Y := Y) r) := by
  intro u v e
  have eq (y : Y) := combo_inj hr (u := u.1 y) (v := u.2.1 y) (w := u.2.2 y)
    (a := v.1 y) (c := v.2.1 y) (d := v.2.2 y) (fun x => congrFun (congrFun (congrFun e y) x) 0)
  exact Prod.ext (funext fun y => (eq y).1)
    (Prod.ext (funext fun y => (eq y).2.1) (funext fun y => (eq y).2.2))

def core (E : Space Y) (r : ℝ) := E ⊓ LinearMap.range (three r)

structure Cover (E : Space Y) (X : Y → Y) (r : ℝ) : Prop where
  finite : FiniteDimensional ℝ E
  periodic : ∀ f ∈ E, ∀ y, f (X (X y)) = f y
  invariant : ∀ j f, f ∈ E → tau X j f ∈ E
  vertical : ∀ f ∈ E, ∀ y x, Differentiable ℝ (f y x) ∧ Function.Periodic (f y x) (2*π)
  z_closed : ∀ f ∈ E, Z f ∈ E
  circle : ∀ f ∈ zFree E, ∀ y, Smooth (fun x => f y x 0) ∧
    Function.Periodic (fun x => f y x 0) (2*π)
  j_closed : ∀ f ∈ zFree E, angular r f ∈ E

theorem Cover.action (a : Cover E X r) (j : Bool) : Action E (tau X j) where
  stable := a.invariant j
  twice f hf := by
    funext y x z
    simp [tau, a.periodic f hf y]

theorem Z_reverse (X : Y → Y) (j : Bool) (f : FieldOn Y) : Z (tau X j f) = -tau X j (Z f) := by
  funext y x z
  exact deriv_comp_neg (f (X y) (angle j - x)) z

theorem angular_reverse (X : Y → Y) (r : ℝ) (j : Bool) (f : FieldOn Y) :
    angular r (tau X j f) = -tau X j (angular r f) := by
  have ha (x : ℝ) : h r (angle j - x) = h r x := by
    cases j <;> simp [angle, show π-x = -x+π by ring]
  funext y x z
  simpa only [angular, tau, LinearMap.coe_mk, AddHom.coe_mk, Pi.neg_apply, neg_zero] using
    congrFun (J_reflect r (angle j) ha (fun t => f (X y) t 0)) x

theorem Cover.reduceZ (a : Cover E X r) : Reduction E (zFree E) Z where
  le := fun _ hf => hf.1
  add f hf g hg := by
    funext y x z
    exact deriv_add ((a.vertical _ hf y x).1 z) ((a.vertical _ hg y x).1 z)
  smul c f hf := by
    funext y x z
    exact deriv_const_mul_field c (v := f y x)
  stable := a.z_closed
  ker f hf := by
    constructor
    · intro eq
      refine ⟨hf, fun y x z => is_const_of_deriv_eq_zero (a.vertical _ hf y x).1 ?_ z 0⟩
      exact fun t => congrFun (congrFun (congrFun eq y) x) t
    · intro hc
      funext y x z
      exact (show deriv (f y x) z = 0 by rw [show f y x = _ from funext (hc.2 y x), deriv_const])
  disjoint f hf hz := by
    funext y x z
    obtain ⟨d,p⟩ := a.vertical _ hf y x
    let c := Z f y x 0
    have dp (t) : HasDerivAt (fun u => c * f y x u) (c^2) t := by
      apply ((d t).hasDerivAt.const_mul c).congr_deriv
      rw [show deriv (f y x) t = c from hz.2 y x t, sq]
    have hp : Function.Periodic (fun u => c * f y x u) (2*π) := fun u => congrArg (c * ·) (p u)
    have eq := derivative_zero_of_periodic (by positivity : 0 < 2*π) hp dp (fun _ => sq_nonneg c) z
    exact (hz.2 y x z).trans (sq_eq_zero_iff.mp eq)

private theorem core_killed (hr : 1 ≤ r) {f : FieldOn Y} (hf : f ∈ core E r) :
    angular r f = 0 := by
  obtain ⟨u,rfl⟩ := hf.2
  funext y x z
  exact congrFun (J_combo hr (u.1 y) (u.2.1 y) (u.2.2 y)) x

theorem Cover.reduceJ (a : Cover E X r) (hr : 1 ≤ r) :
    Reduction (zFree E) (core E r) (angular r) where
  le := by
    rintro _ ⟨hf,⟨u,rfl⟩⟩
    exact ⟨hf, fun _ _ _ => rfl⟩
  add f hf g hg := by
    funext y x z
    exact congrFun (J_add hr (a.circle _ hf y).1 (a.circle _ hg y).1) x
  smul c f hf := by
    funext y x z
    exact congrFun (J_scale r c (fun t => f y t 0)) x
  stable f hf := ⟨a.j_closed _ hf, fun _ _ _ => rfl⟩
  ker f hf := by
    refine ⟨fun hz => ?_, core_killed hr⟩
    have eq (y) : J r (fun x => f y x 0) = 0 :=
      funext fun x => congrFun (congrFun (congrFun hz y) x) 0
    choose u v w spec using fun y => kernel_J hr (a.circle _ hf y).1 (eq y)
    refine ⟨hf.1, ⟨(u,v,w), ?_⟩⟩
    funext y x z
    exact (congrFun (spec y).symm x).trans (hf.2 y x z).symm
  disjoint f hf hJ := by
    have h₂ := core_killed hr hJ
    funext y x z
    exact congrFun (J_disjoint hr (a.circle _ hf y).1 (a.circle _ hf y).2
      (funext fun t => congrFun (congrFun (congrFun h₂ y) t) 0)) x

def multiplicity (E : Space Y) (X : Y → Y) (j : Bool) := finrank ℝ (fixed E (tau X j))

theorem Cover.balance (a : Cover E X r) (hr : 1 ≤ r) (j : Bool) :
    2 * multiplicity E X j + finrank ℝ (core E r) =
      2 * multiplicity (core E r) X j + finrank ℝ E := by
  have := a.finite
  have := Submodule.finiteDimensional_of_le a.reduceZ.le
  have act := a.action j
  have b₁ := a.reduceZ.balance act (fun f _ => Z_reverse X j f)
  have b₂ := (a.reduceJ hr).balance (a.reduceZ.action act (fun f _ => Z_reverse X j f))
    (fun f _ => angular_reverse X r j f)
  unfold multiplicity
  omega

end Steklov
