module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.NormNum

/-! Count fixed vectors before and after taking the kernel of a derivative.
Linearity of the derivative is required only on the solution space. -/

@[expose] public noncomputable section
open Module
namespace Steklov

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def fixed (E : Submodule ℝ V) (T : V →ₗ[ℝ] V) : Submodule ℝ V :=
  E ⊓ LinearMap.ker (T - LinearMap.id)

@[simp] theorem mem_fixed {E : Submodule ℝ V} {T : V →ₗ[ℝ] V} {x : V} :
    x ∈ fixed E T ↔ x ∈ E ∧ T x = x := by
  simp [fixed, sub_eq_zero]

structure Action (E : Submodule ℝ V) (T : V →ₗ[ℝ] V) : Prop where
  stable : ∀ x ∈ E, T x ∈ E
  twice : ∀ x ∈ E, T (T x) = x

structure Reduction (E K : Submodule ℝ V) (D : V → V) : Prop where
  le : K ≤ E
  add : ∀ x ∈ E, ∀ y ∈ E, D (x+y) = D x + D y
  smul : ∀ c : ℝ, ∀ x ∈ E, D (c • x) = c • D x
  stable : ∀ x ∈ E, D x ∈ E
  ker : ∀ x ∈ E, D x = 0 ↔ x ∈ K
  disjoint : ∀ x ∈ E, D x ∈ K → D x = 0

variable {E K : Submodule ℝ V} {D : V → V} {T : V →ₗ[ℝ] V}

theorem Action.neg (a : Action E T) : Action E (-T) where
  stable := fun x hx => E.neg_mem (a.stable x hx)
  twice x hx := by simp [a.twice x hx]

theorem Reduction.action (d : Reduction E K D) (a : Action E T)
    (h : ∀ x ∈ E, D (T x) = -T (D x)) : Action K T where
  stable x hx := by
    apply (d.ker _ (a.stable x (d.le hx))).mp
    rw [h x (d.le hx), (d.ker x (d.le hx)).mpr hx, map_zero, neg_zero]
  twice x hx := a.twice x (d.le hx)

private theorem rank [FiniteDimensional ℝ E] (L : E →ₗ[ℝ] V) (le : K ≤ E)
    (ker : ∀ x : E, L x = 0 ↔ x.val ∈ K) :
    finrank ℝ (LinearMap.range L) + finrank ℝ K = finrank ℝ E := by
  have eq : (LinearMap.ker L).map E.subtype = K := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (ker y).mp hy
    · exact fun hx => ⟨⟨x, le hx⟩, (ker _).mpr hx, rfl⟩
  rw [← eq, Submodule.finrank_map_subtype_eq]
  exact L.finrank_range_add_finrank_ker

private theorem split [FiniteDimensional ℝ E] (a : Action E T) :
    finrank ℝ (fixed E (-T)) + finrank ℝ (fixed E T) = finrank ℝ E := by
  let L := (T - LinearMap.id).domRestrict E
  have ran : LinearMap.range L = fixed E (-T) := by
    ext x
    rw [mem_fixed, LinearMap.neg_apply]
    constructor
    · rintro ⟨⟨v,hv⟩, rfl⟩
      change T v - v ∈ E ∧ -T (T v - v) = T v - v
      exact ⟨E.sub_mem (a.stable _ hv) hv, by rw [map_sub, a.twice _ hv, neg_sub]⟩
    · rintro ⟨hx,he⟩
      refine ⟨⟨(-1/2 : ℝ) • x, E.smul_mem _ hx⟩, ?_⟩
      change T ((-1/2 : ℝ) • x) - (-1/2 : ℝ) • x = x
      rw [map_smul, neg_eq_iff_eq_neg.mp he, smul_neg, ← neg_smul, ← sub_smul]
      norm_num
  rw [← ran]
  apply rank L inf_le_left
  intro x
  change T x.val - x.val = 0 ↔ _
  simp [x.property]

private theorem le_opp [FiniteDimensional ℝ E] (d : Reduction E K D)
    (h : ∀ x ∈ E, D (T x) = -T (D x)) :
    finrank ℝ (fixed E T) + finrank ℝ (fixed K (-T)) ≤
    finrank ℝ (fixed E (-T)) + finrank ℝ (fixed K T) := by
  have := Submodule.finiteDimensional_of_le (show fixed E T ≤ E from inf_le_left)
  have := Submodule.finiteDimensional_of_le (show fixed E (-T) ≤ E from inf_le_left)
  have := Submodule.finiteDimensional_of_le (show fixed K (-T) ≤ E from inf_le_left.trans d.le)
  let L : fixed E T →ₗ[ℝ] V :=
    { toFun x := D x.val
      map_add' x y := d.add _ x.property.1 _ y.property.1
      map_smul' c x := d.smul c _ x.property.1 }
  have rk := rank L (show fixed K T ≤ fixed E T from inf_le_inf_right _ d.le) (by
    intro x
    rw [mem_fixed, and_iff_left (mem_fixed.mp x.property).2]
    exact d.ker _ x.property.1)
  have inc : LinearMap.range L ⊔ fixed K (-T) ≤ fixed E (-T) := by
    apply sup_le _ (inf_le_inf_right _ d.le)
    rintro _ ⟨⟨x,hx⟩,rfl⟩
    obtain ⟨hx,eq⟩ := mem_fixed.mp hx
    exact mem_fixed.mpr ⟨d.stable x hx, (h x hx).symm.trans (congrArg D eq)⟩
  have tr : LinearMap.range L ⊓ fixed K (-T) = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    rintro _ ⟨⟨x,rfl⟩,hy⟩
    exact d.disjoint _ x.property.1 hy.1
  have dim := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range L) (fixed K (-T))
  rw [tr, finrank_bot] at dim
  have bound := Submodule.finrank_mono inc
  omega

/-- The fixed dimension drops by half the codimension of K, independently of T. -/
theorem Reduction.balance [FiniteDimensional ℝ E] (d : Reduction E K D) (a : Action E T)
    (h : ∀ x ∈ E, D (T x) = -T (D x)) :
    2 * finrank ℝ (fixed E T) + finrank ℝ K = 2 * finrank ℝ (fixed K T) + finrank ℝ E := by
  have := Submodule.finiteDimensional_of_le d.le
  have lo := le_opp d h
  have hi := le_opp d (T := -T) (by
    intro x hx
    rw [LinearMap.neg_apply, ← neg_one_smul ℝ (T x), d.smul _ _ (a.stable _ hx),
      neg_one_smul, h x hx, LinearMap.neg_apply])
  rw [neg_neg] at hi
  have s := split a
  have t := split (d.action a h)
  omega

end Steklov
