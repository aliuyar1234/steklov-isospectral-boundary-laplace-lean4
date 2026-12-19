module

public import Steklov.Cover

/-! The three remaining coefficient spaces, including the action of the
two involutions, and the signed multiplicity formula on one cover. -/

@[expose] public noncomputable section
open Real Module
namespace Steklov

abbrev Base (Y : Type) := Submodule ℝ (Y → ℝ)
variable {Y : Type} {X : Y → Y} {E : Space Y} {r : ℝ} {B : ℝ → Base Y}

def shift (X : Y → Y) (j : Bool) : (Y → ℝ) →ₗ[ℝ] (Y → ℝ) :=
  if j then -LinearMap.funLeft ℝ ℝ X else LinearMap.funLeft ℝ ℝ X

def signedDim (X : Y → Y) (A : Base Y) : ℤ :=
  (finrank ℝ (fixed A (shift X false)) : ℤ) - finrank ℝ (fixed A (shift X true))

def Separated (E : Space Y) (r : ℝ) (B : ℝ → Base Y) : Prop :=
  ∀ u v w, three r (u,v,w) ∈ E ↔ u ∈ B 0 ∧ v ∈ B r ∧ w ∈ B (r+1)

theorem tau_three (X : Y → Y) (r : ℝ) (j : Bool) (u v w : Y → ℝ) :
    tau X j (three r (u,v,w)) = three r (shift X false u, shift X j v, shift X (!j) w) := by
  funext y x z
  cases j <;> simp [tau, three, combo, shift, angle,
    show π-x = -x+π by ring, cos_add_pi, sin_add_pi]

private theorem fixed_three (hr : 1 ≤ r) (X : Y → Y) (sep : Separated E r B) (j : Bool)
    (u v w : Y → ℝ) : three r (u,v,w) ∈ fixed (core E r) (tau X j) ↔
      u ∈ fixed (B 0) (shift X false) ∧ v ∈ fixed (B r) (shift X j) ∧
      w ∈ fixed (B (r+1)) (shift X (!j)) := by
  simp only [mem_fixed, core, Submodule.mem_inf, LinearMap.mem_range_self, and_true,
    tau_three, (three_inj hr).eq_iff, Prod.mk.injEq, sep u v w]
  tauto

theorem core_count (hr : 1 ≤ r) (a : Cover E X r) (sep : Separated E r B) (j : Bool) :
    multiplicity (core E r) X j =
      finrank ℝ (fixed (B 0) (shift X false)) +
      (finrank ℝ (fixed (B r) (shift X j)) + finrank ℝ (fixed (B (r+1)) (shift X (!j)))) := by
  let A := fixed (B 0) (shift X false)
  let C := fixed (B r) (shift X j)
  let S := fixed (B (r+1)) (shift X (!j))
  let D := fixed (core E r) (tau X j)
  have := a.finite
  have := Submodule.finiteDimensional_of_le (show D ≤ E from inf_le_left.trans inf_le_left)
  let F : (A × C × S) →ₗ[ℝ] D :=
    { toFun p := ⟨three r (p.1.val, p.2.1.val, p.2.2.val),
        (fixed_three hr X sep j _ _ _).mpr ⟨p.1.property, p.2.1.property, p.2.2.property⟩⟩
      map_add' p q := Subtype.ext (map_add (three r) (p.1.val, p.2.1.val, p.2.2.val)
        (q.1.val, q.2.1.val, q.2.2.val))
      map_smul' c p := Subtype.ext (map_smul (three r) c (p.1.val, p.2.1.val, p.2.2.val)) }
  have bij : Function.Bijective F := by
    constructor
    · intro p q he
      have e : (p.1.val,p.2.1.val,p.2.2.val) = (q.1.val,q.2.1.val,q.2.2.val) :=
        three_inj hr (congrArg Subtype.val he)
      simpa only [Prod.mk.injEq, Subtype.val_inj, ← Prod.ext_iff] using e
    · rintro ⟨f,hf⟩
      obtain ⟨⟨u,v,w⟩,rfl⟩ := hf.1.2
      obtain ⟨hu,hv,hw⟩ := (fixed_three hr X sep j u v w).mp hf
      exact ⟨(⟨u,hu⟩,⟨v,hv⟩,⟨w,hw⟩), rfl⟩
  have := FiniteDimensional.of_injective F bij.1
  have := FiniteDimensional.of_injective (LinearMap.inl ℝ A (C × S)) LinearMap.inl_injective
  have := FiniteDimensional.of_injective (LinearMap.inr ℝ A (C × S)) LinearMap.inr_injective
  have := FiniteDimensional.of_injective (LinearMap.inl ℝ C S) LinearMap.inl_injective
  have := FiniteDimensional.of_injective (LinearMap.inr ℝ C S) LinearMap.inr_injective
  exact (LinearEquiv.ofBijective F bij).finrank_eq.symm.trans (by rw [finrank_prod, finrank_prod])

theorem comparison (hr : 1 ≤ r) (a : Cover E X r) (sep : Separated E r B) :
    (multiplicity E X false : ℤ) - multiplicity E X true =
    signedDim X (B r) - signedDim X (B (r+1)) := by
  have h₀ := a.balance hr false
  have h₁ := a.balance hr true
  rw [core_count hr a sep, Bool.not_false] at h₀
  rw [core_count hr a sep, Bool.not_true] at h₁
  unfold signedDim
  omega

end Steklov
