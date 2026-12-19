module

public import Steklov.Equations

/-! The scalar boundary equation at μ = 1 for the six potentials. -/

@[expose] public noncomputable section
open Real Module
namespace Steklov
open Problem

private theorem periodic_end {f : ℝ → ℝ} (hf : Smooth f) (hp : Function.Periodic f (2*π))
    {a : ℝ} (ha : 0 ≤ a) (he : ∀ x, dd f x = a * f x) :
    (∀ x, f x = f 0) ∧ (0 < a → f 0 = 0) := by
  have per : Function.Periodic (fun x => f x * deriv f x) (2*π) := hp.mul (per_d hp)
  have de (x) : HasDerivAt (fun s => f s * deriv f s) (deriv f x ^ 2 + a * f x ^ 2) x := by
    apply ((hf.has x).fun_mul (hf.d.has x)).congr_deriv
    rw [show deriv (deriv f) x = _ from he x]
    ring
  have z := derivative_zero_of_periodic (by positivity : 0 < 2*π) per de
    (fun _ => add_nonneg (sq_nonneg _) (mul_nonneg ha (sq_nonneg _)))
  have d (x) : deriv f x = 0 := by
    have y := mul_nonneg ha (sq_nonneg (f x))
    exact sq_eq_zero_iff.mp (by linarith [z x, sq_nonneg (deriv f x)])
  refine ⟨fun x => is_const_of_deriv_eq_zero hf.diff d x 0, fun h => ?_⟩
  have hz := z 0
  rw [d, zero_pow (by decide : 2 ≠ 0), zero_add] at hz
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left h.ne')

private def ramp : Scalar := fun y => 1 - y.1 / π

private theorem ramp_sol {P : Potential} (h : P 0 = 1) : ScalarSol (boundary 1) P ramp where
  reg := contDiff_const.sub (contDiff_fst.div_const π)
  per _ _ := rfl
  eq t ht x := by
    rcases (show t = 0 ∨ t = π from ht) with rfl|rfl <;>
      simp [scalarEq, normal, eigen, ramp, dd, deriv_const', h, pi_pos.ne']
  endEq _ _ _ := by simp [robin, normal, robinCoeff]

private theorem shape {P : Potential} (lo : 1 ≤ P 0) (hi : 1 < P π)
    {v} (hv : v ∈ scalarSpace (boundary 1) P) :
    ∃ c : ℝ, c • restrictBase (boundary 1) ramp = v ∧ (1 < P 0 → c = 0) := by
  obtain ⟨u,hu,rfl⟩ := hv
  have end_at (t) (ht : t ∈ ends) (h : 1 ≤ P t) := periodic_end (smooth_x hu.reg t)
    (hu.per t) (sub_nonneg.mpr h) (fun x => by
      have eq := hu.eq t ht x
      simp only [scalarEq, normal, eigen, neg_zero, zero_mul, zero_add, neg_one_mul] at eq
      exact (neg_add_eq_zero.mp eq))
  have a := end_at 0 (Or.inl rfl) lo
  have b := end_at π (Or.inr rfl) hi.le
  refine ⟨u (0,0), ?_, fun h => a.2 (sub_pos.mpr h)⟩
  funext ⟨⟨t,x⟩,ht⟩
  change u (0,0) * (1 - t / π) = u (t,x)
  rcases (show t = 0 ∨ t = π from ht) with rfl|rfl
  · simpa using (a.1 x).symm
  · simpa [pi_pos.ne'] using ((b.1 x).trans (b.2 (sub_pos.mpr hi))).symm

theorem end_count {P : Potential} (lo : 1 ≤ P 0) (hi : 1 < P π) :
    signedDim (boundary 1).X (scalarSpace (boundary 1) P) = if P 0 = 1 then 1 else 0 := by
  let F := restrictBase (boundary 1) ramp
  let A := scalarSpace (boundary 1) P
  have odd : fixed A (shift (boundary 1).X true) = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro v hv
    obtain ⟨hv,he⟩ := mem_fixed.mp hv
    obtain ⟨c,rfl,_⟩ := shape lo hi hv
    funext y
    have h : -(c * F y) = c * F y := congrFun he y
    change c * F y = 0
    linarith
  unfold signedDim
  rw [odd, finrank_bot, Nat.cast_zero, sub_zero]
  split_ifs with h
  · have positive : fixed A (shift (boundary 1).X false) = Submodule.span ℝ {F} := by
      apply le_antisymm
      · intro v hv
        obtain ⟨c,he,_⟩ := shape lo hi hv.1
        exact Submodule.mem_span_singleton.mpr ⟨c,he⟩
      · apply Submodule.span_le.mpr
        rintro _ (rfl : _ = F)
        exact mem_fixed.mpr ⟨⟨ramp,ramp_sol h,rfl⟩,rfl⟩
    have ne : F ≠ 0 := by
      intro he
      have hz := congrFun he ⟨(0,0),Or.inl rfl⟩
      simp [F, restrictBase, ramp] at hz
    rw [positive, finrank_span_singleton ne, Nat.cast_one]
  · have zero : fixed A (shift (boundary 1).X false) = ⊥ := by
      apply (Submodule.eq_bot_iff _).mpr
      intro v hv
      obtain ⟨c,rfl,hc⟩ := shape lo hi hv.1
      rw [hc (lt_of_le_of_ne lo (Ne.symm h)), zero_smul]
    rw [zero, finrank_bot, Nat.cast_zero]

end Steklov
