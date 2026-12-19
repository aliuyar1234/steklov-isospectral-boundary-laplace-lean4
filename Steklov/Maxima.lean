module

public import Steklov.Quotients

/-! One-variable maximum tests used to prove finite dimensionality without
invoking elliptic theory. At a maximum of a penalized two-point difference,
vary each of the two points separately. -/

@[expose] public noncomputable section
open Set Filter Topology
namespace Steklov

variable {f g : ℝ → ℝ} {x a b c : ℝ}

theorem left_test (h : a < b) (hd : HasDerivAt f c a) (hm : ∀ s ∈ Icc a b, f s ≤ f a) :
    c ≤ 0 := by
  apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  filter_upwards [Ioc_mem_nhdsGT h] with s hs
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm s ⟨hs.1.le,hs.2⟩))
    (sub_nonneg.mpr hs.1.le)

theorem right_test (h : a < b) (hd : HasDerivAt f c b) (hm : ∀ s ∈ Icc a b, f s ≤ f b) :
    0 ≤ c := by
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
  filter_upwards [Ico_mem_nhdsLT h] with s hs
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm s ⟨hs.1,hs.2.le⟩)) (sub_nonpos.mpr hs.2.le)

theorem local_test (hf : Smooth f) (hm : IsLocalMax f x) :
    deriv f x = 0 ∧ dd f x ≤ 0 := by
  refine ⟨hm.deriv_eq_zero, ?_⟩
  by_contra! h
  have ev : ∀ᶠ s in 𝓝 x, 0 < dd f s ∧ f s ≤ f x :=
    ((hf.d.d.diff.continuous.continuousAt (x := x)).eventually (lt_mem_nhds h)).and hm
  obtain ⟨l,r,⟨hl,hr⟩,he⟩ := mem_nhds_iff_exists_Ioo_subset.mp ev
  obtain ⟨y,hy,hy'⟩ := exists_between hr
  obtain ⟨z,hz,dz⟩ := exists_deriv_eq_slope f hy hf.diff.continuous.continuousOn hf.diff.differentiableOn
  obtain ⟨w,hw,dw⟩ := exists_deriv_eq_slope (deriv f) hz.1 hf.d.diff.continuous.continuousOn
    hf.d.diff.differentiableOn
  have hy₀ : f y ≤ f x := (he (show y ∈ Ioo l r from ⟨hl.trans hy,hy'⟩)).2
  have hw₀ : 0 < deriv (deriv f) w := (he (show w ∈ Ioo l r from
    ⟨hl.trans hw.1,hw.2.trans (hz.2.trans hy')⟩)).1
  rw [dw, hm.deriv_eq_zero, sub_zero, dz] at hw₀
  exact hw₀.not_ge (div_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy₀) (sub_nonneg.mpr hy.le))
    (sub_nonneg.mpr hz.1.le))

theorem contact (hf : Smooth f) (hg : Smooth g)
    (hm : ∀ᶠ s in 𝓝 x, f s - g s ≤ f x - g x) : deriv f x = deriv g x ∧ dd f x ≤ dd g x := by
  have ht := local_test (f := fun s => f s - g s) (ContDiff.sub hf hg) (x := x) hm
  have d := funext fun s => ((hf.has s).fun_sub (hg.has s)).deriv
  simp only [dd, d, ((hf.d.has x).fun_sub (hg.d.has x)).deriv, sub_eq_zero, sub_nonpos] at ht
  exact ht

theorem contact_all (hf : Smooth f) (hg : Smooth g) (hm : ∀ s, f s - g s ≤ f x - g x) :
    deriv f x = deriv g x ∧ dd f x ≤ dd g x := contact hf hg (Eventually.of_forall hm)

def penalty (d : ℝ) := d - 2 * d ^ 2

theorem penalty_nonneg {d : ℝ} (hd : d ∈ Icc 0 (1/4 : ℝ)) : 0 ≤ penalty d := by
  unfold penalty
  nlinarith [hd.1,hd.2]

private theorem quadratic (M a b y : ℝ) :
    deriv (fun s => M * penalty (a*s+b)) y = M * (1 - 4*(a*y+b)) * a ∧
    dd (fun s => M * penalty (a*s+b)) y = -4*M*a^2 := by
  have d (s : ℝ) := ((hasDerivAt_id' s).const_mul a).add_const b
  have e (s : ℝ) : HasDerivAt (fun t => M * penalty (a*t+b)) (M * (1 - 4*(a*s+b)) * a) s := by
    apply (((d s).fun_sub (((d s).fun_pow 2).const_mul 2)).const_mul M).congr_deriv
    ring
  refine ⟨(e y).deriv,?_⟩
  rw [dd, funext fun t => (e t).deriv]
  apply (((((d y).const_mul 4).const_sub 1).const_mul M).mul_const a).deriv.trans
  ring

theorem bend (hf : Smooth f) {M d : ℝ} (hM : 0 ≤ M) (hd : d ∈ Ioo 0 (1/4 : ℝ))
    (hm : ∀ y s, s ∈ Icc 0 (1/4 : ℝ) → f (y+s) - f y - M * penalty s ≤
      f (x+d) - f x - M * penalty d) :
    dd f (x+d) ≤ -4*M ∧ 4*M ≤ dd f x ∧ |deriv f (x+d)| ≤ M ∧ |deriv f x| ≤ M := by
  have sm (A B C : ℝ) : Smooth (fun s => A * penalty (B*s+C)) := by
    have l : Smooth (fun s => B*s+C) := (contDiff_const.mul contDiff_id).add contDiff_const
    exact contDiff_const.mul (ContDiff.sub l (contDiff_const.mul (ContDiff.pow l 2)))
  have plus := contact hf (sm M 1 (-x)) (x := x+d) (by
    filter_upwards [Ioo_mem_nhds (show x < x+d by linarith [hd.1])
      (show x+d < x+1/4 by linarith [hd.2])] with s hs
    have h := hm x (s-x) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [add_sub_cancel] at h
    simp only [one_mul, ← sub_eq_add_neg, add_sub_cancel_left]
    linarith)
  have minus := contact (sm (-M) (-1) (x+d)) hf (x := x) (by
    filter_upwards [Ioo_mem_nhds (show x+d-1/4 < x by linarith [hd.2])
      (show x < x+d by linarith [hd.1])] with s hs
    have h := hm s (x+d-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [add_sub_cancel] at h
    rw [show -1*s+(x+d) = x+d-s by ring, show -1*x+(x+d) = d by ring]
    linarith)
  rw [(quadratic _ _ _ _).1, (quadratic _ _ _ _).2, show 1*(x+d)+ -x = d by ring] at plus
  rw [(quadratic _ _ _ _).1, (quadratic _ _ _ _).2, show -1*x+(x+d) = d by ring] at minus
  have hd' := mul_le_mul_of_nonneg_left hd.2.le hM
  have hd₀ := mul_nonneg hM hd.1.le
  exact ⟨by linarith [plus.2], by linarith [minus.2],
    abs_le.mpr ⟨by linarith [plus.1], by linarith [plus.1]⟩,
    abs_le.mpr ⟨by linarith [minus.1], by linarith [minus.1]⟩⟩

end Steklov
