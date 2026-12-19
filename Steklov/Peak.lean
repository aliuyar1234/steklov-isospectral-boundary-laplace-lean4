module

public import Steklov.Normal

/-! If a tangential increment is too large, maximize its weighted excess
over a parabola. The PDE and the normal estimate give a lower bound on the
increment of the tangential operator at that pair. -/

@[expose] public noncomputable section
open Real Set
namespace Steklov

inductive Axis | x | angle | z

def Axis.inc (i : Axis) (f : Wave) (t x θ z d : ℝ) :=
  (match i with
  | .x => f (t,x+d) θ z
  | .angle => f (t,x) (θ+d) z
  | .z => f (t,x) θ (z+d)) - f (t,x) θ z

def Estimate (i : Axis) (p : Problem) (f : Wave) (C : ℝ) :=
  ∀ t ∈ p.times, ∀ x θ z, ∀ d ∈ stepRange, i.inc f t x θ z d ≤ C * p.k t * d

def Peak (i : Axis) (f : Wave) (t x θ z d M : ℝ) :=
  ∀ X A Z, ∀ s ∈ stepRange, i.inc f t X A Z s - M * penalty s ≤ i.inc f t x θ z d - M * penalty d

def spatial (e : Edge) (f : Wave) : Wave := fun y θ z => xOp f y.1 y.2 θ z +
  e.a y.1 * thetaOp e f y.1 y.2 θ z + (e.gz y.1 θ)⁻¹ * zOp f y.1 y.2 θ z

def Problem.loss (p : Problem) (M : ℝ) := (p.timeLimit + |p.eigen|) * (2*M)

variable {p : Problem} {e : Edge} {f : Wave} {M C : ℝ}

private theorem spatial_bound (hf : MetricSol p e f) (hb : Bounded p f M)
    {t x θ z X A Z : ℝ} (ht : t ∈ p.times) (hp : 0 < f (t,X) A Z - f (t,x) θ z)
    (hm : ∀ s ∈ p.times, (f (s,X) A Z - f (s,x) θ z) / p.k s ≤
      (f (t,X) A Z - f (t,x) θ z) / p.k t) :
    -(p.loss M) * p.k t ≤ spatial e f (t,X) A Z - spatial e f (t,x) θ z := by
  have he := hf.normal_estimate ht hp hm
  have eql := hf.expanded t ht x θ z
  have eqr := hf.expanded t ht X A Z
  have h := add_nonneg p.timeLimit_pos.le (abs_nonneg p.eigen)
  have hi : f (t,X) A Z - f (t,x) θ z ≤ 2*M*p.k t := by
    linarith [(abs_le.mp (hb t ht X A Z)).2, (abs_le.mp (hb t ht x θ z)).1]
  have u := mul_le_mul_of_nonneg_left hi h
  have v := mul_le_mul_of_nonneg_right (le_abs_self p.eigen) hp.le
  simp only [Problem.loss, spatial]
  linarith only [he, eql, eqr, u, v]

private theorem inc_continuous (i : Axis) (hf : Regular f) :
    Continuous (fun w : BoxPoint => i.inc f w.1.1.1 w.1.1.2 w.1.2.1 w.1.2.2 w.2) := by
  have h := (ContDiff.continuous hf).comp (continuous_fst (Y := ℝ))
  cases i with
  | x => exact ((ContDiff.continuous hf).comp
      ((continuous_fst.fst.fst.prodMk (continuous_fst.fst.snd.add continuous_snd)).prodMk
        continuous_fst.snd)).sub h
  | angle => exact ((ContDiff.continuous hf).comp
      (continuous_fst.fst.prodMk ((continuous_fst.snd.fst.add continuous_snd).prodMk
        continuous_fst.snd.snd))).sub h
  | z => exact ((ContDiff.continuous hf).comp
      (continuous_fst.fst.prodMk (continuous_fst.snd.fst.prodMk
        (continuous_fst.snd.snd.add continuous_snd)))).sub h

theorem peak_of_failure (i : Axis) (hf : MetricSol p e f) (hb : Bounded p f M)
    (hC : 0 < C) (large : 16*M < C) (fail : ¬ Estimate i p f C) :
    ∃ t ∈ p.times, ∃ x θ z, ∃ d ∈ Ioo 0 (1/4 : ℝ), Peak i f t x θ z d (C * p.k t) ∧
      -(p.loss M) * p.k t ≤ i.inc (spatial e f) t x θ z d := by
  let F := fun t x θ z d => i.inc f t x θ z d / p.k t - C * penalty d
  have hc : ContinuousOn (fun w : BoxPoint => F w.1.1.1 w.1.1.2 w.1.2.1 w.1.2.2 w.2) (box p) := by
    have cp : Continuous penalty := continuous_id.sub (continuous_const.mul (continuous_id.pow 2))
    exact (((inc_continuous i hf.reg).div
      (p.k_smooth.diff.continuous.comp continuous_fst.fst.fst) (fun _ => (p.k_pos _).ne')).sub
      (continuous_const.mul (cp.comp continuous_snd))).continuousOn
  have hx (t θ z d) : Function.Periodic (fun s => F t s θ z d) (2*π) := by
    intro x
    have h (a b s) := hf.perX t a b s
    cases i <;> simp [F, Axis.inc, add_right_comm x (2*π) d, h]
  have ha (t x z d) : Function.Periodic (fun s => F t x s z d) (2*π) := by
    intro θ
    have h (y b s) := hf.perθ y b s
    cases i <;> simp [F, Axis.inc, add_right_comm θ (2*π) d, h]
  have hz (t x θ d) : Function.Periodic (fun s => F t x θ s d) (2*π) := by
    intro z
    have h (y a s) := hf.perZ y a s
    cases i <;> simp [F, Axis.inc, add_right_comm z (2*π) d, h]
  obtain ⟨t,ht,x,_,θ,_,z,_,d,hd,hm⟩ := torus_max p F hc hx ha hz
  have hp : 0 < F t x θ z d := by
    unfold Estimate at fail
    push Not at fail
    obtain ⟨s,hs,X,A,Z,D,hD,he⟩ := fail
    apply lt_of_lt_of_le _ (hm s hs X A Z D hD)
    apply sub_pos.mpr
    rw [lt_div_iff₀ (p.k_pos s)]
    have le : penalty D ≤ D := sub_le_self _ (by positivity)
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le hC.le) (p.k_pos s).le]
  have pos : 0 < i.inc f t x θ z d := by
    have h := lt_of_le_of_lt (mul_nonneg hC.le (penalty_nonneg hd)) (sub_pos.mp hp)
    simpa only [zero_mul] using (lt_div_iff₀ (p.k_pos t)).mp h
  have hd' : d ∈ Ioo 0 (1/4 : ℝ) := by
    refine ⟨lt_of_le_of_ne hd.1 (fun h => ?_),lt_of_le_of_ne hd.2 (fun h => ?_)⟩
    · subst d; cases i <;> simp [Axis.inc] at pos
    · subst d
      have hi : i.inc f t x θ z (1/4) ≤ 2*M*p.k t := by
        have lo := (abs_le.mp (hb t ht x θ z)).1
        have up (X A Z) := (abs_le.mp (hb t ht X A Z)).2
        cases i <;> simp only [Axis.inc] <;>
          linarith [up (x+1/4) θ z, up x (θ+1/4) z, up x θ (z+1/4)]
      have too := (lt_div_iff₀ (p.k_pos t)).mp (sub_pos.mp hp)
      norm_num [penalty] at too
      linarith [mul_lt_mul_of_pos_right large (p.k_pos t)]
  refine ⟨t,ht,x,θ,z,d,hd',?_,?_⟩
  · intro X A Z D hD
    have h := mul_le_mul_of_nonneg_right (hm t ht X A Z D hD) (p.k_pos t).le
    simp only [F, sub_mul, div_mul_cancel₀ _ (p.k_pos t).ne'] at h
    linarith
  · have pt (s) (hs : s ∈ p.times) : i.inc f s x θ z d / p.k s ≤ i.inc f t x θ z d / p.k t := by
      simpa only [F, sub_le_sub_iff_right] using hm s hs x θ z d hd
    cases i <;> exact spatial_bound hf hb ht pos pt

end Steklov
