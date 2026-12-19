module

public import Steklov.Maxima
public import Mathlib.Algebra.Field.Periodic

/-! Extrema on a periodic box. A strict supersolution normalizes any
nonzero solution by a boundary value, with a uniform bound on the cover. -/

@[expose] public noncomputable section
open Set Real Filter Topology
namespace Steklov

def arc := Icc 0 (2*π)
def stepRange := Icc 0 (1/4 : ℝ)
abbrev BoxPoint := (TX × ℝ × ℝ) × ℝ
def box (p : Problem) : Set BoxPoint := ((p.times ×ˢ arc) ×ˢ arc ×ˢ arc) ×ˢ stepRange

theorem Problem.in_interval (p : Problem) : p.times ⊆ Icc 0 π := by
  cases p with
  | steklov => exact Subset.rfl
  | boundary =>
    rintro t (h : t = 0 ∨ t = π)
    rcases h with rfl|rfl <;> simp [pi_pos.le]

theorem Problem.has_ends (p : Problem) : ends ⊆ p.times := by
  cases p with
  | boundary => exact Subset.rfl
  | steklov => exact (Problem.boundary 0).in_interval

theorem Problem.compact (p : Problem) : IsCompact p.times := by
  cases p with
  | steklov => exact isCompact_Icc
  | boundary => exact ((finite_singleton π).insert 0).isCompact

theorem torus_max (p : Problem) (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (hc : ContinuousOn (fun w : BoxPoint => F w.1.1.1 w.1.1.2 w.1.2.1 w.1.2.2 w.2) (box p))
    (hx : ∀ t θ z d, Function.Periodic (fun s => F t s θ z d) (2*π))
    (hθ : ∀ t x z d, Function.Periodic (fun s => F t x s z d) (2*π))
    (hz : ∀ t x θ d, Function.Periodic (fun s => F t x θ s d) (2*π)) :
    ∃ t ∈ p.times, ∃ x ∈ arc, ∃ θ ∈ arc, ∃ z ∈ arc, ∃ d ∈ stepRange,
      ∀ s ∈ p.times, ∀ X A Z, ∀ D ∈ stepRange, F s X A Z D ≤ F t x θ z d := by
  have ha : IsCompact arc := isCompact_Icc
  have hb : IsCompact (box p) := ((p.compact.prod ha).prod (ha.prod ha)).prod isCompact_Icc
  have h0 : (0 : ℝ) ∈ arc := left_mem_Icc.mpr two_pi_pos.le
  have ne : (box p).Nonempty :=
    ⟨(((0,0),0,0),0), ⟨⟨p.has_ends (Or.inl rfl),h0⟩,h0,h0⟩,left_mem_Icc.mpr (by norm_num)⟩
  obtain ⟨⟨⟨⟨t,x⟩,θ,z⟩,d⟩,⟨⟨⟨ht,hx₀⟩,hθ₀,hz₀⟩,hd⟩,hm⟩ := hb.exists_isMaxOn ne hc
  refine ⟨t,ht,x,hx₀,θ,hθ₀,z,hz₀,d,hd,?_⟩
  intro s hs X A Z D hD
  obtain ⟨x',hx',ex⟩ := (hx s A Z D).exists_mem_Ico₀ two_pi_pos X
  obtain ⟨θ',hθ',eθ⟩ := (hθ s x' Z D).exists_mem_Ico₀ two_pi_pos A
  obtain ⟨z',hz',ez⟩ := (hz s x' θ' D).exists_mem_Ico₀ two_pi_pos Z
  apply (ex.trans (eθ.trans ez)).trans_le
  exact hm (show (((s,x'),θ',z'),D) ∈ box p from
    ⟨⟨⟨hs,Ico_subset_Icc_self hx'⟩,Ico_subset_Icc_self hθ',Ico_subset_Icc_self hz'⟩,hD⟩)

variable {f : Wave} {p : Problem} {e : Edge}

def ceiling := exp (4*π) + 1
def barrier (t : ℝ) := ceiling - exp (4*t)

theorem ceiling_pos : 0 < ceiling := by unfold ceiling; positivity

theorem barrier_ge {t : ℝ} (ht : t ∈ Icc 0 π) : 1 ≤ barrier t := by
  unfold barrier ceiling
  linarith [exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by norm_num : (0:ℝ) ≤ 4))]

theorem smooth_barrier : Smooth barrier :=
  contDiff_const.sub (contDiff_const.mul contDiff_id).exp

private theorem barrier_strict (e : Edge) (t : ℝ) :
    dd barrier t + e.drift t * deriv barrier t < 0 := by
  have d (s : ℝ) := (((hasDerivAt_id' s).const_mul 4).exp).const_sub ceiling
  have de : deriv barrier = fun s => -(exp (4*s) * (4*1)) := funext fun s => (d s).deriv
  rw [dd, de]
  have e₁ := (((((hasDerivAt_id' t).const_mul 4).exp).mul_const (4*1)).fun_neg).deriv
  rw [e₁]
  have h := mul_le_mul_of_nonneg_right (abs_le.mp (e.abs_drift t)).1 (exp_pos (4*t)).le
  linarith [exp_pos (4*t)]

/-- Contact with a positive multiple of the barrier. Neither function needs a
boundary condition. In particular this also compares two harmonic extensions. -/
theorem maximum_at_end {g : Wave} (hf : Regular f) (hg : Regular g) {σ t x θ z C : ℝ}
    (ht : t ∈ Icc 0 π) (hc : 0 < C)
    (eq : laplacian (.steklov σ) e f t x θ z = laplacian (.steklov σ) e g t x θ z)
    (hm : ∀ s ∈ Icc 0 π, ∀ X A Z, f (s,X) A Z - g (s,X) A Z ≤ C * barrier s)
    (he : f (t,x) θ z - g (t,x) θ z = C * barrier t) : t ∈ ends := by
  by_contra hn
  have hi : t ∈ Ioo 0 π := ⟨lt_of_le_of_ne ht.1 (fun h => hn (Or.inl h.symm)),
    lt_of_le_of_ne ht.2 (fun h => hn (Or.inr h))⟩
  have u : Smooth (fun s => f (s,x) θ z) := smooth_t (hf.base θ z) x
  have v : Smooth (fun s => g (s,x) θ z) := smooth_t (hg.base θ z) x
  have dt := contact u (v.add (smooth_barrier.scale C)) (x := t) (by
    filter_upwards [Ioo_mem_nhds hi.1 hi.2] with s h
    linarith [hm s (Ioo_subset_Icc_self h) x θ z])
  rw [deriv_tangential.add v (smooth_barrier.scale C),dd_add v (smooth_barrier.scale C),
    deriv_const_mul_field',dd_scale] at dt
  have dx := contact_all (smooth_x (hf.base θ z) t) (smooth_x (hg.base θ z) t) (x := x)
    (fun s => (hm t ht s θ z).trans_eq he.symm)
  have da := contact_all ((hf.pair (t,x)).left z) ((hg.pair (t,x)).left z) (x := θ)
    (fun s => (hm t ht x s z).trans_eq he.symm)
  have dz := contact_all ((hf.pair (t,x)).right θ) ((hg.pair (t,x)).right θ) (x := z)
    (fun s => (hm t ht x θ s).trans_eq he.symm)
  have ht' : timeOp e f t x θ z < timeOp e g t x θ z := by
    rw [timeOp,timeOp,dt.1]
    linarith only [dt.2,mul_neg_of_pos_of_neg hc (barrier_strict e t)]
  have ha' : thetaOp e f t x θ z ≤ thetaOp e g t x θ z := by
    rw [thetaOp,thetaOp,da.1]
    exact add_le_add_left (mul_le_mul_of_nonneg_left da.2 (sq_nonneg _)) _
  have hx' : xOp f t x θ z ≤ xOp g t x θ z := dx.2
  have hz' : zOp f t x θ z ≤ zOp g t x θ z := dz.2
  rw [laplace_expand hf,laplace_expand hg,Problem.normal,one_mul,one_mul] at eq
  linarith only [eq,ht',hx',mul_le_mul_of_nonneg_left ha' (e.a_pos t).le,
    mul_le_mul_of_nonneg_left hz' (inv_nonneg.mpr (e.metric t θ).2.1.le)]

theorem MetricSol.normalize (hf : MetricSol p e f) (hne : restrictWave p f ≠ 0) :
    ∃ c : ℝ, ∃ t ∈ ends, ∃ x ∈ arc, ∃ θ ∈ arc, ∃ z ∈ arc,
      1 ≤ (c • f) (t,x) θ z ∧ ∀ s ∈ p.times, ∀ X A Z, |(c • f) (s,X) A Z| ≤ ceiling := by
  have pos (s) (hs : s ∈ p.times) : 0 < barrier s :=
    lt_of_lt_of_le zero_lt_one (barrier_ge (p.in_interval hs))
  let F := fun t x θ z (_ : ℝ) => |f (t,x) θ z| / barrier t
  have hc : ContinuousOn (fun w : BoxPoint => F w.1.1.1 w.1.1.2 w.1.2.1 w.1.2.2 w.2) (box p) :=
    (((ContDiff.continuous hf.reg).comp continuous_fst).abs.continuousOn).div
      (smooth_barrier.diff.continuous.comp continuous_fst.fst.fst).continuousOn
      (fun _ hw => (pos _ hw.1.1.1).ne')
  obtain ⟨t,ht,x,hx,θ,hθ,z,hz,d,hd,hm⟩ := torus_max p F hc
    (fun t θ z d x => congrArg (fun v => |v| / _) (hf.perX t θ z x))
    (fun t x z d θ => congrArg (fun v => |v| / _) (hf.perθ (t,x) z θ))
    (fun t x θ d z => congrArg (fun v => |v| / _) (hf.perZ (t,x) θ z))
  have bound (s) (hs : s ∈ p.times) X A Z := (div_le_div_iff₀ (pos s hs) (pos t ht)).mp
    (hm s hs X A Z d hd)
  have nz : f (t,x) θ z ≠ 0 := by
    intro h
    apply hne
    funext ⟨⟨s,X⟩,hs⟩ A Z
    have b := bound s hs X A Z
    rw [h, abs_zero, zero_mul] at b
    exact abs_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_left b (pos t ht)) (abs_nonneg _))
  let c := barrier t / f (t,x) θ z
  have eq : (c • f) (t,x) θ z = barrier t := div_mul_cancel₀ _ nz
  have bound' (s) (hs : s ∈ p.times) X A Z : |(c • f) (s,X) A Z| ≤ barrier s := by
    change |barrier t / f (t,x) θ z * f (s,X) A Z| ≤ _
    rw [abs_mul, abs_div, abs_of_pos (pos t ht), div_mul_eq_mul_div, div_le_iff₀ (abs_pos.mpr nz)]
    linarith [bound s hs X A Z]
  have he : t ∈ ends := by
    cases p with
    | boundary => exact ht
    | steklov σ =>
      refine maximum_at_end (e := e) (σ := σ) (x := x) (θ := θ) (z := z)
        (hf.scale c).reg (g := 0) contDiff_const ht zero_lt_one ?_ ?_ ?_
      · rw [(hf.scale c).eq t ht]
        simp [Problem.eigen,laplacian,flux,deriv_const']
      · intro s h X A Z
        simpa only [Pi.zero_apply,sub_zero,one_mul] using
          (le_abs_self _).trans (bound' s h X A Z)
      · simpa only [Pi.zero_apply,sub_zero,one_mul] using eq
  refine ⟨c,t,he,x,hx,θ,hθ,z,hz,eq.ge.trans' (barrier_ge (p.in_interval ht)),?_⟩
  exact fun s h X A Z => (bound' s h X A Z).trans (sub_le_self _ (exp_pos _).le)

end Steklov
