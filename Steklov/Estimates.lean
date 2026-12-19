module

public import Steklov.Peak

/-! Uniform tangential estimates. The x and z coefficients are translation
invariant. In the θ direction we first need a bound on the z second derivative. -/

@[expose] public noncomputable section
open Real Set
namespace Steklov

structure Bounds (p : Problem) (e : Edge) (K : ℝ) : Prop where
  one : 1 ≤ K
  a : ∀ t ∈ p.times, 1 ≤ K * e.a t
  z : ∀ t ∈ p.times, ∀ θ, 1 ≤ K * (e.gz t θ)⁻¹
  upper : ∀ t ∈ p.times, ∀ θ, (e.gz t θ)⁻¹ ≤ K

theorem bounds (p : Problem) (e : Edge) : ∃ K, Bounds p e K := by
  let F := fun t (_ : ℝ) θ (_ _ : ℝ) => 1 + (e.a t)⁻¹ + e.gz t θ + (e.gz t θ)⁻¹
  have ha : Continuous (fun w : BoxPoint => e.a w.1.1.1) :=
    e.smooth_a.diff.continuous.comp continuous_fst.fst.fst
  have hz : Continuous (fun w : BoxPoint => e.gz w.1.1.1 w.1.2.1) :=
    e.smooth_metric.2.continuous.comp (continuous_fst.fst.fst.prodMk continuous_fst.snd.fst)
  have hc : ContinuousOn (fun w : BoxPoint => F w.1.1.1 w.1.1.2 w.1.2.1 w.1.2.2 w.2) (box p) :=
    (((continuous_const.add (ha.inv₀ fun _ => (e.a_pos _).ne')).add hz).add
      (hz.inv₀ fun _ => (e.metric _ _).2.1.ne')).continuousOn
  obtain ⟨t,ht,x,_,θ,_,z,_,d,hd,hm⟩ := torus_max p F hc (fun _ _ _ _ _ => rfl)
    (by intros; intro y; simp [F, Edge.gz, h, cos_periodic y]) (fun _ _ _ _ _ => rfl)
  refine ⟨F t x θ z d, ?_, ?_, ?_, ?_⟩
  · have h₁ := inv_pos.mpr (e.a_pos t)
    have h₂ := (e.metric t θ).2.1
    unfold F; linarith [inv_pos.mpr h₂]
  · intro s hs
    rw [← div_le_iff₀ (e.a_pos s), one_div]
    apply le_trans _ (hm s hs x θ z d hd)
    have h := (e.metric s θ).2.1
    unfold F; linarith [inv_pos.mpr h]
  · intro s hs y
    rw [← div_le_iff₀ (inv_pos.mpr (e.metric s y).2.1), one_div, inv_inv]
    apply le_trans _ (hm s hs x y z d hd)
    unfold F; linarith [inv_pos.mpr (e.a_pos s), inv_pos.mpr (e.metric s y).2.1]
  · intro s hs y
    apply le_trans _ (hm s hs x y z d hd)
    unfold F; linarith [inv_pos.mpr (e.a_pos s), (e.metric s y).2.1]

variable {p : Problem} {e : Edge} {f : Wave} {M N K : ℝ}

def cost (p : Problem) (K M N : ℝ) := K * (16*M + p.loss M + 2*K*N + 1)

theorem Bounds.cost_large (h : Bounds p e K) (hm : 0 < M) (hn : 0 ≤ N) :
    16*M < cost p K M N ∧ ∀ q, 1 ≤ K*q → p.loss M + 2*K*N < q * cost p K M N := by
  have hK := zero_lt_one.trans_le h.one
  have hl : 0 < p.loss M := by have := p.timeLimit_pos; unfold Problem.loss; positivity
  have hx : 0 ≤ 2*K*N := by positivity
  have hg : 0 ≤ 16*M + p.loss M + 2*K*N + 1 := by positivity
  unfold cost
  refine ⟨lt_of_lt_of_le (by linarith) (le_mul_of_one_le_left hg h.one), ?_⟩
  intro q hq
  rw [← mul_assoc, mul_comm q K]
  exact lt_of_lt_of_le (by linarith) (le_mul_of_one_le_left hg hq)

theorem Bounds.cost_pos (h : Bounds p e K) (hm : 0 < M) (hn : 0 ≤ N) : 0 < cost p K M N :=
  lt_trans (by positivity) (h.cost_large hm hn).1

private theorem theta_compare (hf : Regular f) (e : Edge) {t x θ z X Z : ℝ}
    (hm : ∀ a, f (t,X) a Z - f (t,x) a z ≤ f (t,X) θ Z - f (t,x) θ z) :
    e.a t * thetaOp e f t X θ Z ≤ e.a t * thetaOp e f t x θ z := by
  have he := contact_all ((hf.pair (t,X)).left Z) ((hf.pair (t,x)).left z) hm
  unfold thetaOp
  rw [he.1]
  exact mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left he.2
    (sq_nonneg _)) _) (e.a_pos t).le

theorem estimate_x (h : Bounds p e K) (hm : 0 < M) (hf : MetricSol p e f) (hb : Bounded p f M) :
    Estimate .x p f (cost p K M 0) := by
  let C := cost p K M 0
  have big := h.cost_large hm (le_refl 0)
  have pos := h.cost_pos hm (le_refl 0)
  by_contra fail
  obtain ⟨t,ht,x,θ,z,d,hd,peak,lo⟩ := peak_of_failure .x hf hb pos big.1 fail
  have fixed (X A Z) := (sub_le_sub_iff_right _).mp (peak X A Z d (Ioo_subset_Icc_self hd))
  have hk : 0 < C * p.k t := mul_pos pos (p.k_pos _)
  have u : Smooth (fun s => f (t,s) θ z) := smooth_x (hf.reg.base θ z) t
  have dx := bend u hk.le hd (x := x) (fun y s => peak y θ z s)
  have da := theta_compare hf.reg e (x := x) (X := x+d) (θ := θ) (t := t) (z := z) (Z := z)
    (fun a => fixed x a z)
  have dz := contact_all ((hf.reg.pair (t,x+d)).right θ) ((hf.reg.pair (t,x)).right θ)
    (x := z) (fun s => fixed x θ s)
  have hz := mul_le_mul_of_nonneg_left dz.2 (inv_pos.mpr (e.metric t θ).2.1).le
  have hC : p.loss M < C := by simpa using big.2 1 (by simpa using h.one)
  simp only [Axis.inc, spatial, xOp, zOp] at lo
  unfold C at *
  linarith only [lo, dx.1, dx.2.1, da, hz, hk, mul_lt_mul_of_pos_right hC (p.k_pos t)]

theorem estimate_z (h : Bounds p e K) (hm : 0 < M) (hf : MetricSol p e f) (hb : Bounded p f M) :
    Estimate .z p f (cost p K M 0) := by
  have big := h.cost_large hm (le_refl 0)
  have pos := h.cost_pos hm (le_refl 0)
  by_contra fail
  obtain ⟨t,ht,x,θ,z,d,hd,peak,lo⟩ := peak_of_failure .z hf hb pos big.1 fail
  have fixed (X A Z) := (sub_le_sub_iff_right _).mp (peak X A Z d (Ioo_subset_Icc_self hd))
  have hk := mul_pos pos (p.k_pos t)
  have a : Smooth (fun s => f (t,s) θ (z+d)) := smooth_x (hf.reg.base θ (z+d)) t
  have b : Smooth (fun s => f (t,s) θ z) := smooth_x (hf.reg.base θ z) t
  have dx := contact_all a b (x := x) (fun s => fixed s θ z)
  have da := theta_compare hf.reg e (x := x) (X := x) (θ := θ) (t := t) (z := z) (Z := z+d)
    (fun a => fixed x a z)
  have dz := bend ((hf.reg.pair (t,x)).right θ) hk.le hd (x := z) (fun y s => peak x θ y s)
  have hz := inv_pos.mpr (e.metric t θ).2.1
  have hC := mul_lt_mul_of_pos_right (big.2 _ (h.z t ht θ)) (p.k_pos t)
  simp only [Axis.inc, spatial, xOp, zOp] at lo
  linarith only [lo, dx.2, da, mul_le_mul_of_nonneg_left dz.1 hz.le,
    mul_le_mul_of_nonneg_left dz.2.1 hz.le, mul_pos hz hk, hC]

private theorem deriv_bound {u : ℝ → ℝ} (hu : Smooth u) (x C : ℝ)
    (h : ∀ d ∈ stepRange, u (x+d) - u x ≤ C*d) : deriv u x ≤ C := by
  have d : HasDerivAt (fun s => u (x+s) - C*s) (deriv u x - C) 0 := by
    have a := (hu.has (x+0)).comp 0 ((hasDerivAt_id' 0).const_add x)
    simpa using a.fun_sub ((hasDerivAt_id' 0).const_mul C)
  exact sub_nonpos.mp (left_test (by norm_num : (0:ℝ) < 1/4) d (fun s hs => by
    simp only [add_zero, mul_zero, sub_zero]; linarith [h s hs]))

theorem bound_z (h : Bounds p e K) (hm : 0 < M) (hf : MetricSol p e f) (hb : Bounded p f M) :
    Bounded p (Z f) (cost p K M 0) := by
  have hn : Bounded p ((-1 : ℝ) • f) M := by
    intro t ht x θ z; simpa using hb t ht x θ z
  intro t ht x θ z
  apply abs_le.mpr
  have hu := (hf.reg.pair (t,x)).right θ
  have up := estimate_z h hm hf hb t ht x θ z
  have dn := estimate_z h hm (hf.scale (-1)) hn t ht x θ z
  have d := deriv_bound (hu.scale (-1)) z (cost p K M 0 * p.k t) dn
  rw [deriv_const_mul_field] at d
  exact ⟨by unfold Z; linarith, deriv_bound hu z _ up⟩

private theorem theta_bend (hf : Regular f) (e : Edge) {t x θ z d : ℝ}
    (hm : 0 < M) (hd : d ∈ Ioo 0 (1/4 : ℝ)) (peak : Peak .angle f t x θ z d M) :
    thetaOp e f t x (θ+d) z - thetaOp e f t x θ z ≤ -2*M := by
  have u := (hf.pair (t,x)).left z
  obtain ⟨hi,lo,da,db⟩ := bend u hm.le hd (x := θ) (fun y s => peak x y z s)
  have ha (a) : 1 ≤ h e.r a ^ 2 := by rw [h_sq e.r_ge]; linarith [e.r_ge, sq_nonneg (cos a)]
  have drift (a D : ℝ) (hD : |D| ≤ M) : |3*b a*D| ≤ 3*M := by
    have h : |b a| ≤ 1 := by
      rw [b, abs_mul, abs_neg]
      simpa using mul_le_mul (abs_sin_le_one a) (abs_cos_le_one a) (abs_nonneg _) zero_le_one
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)]
    exact mul_le_mul (by linarith) hD (abs_nonneg _) (by norm_num)
  have hi' := mul_le_mul_of_nonneg_left hi (sq_nonneg (h e.r (θ+d)))
  have lo' := mul_le_mul_of_nonneg_left lo (sq_nonneg (h e.r θ))
  unfold thetaOp
  linarith only [hi', lo', (abs_le.mp (drift (θ+d) _ da)).2, (abs_le.mp (drift θ _ db)).1,
    mul_le_mul_of_nonneg_right (ha (θ+d)) hm.le, mul_le_mul_of_nonneg_right (ha θ) hm.le]

theorem estimate_angle (h : Bounds p e K) (hm : 0 < M) (hn : 0 ≤ N) (hf : MetricSol p e f)
    (hb : Bounded p f M) (hzz : Bounded p (Z (Z f)) N) : Estimate .angle p f (cost p K M N) := by
  have big := h.cost_large hm hn
  have pos := h.cost_pos hm hn
  by_contra fail
  obtain ⟨t,ht,x,θ,z,d,hd,peak,lo⟩ := peak_of_failure .angle hf hb pos big.1 fail
  have hk := mul_pos pos (p.k_pos t)
  have a : Smooth (fun s => f (t,s) (θ+d) z) := smooth_x (hf.reg.base (θ+d) z) t
  have b : Smooth (fun s => f (t,s) θ z) := smooth_x (hf.reg.base θ z) t
  have dx := contact_all a b (x := x) (fun s =>
    (sub_le_sub_iff_right _).mp (peak s θ z d (Ioo_subset_Icc_self hd)))
  have da := mul_le_mul_of_nonneg_left (theta_bend hf.reg e hk hd peak) (e.a_pos t).le
  have dz (A) : |(e.gz t A)⁻¹ * zOp f t x A z| ≤ K * (N * p.k t) := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr (e.metric t A).2.1)]
    exact mul_le_mul (h.upper t ht A) (hzz t ht x A z) (abs_nonneg _) (zero_lt_one.trans_le h.one).le
  have hC := mul_lt_mul_of_pos_right (big.2 _ (h.a t ht)) (p.k_pos t)
  simp only [Axis.inc, spatial, xOp] at lo
  linarith only [lo, dx.2, da, (abs_le.mp (dz (θ+d))).2, (abs_le.mp (dz θ)).1,
    mul_pos (e.a_pos t) hk, hC]

theorem tangential_bounds (p : Problem) (e : Edge) : ∃ C : ℝ, 0 < C ∧
    ∀ f, MetricSol p e f → Bounded p f ceiling → ∀ i, Estimate i p f C := by
  obtain ⟨K,h⟩ := bounds p e
  let B := cost p K ceiling 0
  let N := cost p K B 0
  let A := cost p K ceiling N
  have hb : 0 < B := h.cost_pos ceiling_pos le_rfl
  have hn : 0 < N := h.cost_pos hb le_rfl
  have ha : 0 < A := h.cost_pos ceiling_pos hn.le
  refine ⟨max A B, ha.trans_le (le_max_left _ _), ?_⟩
  intro f hf hu i
  have he : Bounded p (Z (Z f)) N := bound_z h hb hf.vertical (bound_z h ceiling_pos hf hu)
  have mono {C : ℝ} (hle : C ≤ max A B) (hh : Estimate i p f C) : Estimate i p f (max A B) := by
    intro t ht x θ z d hd
    exact (hh t ht x θ z d hd).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hle (p.k_pos t).le) hd.1)
  cases i with
  | x => exact mono (le_max_right _ _) (estimate_x h ceiling_pos hf hu)
  | z => exact mono (le_max_right _ _) (estimate_z h ceiling_pos hf hu)
  | angle => exact mono (le_max_left _ _) (estimate_angle h ceiling_pos hn.le hf hu he)

end Steklov
