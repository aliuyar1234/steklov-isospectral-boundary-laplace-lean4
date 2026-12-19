module

public import Steklov.Green
public import Steklov.Traces

/-! At parameter zero apply Green's identity in the original metric, before
any change of unknown. The two faces are independent in the intrinsic case. -/

@[expose] public noncomputable section
open Real Set Module
open scoped ContDiff
namespace Steklov.Green

def wa (e : Edge) (t θ : ℝ) := density e t θ * (e.gθ t θ)⁻¹
def wz (e : Edge) (t θ : ℝ) := density e t θ * (e.gz t θ)⁻¹

theorem weights (e : Edge) : Joint (density e) ∧ Joint (wa e) ∧ Joint (wz e) := by
  have hd : Joint (density e) := by
    have he : Function.uncurry (density e) = fun p => e.H p.1 ^ 2 * h e.r p.2 :=
      funext fun p => (e.metric p.1 p.2).2.2
    rw [Joint,he]
    exact (((show ContDiff ℝ ∞ e.H from e.smooth_H).comp contDiff_fst).pow 2).mul
      ((show ContDiff ℝ ∞ (h e.r) from smooth_h e.r_ge).comp contDiff_snd)
  exact ⟨hd,ContDiff.mul hd (e.smooth_metric.1.inv fun p => (e.metric p.1 p.2).1.ne'),
    ContDiff.mul hd (e.smooth_metric.2.inv fun p => (e.metric p.1 p.2).2.1.ne')⟩

def T (e : Edge) (f : Wave) (y : P) :=
  flow (fun s => density e s y.2.1) (fun s => f (s,y.1.2) y.2.1 y.2.2) y.1.1
def X (e : Edge) (f : Wave) (y : P) :=
  flow (fun _ => density e y.1.1 y.2.1) (fun s => f (y.1.1,s) y.2.1 y.2.2) y.1.2
def A (e : Edge) (f : Wave) (y : P) :=
  flow (wa e y.1.1) (fun s => f y.1 s y.2.2) y.2.1
def Z (e : Edge) (f : Wave) (y : P) :=
  flow (fun _ => wz e y.1.1 y.2.1) (f y.1 y.2.1) y.2.2

variable {p : Problem} {e : Edge} {f : Wave}

theorem continuous (e : Edge) (hf : Regular f) : Continuous (T e f) ∧ Continuous (X e f) ∧
    Continuous (A e f) ∧ Continuous (Z e f) := by
  obtain ⟨d,a,k⟩ := weights e
  refine ⟨?_,?_,?_,?_⟩
  · exact flow_cont (w := fun y s => density e s y.2.1)
      (u := fun y s => f (s,y.1.2) y.2.1 y.2.2)
      (ContDiff.comp (g := Function.uncurry (density e)) d
        (contDiff_snd.prodMk contDiff_fst.snd.fst))
      (hf.eval (contDiff_snd.prodMk contDiff_fst.fst.snd) contDiff_fst.snd.fst
        contDiff_fst.snd.snd) continuous_fst.fst
  · exact flow_cont (w := fun y _ => density e y.1.1 y.2.1)
      (u := fun y s => f (y.1.1,s) y.2.1 y.2.2)
      (ContDiff.comp (g := Function.uncurry (density e)) d
        (contDiff_fst.fst.fst.prodMk contDiff_fst.snd.fst))
      (hf.eval (contDiff_fst.fst.fst.prodMk contDiff_snd) contDiff_fst.snd.fst
        contDiff_fst.snd.snd) continuous_fst.snd
  · exact flow_cont (w := fun y => wa e y.1.1) (u := fun y s => f y.1 s y.2.2)
      (ContDiff.comp a (contDiff_fst.fst.fst.prodMk contDiff_snd))
      (hf.eval contDiff_fst.fst contDiff_snd contDiff_fst.snd.snd) continuous_snd.fst
  · exact flow_cont (w := fun y _ => wz e y.1.1 y.2.1) (u := fun y => f y.1 y.2.1)
      (ContDiff.comp k (contDiff_fst.fst.fst.prodMk contDiff_fst.snd.fst))
      (hf.eval contDiff_fst.fst contDiff_fst.snd.fst contDiff_snd) continuous_snd.snd

def zeroProblem (p : Problem) := p = .steklov 0 ∨ p = .boundary 0

def vanishing (p : Problem) (f : Wave) (t x θ z : ℝ) :=
  (p.normal = 1 → deriv (fun s => f (s,x) θ z) t = 0) ∧
  deriv (fun s => f (t,s) θ z) x = 0 ∧ deriv (fun s => f (t,x) s z) θ = 0 ∧
  deriv (f (t,x) θ) z = 0

theorem energy (hp : zeroProblem p) (hf : MetricSol p e f) {t : ℝ} (ht : t ∈ p.times)
    (x θ z : ℝ) :
    let y : P := ((t,x),θ,z)
    let E := p.normal * T e f y + X e f y + A e f y + Z e f y
    0 ≤ E ∧ (E = 0 → vanishing p f t x θ z) := by
  have hd : 0 < density e t θ := by
    rw [density,(e.metric t θ).2.2]
    exact mul_pos (pow_pos (e.H_pos _) _) (h_pos e.r_ge _)
  have ha : 0 < wa e t θ := mul_pos hd (inv_pos.mpr (e.metric t θ).1)
  have hz : 0 < wz e t θ := mul_pos hd (inv_pos.mpr (e.metric t θ).2.1)
  have hn : 0 ≤ p.normal := by cases p <;> simp [Problem.normal]
  have he := hf.eq t ht x θ z
  have eig : p.eigen = 0 := by rcases hp with rfl|rfl <;> rfl
  rw [laplacian,eig,zero_mul,div_eq_zero_iff] at he
  have hsum := neg_eq_zero.mp (he.resolve_right hd.ne')
  let u := fun s => f (s,x) θ z
  let v := fun s => f (t,s) θ z
  let w := fun s => f (t,x) s z
  have hu : Smooth u := smooth_t (hf.reg.base θ z) x
  have hv : Smooth v := smooth_x (hf.reg.base θ z) t
  have hw : Smooth w := (hf.reg.pair (t,x)).left z
  have h := (hf.reg.pair (t,x)).right θ
  intro y E
  have formula : E = p.normal * density e t θ * deriv u t ^ 2 + density e t θ * deriv v x ^ 2 +
      wa e t θ * deriv w θ ^ 2 + wz e t θ * deriv (f (t,x) θ) z ^ 2 := by
    obtain ⟨d,a,_⟩ := weights e
    change p.normal * flow (fun s => density e s θ) u t + flow (fun _ => density e t θ) v x +
      flow (wa e t) w θ + flow (fun _ => wz e t θ) (f (t,x) θ) z = _
    rw [expand (d.left θ) hu,expand contDiff_const hv,expand (a.right t) hw,
      expand contDiff_const h]
    unfold u v w wa wz
    linear_combination f (t,x) θ z * hsum
  rw [formula]
  refine ⟨by positivity,fun heq => ?_⟩
  have pe := mul_nonneg (mul_nonneg hn hd.le) (sq_nonneg (deriv u t))
  have px := mul_nonneg hd.le (sq_nonneg (deriv v x))
  have pa := mul_nonneg ha.le (sq_nonneg (deriv w θ))
  have pz := mul_nonneg hz.le (sq_nonneg (deriv (f (t,x) θ) z))
  obtain ⟨q₁,q₂,q₃,q₄⟩ := (show p.normal * density e t θ * deriv u t ^ 2 = 0 ∧
      density e t θ * deriv v x ^ 2 = 0 ∧ wa e t θ * deriv w θ ^ 2 = 0 ∧
      wz e t θ * deriv (f (t,x) θ) z ^ 2 = 0 from by
    refine ⟨?_,?_,?_,?_⟩ <;> linarith only [heq,pe,px,pa,pz])
  have drop {a v : ℝ} (h : 0 < a) (e : a * v ^ 2 = 0) : v = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left h.ne')
  exact ⟨fun e => drop (by rw [e,one_mul];exact hd) q₁,drop hd q₂,drop ha q₃,drop hz q₄⟩

/-- For the boundary problem integrate over a dummy time variable, always
evaluating all spatial terms at the specified face. The normal term is zero. -/
def freeze : Problem → ℝ → ℝ → ℝ
  | .steklov _,_ => id
  | .boundary _,t => fun _ => t

theorem gradient (hp : zeroProblem p) (hf : MetricSol p e f) {t x θ z : ℝ} (ht : t ∈ p.times)
    (hx : x ∈ arc) (ha : θ ∈ arc) (hz : z ∈ arc) : vanishing p f t x θ z := by
  let R (y : P) : P := ((freeze p t y.1.1,y.1.2),y.2)
  have cr : Continuous R := by
    have hc : Continuous (freeze p t) := by cases p; exact continuous_id; exact continuous_const
    exact ((hc.comp continuous_fst.fst).prodMk continuous_fst.snd).prodMk continuous_snd
  obtain ⟨ct,cx,ca,cz⟩ := continuous e hf.reg
  obtain ⟨d,a,_⟩ := weights e
  have h := conservation (continuous_const (y := p.normal) |>.mul (ct.comp cr))
    (cx.comp cr) (ca.comp cr) (cz.comp cr)
  apply (energy hp hf ht x θ z).2
  have hr : R ((t,x),θ,z) = ((t,x),θ,z) := by cases p <;> rfl
  rw [← hr]
  refine h ?_ ?_ ?_ ?_ ?_ _ ⟨⟨p.in_interval ht,hx⟩,ha,hz⟩
  · intro X θ z
    rcases hp with rfl|rfl
    · simp only [Pi.mul_apply,Problem.normal,one_mul,Function.comp_apply,R,freeze,id_eq,T]
      have hu : Smooth (fun s => f (s,X) θ z) := smooth_t (hf.reg.base θ z) X
      apply cancel (d.left θ) hu pi_pos.le
      have h₀ := hf.endEq 0 rfl 0 (Or.inl rfl) X θ z
      have hπ := hf.endEq 0 rfl π (Or.inr rfl) X θ z
      simp [outward,pi_pos.ne'] at h₀ hπ
      simp [h₀,hπ]
    · simp [Problem.normal]
  · intro s a z
    exact circle (w := fun _ => density e (freeze p t s) a) contDiff_const
      (smooth_x (hf.reg.base a z) (freeze p t s)) (hf.perX _ _ _) rfl
  · intro s x z
    exact circle (a.right (freeze p t s)) ((hf.reg.pair (freeze p t s,x)).left z) (hf.perθ _ _)
      (by simp [wa,density,Edge.gθ,Edge.gz,Steklov.h])
  · intro s x a
    exact circle (w := fun _ => wz e (freeze p t s) a) contDiff_const
      ((hf.reg.pair (freeze p t s,x)).right a) (hf.perZ _ _) rfl
  · intro y hy
    have hs : freeze p t y.1.1 ∈ p.times := by cases p; exact hy.1.1; exact ht
    exact (energy hp hf hs y.1.2 y.2.1 y.2.2).1

private theorem same {u : ℝ → ℝ} {t b : ℝ} (hu : Smooth u) (ht : t ∈ Icc 0 b)
    (hd : ∀ s ∈ Icc 0 b, deriv u s = 0) : u t = u 0 := by
  rcases ht.1.eq_or_lt with h | h
  · rw [h]
  obtain ⟨s,hs,he⟩ := exists_deriv_eq_slope u h hu.diff.continuous.continuousOn hu.diff.differentiableOn
  rw [hd s ⟨hs.1.le,hs.2.le.trans ht.2⟩] at he
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right (sub_pos.mpr h).ne')

private theorem origin : (0 : ℝ) ∈ arc := left_mem_Icc.mpr two_pi_pos.le

theorem on_slice (hp : zeroProblem p) (hf : MetricSol p e f) {t : ℝ} (ht : t ∈ p.times)
    (x θ z : ℝ) : f (t,x) θ z = f (t,0) 0 0 := by
  obtain ⟨X,hx,ex⟩ := (hf.perX t θ z).exists_mem_Ico₀ two_pi_pos x
  obtain ⟨A,ha,ea⟩ := (hf.perθ (t,X) z).exists_mem_Ico₀ two_pi_pos θ
  obtain ⟨Z,hz,ez⟩ := (hf.perZ (t,X) A).exists_mem_Ico₀ two_pi_pos z
  have hx' : X ∈ arc := Ico_subset_Icc_self hx
  have ha' : A ∈ arc := Ico_subset_Icc_self ha
  refine (ex.trans (ea.trans ez)).trans ?_
  have z0 := same ((hf.reg.pair (t,X)).right A) (Ico_subset_Icc_self hz)
    (fun s hs => (gradient hp hf ht hx' ha' hs).2.2.2)
  have a0 := same ((hf.reg.pair (t,X)).left 0) ha'
    (fun s hs => (gradient hp hf ht hx' hs origin).2.2.1)
  have x0 := same (smooth_x (hf.reg.base 0 0) t) hx'
    (fun s hs => (gradient hp hf ht hs origin origin).2.1)
  exact z0.trans (a0.trans x0)

private def l : EndPoint := ⟨(0,0),Or.inl rfl⟩
private def r : EndPoint := ⟨(π,0),Or.inr rfl⟩

theorem steklov (e : Edge) (j : Bool) :
    multiplicity (metricSpace (.steklov 0) e) (Problem.steklov 0).X j = 1 := by
  let F : traceSpace (.steklov 0) e j →ₗ[ℝ] ℝ :=
    { toFun v := v.val l 0 0, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have bij : Function.Bijective F := by
    constructor
    · rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
      rintro ⟨v,hv⟩ hz
      obtain ⟨f,hf,_,he⟩ := (mem_trace _ _ _ _).mp hv
      apply Subtype.ext
      funext y θ z
      have ht := (Problem.steklov 0).has_ends y.property
      have time := same (smooth_t (hf.reg.base 0 0) 0) (show y.val.1 ∈ Icc 0 π from ht)
        (fun s hs => (gradient (.inl rfl) hf hs origin origin origin).1 rfl)
      exact (he y θ z).symm.trans ((on_slice (.inl rfl) hf ht _ θ z).trans
        (time.trans ((he l 0 0).trans hz)))
    · intro c
      refine ⟨⟨fun _ _ _ => c,(mem_trace _ _ _ _).mpr ⟨fun _ _ _ => c,
        ⟨contDiff_const,fun _ _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,?_,?_⟩,
        fun _ _ _ _ _ => rfl,fun _ _ _ => rfl⟩⟩,rfl⟩
      · intros; simp [laplacian,Problem.eigen,flux,deriv_const']
      · rintro σ h; cases h; intros; simp [outward]
  rw [← trace_dim,(LinearEquiv.ofBijective F bij).finrank_eq,finrank_self]

theorem boundary (e : Edge) (j : Bool) :
    multiplicity (metricSpace (.boundary 0) e) (Problem.boundary 0).X j = 2 := by
  let F : traceSpace (.boundary 0) e j →ₗ[ℝ] ℝ × ℝ :=
    { toFun v := (v.val l 0 0,v.val r 0 0), map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have bij : Function.Bijective F := by
    constructor
    · rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
      rintro ⟨v,hv⟩ hz
      obtain ⟨f,hf,_,he⟩ := (mem_trace _ _ _ _).mp hv
      apply Subtype.ext
      funext y θ z
      refine (he y θ z).symm.trans ((on_slice (.inr rfl) hf y.property _ θ z).trans ?_)
      change f (y.val.1,0) 0 0 = 0
      rcases y.property with h | h
      · rw [h]; exact (he l 0 0).trans (congrArg Prod.fst hz)
      · rw [show y.val.1 = π from h]; exact (he r 0 0).trans (congrArg Prod.snd hz)
    · rintro ⟨c,d⟩
      let u (t : ℝ) := c + t / π * (d-c)
      refine ⟨⟨fun y _ _ => u y.val.1,(mem_trace _ _ _ _).mpr ⟨fun y _ _ => u y.1,
        ⟨contDiff_const.add ((contDiff_fst.fst.div_const π).mul contDiff_const),
          fun _ _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,?_,by intro _ h;cases h⟩,
        fun _ _ _ _ _ => rfl,fun _ _ _ => rfl⟩⟩,?_⟩
      · intros; simp [laplacian,Problem.normal,Problem.eigen,flux,deriv_const']
      · change (u 0,u π) = (c,d)
        simp [u,pi_pos.ne']
  rw [← trace_dim,(LinearEquiv.ofBijective F bij).finrank_eq,finrank_prod,finrank_self]

theorem nullities (j : Bool) : metricCount (.steklov 0) j = 3 ∧ metricCount (.boundary 0) j = 6 := by
  simp only [metricCount,steklov,boundary]
  decide

end Steklov.Green
