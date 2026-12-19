module

public import Steklov.Descent

/-! The metric in the quotient charts. The two signs in a chart change
drop out of the bilinear form. The time term uses the actual differential
of the interval inclusion, not the chart coordinate on the half-line. -/

@[expose] public noncomputable section
open Real Set Topology Filter IsManifold
open scoped Manifold ContDiff
namespace Steklov.Orbit
open Cylinder Tensor
local notation "J" => Cylinder.J
variable {b : Bool}

theorem jacobian {c f : Chart b} (hc : c ∈ atlas V (X b)) (hf : f ∈ atlas V (X b))
    {u : V} (hu : u ∈ c.target) (hv : c.symm u ∈ f.source) :
    ∃ s, fderiv ℝ (f ∘ c.symm) u = A s := by
  obtain ⟨s,a,he⟩ := transition hc hf (u := u) ⟨hu,hv⟩
  exact ⟨s,by rw [he.fderiv_eq,fderiv_add_const,ContinuousLinearMap.fderiv]⟩

theorem tangent_sign {x y : X b} (h : y ∈ (chartAt V x).source) :
    ∃ s, tangentCoordChange I y x y = A s := by
  rw [tangentCoordChange_def]
  have hu := mem_chart_source V y
  have hv : (chartAt V y).symm (chartAt V y y) ∈ (chartAt V x).source := by
    rwa [(chartAt V y).left_inv hu]
  change ∃ s, fderivWithin ℝ (chartAt V x ∘ (chartAt V y).symm) (range id) (chartAt V y y) = A s
  rw [range_id,fderivWithin_univ]
  exact jacobian (chart_mem_atlas V y) (chart_mem_atlas V x) ((chartAt V y).map_source hu) hv

set_option backward.isDefEq.respectTransparency false in
theorem chart_sign {c : Chart b} (hc : c ∈ atlas V (X b)) {u : V} (hu : u ∈ c.target) :
    ∃ s, mfderiv I I c.symm u = A s := by
  have hd : ContMDiffAt I I ∞ c.symm u :=
    contMDiffAt_symm_of_mem_maximalAtlas (subset_maximalAtlas hc) hu
  rw [(hd.mdifferentiableAt (by simp)).mfderiv_abuse]
  change ∃ s, fderivWithin ℝ (chartAt V (c.symm u) ∘ c.symm) (range id) u = A s
  rw [range_id,fderivWithin_univ]
  exact jacobian hc (chart_mem_atlas V _) hu (mem_chart_source V _)

def square (L : V →L[ℝ] ℝ) := pull (ContinuousLinearMap.mul ℝ ℝ) L

def diag (a k : ℝ) : Form V :=
  square (ContinuousLinearMap.fst ℝ _ _) +
  a • square ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) +
  k • square ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

theorem diag_eval (a k : ℝ) (v w : V) : diag a k v w =
    v.1*w.1 + a*(v.2.1*w.2.1) + k*(v.2.2*w.2.2) := rfl

theorem diag_symm (a k : ℝ) (v w : V) : diag a k v w = diag a k w v := by
  rw [diag_eval,diag_eval]; ring

theorem diag_rot (a k : ℝ) (s : Bool) (v w : V) : diag a k (A s v) (A s w) = diag a k v w := by
  cases s
  · rfl
  · change diag a k (v.1,-v.2.1,-v.2.2) (w.1,-w.2.1,-w.2.2) = _
    simp [diag_eval]

theorem diag_pos {a k : ℝ} (h : 0 < a ∧ 0 < k) (v : V) (hv : v ≠ 0) : 0 < diag a k v v := by
  obtain ⟨ha,hk⟩ := h
  rw [diag_eval,← sq,← sq,← sq]
  by_cases h₁ : v.1 = 0
  · by_cases h₂ : v.2.1 = 0
    · have h₃ : v.2.2 ≠ 0 := fun he => hv (Prod.ext h₁ (Prod.ext h₂ he))
      positivity
    · positivity
  · positivity

variable (a k : M (X b) → ℝ)

def form (p : M (X b)) : Form W :=
  pull (diag (a p) (k p)) (mfderiv J I Prod.fst p) +
  pull (ContinuousLinearMap.mul ℝ ℝ) (mfderiv J 𝓘(ℝ) time p)

theorem form_eval (p : M (X b)) (v w : W) : form a k p v w =
    diag (a p) (k p) v.1 w.1 + (show ℝ from mfderiv J 𝓘(ℝ) time p v) *
      (show ℝ from mfderiv J 𝓘(ℝ) time p w) := by
  unfold form Cylinder.J I
  rw [mfderiv_fst]; rfl

theorem form_symm (p : M (X b)) (v w : W) : form a k p v w = form a k p w v := by
  rw [form_eval,form_eval,diag_symm,mul_comm]

theorem form_pos (hp : ∀ p, 0 < a p ∧ 0 < k p) (p : M (X b)) (v : W) (hv : v ≠ 0) :
    0 < form a k p v v := by
  rw [form_eval]
  by_cases h : v.1 = 0
  · rw [h,show diag (a p) (k p) 0 0 = 0 by simp,zero_add,dt_eq]
    apply mul_self_pos.mpr
    intro he
    have hin := (isImmersionOfComplement_subtypeVal_Icc (n := 1)).mfderiv_injective one_ne_zero p.2
    exact hv (Prod.ext h (hin (he.trans (map_zero _).symm)))
  · exact add_pos_of_pos_of_nonneg (diag_pos (hp p) _ h) (mul_self_nonneg _)

theorem diag_smooth (hs : ContMDiff J 𝓘(ℝ) ∞ a ∧ ContMDiff J 𝓘(ℝ) ∞ k) :
    ContMDiff J 𝓘(ℝ,Form V) ∞ (fun p => diag (a p) (k p)) := by
  have hc (L : Form V) : ContMDiff J 𝓘(ℝ,Form V) ∞ (fun _ : M (X b) => L) := contMDiff_const
  unfold diag
  exact (((hc _).add (hs.1.smul (hc _))).add (hs.2.smul (hc _)))

theorem form_smooth (hs : ContMDiff J 𝓘(ℝ) ∞ a ∧ ContMDiff J 𝓘(ℝ) ∞ k) :
    SmoothForm J (form a k) := by
  apply SmoothForm.add
  · apply pull_smooth Prod.fst contMDiff_fst _ (diag_smooth _ _ hs)
    intro y x h v w
    obtain ⟨s,he⟩ := tangent_sign h
    rw [he,diag_rot]
  · apply pull_smooth time smooth_time _ contMDiff_const
    intro y x _ v w
    unfold tangentCoordChange
    rw [TangentBundle.coordChange_model_space]
    rfl

theorem slice_smooth (hs : ContMDiff J 𝓘(ℝ) ∞ a ∧ ContMDiff J 𝓘(ℝ) ∞ k) (t : Seg) :
    SmoothForm I (fun y => diag (a (y,t)) (k (y,t))) := by
  intro p
  refine (((diag_smooth a k hs).comp (smooth_face t)) p).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt V p).open_source.mem_nhds (mem_chart_source V p)] with y hy
  have hx : (chartAt V p).symm (chartAt V p y) ∈ (chartAt V y).source := by
    rw [(chartAt V p).left_inv hy]; exact mem_chart_source V y
  obtain ⟨s,he⟩ := jacobian (chart_mem_atlas V p) (chart_mem_atlas V y)
    ((chartAt V p).map_source hy) hx
  have hc : tangentCoordChange I p y y = A s := by
    change fderivWithin ℝ (chartAt V y ∘ (chartAt V p).symm) (range id) (chartAt V p y) = _
    rwa [range_id,fderivWithin_univ]
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  rw [eval,hc,diag_rot]; rfl

theorem dt_incl (y : X b) (t : Seg) (v : TangentSpace I y) :
    mfderiv J 𝓘(ℝ) time (y,t) (incl y t v) = (0 : ℝ) := by
  rw [incl_eq,dt_eq]
  exact map_zero (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Seg → ℝ) t)

def realize (hp : ∀ p, 0 < a p ∧ 0 < k p) (hs : ContMDiff J 𝓘(ℝ) ∞ a ∧ ContMDiff J 𝓘(ℝ) ∞ k) :
    Geometry (X b) where
  body := metric (form a k) (form_symm a k) (form_pos a k hp) (form_smooth a k hs)
  slice t := metric (fun y => diag (a (y,t)) (k (y,t))) (fun _ => diag_symm _ _)
    (fun y => diag_pos (hp (y,t))) (slice_smooth a k hs t)
  a := a
  k := k
  positive := hp
  smooth := hs
  induced := by
    intro y t v w
    change diag (a (y,t)) (k (y,t)) v w = form a k (y,t) (incl y t v) (incl y t w)
    erw [form_eval,dt_incl,zero_mul,add_zero,incl_eq,incl_eq]
  chart := by
    intro c hc u hu t v w
    obtain ⟨s,he⟩ := chart_sign hc hu
    rw [he]
    exact diag_rot _ _ s v w
  orthogonal := by
    intro y t v
    change form a k (y,t) (vertical y t) (incl y t v) = 0
    erw [form_eval,dt_incl,mul_zero,vertical_eq]; simp
  unit := by
    intro y t
    change form a k (y,t) (vertical y t) (vertical y t) = 1
    erw [form_eval,dt_vertical,vertical_eq]; simp
    exact one_mul (1 : ℝ)

theorem coefficient (b : Bool) (g : Edge → ℝ → ℝ → ℝ)
    (hs : ∀ e, ContDiff ℝ ∞ (Function.uncurry (g e)))
    (hp : ∀ e t, Function.Periodic (g e t) (2*π))
    (hr : ∀ e t j θ, g e t (angle j - θ) = g e t θ) :
    ∃ u : M (X b) → ℝ, ContMDiff J 𝓘(ℝ) ∞ u ∧
      ∀ e v (t : Seg), u (q b e v,t) = g e t.val v.2.1 := by
  let f (e : Edge) : Wave := fun y θ _ => g e y.1 θ
  have hf (e : Edge) : Regular (f e) :=
    (hs e).comp (contDiff_fst.fst.prodMk contDiff_snd.fst)
  have ht (e : Edge) : Toric (f e) := fun t _ _ he =>
    periodic_eq (hp e t) (congrArg (fun x : Torus => x.2.1) he)
  obtain ⟨U,hU,hu⟩ := descend (b := b) (D := univ) hf ht (fun e t _ v => hr e t _ v.2.1)
  exact ⟨fun p => U (p.1,time p),hU.comp (contMDiff_fst.prodMk smooth_time),
    fun e v t => hu e t.val trivial v⟩

def Matches (G : Geometry (X b)) := ∀ e v (t : Seg),
  G.a (q b e v,t) = e.gθ t.val v.2.1 ∧ G.k (q b e v,t) = e.gz t.val v.2.1

theorem realized (b : Bool) : ∃ G : Geometry (X b), Matches G := by
  obtain ⟨a,ha,ea⟩ := coefficient b Edge.gθ (fun e => e.smooth_metric.1)
    (fun e t θ => by simp [Edge.gθ,h,cos_periodic θ])
    (fun e t j θ => by cases j <;> simp [angle,Edge.gθ,show π-θ = -θ+π by ring])
  obtain ⟨k,hk,ek⟩ := coefficient b Edge.gz (fun e => e.smooth_metric.2)
    (fun e t θ => by simp [Edge.gz,h,cos_periodic θ])
    (fun e t j θ => by cases j <;> simp [angle,Edge.gz,show π-θ = -θ+π by ring])
  have hp (p : M (X b)) : 0 < a p ∧ 0 < k p := by
    obtain ⟨y,t⟩ := p
    obtain ⟨e,v,rfl⟩ := onto y
    rw [ea,ek]
    exact ⟨(e.metric _ _).1,(e.metric _ _).2.1⟩
  exact ⟨realize a k hp ⟨ha,hk⟩,fun e v t => ⟨ea e v t,ek e v t⟩⟩

end Steklov.Orbit
