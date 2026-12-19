module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-! Assemble actual smooth Riemannian metrics on tangent bundles from
forms in the preferred charts. All coordinate changes here act on vectors. -/

@[expose] public noncomputable section
open Set Topology Filter Bundle Bornology
open scoped Manifold ContDiff
namespace Steklov.Tensor

abbrev Form (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E →L[ℝ] ℝ

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H K : Type} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {M N : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]

def pull (g : Form F) (L : E →L[ℝ] F) : Form E := (L.precomp ℝ).comp (g.comp L)

theorem eval (g : Form F) (L : E →L[ℝ] F) (v w : E) : pull g L v w = g (L v) (L w) := rfl

theorem bounded [FiniteDimensional ℝ E] [Nontrivial E] (g : Form E)
    (hp : ∀ v, v ≠ 0 → 0 < g v v) : IsVonNBounded ℝ {v | g v v < 1} := by
  obtain ⟨w,hw,hm⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) (g.continuous.clm_apply continuous_id).continuousOn
  have hw' : 0 < g w w := hp w (by intro he; simp [he] at hw)
  refine (NormedSpace.isVonNBounded_iff' ℝ).mpr ⟨√(1 / g w w),fun v hv => ?_⟩
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ hw']
  by_cases h : v = 0
  · simp [h]
  have hn := norm_pos_iff.mpr h
  have hs : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 := by
    simp [norm_smul, inv_mul_cancel₀ hn.ne']
  have he : g w w ≤ g (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) := hm hs
  rw [map_smul,map_smul] at he
  change g w w ≤ ‖v‖⁻¹ * (‖v‖⁻¹ * g v v) at he
  apply le_trans _ (show g v v < 1 from hv).le
  field_simp at he
  linarith

def SmoothForm (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] (g : M → Form E) :=
  ∀ p, ContMDiffAt I 𝓘(ℝ,Form E) ∞ (fun y => pull (g y) (tangentCoordChange I p y y)) p

theorem SmoothForm.add {g k : M → Form E} (hg : SmoothForm I g) (hk : SmoothForm I k) :
    SmoothForm I (fun y => g y + k y) := fun p => (hg p).add (hk p)

set_option backward.isDefEq.respectTransparency false in
theorem pull_smooth (f : M → N) (hf : ContMDiff I J ∞ f) (g : M → Form F)
    (hg : ContMDiff I 𝓘(ℝ,Form F) ∞ g)
    (hi : ∀ y x, f y ∈ (chartAt K x).source → ∀ v w,
      g y (tangentCoordChange J (f y) x (f y) v) (tangentCoordChange J (f y) x (f y) w) =
        g y v w) : SmoothForm I (fun y => pull (g y) (mfderiv I J f y)) := by
  intro p
  have hd := (hf p).mfderiv_const (m := ∞) (by simp)
  refine ((hd.clm_precomp (F₃ := ℝ)).clm_comp ((hg p).clm_comp hd)).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt H p).open_source.mem_nhds (mem_chart_source H p),
    (hf p).continuousAt ((chartAt K (f p)).open_source.mem_nhds (mem_chart_source K (f p)))]
    with y hy hx
  rw [inTangentCoordinates_eq _ _ _ hy hx]
  ext v w
  exact (hi y (f p) hx (mfderiv I J f y (tangentCoordChange I p y y v))
    (mfderiv I J f y (tangentCoordChange I p y y w))).symm

set_option backward.isDefEq.respectTransparency false in
def metric [FiniteDimensional ℝ E] [Nontrivial E] (g : M → Form E)
    (hs : ∀ p v w, g p v w = g p w v) (hp : ∀ p v, v ≠ 0 → 0 < g p v v)
    (hd : SmoothForm I g) : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type) where
  inner p := g p
  symm := hs
  pos := hp
  isVonNBounded p := bounded (E := E) (g p) (hp p)
  contMDiff := by
    intro p
    rw [contMDiffAt_section_iff]
    refine (hd p).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt H p).open_source.mem_nhds (mem_chart_source H p)] with y hy
    have h : y ∈ (trivializationAt E (TangentSpace I) p).baseSet := hy
    ext v w
    rw [hom_trivializationAt_apply]
    dsimp only
    rw [inCoordinates_apply_eq₂ h h (Set.mem_univ _)]
    simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
      LinearMap.id_apply]
    rw [← Trivialization.symmL_apply (R := ℝ) _ h, ← Trivialization.symmL_apply (R := ℝ) _ h,
      TangentBundle.symmL_trivializationAt_eq_core hy]
    rfl

end Steklov.Tensor
