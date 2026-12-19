module

public import Steklov.Cylinder
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Smoothness on a manifold with boundary means smoothness in open
neighborhoods locally across the boundary. No common extension of all
charts, periodic lift, or equation outside the interior is postulated. -/

@[expose] public noncomputable section
open Real Set Topology Filter
open scoped Manifold ContDiff
namespace Steklov.Cylinder

abbrev OpenModel := I.prod 𝓘(ℝ)
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace Orbit.V Y]

def embed (p : M Y) : Y × ℝ := (p.1,time p)

def SmoothUpTo (u : M Y → ℝ) := ∀ p : M Y, ∃ O ∈ 𝓝 (embed p), ∃ g : Y × ℝ → ℝ,
  ContMDiffOn OpenModel 𝓘(ℝ) ∞ g O ∧ ∀ q, embed q ∈ O → g (embed q) = u q

theorem restrict_smooth {U : Y × ℝ → ℝ} (hU : ContMDiff OpenModel 𝓘(ℝ) ∞ U) :
    SmoothUpTo (U ∘ embed) ∧ ContMDiff J 𝓘(ℝ) ∞ (U ∘ embed) :=
  ⟨fun _ => ⟨univ,univ_mem,U,hU.contMDiffOn,fun _ _ => rfl⟩,
    hU.comp (contMDiff_fst.prodMk smooth_time)⟩

/-- On the slab prescribe the given singleton; off it there is no constraint.
A partition of unity on the boundaryless ambient manifold glues the extensions. -/
theorem extend [IsManifold I ∞ Y] [T2Space Y] [CompactSpace Y] {u : M Y → ℝ} (h : SmoothUpTo u) :
    ∃ U : Y × ℝ → ℝ, ContMDiff OpenModel 𝓘(ℝ) ∞ U ∧ U ∘ embed = u := by
  let S (z : Y × ℝ) := {r : ℝ | ∀ p, embed p = z → r = u p}
  have hc (z) : Convex ℝ (S z) := by
    intro r hr s hs a b _ _ he p hp
    rw [hr p hp,hs p hp,← add_smul,he,one_smul]
  have hl (z) : ∃ O ∈ 𝓝 z, ∃ g : Y × ℝ → ℝ,
      ContMDiffOn OpenModel 𝓘(ℝ) ∞ g O ∧ ∀ y ∈ O, g y ∈ S y := by
    by_cases hz : z.2 ∈ Icc (0:ℝ) π
    · obtain ⟨O,ho,g,hg,he⟩ := h (z.1,⟨z.2,hz⟩)
      refine ⟨O,ho,g,hg,?_⟩
      rintro _ hy p rfl
      exact he p hy
    · have hc' : IsClosed {p : Y × ℝ | p.2 ∈ Icc (0:ℝ) π} := isClosed_Icc.preimage continuous_snd
      exact ⟨_,hc'.isOpen_compl.mem_nhds hz,fun _ => 0,contMDiffOn_const,
        by rintro _ hy p rfl; exact (hy p.2.property).elim⟩
  obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local OpenModel (n := ⊤) hc hl
  exact ⟨g,g.contMDiff,funext fun p => hg (embed p) p rfl⟩

theorem extend_ends {u : Face Y → ℝ}
    (h : ∀ t : End, ContMDiff I 𝓘(ℝ) ∞ (fun y => u (y,t))) :
    ∃ U : Y × ℝ → ℝ, ContMDiff OpenModel 𝓘(ℝ) ∞ U ∧ ∀ y (t : End), U (y,t.val) = u (y,t) := by
  let l : End := ⟨0,.inl rfl⟩
  let r : End := ⟨π,.inr rfl⟩
  let U (p : Y × ℝ) := u (p.1,l) + p.2 * π⁻¹ * (u (p.1,r) - u (p.1,l))
  have hl : ContMDiff OpenModel 𝓘(ℝ) ∞ (fun p : Y × ℝ => u (p.1,l)) := (h l).comp contMDiff_fst
  have hr : ContMDiff OpenModel 𝓘(ℝ) ∞ (fun p : Y × ℝ => u (p.1,r)) := (h r).comp contMDiff_fst
  have hπ : ContMDiff OpenModel 𝓘(ℝ) ∞ (fun _ : Y × ℝ => π⁻¹) := contMDiff_const
  refine ⟨U,hl.add ((contMDiff_snd.smul hπ).smul (hr.sub hl)),?_⟩
  intro y t
  rcases (show t = l ∨ t = r from t.property.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h))
    with rfl | rfl <;> simp [U,l,r,pi_pos.ne']

/-- Evaluate the manifold differential on the outward unit normal. Only
agreement with the real function on the interval is needed, even at the ends. -/
theorem normal_derivative {u : M Y → ℝ} (h : ContMDiff J 𝓘(ℝ) ∞ u) (y : Y) (t : End)
    {f : ℝ → ℝ} (hf : Smooth f) (he : ∀ r : Seg, u (y,r) = f r.val) :
    mfderiv J 𝓘(ℝ) u (y,endpoint t) (normal y t) = side t * deriv f t.val := by
  let C (r : Seg) := (y,r)
  have hc : ContMDiff (𝓡∂ 1) J ∞ C := contMDiff_const.prodMk contMDiff_id
  have hm : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ f := contMDiff_iff_contDiff.mpr hf
  have ee : u ∘ C = f ∘ Subtype.val := funext he
  have dh := congrArg (fun g : Seg → ℝ => mfderiv (𝓡∂ 1) 𝓘(ℝ) g (endpoint t) 1) ee
  rw [mfderiv_comp _ ((h _).mdifferentiableAt (by simp)) ((hc _).mdifferentiableAt (by simp)),
    mfderiv_comp _ ((hm _).mdifferentiableAt (by simp))
      ((contMDiff_subtypeVal_Icc (n := 1) _).mdifferentiableAt one_ne_zero),
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,mfderiv_subtypeVal_Icc_one,
    mfderiv_eq_fderiv] at dh
  rw [normal,map_smul]
  exact congrArg (fun z : ℝ => side t * z) dh

end Steklov.Cylinder
