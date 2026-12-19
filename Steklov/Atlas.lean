module

public import Steklov.Orbit
public import Mathlib.Geometry.Manifold.Instances.Icc

/-! Use all local inverses of the quotient maps as an atlas. The maps
between lifts are locally translations, possibly reversing two coordinates. -/

@[expose] public noncomputable section
open Real Set Topology Function Filter IsManifold
open scoped Manifold ContDiff
namespace Steklov.Orbit

abbrev Chart (b : Bool) := OpenPartialHomeomorph (X b) V

theorem lift_chart (b : Bool) (e : Edge) (u : V) :
    ∃ c : Chart b, u ∈ c.target ∧ (⇑c.symm) = q b e := by
  obtain ⟨c,hc,he⟩ := local_q b e u
  exact ⟨c.symm,hc,he.symm⟩

theorem covering {b : Bool} (x : X b) :
    ∃ c : Chart b, x ∈ c.source ∧ ∃ e, (⇑c.symm) = q b e := by
  obtain ⟨e,u,rfl⟩ := onto x
  obtain ⟨c,hc,he⟩ := lift_chart b e u
  exact ⟨c,by rw [← he]; exact c.map_target hc,e,he⟩

instance (b : Bool) : ChartedSpace V (X b) where
  atlas := {c | ∃ e, (⇑c.symm) = q b e}
  chartAt x := (covering x).choose
  mem_chart_source x := (covering x).choose_spec.1
  chart_mem_atlas x := (covering x).choose_spec.2

theorem atlas_iff {b : Bool} {c : Chart b} :
    c ∈ atlas V (X b) ↔ ∃ e, (⇑c.symm) = q b e := Iff.rfl

def A (s : Bool) : V →L[ℝ] V :=
  if s then (ContinuousLinearMap.id ℝ ℝ).prodMap (-(ContinuousLinearMap.id ℝ (ℝ × ℝ)))
  else ContinuousLinearMap.id ℝ V

theorem deck {b : Bool} {e d : Edge} {u v : V} (h : q b e u = q b d v) :
    ∃ (s : Bool) (a : V), A s u + a = v ∧ ∀ w, q b d (A s w + a) = q b e w := by
  obtain ⟨hd,hor⟩ := q_eq.mp h
  subst d
  have lift (p : V) (hp : wrap p = wrap v) (w : V) : q b e (w + (v-p)) = q b e w := by
    have hw : wrap (w + (v-p)) = wrap w + (wrap v - wrap p) := rfl
    exact q_eq.mpr ⟨rfl,.inl (by rw [hw, hp, sub_self, add_zero])⟩
  rcases hor with h | h
  · exact ⟨false,v-u,by change u + (v-u) = v; rw [add_comm,sub_add_cancel],lift u h⟩
  · let k : V := (π,angle (sign b e),0)
    have he (w : V) : A true w + k = reflect b e w := by
      change (w.1 + π, -w.2.1 + angle (sign b e), -w.2.2 + 0) = _
      simp [reflect,sub_eq_add_neg,add_comm]
    refine ⟨true,k + (v-reflect b e u),by rw [← add_assoc,he,add_comm,sub_add_cancel],?_⟩
    intro w
    rw [← add_assoc,he,lift _ h,q_reflect]

theorem transition {b : Bool} {c f : Chart b} (hc : c ∈ atlas V (X b))
    (hf : f ∈ atlas V (X b)) {u : V} (hu : u ∈ (c.symm ≫ₕ f).source) :
    ∃ (s : Bool) (a : V), (f ∘ c.symm) =ᶠ[𝓝 u] (fun w => A s w + a) := by
  obtain ⟨e,he⟩ := atlas_iff.mp hc
  obtain ⟨d,hd⟩ := atlas_iff.mp hf
  have h : q b e u = q b d (f (c.symm u)) := by
    rw [← he,← hd]
    exact (f.left_inv hu.2).symm
  obtain ⟨s,a,hv,hq⟩ := deck h
  have ht : A s u + a ∈ f.target := hv.symm ▸ f.map_source hu.2
  refine ⟨s,a,?_⟩
  filter_upwards [((A s).continuous.add continuous_const).continuousAt
    (f.open_target.mem_nhds ht)] with w hw
  change f (c.symm w) = A s w + a
  rw [he,← hq,← hd]
  exact f.right_inv hw

instance (b : Bool) : IsManifold 𝓘(ℝ,V) ∞ (X b) := by
  apply isManifold_of_contDiffOn
  intro c f hc hf u hu
  obtain ⟨s,a,he⟩ := transition hc hf (u := u) hu.1
  exact (((A s).contDiff.add (contDiff_const (c := a))).contDiffAt.congr_of_eventuallyEq
    he).contDiffWithinAt

theorem smooth_q (b : Bool) (e : Edge) : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ (q b e) := by
  intro u
  obtain ⟨c,hc,he⟩ := lift_chart b e u
  rw [← he]
  exact contMDiffAt_symm_of_mem_maximalAtlas (subset_maximalAtlas (atlas_iff.mpr ⟨e,he⟩)) hc

end Steklov.Orbit
