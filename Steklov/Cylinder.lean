module

public import Steklov.Atlas
public import Steklov.Tensor

/-! The geometric setting for the spectral problem: a slab over a closed
three-manifold Y. Time is the physical coordinate on the interval, even
in its orientation-reversing chart. -/

@[expose] public noncomputable section
open Real Set Topology Bundle Module
open scoped Manifold ContDiff Fact.Manifold
namespace Steklov.Cylinder
open Orbit (V)

instance : Fact ((0 : ℝ) < π) := ⟨pi_pos⟩
abbrev Seg := ↥(Icc (0 : ℝ) π)
abbrev End := ↥ends
abbrev M (Y : Type) := Y × Seg
abbrev Face (Y : Type) := Y × End
abbrev W := V × EuclideanSpace ℝ (Fin 1)
abbrev I := 𝓘(ℝ,V)
abbrev J := I.prod (𝓡∂ 1)

def endpoint (t : End) : Seg := ⟨t.val,by
  rcases t.property with h | h
  · rw [h]; exact ⟨le_rfl,pi_pos.le⟩
  · rw [show t.val = π from h]; exact ⟨pi_pos.le,le_rfl⟩⟩

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace V Y]

def includeFace (a : Face Y) : M Y := (a.1,endpoint a.2)

theorem bijective_faces : BijOn (includeFace (Y := Y)) univ (J.boundary (M Y)) := by
  rw [boundary_product]
  refine ⟨fun a _ => ⟨trivial,?_⟩,?_,?_⟩
  · rcases a.2.property with h | h
    · exact .inl (Subtype.ext h)
    · exact .inr (Subtype.ext h)
  · rintro ⟨x,t⟩ _ ⟨y,s⟩ _ h
    exact Prod.ext (congrArg (fun z : M Y => z.1) h)
      (Subtype.ext (congrArg (fun z : M Y => z.2.val) h))
  · rintro ⟨x,t⟩ ⟨_,h⟩
    change t = ⊥ ∨ t = ⊤ at h
    rcases h with rfl | rfl
    · exact ⟨(x,⟨0,.inl rfl⟩),trivial,rfl⟩
    · exact ⟨(x,⟨π,.inr rfl⟩),trivial,rfl⟩

theorem every_component (p : M Y) : (connectedComponent p ∩ J.boundary (M Y)).Nonempty := by
  refine ⟨(p.1,⊥),?_,?_⟩
  · have : PreconnectedSpace Seg := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
    have h := isPreconnected_range (continuous_const (y := p.1) |>.prodMk
      (continuous_id (X := Seg)))
    exact h.subset_connectedComponent (mem_range_self p.2) (mem_range_self ⊥)
  · rw [boundary_product]; exact ⟨trivial,.inl rfl⟩

theorem dimension : finrank ℝ W = 4 := by
  simp [W,V,finrank_prod]

def time (p : M Y) := p.2.val
def face (t : Seg) (y : Y) : M Y := (y,t)

theorem smooth_time : ContMDiff J 𝓘(ℝ) ∞ (time (Y := Y)) :=
  contMDiff_subtypeVal_Icc.comp contMDiff_snd

theorem smooth_face (t : Seg) : ContMDiff I J ∞ (face (Y := Y) t) :=
  contMDiff_id.prodMk contMDiff_const

def incl (y : Y) (t : Seg) := mfderiv I J (face t) y
def vertical (y : Y) (t : Seg) : TangentSpace J (y,t) :=
  mfderiv (𝓡∂ 1) J (fun r : Seg => (y,r)) t 1

def side (t : End) : ℝ := if t.val = 0 then -1 else 1
def normal (y : Y) (t : End) : TangentSpace J (y,endpoint t) :=
  side t • vertical y (endpoint t)

theorem incl_eq (y : Y) (t : Seg) (v : TangentSpace I y) :
    incl y t v = ((v,0) : W) := by
  unfold incl face
  rw [mfderiv_prod_left]
  rfl

theorem vertical_eq (y : Y) (t : Seg) :
    vertical y t = ((0,(1 : TangentSpace (𝓡∂ 1) t)) : W) := by
  rw [vertical,mfderiv_prod_right]
  rfl

theorem dt_eq (p : M Y) (v : W) : mfderiv J 𝓘(ℝ) time p v =
    mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Seg → ℝ) p.2 v.2 := by
  change mfderiv J 𝓘(ℝ) (Subtype.val ∘ Prod.snd) p v = _
  rw [mfderiv_comp _ (I' := 𝓡∂ 1) (contMDiff_subtypeVal_Icc (n := 1) _ |>.mdifferentiableAt
    one_ne_zero) mdifferentiableAt_snd, mfderiv_snd]
  rfl

theorem dt_vertical (y : Y) (t : Seg) : mfderiv J 𝓘(ℝ) time (y,t) (vertical y t) = 1 := by
  rw [vertical_eq,dt_eq]
  exact mfderiv_subtypeVal_Icc_one _

theorem side_sq (t : End) : side t * side t = 1 := by unfold side; split <;> norm_num

theorem dt_normal (y : Y) (t : End) :
    mfderiv J 𝓘(ℝ) time (y,endpoint t) (normal y t) = if t.val = 0 then (-1 : ℝ) else 1 := by
  rw [normal,map_smul,dt_vertical]
  exact mul_one (side t)

variable [IsManifold I ∞ Y]

abbrev BodyMetric (Y : Type) [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold I ∞ Y] :=
  ContMDiffRiemannianMetric J ∞ W (TangentSpace J : M Y → Type)

abbrev SliceMetric (Y : Type) [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold I ∞ Y] :=
  ContMDiffRiemannianMetric I ∞ V (TangentSpace I : Y → Type)

/-- Orthogonal coordinates, with no condition of separation of variables.
The slice tensor must be exactly the pullback by the slice inclusion.
The last two identities give orthogonality and unit speed in time. -/
structure Geometry (Y : Type) [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold I ∞ Y] where
  body : BodyMetric Y
  slice : Seg → SliceMetric Y
  a : M Y → ℝ
  k : M Y → ℝ
  positive : ∀ p, 0 < a p ∧ 0 < k p
  smooth : ContMDiff J 𝓘(ℝ) ∞ a ∧ ContMDiff J 𝓘(ℝ) ∞ k
  induced : ∀ y t v w, (slice t).inner y v w =
    body.inner (y,t) (incl y t v) (incl y t w)
  chart : ∀ c ∈ atlas V Y, ∀ u ∈ c.target, ∀ (t : Seg) (v w : V),
    (slice t).inner (c.symm u) (mfderiv I I c.symm u v) (mfderiv I I c.symm u w) =
    v.1*w.1 + a (c.symm u,t)*(v.2.1*w.2.1) + k (c.symm u,t)*(v.2.2*w.2.2)
  orthogonal : ∀ y t v, body.inner (y,t) (vertical y t) (incl y t v) = 0
  unit : ∀ y t, body.inner (y,t) (vertical y t) (vertical y t) = 1

theorem Geometry.unit_normal (G : Geometry Y) (y : Y) (t : End) :
    G.body.inner (y,endpoint t) (normal y t) (normal y t) = 1 ∧
    ∀ v, G.body.inner (y,endpoint t) (normal y t) (incl y (endpoint t) v) = 0 := by
  unfold normal
  constructor
  · rw [map_smul,map_smul]
    change side t * (side t * G.body.inner _ _ _) = 1
    rw [G.unit,mul_one,side_sq]
  · intro v
    rw [map_smul]
    change side t * G.body.inner _ _ _ = 0
    rw [G.orthogonal,mul_zero]

end Steklov.Cylinder
