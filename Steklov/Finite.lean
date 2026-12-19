module

public import Steklov.Estimates

/-! Evaluation on a sufficiently fine finite set on the two ends is
injective: a nonzero solution can be normalized to be at least one at a
boundary point, while each of three short steps changes it by at most 1/4. -/

@[expose] public noncomputable section
open Real Set
namespace Steklov

private theorem mesh {B : ℝ} (hB : 0 < B) :
    ∃ S : Finset ℝ, ∀ x ∈ arc, ∃ y ∈ S, x-y ∈ stepRange ∧ B*(x-y) ≤ 1/4 := by
  let ε := min (1/4 : ℝ) ((1/4)/B)
  have hε : 0 < ε := by unfold ε; positivity
  have ha : IsCompact arc := isCompact_Icc
  have cov : arc ⊆ ⋃ y : ℝ, Ioo y (y+ε) := by
    intro x _
    exact mem_iUnion.mpr ⟨x-ε/2, by constructor <;> linarith⟩
  obtain ⟨S,hS⟩ := ha.elim_finite_subcover (fun y => Ioo y (y+ε)) (fun _ => isOpen_Ioo) cov
  refine ⟨S,fun x hx => ?_⟩
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hS hx)
  have h := le_min_iff.mp (show x-y ≤ ε by linarith [hxy.2])
  exact ⟨y,hy,⟨sub_nonneg.mpr hxy.1.le,h.1⟩,by rw [mul_comm]; exact (le_div_iff₀ hB).mp h.2⟩

theorem finite_metric (p : Problem) (e : Edge) : FiniteDimensional ℝ (metricSpace p e) := by
  obtain ⟨C,hC,est⟩ := tangential_bounds p e
  obtain ⟨S,hS⟩ := mesh (mul_pos hC (p.k_pos 0))
  let : Fintype ends := ((finite_singleton π).insert 0).fintype
  let sample : metricSpace p e →ₗ[ℝ] (ends × S × S × S → ℝ) :=
    { toFun u y := u.val ⟨(y.1.val, y.2.1.val), p.has_ends y.1.property⟩ y.2.2.1.val y.2.2.2.val
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  apply FiniteDimensional.of_injective sample
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨_,⟨f,hf,rfl⟩⟩ hzero
  apply Subtype.ext
  change restrictWave p f = 0
  by_contra hn
  obtain ⟨c,t,ht,x,hx,θ,hθ,z,hz,top,hu⟩ := hf.normalize hn
  obtain ⟨X,hX,dx,bx⟩ := hS x hx
  obtain ⟨A,hA,da,ba⟩ := hS θ hθ
  obtain ⟨Z,hZ,dz,bz⟩ := hS z hz
  have hs : f (t,X) A Z = 0 := congrFun hzero (⟨t,ht⟩,⟨X,hX⟩,⟨A,hA⟩,⟨Z,hZ⟩)
  let g := c • f
  have he : g (t,X) A Z = 0 := by simp [g, hs]
  have hb : Bounded p g ceiling := fun s h x θ z =>
    (hu s h x θ z).trans (le_mul_of_one_le_right ceiling_pos.le (p.k_ge s))
  have step (i) := est g (hf.scale c) hb i t (p.has_ends ht)
  have sx := step .x X A Z (x-X) dx
  have sa := step .angle x A Z (θ-A) da
  have sz := step .z x θ Z (z-Z) dz
  simp only [Axis.inc, add_sub_cancel, p.k_ends t ht] at sx sa sz
  change 1 ≤ g (t,x) θ z at top
  linarith only [he,top,sx,sa,sz,bx,ba,bz]

theorem finite_covers (p : Problem) : FiniteCovers p := by
  intro e
  have := finite_metric p e
  exact ((gauge p e).ofSubmodules _ _ (gauge_cover p e)).finiteDimensional

end Steklov
