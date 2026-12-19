module

public import Steklov.Box
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Green's identity on the rectangle. Each summand of the divergence has
integral zero along its own coordinate lines. Their sum is nonnegative, so
it must vanish pointwise, including on the faces of the rectangle. -/

@[expose] public noncomputable section
open Real Set MeasureTheory
open scoped ContDiff
namespace Steklov.Green

abbrev P := TX × ℝ × ℝ
def cell : Set P := (Icc 0 π ×ˢ arc) ×ˢ arc ×ˢ arc

section
variable {A B : Type} [MeasureSpace A] [MeasureSpace B]
  [SFinite (volume : Measure A)] [SFinite (volume : Measure B)]
  {S : Set A} {T : Set B} {f : A × B → ℝ}

private theorem rows (hf : IntegrableOn f (S ×ˢ T)) (h : ∀ x, (∫ y in T, f (x,y)) = 0) :
    (∫ p in S ×ˢ T, f p) = 0 := by
  rw [Measure.volume_eq_prod A B,setIntegral_prod f hf]
  exact setIntegral_eq_zero_of_forall_eq_zero fun x _ => h x

private theorem cols (hf : IntegrableOn f (S ×ˢ T)) (h : ∀ y, (∫ x in S, f (x,y)) = 0) :
    (∫ p in S ×ˢ T, f p) = 0 := by
  unfold IntegrableOn at hf
  rw [Measure.volume_eq_prod A B,← Measure.prod_restrict] at hf ⊢
  rw [integral_prod_symm f hf]
  exact setIntegral_eq_zero_of_forall_eq_zero fun y _ => h y

end

theorem conservation {T X A Z : P → ℝ} (ct : Continuous T) (cx : Continuous X)
    (ca : Continuous A) (cz : Continuous Z)
    (ht : ∀ x θ z, (∫ t in Icc 0 π, T ((t,x),θ,z)) = 0)
    (hx : ∀ t θ z, (∫ x in arc, X ((t,x),θ,z)) = 0)
    (ha : ∀ t x z, (∫ θ in arc, A ((t,x),θ,z)) = 0)
    (hz : ∀ t x θ, (∫ z in arc, Z ((t,x),θ,z)) = 0)
    (h : ∀ p ∈ cell, 0 ≤ T p + X p + A p + Z p) :
    ∀ p ∈ cell, T p + X p + A p + Z p = 0 := by
  have ar : IsCompact arc := isCompact_Icc
  have left : IsCompact (Icc (0 : ℝ) π ×ˢ arc) := isCompact_Icc.prod ar
  have right := ar.prod ar
  have hc : IsCompact cell := left.prod right
  have int {f : P → ℝ} (cf : Continuous f) := cf.continuousOn.integrableOn_compact
    (μ := volume) hc
  have it : (∫ p in cell, T p) = 0 := cols (int ct) fun y => cols
    ((ct.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact left)
    (fun x => ht x y.1 y.2)
  have ix : (∫ p in cell, X p) = 0 := cols (int cx) fun y => rows
    ((cx.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact left)
    (fun t => hx t y.1 y.2)
  have ia : (∫ p in cell, A p) = 0 := rows (int ca) fun y => cols
    ((ca.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact right)
    (fun z => ha y.1 y.2 z)
  have iz : (∫ p in cell, Z p) = 0 := rows (int cz) fun y => rows
    ((cz.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact right)
    (fun θ => hz y.1 y.2 θ)
  let F := T + X + A + Z
  have cf : Continuous F := ((ct.add cx).add ca).add cz
  have ie : (∫ p in cell, F p) = 0 := by
    unfold F
    rw [integral_add' (int ((ct.add cx).add ca)) (int cz),integral_add' (int (ct.add cx)) (int ca),
      integral_add' (int ct) (int cx),it,ix,ia,iz]; norm_num
  have hn : 0 ≤ᵐ[volume.restrict cell] F := (ae_restrict_mem hc.measurableSet).mono h
  have eq := (integral_eq_zero_iff_of_nonneg_ae hn (int cf)).mp ie
  have hd : cell ⊆ closure (interior cell) := by
    simp only [cell,arc,interior_prod_eq,closure_prod_eq,closure_interior_Icc pi_pos.ne,
      closure_interior_Icc two_pi_pos.ne,Subset.rfl]
  exact fun _ hp => Measure.eqOn_of_ae_eq eq cf.continuousOn continuousOn_const hd hp

def flow (w u : ℝ → ℝ) := deriv (fun s => u s * (w s * deriv u s))

theorem flow_cont {w u : P → ℝ → ℝ} {v : P → ℝ}
    (hw : ContDiff ℝ ∞ (Function.uncurry w)) (hu : ContDiff ℝ ∞ (Function.uncurry u))
    (hv : Continuous v) : Continuous (fun p => flow (w p) (u p) (v p)) :=
  (smooth_partial (f := fun p s => u p s * (w p s * deriv (u p) s))
    (hu.mul (hw.mul (smooth_partial hu)))).continuous.comp (continuous_id.prodMk hv)

variable {w u : ℝ → ℝ}

theorem expand (hw : Smooth w) (hu : Smooth u) (x : ℝ) :
    flow w u x = u x * flux w u x + w x * deriv u x ^ 2 := by
  have hp : Smooth (fun s => w s * deriv u s) := ContDiff.mul hw hu.d
  rw [flow,((hu.has x).fun_mul (hp.has x)).deriv,flux]; ring

theorem cancel (hw : Smooth w) (hu : Smooth u) {b : ℝ} (hb : 0 ≤ b)
    (he : u b * (w b * deriv u b) = u 0 * (w 0 * deriv u 0)) : (∫ s in Icc 0 b, flow w u s) = 0 := by
  have hp : Smooth (fun s => u s * (w s * deriv u s)) := ContDiff.mul hu (ContDiff.mul hw hu.d)
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hb,flow,
    intervalIntegral.integral_deriv_eq_sub (fun s _ => hp.diff s)
      (hp.d.diff.continuous.intervalIntegrable _ _),he,sub_self]

theorem circle (hw : Smooth w) (hu : Smooth u) (h : Function.Periodic u (2*π))
    (he : w (2*π) = w 0) : (∫ s in arc, flow w u s) = 0 :=
  cancel hw hu two_pi_pos.le (by rw [h.eq,(per_d h).eq,he])

end Steklov.Green
