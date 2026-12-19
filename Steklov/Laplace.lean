module

public import Steklov.Realize
public import Steklov.Spectra

/-! Evaluate both Laplacians in any lifted chart. Only the tangential
fluxes enter the intrinsic problem. For Steklov, extend the equation from
the open cylinder to the closed interval by continuity, not by assumption. -/

@[expose] public noncomputable section
open Real Set Filter Topology
open scoped ContDiff Manifold
namespace Steklov.Orbit
open Cylinder
variable {b : Bool} {G : Geometry (X b)} {e : Edge} {f : Wave}

theorem laplace_cont (p : Problem) (e : Edge) (hf : Regular f) (x θ z : ℝ) :
    Continuous (fun t => laplacian p e f t x θ z) := by
  have ht := smooth_t (hf.base θ z) x
  have hx : Joint (fun t s => f (t,s) θ z) := hf.base θ z
  have hy : Joint (fun t s => f (t,x) s z) := hf.eval (contDiff_fst.prodMk contDiff_const)
    contDiff_snd contDiff_const
  have hz : Joint (fun t => f (t,x) θ) := hf.eval (contDiff_fst.prodMk contDiff_const)
    contDiff_const contDiff_snd
  have hc : Continuous e.drift := (continuous_const.mul e.smooth_H.d.diff.continuous).div
    e.smooth_H.diff.continuous (fun t => (e.H_pos t).ne')
  have hk : Continuous (fun t => (e.gz t θ)⁻¹) :=
    (Joint.left e.smooth_metric.2 θ).diff.continuous.inv₀ (fun t => (e.metric t θ).2.1.ne')
  simp only [laplace_expand hf,timeOp,xOp,thetaOp,zOp]
  exact (((continuous_const.mul (ht.d.d.diff.continuous.add (hc.mul ht.d.diff.continuous))).add
    (hx.dy.dy.left x).diff.continuous).add (e.smooth_a.diff.continuous.mul
      ((continuous_const.mul (hy.dy.dy.left θ).diff.continuous).add
        (continuous_const.mul (hy.dy.left θ).diff.continuous))) |>.add
    (hk.mul (hz.dy.dy.left z).diff.continuous)).neg

theorem close_interior {σ : ℝ} (hf : Regular f)
    (he : ∀ t ∈ Ioo 0 π, ∀ x θ z, laplacian (.steklov σ) e f t x θ z = 0)
    (t : ℝ) (ht : t ∈ Icc 0 π) (x θ z : ℝ) : laplacian (.steklov σ) e f t x θ z = 0 := by
  have h : EqOn (fun s => laplacian (.steklov σ) e f s x θ z) (fun _ => 0) (Ioo 0 π) :=
    fun {s} hs => he s hs x θ z
  rw [← closure_Ioo pi_pos.ne] at ht
  exact h.closure (laplace_cont _ _ hf x θ z) continuous_const ht

theorem vol_eq (hg : Matches G) (e : Edge) (v : V) (t : Seg) :
    G.vol (q b e v,t) = density e t.val v.2.1 := by
  rw [Geometry.vol,(hg e v t).1,(hg e v t).2]; rfl

theorem spatial_eq (hg : Matches G) {u : X b → ℝ} {t : Seg}
    (hu : ∀ v, u (q b e v) = val f t.val v) (x θ z : ℝ) :
    G.spatial u (q b e) t (x,θ,z) =
      flux (fun _ => density e t θ) (fun s => f (t,s) θ z) x +
      flux (fun s => density e t s * (e.gθ t s)⁻¹) (fun s => f (t,x) s z) θ +
      flux (fun _ => density e t θ * (e.gz t θ)⁻¹) (f (t,x) θ) z := by
  simp only [Geometry.spatial,Function.comp_def,hu,vol_eq hg,val,
    fun v => (hg e v t).1,fun v => (hg e v t).2]

theorem intrinsic_eq (hg : Matches G) {u : X b → ℝ} {t : Seg}
    (hu : ∀ v, u (q b e v) = val f t.val v) (μ x θ z : ℝ) :
    G.intrinsic u (q b e) t (x,θ,z) = laplacian (.boundary μ) e f t.val x θ z := by
  rw [Geometry.intrinsic,spatial_eq hg hu,vol_eq hg]
  simp only [laplacian,Problem.normal,zero_mul,zero_add]

theorem interior_eq (hg : Matches G) {u : M (X b) → ℝ}
    (hu : ∀ (t : Seg) v, u (q b e v,t) = val f t.val v) {t : Seg}
    (ht : t.val ∈ Ioo 0 π) (σ x θ z : ℝ) :
    G.laplace u (q b e) t (x,θ,z) = laplacian (.steklov σ) e f t.val x θ z := by
  let line (s : ℝ) := (q b e (x,θ,z),projIcc 0 π pi_pos.le s)
  have hw : G.vol ∘ line =ᶠ[𝓝 t.val] fun s => density e s θ := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    dsimp only [Function.comp_apply,line]
    rw [projIcc_of_mem pi_pos.le (Ioo_subset_Icc_self hs)]
    exact vol_eq hg _ _ _
  have hf : u ∘ line =ᶠ[𝓝 t.val] fun s => f (s,x) θ z := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    dsimp only [Function.comp_apply,line]
    rw [projIcc_of_mem pi_pos.le (Ioo_subset_Icc_self hs)]
    exact hu _ _
  have he : flux (G.vol ∘ line) (u ∘ line) t.val =
      flux (fun s => density e s θ) (fun s => f (s,x) θ z) t.val :=
    (hw.mul hf.deriv).deriv_eq
  simp only [Geometry.laplace,spatial_eq hg (u := fun y => u (y,t)) (hu t),vol_eq hg,
    laplacian,Problem.normal,one_mul,add_assoc]
  rw [he]

end Steklov.Orbit
