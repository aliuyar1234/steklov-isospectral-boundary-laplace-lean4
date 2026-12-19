module

public import Steklov.Cylinder
public import Steklov.Divergence

/-! Descent for smooth functions, including functions whose invariance is
only required on a closed set of times. Average the *extension* over the
involution before descending. Its prescribed values do not change. -/

@[expose] public noncomputable section
open Real Set Topology Filter IsManifold
open scoped Manifold ContDiff
namespace Steklov.Orbit
open Cylinder (I)

abbrev Ambient := I.prod 𝓘(ℝ)
abbrev Full (b : Bool) := X b × ℝ → ℝ
variable {b : Bool}

def lift (U : Full b) (e : Edge) : Wave := fun y θ z => U (q b e (y.2,θ,z),y.1)
def val (f : Wave) (t : ℝ) (v : V) := f (t,v.1) v.2.1 v.2.2

theorem lift_reg {U : Full b} (h : ContMDiff Ambient 𝓘(ℝ) ∞ U) (e : Edge) : Regular (lift U e) := by
  have hv : ContDiff ℝ ∞ (fun w : TX × ℝ × ℝ => (w.1.2,w.2)) :=
    contDiff_fst.snd.prodMk contDiff_snd
  have ht : ContDiff ℝ ∞ (fun w : TX × ℝ × ℝ => w.1.1) := contDiff_fst.fst
  exact contMDiff_iff_contDiff.mp (h.comp (((smooth_q b e).comp
    (contMDiff_iff_contDiff.mpr hv)).prodMk (contMDiff_iff_contDiff.mpr ht)))

theorem smooth_of_lifts {U : Full b} (h : ∀ e, Regular (lift U e)) :
    ContMDiff Ambient 𝓘(ℝ) ∞ U := by
  rintro ⟨x,t⟩
  obtain ⟨c,hc,e,he⟩ := covering x
  have hc' : ContMDiffAt I I ∞ c x := contMDiffAt_of_mem_maximalAtlas
    (subset_maximalAtlas (atlas_iff.mpr ⟨e,he⟩)) hc
  have he' : ContMDiffAt Ambient I ∞ (c ∘ Prod.fst) (x,t) := hc'.comp _ contMDiffAt_fst
  have hv : ContDiff ℝ ∞ (fun z : V × ℝ => val (lift U e) z.2 z.1) :=
    (h e).eval (contDiff_snd.prodMk contDiff_fst.fst) contDiff_fst.snd.fst contDiff_fst.snd.snd
  refine ((contMDiff_iff_contDiff.mpr hv).contMDiffAt.comp (x,t)
    (he'.prodMk_space contMDiffAt_snd)).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst (c.open_source.mem_nhds hc)] with y hy
  change U y = U (q b e (c y.1),y.2)
  rw [← he,c.left_inv (show y.1 ∈ c.source from hy)]

def Toric (f : Wave) := ∀ t u v, wrap u = wrap v → val f t u = val f t v

theorem periodic_eq {f : ℝ → ℝ} (hf : Function.Periodic f (2*π)) {u v : ℝ}
    (h : (u : Circle) = (v : Circle)) : f u = f v := by
  rw [← hf.lift_coe u,← hf.lift_coe v,h]

theorem toric {p : Problem} {e : Edge} {f : Wave} (h : MetricSol p e f) : Toric f := by
  rintro t ⟨x,θ,z⟩ ⟨y,φ,w⟩ he
  obtain ⟨hx,hθ,hz⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
  exact (periodic_eq (h.perX t θ z) hx).trans ((periodic_eq (h.perθ (t,y) z) hθ).trans
    (periodic_eq (h.perZ (t,y) φ) hz))

def Prescribed (b : Bool) (D : Set ℝ) (f : Edge → Wave) :=
  ∀ e t, t ∈ D → ∀ u, val (f e) t (reflect b e u) = val (f e) t u

def mean (b : Bool) (e : Edge) (f : Wave) : Wave := fun y θ z =>
  (f y θ z + val f y.1 (reflect b e (y.2,θ,z))) / 2

theorem mean_reg (b : Bool) (e : Edge) {f : Wave} (h : Regular f) : Regular (mean b e f) := by
  have hv : ContDiff ℝ ∞ (fun w : TX × ℝ × ℝ => (w.1.1,w.1.2+π)) :=
    contDiff_fst.fst.prodMk (contDiff_fst.snd.add contDiff_const)
  exact (ContDiff.add h (h.eval hv (contDiff_const.sub contDiff_snd.fst)
    contDiff_snd.snd.neg)).div_const 2

theorem mean_eq {e d : Edge} {u v : V} (h : q b e u = q b d v) (f : Edge → Wave)
    (hp : ∀ e, Toric (f e)) (t : ℝ) : val (mean b e (f e)) t u = val (mean b d (f d)) t v := by
  obtain ⟨hd,hor⟩ := q_eq.mp h
  subst d
  have hi (x y : V) (he : wrap x = wrap y) :
      wrap (reflect b e x) = wrap (reflect b e y) := by
    have hf := flip_wrap b e x
    rw [he,flip_wrap] at hf
    exact (Prod.mk.inj hf).2.symm
  have hs : wrap (reflect b e (reflect b e u)) = wrap u := by
    have ht := twice b (e,wrap u)
    rw [flip_wrap,flip_wrap] at ht
    exact (Prod.mk.inj ht).2
  change (val (f e) t u + val (f e) t (reflect b e u)) / 2 =
    (val (f e) t v + val (f e) t (reflect b e v)) / 2
  rcases hor with hor | hor
  · rw [hp e t _ _ hor,hp e t _ _ (hi _ _ hor)]
  · rw [hp e t _ _ hor,hp e t _ _ (hs.symm.trans (hi _ _ hor)),add_comm]

theorem descend {D : Set ℝ} {f : Edge → Wave} (hr : ∀ e, Regular (f e))
    (hp : ∀ e, Toric (f e)) (hi : Prescribed b D f) :
    ∃ U : Full b, ContMDiff Ambient 𝓘(ℝ) ∞ U ∧
      ∀ e t, t ∈ D → ∀ v, U (q b e v,t) = val (f e) t v := by
  choose E V' h using (onto (b := b))
  let U : Full b := fun y => val (mean b (E y.1) (f (E y.1))) y.2 (V' y.1)
  have hu (e : Edge) (t : ℝ) (v : V) : U (q b e v,t) = val (mean b e (f e)) t v :=
    mean_eq (h _) f hp t
  refine ⟨U,smooth_of_lifts (fun e => ?_),fun e t ht v => ?_⟩
  · rw [show lift U e = mean b e (f e) from funext fun y => funext fun θ =>
      funext fun z => hu e y.1 (y.2,θ,z)]
    exact mean_reg b e (hr e)
  · rw [hu]
    change (val (f e) t v + val (f e) t (reflect b e v)) / 2 = val (f e) t v
    rw [hi e t ht v]; ring

end Steklov.Orbit
