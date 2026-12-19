module

public import Steklov.Multiplicity
public import Steklov.Nullity
public import Steklov.Pairs

/-! `question_1_11` gives the pair of Riemannian manifolds. `witness` is
the intermediate existence statement for the three periodic covers. -/

public section
namespace Steklov
open Problem Real Module
open scoped ContDiff

theorem steklov_isospectral (σ : ℝ) :
    metricCount (steklov σ) false = metricCount (steklov σ) true := by
  rw [metricCount_eq, metricCount_eq]
  exact all_steklov σ (finite_covers _)

theorem boundary_mismatch :
    metricCount (boundary 1) false = metricCount (boundary 1) true + 1 := by
  rw [metricCount_eq, metricCount_eq]
  exact boundary_gap (finite_covers _)

theorem counterexample :
    (∀ σ : ℝ, metricCount (steklov σ) false = metricCount (steklov σ) true) ∧
    metricCount (boundary 1) false = metricCount (boundary 1) true + 1 :=
  ⟨steklov_isospectral, boundary_mismatch⟩

/-- Existence statement in Lean and Mathlib terms alone. For each metric
diag(1,1,g,k), E j S ℓ consists exactly of the traces on both ends of
invariant solutions. The first flag chooses the quotient reflection;
S = true means Steklov at ℓ, S = false the boundary Laplacian at ℓ. -/
theorem witness :
    let D : Set ℝ := {0,π}
    let Y := {y : ℝ × ℝ // y.1 ∈ D}
    let Family := Bool → Bool → ℝ → Submodule ℝ (Y → ℝ → ℝ → ℝ)
    let good (g : ℝ → ℝ → ℝ) := ContDiff ℝ ∞ (Function.uncurry g) ∧
      ∀ t θ, 0 < g t θ ∧ g t (θ+2*π) = g t θ ∧ g t (-θ) = g t θ ∧ g t (π-θ) = g t θ
    let divTerm (w u : ℝ → ℝ) (x : ℝ) := deriv (fun s => w s * deriv u s) x
    let realizes (E : Family) := ∃ g k : ℝ → ℝ → ℝ, good g ∧ good k ∧
      ∀ (j S : Bool) (ℓ : ℝ), FiniteDimensional ℝ (E j S ℓ) ∧ ∀ v, v ∈ E j S ℓ ↔
        let I := if S then Set.Icc 0 π else D
        let ρ (t θ : ℝ) := √(g t θ * k t θ)
        ∃ u : ℝ × ℝ → ℝ → ℝ → ℝ,
          ContDiff ℝ ∞ (fun y : (ℝ × ℝ) × ℝ × ℝ => u y.1 y.2.1 y.2.2) ∧
          (∀ t θ z, Function.Periodic (fun x => u (t,x) θ z) (2*π)) ∧
          (∀ y z, Function.Periodic (fun θ => u y θ z) (2*π)) ∧
          (∀ y θ, Function.Periodic (u y θ) (2*π)) ∧
          (∀ t ∈ I, ∀ x θ z,
            -((if S then 1 else 0) * divTerm (fun s => ρ s θ) (fun s => u (s,x) θ z) t +
              divTerm (fun _ => ρ t θ) (fun s => u (t,s) θ z) x +
              divTerm (fun s => ρ t s * (g t s)⁻¹) (fun s => u (t,x) s z) θ +
              divTerm (fun _ => ρ t θ * (k t θ)⁻¹) (u (t,x) θ) z) / ρ t θ =
              (if S then 0 else ℓ) * u (t,x) θ z) ∧
          (S = true → ∀ t ∈ D, ∀ x θ z,
            (if t = 0 then (-1 : ℝ) else 1) * deriv (fun s => u (s,x) θ z) t = ℓ * u (t,x) θ z) ∧
          (∀ t ∈ I, ∀ x θ z, u (t,x+π) ((if j then π else 0)-θ) (-z) = u (t,x) θ z) ∧
          (∀ y : Y, ∀ θ z, u y.val θ z = v y θ z)
    let total (E F G : Family) (j S : Bool) (ℓ : ℝ) :=
      finrank ℝ (E j S ℓ) + finrank ℝ (F j S ℓ) + finrank ℝ (G (!j) S ℓ)
    ∃ E F G : Family, realizes E ∧ realizes F ∧ realizes G ∧
      (∀ σ : ℝ, total E F G false true σ = total E F G true true σ) ∧
      total E F G false false 1 = total E F G true false 1 + 1 := by
  intro D Y Family good divTerm realizes total
  let spaces (e : Edge) (j S : Bool) (ℓ : ℝ) :=
    traceSpace (if S then steklov ℓ else boundary ℓ) e j
  have valid (e : Edge) : realizes (spaces e) := by
    refine ⟨e.gθ,e.gz,⟨e.smooth_metric.1,?_⟩,⟨e.smooth_metric.2,?_⟩,?_⟩
    · intro t θ
      exact ⟨(e.metric _ _).1, by simp [Edge.gθ, h, cos_periodic θ],
        (e.reflection _ _).1, (e.reflection _ _).2.2.1⟩
    · intro t θ
      exact ⟨(e.metric _ _).2.1, by simp [Edge.gz, h, cos_periodic θ],
        (e.reflection _ _).2.1, (e.reflection _ _).2.2.2⟩
    intro j S ℓ
    refine ⟨trace_finite _ _ _,fun v => ?_⟩
    unfold spaces
    rw [mem_trace]
    constructor
    · rintro ⟨u,hu,hi,hv⟩
      refine ⟨u,hu.reg,hu.perX,hu.perθ,hu.perZ,?_,?_,?_,hv⟩
      · cases S <;> exact hu.eq
      · intro hs; subst S; exact hu.endEq ℓ rfl
      · cases S <;> exact hi
    · rintro ⟨u,hr,hx,ha,hz,he,hb,hi,hv⟩
      refine ⟨u,⟨hr,hx,ha,hz,?_,?_⟩,?_,hv⟩
      · cases S <;> exact he
      · intro σ eq
        cases S <;> cases eq
        exact hb rfl
      · cases S <;> exact hi
  have dim (j S : Bool) (ℓ : ℝ) : total (spaces .e12) (spaces .e23) (spaces .e13) j S ℓ =
      metricCount (if S then steklov ℓ else boundary ℓ) j :=
    congrArg₂ Nat.add (congrArg₂ Nat.add (trace_dim _ _ _) (trace_dim _ _ _)) (trace_dim _ _ _)
  refine ⟨spaces .e12,spaces .e23,spaces .e13,valid _,valid _,valid _,?_⟩
  simp only [dim]
  exact counterexample

open Set Topology
open Bundle (ContMDiffRiemannianMetric)
open scoped Manifold Fact.Manifold

/-- Girouard–Parnovski–Polterovich–Sher, Question 1.11 (existence form).
Both manifolds are slabs over closed three-manifolds. The tensors have
orthogonal coordinates, so we can write out the Laplace-Beltrami operators
directly in every chart. `s` is shared by the two entire Steklov spectra;
`l` and `r` are the spectra of the induced metrics on the whole boundary.
The type uses only Lean and Mathlib, with no reference to the construction. -/
theorem question_1_11 :
    let V := ℝ × ℝ × ℝ
    let W := V × EuclideanSpace ℝ (Fin 1)
    let I := 𝓘(ℝ,V)
    let J := I.prod (𝓡∂ 1)
    let _ : Fact ((0 : ℝ) < π) := ⟨pi_pos⟩
    let T := ↥(Icc (0 : ℝ) π)
    let D := ↥({0,π} : Set ℝ)
    let atEnd : D → T := Set.inclusion (pair_subset (left_mem_Icc.mpr pi_pos.le)
      (right_mem_Icc.mpr pi_pos.le))
    let divTerm (w u : ℝ → ℝ) (x : ℝ) := deriv (fun s => w s * deriv u s) x
    let realizes (s l : ℝ → ℕ) :=
      ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace V Y) (_ : IsManifold I ∞ Y),
      let M := Y × T
      let ι (p : Y × D) : M := (p.1,atEnd p.2)
      let time (p : M) := p.2.val
      let dy (y : Y) (t : T) := mfderiv I J (fun x => (x,t)) y
      let dt (y : Y) (t : T) := mfderiv (𝓡∂ 1) J (fun r => (y,r)) t 1
      CompactSpace Y ∧ T2Space Y ∧ SecondCountableTopology Y ∧ BoundarylessManifold I Y ∧
      CompactSpace M ∧ T2Space M ∧ SecondCountableTopology M ∧ IsManifold J ∞ M ∧
      (J.boundary M).Nonempty ∧ (∀ p, (connectedComponent p ∩ J.boundary M).Nonempty) ∧
      IsClosedEmbedding ι ∧ BijOn ι univ (J.boundary M) ∧
      ∃ (g : ContMDiffRiemannianMetric J ∞ W (TangentSpace J : M → Type))
        (γ : T → ContMDiffRiemannianMetric I ∞ V (TangentSpace I : Y → Type))
        (a k : M → ℝ) (ν : ∀ y d, TangentSpace J (ι (y,d))),
      (∀ p, 0 < a p ∧ 0 < k p) ∧ ContMDiff J 𝓘(ℝ) ∞ a ∧ ContMDiff J 𝓘(ℝ) ∞ k ∧
      (∀ y t v w, (γ t).inner y v w = g.inner (y,t) (dy y t v) (dy y t w)) ∧
      (∀ c ∈ atlas V Y, ∀ u ∈ c.target, ∀ (t : T) (v w : V),
        (γ t).inner (c.symm u) (mfderiv I I c.symm u v) (mfderiv I I c.symm u w) =
          v.1*w.1 + a (c.symm u,t)*(v.2.1*w.2.1) + k (c.symm u,t)*(v.2.2*w.2.2)) ∧
      (∀ y t v, g.inner (y,t) (dt y t) (dy y t v) = 0) ∧
      (∀ y t, g.inner (y,t) (dt y t) (dt y t) = 1) ∧
      (∀ y d, g.inner (ι (y,d)) (ν y d) (ν y d) = 1 ∧
        ∀ v, g.inner (ι (y,d)) (ν y d) (dy y (atEnd d) v) = 0) ∧
      (∀ y d, mfderiv J 𝓘(ℝ) time (ι (y,d)) (ν y d) = if d.val = 0 then (-1 : ℝ) else 1) ∧
      let ρ (p : M) := √(a p * k p)
      let tangential (u : Y → ℝ) (c : V → Y) (t : T) (v : V) :=
        let x (s : ℝ) := c (s,v.2.1,v.2.2)
        let y (s : ℝ) := c (v.1,s,v.2.2)
        let z (s : ℝ) := c (v.1,v.2.1,s)
        divTerm (fun s => ρ (x s,t)) (u ∘ x) v.1 +
        divTerm (fun s => ρ (y s,t) * (a (y s,t))⁻¹) (u ∘ y) v.2.1 +
        divTerm (fun s => ρ (z s,t) * (k (z s,t))⁻¹) (u ∘ z) v.2.2
      let embed (p : M) := (p.1,time p)
      let smooth (u : M → ℝ) := ∀ p, ∃ O ∈ 𝓝 (embed p), ∃ f : Y × ℝ → ℝ,
        ContMDiffOn (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ f O ∧ ∀ q, embed q ∈ O → f (embed q) = u q
      let harmonic (u : M → ℝ) := ∀ c ∈ atlas V Y, ∀ v ∈ c.target, ∀ t : T,
        (c.symm v,t) ∈ J.interior M →
          let line (r : ℝ) := (c.symm v,projIcc 0 π pi_pos.le r);
          -(divTerm (ρ ∘ line) (u ∘ line) t.val + tangential (fun y => u (y,t)) c.symm t v) /
            ρ (c.symm v,t) = 0
      let st (σ : ℝ) (φ : Y × D → ℝ) := ∃ u : M → ℝ, smooth u ∧ harmonic u ∧
        ∀ y d, u (ι (y,d)) = φ (y,d) ∧ mfderiv J 𝓘(ℝ) u (ι (y,d)) (ν y d) = σ * φ (y,d)
      let lap (μ : ℝ) (φ : Y × D → ℝ) := ∀ d : D,
        ContMDiff I 𝓘(ℝ) ∞ (fun y => φ (y,d)) ∧ ∀ c ∈ atlas V Y, ∀ v ∈ c.target,
          -tangential (fun y => φ (y,d)) c.symm (atEnd d) v / ρ (ι (c.symm v,d)) = μ * φ (c.symm v,d)
      let spectrum (E : ℝ → (Y × D → ℝ) → Prop) (m : ℝ → ℕ) :=
        ∀ ℓ : ℝ, ∃ S : Submodule ℝ (Y × D → ℝ), (∀ φ, φ ∈ S ↔ E ℓ φ) ∧
          FiniteDimensional ℝ S ∧ finrank ℝ S = m ℓ
      (∀ u, smooth u → ContMDiff J 𝓘(ℝ) ∞ u) ∧
      (∀ u v, smooth u → harmonic u → smooth v → harmonic v →
        (∀ y d, u (ι (y,d)) = v (ι (y,d))) → u = v) ∧
      spectrum st s ∧ spectrum lap l
    finrank ℝ W = 4 ∧ ∃ s l r, realizes s l ∧ realizes s r ∧
      s 0 = 3 ∧ l 0 = 6 ∧ r 0 = 6 ∧ l 1 = r 1 + 1 := by
  intro V W I J _ T D atEnd divTerm realizes
  let s (b : Bool) (σ : ℝ) := metricCount (steklov σ) b
  let l (b : Bool) (μ : ℝ) := metricCount (boundary μ) b
  have valid (b : Bool) : realizes (s b) (l b) := by
    obtain ⟨G,hG⟩ := Orbit.realized b
    let y := Orbit.q b .e12 0
    have hi := Cylinder.bijective_faces (Y := Orbit.X b)
    have he : IsClosedEmbedding (Cylinder.includeFace (Y := Orbit.X b)) :=
      Continuous.isClosedEmbedding (continuous_fst.prodMk (continuous_snd.subtypeVal.subtype_mk
        (fun a => (Cylinder.endpoint a.2).property))) (injOn_univ.mp hi.2.1)
    refine ⟨Orbit.X b,inferInstance,inferInstance,inferInstance,
      inferInstance,inferInstance,inferInstance,inferInstance,
      inferInstance,inferInstance,inferInstance,inferInstance,
      (Cylinder.every_component (y,⊥)).mono inter_subset_right,Cylinder.every_component,
      he,hi,G.body,G.slice,G.a,G.k,Cylinder.normal,G.positive,G.smooth.1,G.smooth.2,
      G.induced,G.chart,G.orthogonal,G.unit,G.unit_normal,Cylinder.dt_normal,?_,
      Orbit.harmonic_unique hG,Orbit.both hG⟩
    intro u hu
    obtain ⟨U,hU,rfl⟩ := Cylinder.extend (Y := Orbit.X b) (u := u) hu
    exact (Cylinder.restrict_smooth hU).2
  exact ⟨Cylinder.dimension,s false,l false,l true,valid false,
    (show s true = s false from (funext steklov_isospectral).symm) ▸ valid true,
    (Green.nullities false).1,(Green.nullities false).2,(Green.nullities true).2,boundary_mismatch⟩

end Steklov
