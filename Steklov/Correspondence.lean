module

public import Steklov.Laplace
public import Steklov.Traces

/-! Trace equivalence, in both directions, for every spectral parameter.
The lifted equations are imposed only on the indicated domain. -/

@[expose] public noncomputable section
open Real Set
open scoped Manifold ContDiff
namespace Steklov.Orbit
open Cylinder

abbrev Data (b : Bool) := Face (X b) → ℝ
abbrev Rows := Edge → FieldOn EndPoint
variable {b : Bool} {G : Geometry (X b)} {p : Problem}

def eigen (G : Geometry (X b)) : Problem → Data b → Prop
  | .steklov σ => G.steklov σ
  | .boundary μ => G.boundary μ

def gather (b : Bool) : Data b →ₗ[ℝ] Rows where
  toFun φ e y θ z := φ (q b e (y.val.2,θ,z),⟨y.val.1,y.property⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem gather_inj (b : Bool) : Function.Injective (gather b) := by
  intro φ ψ he
  funext ⟨y,t⟩
  obtain ⟨e,⟨x,θ,z⟩,rfl⟩ := onto y
  exact congrArg (fun r : Rows => r e ⟨(t.val,x),t.property⟩ θ z) he

def Good (p : Problem) (b : Bool) (r : Rows) := ∀ e, r e ∈ traceSpace p e (sign b e)

def endsOf (U : Full b) : Data b := fun a => U (a.1,a.2.val)

theorem lift_good (p : Problem) {U : Full b} (h : ContMDiff Ambient 𝓘(ℝ) ∞ U)
    (he : ∀ e t, t ∈ p.times → ∀ x θ z, laplacian p e (lift U e) t x θ z =
      p.eigen * lift U e (t,x) θ z)
    (hn : ∀ σ, p = .steklov σ → ∀ e t, t ∈ ends → ∀ x θ z,
      outward (lift U e) t x θ z = σ * lift U e (t,x) θ z) :
    Good p b (gather b (endsOf U)) := by
  intro e
  refine (mem_trace _ _ _ _).mpr ⟨lift U e,
    ⟨lift_reg h _,?_,?_,?_,he e,fun σ hσ => hn σ hσ e⟩,?_,fun _ _ _ => rfl⟩
  · intro t θ z x; simp [lift,q,wrap]
  · intro y z θ; simp [lift,q,wrap]
  · intro y θ z; simp [lift,q,wrap]
  · intro t _ x θ z
    exact congrArg (fun y => U (y,t)) (q_reflect b e (x,θ,z))

theorem lift_harmonic (hg : Matches G) {U : Full b} (hU : ContMDiff Ambient 𝓘(ℝ) ∞ U)
    (harm : G.harmonic (U ∘ embed)) (σ : ℝ) (e : Edge) :
    ∀ t ∈ Icc 0 π, ∀ x θ z, laplacian (.steklov σ) e (lift U e) t x θ z = 0 := by
  apply close_interior (lift_reg hU e)
  intro s hs x θ z
  let r : Seg := ⟨s,Ioo_subset_Icc_self hs⟩
  obtain ⟨c,hc,ec⟩ := lift_chart b e (x,θ,z)
  have eq := harm c (atlas_iff.mpr ⟨e,ec⟩) _ hc r ((interior_iff _ _).mpr hs)
  rw [ec,interior_eq hg (f := lift U e) (fun _ _ => rfl) hs σ] at eq
  exact eq

/-- Uniqueness for arbitrary smooth harmonic functions on the quotient,
without any relation between the trace and the normal derivative. -/
theorem harmonic_unique (hg : Matches G) (u v : M (X b) → ℝ) (hu : SmoothUpTo u)
    (au : G.harmonic u) (hv : SmoothUpTo v) (av : G.harmonic v)
    (he : ∀ y d, u (y,endpoint d) = v (y,endpoint d)) : u = v := by
  obtain ⟨U,hU,rfl⟩ := Cylinder.extend hu
  obtain ⟨V,hV,rfl⟩ := Cylinder.extend hv
  suffices comp : ∀ (f g : Full b), ContMDiff Ambient 𝓘(ℝ) ∞ f → G.harmonic (f ∘ embed) →
      ContMDiff Ambient 𝓘(ℝ) ∞ g → G.harmonic (g ∘ embed) → endsOf f = endsOf g →
      f ∘ embed ≤ g ∘ embed by
    have h : endsOf U = endsOf V := funext fun ⟨y,d⟩ => he y d
    exact le_antisymm (comp _ _ hU au hV av h) (comp _ _ hV av hU au h.symm)
  intro f g hf af hg' ag hb p
  by_contra! hp
  let F (q : M (X b)) := (f (embed q) - g (embed q)) / barrier (time q)
  have pos (t : Seg) : 0 < barrier t.val := zero_lt_one.trans_le (barrier_ge t.property)
  have hc : Continuous F :=
    ((restrict_smooth hf).2.continuous.sub (restrict_smooth hg').2.continuous).div
      (smooth_barrier.diff.continuous.comp smooth_time.continuous) (fun a => (pos a.2).ne')
  obtain ⟨⟨y,t⟩,_,hm⟩ := isCompact_univ.exists_isMaxOn ⟨p,trivial⟩ hc.continuousOn
  obtain ⟨e,⟨x,θ,z⟩,rfl⟩ := onto y
  have hpos : 0 < F (q b e (x,θ,z),t) := (div_pos (sub_pos.mpr hp) (pos p.2)).trans_le
    (hm (mem_univ p))
  have ht := maximum_at_end (lift_reg hf e) (lift_reg hg' e) t.property hpos
    ((lift_harmonic hg hf af 0 e _ t.property x θ z).trans
      (lift_harmonic hg hg' ag 0 e _ t.property x θ z).symm)
    (fun s hs X A Z => (div_le_iff₀ (pos ⟨s,hs⟩)).mp
      (hm (mem_univ (q b e (X,A,Z),(⟨s,hs⟩ : Seg)))))
    (div_mul_cancel₀ _ (pos t).ne').symm
  have hfg : f (q b e (x,θ,z),t.val) = g (q b e (x,θ,z),t.val) :=
    congrFun hb (q b e (x,θ,z),⟨_,ht⟩)
  simp [F,embed,time,hfg] at hpos

theorem from_quotient (hg : Matches G) {φ : Data b} (h : eigen G p φ) :
    Good p b (gather b φ) := by
  cases p with
  | steklov σ =>
    obtain ⟨u,hs,harm,bc⟩ := h
    obtain ⟨U,hU,rfl⟩ := Cylinder.extend hs
    have he : endsOf U = φ := funext fun ⟨y,t⟩ => (bc y t).1
    rw [← he]
    apply lift_good _ hU
    · intro e t ht x θ z
      rw [Problem.eigen,zero_mul]
      exact lift_harmonic hg hU harm σ e t ht x θ z
    · intro σ' eq e t ht x θ z
      cases eq
      have h' := normal_derivative (restrict_smooth hU).2 (q b e (x,θ,z)) ⟨t,ht⟩
        (smooth_t ((lift_reg hU e).base θ z) x) (fun _ => rfl)
      obtain ⟨h₁,h₂⟩ := bc (q b e (x,θ,z)) ⟨t,ht⟩
      rw [h',← h₁] at h₂
      exact h₂
  | boundary μ =>
    obtain ⟨U,hU,hφ⟩ := extend_ends (u := φ) (fun t => (h t).1)
    have he : endsOf U = φ := funext fun ⟨y,t⟩ => hφ y t
    rw [← he]
    refine lift_good _ hU ?_ (by intro _ he; cases he)
    intro e t ht x θ z
    let r : End := ⟨t,ht⟩
    obtain ⟨c,hc,ec⟩ := lift_chart b e (x,θ,z)
    have eq := (h r).2 c (atlas_iff.mpr ⟨e,ec⟩) _ hc
    have hv (v : V) : φ (q b e v,r) = val (lift U e) (endpoint r).val v := (hφ _ _).symm
    rw [ec,intrinsic_eq hg (u := fun y => φ (y,r)) hv μ,hv] at eq
    exact eq

theorem to_quotient (hg : Matches G) {r : Rows} (hr : Good p b r) :
    ∃ φ : Data b, eigen G p φ ∧ gather b φ = r := by
  choose f hf hi ht using (fun e => (mem_trace p e (sign b e) _).mp (hr e))
  have hp : Prescribed b p.times f := fun e t h v => hi e t h v.1 v.2.1 v.2.2
  obtain ⟨U,hU,hu⟩ := descend (fun e => (hf e).reg) (fun e => toric (hf e)) hp
  refine ⟨endsOf U,?_,?_⟩
  · cases p with
    | steklov σ =>
      have hv (e) (t : Seg) (v : V) : (U ∘ embed) (q b e v,t) = val (f e) t.val v :=
        hu e t.val t.property v
      refine ⟨U ∘ embed,(restrict_smooth hU).1,?_,?_⟩
      · rintro c hc ⟨x,θ,z⟩ _ t ht
        obtain ⟨e,ec⟩ := atlas_iff.mp hc
        rw [ec,interior_eq hg (hv e) ((interior_iff _ _).mp ht) σ,(hf e).eq _ t.property,
          Problem.eigen,zero_mul]
      · intro y t
        obtain ⟨e,⟨x,θ,z⟩,rfl⟩ := onto y
        refine ⟨rfl,?_⟩
        have hd := normal_derivative (restrict_smooth hU).2 (q b e (x,θ,z)) t
          (smooth_t ((hf e).reg.base θ z) x) (fun s => hv e s (x,θ,z))
        rw [hd]
        change outward (f e) t.val x θ z = σ * (U ∘ embed) (q b e (x,θ,z),endpoint t)
        rw [hv]
        exact (hf e).endEq σ rfl _ t.property x θ z
    | boundary μ =>
      intro t
      refine ⟨hU.comp (contMDiff_id.prodMk (contMDiff_const (c := t.val))),?_⟩
      rintro c hc ⟨x,θ,z⟩ _
      obtain ⟨e,ec⟩ := atlas_iff.mp hc
      have hv (v : V) : endsOf U (q b e v,t) = val (f e) (endpoint t).val v :=
        hu e _ t.property v
      rw [ec,intrinsic_eq hg (u := fun y => endsOf U (y,t)) hv μ,hv]
      exact (hf e).eq _ t.property x θ z
  · funext e y θ z
    exact (hu e _ (p.has_ends y.property) (y.val.2,θ,z)).trans (ht e y θ z)

theorem correspondence (hg : Matches G) (p : Problem) (φ : Data b) :
    Good p b (gather b φ) ↔ eigen G p φ := by
  refine ⟨fun h => ?_,from_quotient hg⟩
  obtain ⟨ψ,hψ,he⟩ := to_quotient hg h
  rwa [← gather_inj b he]

end Steklov.Orbit
