module

public import Steklov.Extension
public import Steklov.Divergence

/-! The two eigenproblems in orthogonal product charts. These definitions
refer to functions on the actual manifold and its two faces. No cover,
involution, Fourier subspace, or global extension occurs in them. -/

@[expose] public noncomputable section
open Real Set Module
open scoped Manifold ContDiff Fact.Manifold
namespace Steklov.Cylinder
open Orbit (V)
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace V Y]

theorem interior_iff (y : Y) (t : Seg) : (y,t) ∈ J.interior (M Y) ↔ t.val ∈ Ioo 0 π := by
  rw [← ModelWithCorners.compl_boundary,boundary_product]
  change (¬ (True ∧ (t = ⊥ ∨ t = ⊤))) ↔ _
  constructor
  · intro hn
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc t.property with h | h | h
    · exact (hn ⟨trivial,.inl (Subtype.ext h)⟩).elim
    · exact (hn ⟨trivial,.inr (Subtype.ext h)⟩).elim
    · exact h
  · rintro ht ⟨_,rfl | rfl⟩
    · exact (lt_irrefl (0 : ℝ)) ht.1
    · exact (lt_irrefl π) ht.2

variable [IsManifold I ∞ Y]

namespace Geometry

def vol (G : Geometry Y) (p : M Y) : ℝ := √(G.a p * G.k p)

/-- The three tangential terms of div grad, before division by the volume
density. The chart goes from coordinates to points. All three coefficients
may vary with every coordinate here. -/
def spatial (G : Geometry Y) (u : Y → ℝ) (c : V → Y) (t : Seg) (v : V) :=
  let x (s : ℝ) := c (s,v.2.1,v.2.2)
  let y (s : ℝ) := c (v.1,s,v.2.2)
  let z (s : ℝ) := c (v.1,v.2.1,s)
  flux (fun s => G.vol (x s,t)) (u ∘ x) v.1 +
  flux (fun s => G.vol (y s,t) * (G.a (y s,t))⁻¹) (u ∘ y) v.2.1 +
  flux (fun s => G.vol (z s,t) * (G.k (z s,t))⁻¹) (u ∘ z) v.2.2

/-- Nonnegative Laplace-Beltrami operator in the interior. `projIcc` is the
identity near every evaluation time. The first metric coefficient is 1. -/
def laplace (G : Geometry Y) (u : M Y → ℝ) (c : V → Y) (t : Seg) (v : V) :=
  let line (s : ℝ) := (c v,projIcc 0 π pi_pos.le s);
  -(flux (G.vol ∘ line) (u ∘ line) t.val + G.spatial (fun y => u (y,t)) c t v) /
    G.vol (c v,t)

/-- The intrinsic operator for the pullback metric on a slice. -/
def intrinsic (G : Geometry Y) (u : Y → ℝ) (c : V → Y) (t : Seg) (v : V) :=
  -G.spatial u c t v / G.vol (c v,t)

def harmonic (G : Geometry Y) (u : M Y → ℝ) :=
  ∀ c ∈ atlas V Y, ∀ v ∈ c.target, ∀ t : Seg, (c.symm v,t) ∈ J.interior (M Y) →
    G.laplace u c.symm t v = 0

/-- Traces of all smooth solutions of (1.1) in GPPS, allowing zero. -/
def steklov (G : Geometry Y) (σ : ℝ) (φ : Face Y → ℝ) :=
  ∃ u : M Y → ℝ, SmoothUpTo u ∧ G.harmonic u ∧
    ∀ y t, u (y,endpoint t) = φ (y,t) ∧
      mfderiv J 𝓘(ℝ) u (y,endpoint t) (normal y t) = σ * φ (y,t)

/-- The boundary is the disjoint union of both faces. There is no relation
between the values of a boundary eigenfunction on different faces. -/
def boundary (G : Geometry Y) (μ : ℝ) (φ : Face Y → ℝ) :=
  ∀ t : End, ContMDiff I 𝓘(ℝ) ∞ (fun y => φ (y,t)) ∧
    ∀ c ∈ atlas V Y, ∀ v ∈ c.target,
      G.intrinsic (fun y => φ (y,t)) c.symm (endpoint t) v = μ * φ (c.symm v,t)

end Geometry

/-- Multiplicity as a function on the whole real line. The equivalence
requires the entire eigenspace; finiteness prevents a spurious zero rank. -/
def Spectrum (E : ℝ → (Face Y → ℝ) → Prop) (m : ℝ → ℕ) :=
  ∀ r : ℝ, ∃ S : Submodule ℝ (Face Y → ℝ), (∀ φ, φ ∈ S ↔ E r φ) ∧
    FiniteDimensional ℝ S ∧ finrank ℝ S = m r

omit [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold I ∞ Y] in
theorem spectrum_unique {E : ℝ → (Face Y → ℝ) → Prop} {m n : ℝ → ℕ}
    (hm : Spectrum E m) (hn : Spectrum E n) : m = n := by
  funext r
  obtain ⟨S,hs,_,es⟩ := hm r
  obtain ⟨T,ht,_,et⟩ := hn r
  have eq : S = T := Submodule.ext fun φ => (hs φ).trans (ht φ).symm
  rw [← es,← et,eq]

end Steklov.Cylinder
