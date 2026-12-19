module

public import Steklov.Correspondence

/-! Linear equivalence with the product of the three component spaces.
All spaces here consist of traces on the entire boundary. -/

@[expose] public noncomputable section
open Module
namespace Steklov.Orbit
open Cylinder
variable {b : Bool} {G : Geometry (X b)}

def space (p : Problem) (b : Bool) : Submodule ℝ (Data b) where
  carrier := {φ | Good p b (gather b φ)}
  zero_mem' := fun _ => Submodule.zero_mem _
  add_mem' := by intro _ _ h k e; exact Submodule.add_mem _ (h e) (k e)
  smul_mem' := by intro c _ h e; exact Submodule.smul_mem _ c (h e)

theorem actual (hg : Matches G) (p : Problem) :
    ∃ S : Submodule ℝ (Data b), (∀ φ, φ ∈ S ↔ eigen G p φ) ∧
      FiniteDimensional ℝ S ∧ finrank ℝ S = metricCount p b := by
  classical
  let C (e : Edge) := traceSpace p e (sign b e)
  let F : space p b →ₗ[ℝ] (∀ e, C e) :=
    { toFun φ e := ⟨gather b φ.val e,φ.property e⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have bij : Function.Bijective F := by
    constructor
    · intro φ ψ h
      exact Subtype.ext (gather_inj b (funext fun e => congrArg Subtype.val (congrFun h e)))
    · intro r
      obtain ⟨φ,hφ,h⟩ := to_quotient (p := p) (r := fun e => (r e).val) hg
        (fun e => (r e).property)
      exact ⟨⟨φ,from_quotient hg hφ⟩,funext fun e => Subtype.ext (congrFun h e)⟩
  let _ := Fintype.ofFinite Edge
  have : ∀ e, FiniteDimensional ℝ (C e) := fun e => trace_finite _ _ _
  refine ⟨space p b,correspondence hg p,FiniteDimensional.of_injective F bij.1,?_⟩
  have univ : (Finset.univ : Finset Edge) = {.e12,.e23,.e13} := by
    ext e; cases e <;> simp
  rw [(LinearEquiv.ofBijective F bij).finrank_eq,finrank_pi_fintype,univ]
  simp [C,sign,metricCount,add_assoc]
  exact congrArg₂ Nat.add (trace_dim _ _ _) (congrArg₂ Nat.add (trace_dim _ _ _) (trace_dim _ _ _))

theorem both (hg : Matches G) :
    Spectrum G.steklov (fun σ => metricCount (.steklov σ) b) ∧
    Spectrum G.boundary (fun μ => metricCount (.boundary μ) b) :=
  ⟨fun σ => actual hg (.steklov σ),fun μ => actual hg (.boundary μ)⟩

end Steklov.Orbit
