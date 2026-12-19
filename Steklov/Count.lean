module

public import Steklov.Separation
public import Steklov.Ends

/-! Exact comparison at every Steklov parameter and at boundary eigenvalue 1.
The only input here is finite dimensionality of the cover solution spaces. -/

@[expose] public noncomputable section
namespace Steklov
open Edge Problem

def FiniteCovers (p : Problem) : Prop := ∀ e, FiniteDimensional ℝ (solutionSpace p e)

/-- `false` selects M and `true` selects N. The third pair is reversed. -/
def count (p : Problem) (j : Bool) :=
  multiplicity (solutionSpace p e12) p.X j + multiplicity (solutionSpace p e23) p.X j +
  multiplicity (solutionSpace p e13) p.X (!j)

def bias (p : Problem) (P : Potential) := signedDim p.X (scalarSpace p P)

theorem difference {p : Problem} (fin : FiniteCovers p) :
    (count p false : ℤ) - count p true =
    (bias p (p.potential e12 2) - bias p (p.potential e12 3)) +
    (bias p (p.potential e23 2) - bias p (p.potential e23 3)) -
    (bias p (p.potential e13 1) - bias p (p.potential e13 2)) := by
  have eq (e : Edge) := comparison e.r_ge (cover (fin e)) (separated p e)
  have a := eq e12
  have b := eq e23
  have c := eq e13
  norm_num only [Edge.r] at a b c
  simp only [count, bias, Bool.not_true, Bool.not_false]
  omega

theorem all_steklov (σ : ℝ) (fin : FiniteCovers (steklov σ)) :
    count (steklov σ) false = count (steklov σ) true := by
  have h := difference fin
  rw [potential, matching.1, matching.2.1, matching.2.2] at h
  omega

theorem boundary_gap (fin : FiniteCovers (boundary 1)) :
    count (boundary 1) false = count (boundary 1) true + 1 := by
  have h := difference fin
  have eval (P : Potential) (lo : 1 ≤ P 0) (hi : 1 < P Real.pi) :
      bias (boundary 1) P = if P 0 = 1 then 1 else 0 := end_count lo hi
  rw [potential, eval, eval, eval, eval, eval, eval] at h
  all_goals norm_num [V, Edge.a, A, B, Real.sin_two_pi] at *
  omega

end Steklov
