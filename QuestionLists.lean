module

public import Steklov
public import SpectrumAudit

public section
namespace SpectrumAudit

/-- Choose the multiplicities from the four-dimensional example. For any lists
enumerating them with repetition, the Steklov lists agree and the boundary
Laplace lists differ. The choices select multiplicity functions, not lists. -/
theorem question_1_11_lists :
    let h := Steklov.question_1_11.2
    let s := h.choose
    let l := h.choose_spec.choose
    let r := h.choose_spec.choose_spec.choose
    ∀ σ τ μ ν, Lists s σ → Lists s τ → Lists l μ → Lists r ν →
      (∀ j, σ j = τ j) ∧ ¬ (∀ j, μ j = ν j) := by
  intro h s l r σ τ μ ν
  obtain ⟨_, _, _, _, _, gap⟩ := h.choose_spec.choose_spec.choose_spec
  exact compare_lists gap

end SpectrumAudit
