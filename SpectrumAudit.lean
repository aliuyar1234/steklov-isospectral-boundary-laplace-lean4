module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card

/-!
# Question 1.11: multiplicities versus ordered eigenvalue lists

This independent check uses Lean and Mathlib v4.37.0 only. Run it from R2-05C
with `lake env lean -DautoImplicit=false -DwarningAsError=true SpectrumAudit.lean`.

Source comparison for `Steklov.question_1_11` at bce5481 (Steklov.lean:110–174):

* Girouard, Parnovski, Polterovich and Sher, arXiv:1311.5533v1, §1.1 (1.1),
  write D on smooth boundary functions, Dφ = ∂ν(Hφ). For Dφ = σφ, Hφ witnesses
  `st σ φ`. Conversely a witness u has smooth trace φ, and uniqueness in lines
  170–171 identifies u with Hφ. Thus `st` describes the entire kernel, including
  its zero vector. The trace is a linear bijection on the solution space.
* Lines 128–152 give the whole boundary, the pullback metric diag(1,a,k) and
  the outward unit normal. In `lap` (163–165) the density is √(ak), and the
  inverse coefficients are 1, 1/a, 1/k. This is exactly the intrinsic operator
  on each face, with independent smooth data. See Levitin, Mangoubi and
  Polterovich, Topics in Spectral Geometry (May 29, 2023), Def. 1.2.3 and
  (1.2.11). Definitions 1.1.11 and 6.2.1 give multiplicity as the dimension
  and isospectrality as equality of multisets. All equations have real
  coefficients, so real bases also give complex bases by complexification.
* `spectrum` (166–168) requires membership to be equivalent to solving the
  equation, and proves finite dimension at every real parameter. Both examples
  share s, with s 0 = 3, l 0 = r 0 = 6 and l 1 = r 1 + 1. GPPS §2.3 identifies
  multisets with their nondecreasing enumerations. This file compares any such
  lists starting at index zero. It does not prove existence of enumerations,
  regularity of weak solutions, or a spectral theorem for L² operators.

The source comparison above is prose. This file proves the list lemmas without
importing Steklov. QuestionLists.lean applies `compare_lists` to the witnesses
of `Steklov.question_1_11`. The geometric theorem needs no lists.

GPPS, pages 1, 3 and 7: https://arxiv.org/pdf/1311.5533v1
LMP, pages 17, 24–25 and 207: https://metaphor.ethz.ch/x/2025/fs/401-4444-25L/l4.pdf
-/

@[expose] public section
namespace SpectrumAudit

/-- Count all occurrences, with an infinite fibre counted as infinity, never zero. -/
def Lists (m : ℝ → ℕ) (a : ℕ → ℝ) : Prop :=
  Monotone a ∧ ∀ x : ℝ, {j | a j = x}.encard = m x

private theorem not_smaller {m : ℝ → ℕ} {a b : ℕ → ℝ} {k : ℕ}
    (ha : Lists m a) (hb : Lists m b) (agree : ∀ i < k, a i = b i) : ¬ a k < b k := by
  intro lt
  -- All occurrences of a k in b must precede k; a has at least one more.
  have sub : {i | b i = a k} ⊂ {i | a i = a k} := by
    constructor
    · intro i hi
      have h : i < k := lt_of_not_ge fun le => (lt.trans_le (hb.1 le)).ne (Eq.symm hi)
      exact (agree i h).trans hi
    · intro h
      exact lt.ne' (h (show k ∈ {i | a i = a k} from rfl))
  have fin := Set.finite_of_encard_eq_coe (hb.2 (a k))
  exact (fin.encard_lt_encard sub).ne ((hb.2 _).trans (ha.2 _).symm)

theorem ordered_eq_iff {m n : ℝ → ℕ} {a b : ℕ → ℝ} (ha : Lists m a) (hb : Lists n b) :
    (∀ j, a j = b j) ↔ m = n := by
  constructor
  · intro h
    obtain rfl := funext h
    funext x
    exact ENat.natCast_inj.mp ((ha.2 x).symm.trans (hb.2 x))
  · rintro rfl k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      exact le_antisymm (le_of_not_gt (not_smaller hb ha (fun i hi => (ih i hi).symm)))
        (le_of_not_gt (not_smaller ha hb ih))

theorem compare_lists {s l r : ℝ → ℕ} (h : l 1 = r 1 + 1) {σ τ μ ν : ℕ → ℝ}
    (hs : Lists s σ) (ht : Lists s τ) (hl : Lists l μ) (hr : Lists r ν) :
    (∀ j, σ j = τ j) ∧ ¬ (∀ j, μ j = ν j) := by
  refine ⟨(ordered_eq_iff hs ht).mpr rfl, fun eq => ?_⟩
  have e := congrFun ((ordered_eq_iff hl hr).mp eq) 1
  exact (Nat.lt_succ_self (r 1)).ne (e.symm.trans h)

#print axioms ordered_eq_iff
#print axioms compare_lists

end SpectrumAudit
