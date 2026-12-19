module

/-! Finite part of the connected example in Section 5. This check starts
after reduction to products of four angular kernel functions. It does not
assume the two-row table or identify the seven-dimensional PDE spaces. -/

public section
namespace Steklov

/-- In each slot, 0 stands for h, 1 for cosine and 2 for sine. The two
half-turns impose `allowed`; M and N are the signs of T₃ and T₁. The
angular potential is `a + b cos t`. The normal term adds `sin² t + cos t`,
so the coefficient that may change sign under interval reversal is `1+b`.
The last two claims classify the differing signs at threshold 6. -/
theorem connected_pairing :
    let Pair := Fin 3 × Fin 3
    let Word := Pair × Pair
    let turn (i : Fin 3) := if i = 0 then (1 : Int) else -1
    let refl (i : Fin 3) := if i = 2 then (-1 : Int) else 1
    let allowed (w : Word) := turn w.1.1 * turn w.1.2 = 1 ∧ turn w.2.1 * turn w.2.2 = 1
    let base (w : Word) := refl w.1.1 * refl w.1.2 * refl w.2.1 * refl w.2.2
    let M (w : Word) := base w * turn w.2.1
    let N (w : Word) := base w * turn w.1.1
    let partner (w : Word) := if M w = N w then w else (w.2,w.1)
    let eigen (r : Int) (i : Fin 3) := if i = 0 then 0 else r + i.val - 1
    let a (w : Word) := 2 * (eigen 1 w.1.1 + eigen 3 w.1.2 + eigen 2 w.2.1 + eigen 2 w.2.2)
    let b (w : Word) := eigen 1 w.1.1 - eigen 3 w.1.2 - eigen 2 w.2.1 + eigen 2 w.2.2
    let extra : Word := ((1,1),(0,0))
    (∀ w : Word, allowed w → allowed (partner w) ∧ partner (partner w) = w ∧
      M w = N (partner w) ∧ a w = a (partner w) ∧
      (1 + b w = 1 + b (partner w) ∨ 1 + b w = -(1 + b (partner w)))) ∧
    (allowed extra ∧ M extra = 1 ∧ N extra = -1 ∧ a extra + b extra = 6) ∧
    (∀ w : Word, allowed w → M w ≠ N w → 6 < a w - b w ∧ (w = extra ∨ 6 < a w + b w)) := by
  dsimp only
  refine ⟨?_, by decide, ?_⟩
  all_goals
    rintro ⟨⟨i,j⟩,k,l⟩
    revert i j k l
    decide +kernel

end Steklov
