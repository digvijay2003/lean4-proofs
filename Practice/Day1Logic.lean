module

import Mathlib.Tactic

/-! # Day 1: logic

Replace each `sorry` with your own proof. Put the cursor on a line and read the goal in the
Infoview (Ctrl+Shift+Enter opens it).

Tactics for today: `intro`, `exact`, `apply`, `constructor`, `obtain`, `left`, `right`, `use`.
Try not to use `tauto`, `grind` or `simp` today: they solve these in one step and teach you nothing.
-/

namespace Day1

variable (p q r : Prop)

/-- Worked example. Read it line by line in the Infoview. -/
theorem example0 : p → (p → q) → q := by
  intro hp h   -- assume `p` (call it `hp`) and `p → q` (call it `h`)
  apply h      -- to prove `q`, it is enough to prove `p`
  exact hp     -- and that is exactly `hp`

theorem ex1 : p → q → p := by
  sorry

-- Hint: `obtain ⟨hp, hq⟩ := h` opens an "and". `constructor` splits an "and" goal in two.
theorem ex2 : p ∧ q → q ∧ p := by
  sorry

-- Hint: `obtain hp | hq := h` gives two cases. `left` and `right` choose a side of the goal.
theorem ex3 : p ∨ q → q ∨ p := by
  sorry

theorem ex4 : (p → q) → (q → r) → (p → r) := by
  sorry

-- Hint: `¬p` means `p → False`, so `intro` works on it too.
theorem ex5 : (p → q) → ¬q → ¬p := by
  sorry

-- Hint: `obtain ⟨x, hP, hQ⟩ := h` opens an "exists". `use x` proves an "exists".
theorem ex6 (P Q : ℕ → Prop) : (∃ x, P x ∧ Q x) → ∃ x, P x := by
  sorry

-- Hint: `constructor` splits `↔` into two directions.
theorem ex7 : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) := by
  sorry

end Day1
