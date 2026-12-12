module

import Mathlib.Tactic

/-! # Day 2: numbers

Tactics for today: `rw`, `ring`, `linarith`, `positivity`, `obtain`, `use`, `induction`.
-/

open Finset

namespace Day2

/-- Worked example: `rw` replaces, `ring` finishes the algebra. -/
theorem example0 (a b : ℝ) (h : a = b + 1) : a * b = b ^ 2 + b := by
  rw [h]   -- replace `a` by `b + 1`
  ring     -- both sides are now the same polynomial

theorem ex1 (a b : ℝ) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  sorry

theorem ex2 (a b : ℝ) (h : a = 2 * b) : a ^ 2 = 4 * b ^ 2 := by
  sorry

-- Hint: `linarith` combines linear inequalities from your assumptions.
theorem ex3 (x y : ℝ) (h1 : 2 * x + 3 < y) (h2 : y < 7) : x < 2 := by
  sorry

-- Hint: first prove `have h : 0 ≤ (a - b) ^ 2 := by positivity`.
theorem ex4 (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  sorry

-- Hint: `a ∣ b` means "there is `x` with `b = a * x`", so `obtain ⟨x, hx⟩ := h1` works.
theorem ex5 (a b c : ℕ) (h1 : a ∣ b) (h2 : b ∣ c) : a ∣ c := by
  sorry

-- Hint: `Even a` means "there is `x` with `a = x + x`".
theorem ex6 (a b : ℤ) (ha : Even a) (hb : Even b) : Even (a + b) := by
  sorry

-- Hint: `Odd a` means "there is `x` with `a = 2 * x + 1`". Work out the new `x` on paper first.
theorem ex7 (a : ℤ) (ha : Odd a) : Odd (a ^ 2) := by
  sorry

-- Hint: the `zero` case is `simp`. In the `succ` case, start with `rw [sum_range_succ]`.
theorem ex8 (n : ℕ) : 2 * ∑ i ∈ range (n + 1), i = n * (n + 1) := by
  induction n with
  | zero => sorry
  | succ n ih => sorry

end Day2
