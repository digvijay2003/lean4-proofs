module

import Mathlib.Tactic

/-! # Day 3: the coin problem

A small version of mathlib PR #47257. After this file you should be able to explain that proof.
-/

namespace Day3

/-- The amount `k` can be paid with coins worth `m` and `n`. -/
def Payable (m n k : ℕ) : Prop := ∃ a b : ℕ, a * m + b * n = k

/-- Worked example: `11 = 2 * 3 + 1 * 5`. -/
theorem example0 : Payable 3 5 11 := by
  use 2, 1

theorem ex1 : Payable 3 5 8 := by
  sorry

-- Hint: `intro h`, then open `h` with `obtain`. `lia` solves whole-number arithmetic.
theorem ex2 : ¬ Payable 3 5 7 := by
  sorry

-- If two amounts can be paid, so can their sum.
theorem ex3 (m n j k : ℕ) (hj : Payable m n j) (hk : Payable m n k) : Payable m n (j + k) := by
  sorry

-- The "not both" half of the PR.
-- Hint: use `ex3` on `k` and `N - k`. Then `Nat.add_sub_cancel' hkN : k + (N - k) = N` helps.
theorem ex4 (m n k N : ℕ) (hN : ¬ Payable m n N) (hkN : k ≤ N) (hk : Payable m n k) :
    ¬ Payable m n (N - k) := by
  sorry

-- Harder. Every amount from 8 up can be paid.
-- Hint: check 8, 9 and 10 by hand (`interval_cases k`). For `k ≥ 11`, use `ih (k - 3)`.
theorem ex5 (k : ℕ) (hk : 8 ≤ k) : Payable 3 5 k := by
  induction k using Nat.strong_induction_on with
  | _ k ih => sorry

-- Harder. The full symmetry for coins 3 and 5.
-- Hint: one direction is `ex4` with `ex2`. For the other, `interval_cases k` gives 8 small cases.
theorem ex6 (k : ℕ) (hk : k ≤ 7) : Payable 3 5 k ↔ ¬ Payable 3 5 (7 - k) := by
  sorry

end Day3
