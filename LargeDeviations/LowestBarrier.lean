module

public import Mathlib

/-!
# The lowest barrier dominates

When a noisy system can escape through two routes (for example over two different saddle points),
each route `i` contributes a rate `Cᵢ e^{-Φᵢ/ε}`, and the rates add. The same happens in a
network of several stable states, where the transition rates of competing routes add up.

This file proves that on the logarithmic scale only the lowest barrier survives as the noise
`ε` goes to zero:

* `lowest_barrier_dominates`:
  `ε · log (C₁ e^{-Φ₁/ε} + C₂ e^{-Φ₂/ε}) → -min Φ₁ Φ₂` as `ε → 0⁺`.
* `mean_time_barrier`: the mean time `1 / (C₁ e^{-Φ₁/ε} + C₂ e^{-Φ₂/ε})` satisfies
  `ε · log τ → min Φ₁ Φ₂`.

The prefactors `C₁` and `C₂` do not matter in the limit, but at any fixed noise level the higher
barrier still contributes. When the two barriers are close, that contribution is large, which is
why the two routes have to be separated before fitting a single barrier to data.

The proof squeezes the sum between `C₁ e^{-Φ₁/ε}` and `(C₁ + C₂) e^{-Φ₁/ε}` when `Φ₁ ≤ Φ₂`.
-/

@[expose] public section

namespace LargeDeviations

open Filter Topology Real

/-- The case `Φ₁ ≤ Φ₂` of `lowest_barrier_dominates`. -/
theorem lowest_barrier_dominates_of_le {C₁ C₂ Φ₁ Φ₂ : ℝ} (h₁ : 0 < C₁) (h₂ : 0 < C₂)
    (hΦ : Φ₁ ≤ Φ₂) :
    Tendsto (fun ε => ε * log (C₁ * exp (-Φ₁ / ε) + C₂ * exp (-Φ₂ / ε))) (𝓝[>] 0)
      (𝓝 (-Φ₁)) := by
  -- Both bounds `ε * k - Φ₁` tend to `-Φ₁`.
  have lim (k : ℝ) : Tendsto (fun ε : ℝ => ε * k - Φ₁) (𝓝[>] 0) (𝓝 (-Φ₁)) := by
    have h0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (h0.mul_const k).sub_const Φ₁
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (lim (log C₁)) (lim (log (C₁ + C₂)))
    ?_ ?_
  · -- Lower bound: the sum is at least its first term.
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hA : 0 < C₁ * exp (-Φ₁ / ε) := by positivity
    have hS : C₁ * exp (-Φ₁ / ε) ≤ C₁ * exp (-Φ₁ / ε) + C₂ * exp (-Φ₂ / ε) :=
      le_add_of_nonneg_right (by positivity)
    have hlog := log_le_log hA hS
    rw [log_mul h₁.ne' (exp_pos _).ne', log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hε.le
    have hcancel : ε * (-Φ₁ / ε) = -Φ₁ := by field_simp
    linarith [mul_add ε (log C₁) (-Φ₁ / ε)]
  · -- Upper bound: both exponentials are at most `exp (-Φ₁ / ε)`.
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hexp : exp (-Φ₂ / ε) ≤ exp (-Φ₁ / ε) :=
      exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith) hε.le)
    have hA : 0 < C₁ * exp (-Φ₁ / ε) + C₂ * exp (-Φ₂ / ε) := by positivity
    have hS : C₁ * exp (-Φ₁ / ε) + C₂ * exp (-Φ₂ / ε) ≤ (C₁ + C₂) * exp (-Φ₁ / ε) := by
      nlinarith
    have hlog := log_le_log hA hS
    rw [log_mul (by positivity) (exp_pos _).ne', log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hε.le
    have hcancel : ε * (-Φ₁ / ε) = -Φ₁ := by field_simp
    linarith [mul_add ε (log (C₁ + C₂)) (-Φ₁ / ε)]

/-- **The lowest barrier dominates.** For two escape routes with prefactors `C₁, C₂ > 0` and
barriers `Φ₁, Φ₂`, `ε · log (C₁ e^{-Φ₁/ε} + C₂ e^{-Φ₂/ε}) → -min Φ₁ Φ₂` as `ε → 0⁺`. -/
theorem lowest_barrier_dominates {C₁ C₂ Φ₁ Φ₂ : ℝ} (h₁ : 0 < C₁) (h₂ : 0 < C₂) :
    Tendsto (fun ε => ε * log (C₁ * exp (-Φ₁ / ε) + C₂ * exp (-Φ₂ / ε))) (𝓝[>] 0)
      (𝓝 (-min Φ₁ Φ₂)) := by
  rcases le_total Φ₁ Φ₂ with h | h
  · rw [min_eq_left h]
    exact lowest_barrier_dominates_of_le h₁ h₂ h
  · rw [min_eq_right h]
    exact (lowest_barrier_dominates_of_le h₂ h₁ h).congr fun ε => by rw [add_comm]

/-- **The mean escape time sees the lowest barrier.** If the mean time is the inverse of the total
rate, `τ(ε) = 1 / (C₁ e^{-Φ₁/ε} + C₂ e^{-Φ₂/ε})`, then `ε · log τ(ε) → min Φ₁ Φ₂`. -/
theorem mean_time_barrier {C₁ C₂ Φ₁ Φ₂ : ℝ} (h₁ : 0 < C₁) (h₂ : 0 < C₂) :
    Tendsto (fun ε => ε * log (1 / (C₁ * exp (-Φ₁ / ε) + C₂ * exp (-Φ₂ / ε)))) (𝓝[>] 0)
      (𝓝 (min Φ₁ Φ₂)) := by
  have h := (lowest_barrier_dominates (Φ₁ := Φ₁) (Φ₂ := Φ₂) h₁ h₂).neg
  rw [neg_neg] at h
  refine h.congr fun ε => ?_
  rw [one_div, log_inv, mul_neg]

end LargeDeviations

end
