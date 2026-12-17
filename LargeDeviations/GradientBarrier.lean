module

public import Mathlib

/-!
# The energy barrier of a gradient diffusion

Take the one-dimensional diffusion in a potential `V`

  `dX_t = -V'(X_t) dt + √(2ε) dW_t`.

When the noise `ε` is small, Freidlin–Wentzell theory says that following a path
`γ : [0, T] → ℝ` costs the *action*

  `S_T(γ) = ¼ ∫₀ᵀ (γ'(t) + V'(γ(t)))² dt`,

in the sense that the probability of staying near `γ` is about `exp (-S_T(γ) / ε)`.
The time needed to escape from the bottom of a well then grows like `exp (Φ / ε)`,
where the *barrier* `Φ` is the smallest action needed to climb out.

This file proves the elementary half of the classical fact `Φ = V(top) - V(bottom)`:

* `climb_le_action`: every path pays at least the height it climbs,
  `V (γ T) - V (γ 0) ≤ S_T(γ)`.
* `escape_cost_ge_barrier`: the same statement for a path that runs from
  the bottom `m` of a well to the top `s`.
* `action_eq_climb_of_uphill`: a path that runs the gradient flow backwards, `γ' = V'(γ)`,
  pays exactly the height it climbs, so the bound is sharp.

The proof is two lines of calculus. First, `ab ≤ (a + b)² / 4` for all real `a` and `b`,
because the difference is `(a - b)² / 4`. Second, `V'(γ(t)) γ'(t)` is the derivative of
`V(γ(t))`, so it integrates to the height climbed.

## References

* M. I. Freidlin and A. D. Wentzell, *Random Perturbations of Dynamical Systems*, Springer.
* N. Berglund, *Kramers' law: validity, derivations and generalisations*,
  Markov Processes Relat. Fields 19 (2013).
-/

@[expose] public section

namespace LargeDeviations

/-- The Freidlin–Wentzell action of the path `γ` (with derivative `γ'`) on `[0, T]`, for the
diffusion `dX = -V'(X) dt + √(2ε) dW`. -/
noncomputable def action (V' γ γ' : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, (γ' t + V' (γ t)) ^ 2 / 4

/-- The algebra behind the whole argument: `ab ≤ (a + b)² / 4`. -/
theorem mul_le_sq_add_div_four (a b : ℝ) : a * b ≤ (a + b) ^ 2 / 4 := by
  nlinarith [sq_nonneg (a - b)]

/-- The height climbed by a path is the integral of `V'(γ(t)) γ'(t)`
(chain rule and the fundamental theorem of calculus). -/
theorem integral_eq_climb (V V' γ γ' : ℝ → ℝ) (T : ℝ)
    (hV : ∀ x, HasDerivAt V (V' x) x) (hγ : ∀ t, HasDerivAt γ (γ' t) t)
    (hV'c : Continuous V') (hγ'c : Continuous γ') :
    ∫ t in (0 : ℝ)..T, V' (γ t) * γ' t = V (γ T) - V (γ 0) := by
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := V ∘ γ)
    (fun t _ => (hV (γ t)).comp t (hγ t))
    (((hV'c.comp hγc).mul hγ'c).intervalIntegrable 0 T)

/-- **Every path pays at least the height it climbs.** -/
theorem climb_le_action (V V' γ γ' : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hV : ∀ x, HasDerivAt V (V' x) x) (hγ : ∀ t, HasDerivAt γ (γ' t) t)
    (hV'c : Continuous V') (hγ'c : Continuous γ') :
    V (γ T) - V (γ 0) ≤ action V' γ γ' T := by
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
  rw [← integral_eq_climb V V' γ γ' T hV hγ hV'c hγ'c, action]
  apply intervalIntegral.integral_mono_on hT
  · exact ((hV'c.comp hγc).mul hγ'c).intervalIntegrable 0 T
  · exact (((hγ'c.add (hV'c.comp hγc)).pow 2).div_const 4).intervalIntegrable 0 T
  · intro t _
    have key := mul_le_sq_add_div_four (V' (γ t)) (γ' t)
    rwa [add_comm (V' (γ t))] at key

/-- **Escaping a well costs at least the barrier.** A path that starts at the bottom `m` of a well
and reaches the top `s` has action at least `V s - V m`. -/
theorem escape_cost_ge_barrier (V V' γ γ' : ℝ → ℝ) (T m s : ℝ) (hT : 0 ≤ T)
    (hV : ∀ x, HasDerivAt V (V' x) x) (hγ : ∀ t, HasDerivAt γ (γ' t) t)
    (hV'c : Continuous V') (hγ'c : Continuous γ') (hstart : γ 0 = m) (hend : γ T = s) :
    V s - V m ≤ action V' γ γ' T := by
  rw [← hstart, ← hend]
  exact climb_le_action V V' γ γ' T hT hV hγ hV'c hγ'c

/-- **The bound is sharp.** A path that runs the gradient flow backwards (`γ' = V'(γ)`, straight
uphill) pays exactly the height it climbs. Such a path cannot start exactly at the bottom of the
well, but starting closer and closer to it brings the action as close to the barrier as wanted. -/
theorem action_eq_climb_of_uphill (V V' γ γ' : ℝ → ℝ) (T : ℝ)
    (hV : ∀ x, HasDerivAt V (V' x) x) (hγ : ∀ t, HasDerivAt γ (γ' t) t)
    (hV'c : Continuous V') (hγ'c : Continuous γ') (hup : ∀ t, γ' t = V' (γ t)) :
    action V' γ γ' T = V (γ T) - V (γ 0) := by
  rw [← integral_eq_climb V V' γ γ' T hV hγ hV'c hγ'c, action]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [hup t]
  ring

end LargeDeviations

end
