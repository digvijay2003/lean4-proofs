module

public import Mathlib

/-!
# The energy barrier of a gradient diffusion in several dimensions

This is the version of `LargeDeviations.GradientBarrier` for a diffusion in any real inner
product space `E` (for example `ℝⁿ`):

  `dX_t = -∇V(X_t) dt + √(2ε) dW_t`.

The Freidlin–Wentzell action of a path `γ : [0, T] → E` is

  `S_T(γ) = ¼ ∫₀ᵀ ‖γ'(t) + ∇V(γ(t))‖² dt`.

The results and proofs are the same as in one dimension, with products replaced by inner
products:

* `climb_le_action`: every path pays at least the height it climbs,
  `V (γ T) - V (γ 0) ≤ S_T(γ)`.
* `escape_cost_ge_barrier`: a path from the bottom `m` of a well to a point `s` on its rim
  (for example a saddle point of `V`) costs at least `V s - V m`.
* `action_eq_climb_of_uphill`: a path that goes straight uphill, `γ' = ∇V(γ)`, pays exactly
  the height it climbs.

The algebra step is `⟪a, b⟫ ≤ ‖a + b‖² / 4`, because the difference is `‖a - b‖² / 4`.

## References

* M. I. Freidlin and A. D. Wentzell, *Random Perturbations of Dynamical Systems*, Springer.
-/

@[expose] public section

namespace LargeDeviations.Multi

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Freidlin–Wentzell action of the path `γ` (with derivative `γ'`) on `[0, T]`, for the
diffusion `dX = -∇V(X) dt + √(2ε) dW` whose potential has gradient `gradV`. -/
noncomputable def action (gradV : E → E) (γ γ' : ℝ → E) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, ‖γ' t + gradV (γ t)‖ ^ 2 / 4

/-- The algebra behind the whole argument: `⟪a, b⟫ ≤ ‖a + b‖² / 4`. -/
theorem inner_le_norm_add_sq_div_four (a b : E) : ⟪a, b⟫ ≤ ‖a + b‖ ^ 2 / 4 := by
  linarith [norm_add_sq_real a b, norm_sub_sq_real a b, sq_nonneg ‖a - b‖]

/-! Gradients (`HasGradientAt`) need a complete space, such as `ℝⁿ`. -/

variable [CompleteSpace E]

/-- The height climbed by a path is the integral of `⟪∇V(γ(t)), γ'(t)⟫`
(chain rule and the fundamental theorem of calculus). -/
theorem integral_eq_climb (V : E → ℝ) (gradV : E → E) (γ γ' : ℝ → E) (T : ℝ)
    (hV : ∀ x, HasGradientAt V (gradV x) x) (hγ : ∀ t, HasDerivAt γ (γ' t) t)
    (hgc : Continuous gradV) (hγ'c : Continuous γ') :
    ∫ t in (0 : ℝ)..T, ⟪gradV (γ t), γ' t⟫ = V (γ T) - V (γ 0) := by
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := V ∘ γ)
    (fun t _ => (hV (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ t))
    (((hgc.comp hγc).inner hγ'c).intervalIntegrable 0 T)

/-- **Every path pays at least the height it climbs.** -/
theorem climb_le_action (V : E → ℝ) (gradV : E → E) (γ γ' : ℝ → E) (T : ℝ) (hT : 0 ≤ T)
    (hV : ∀ x, HasGradientAt V (gradV x) x) (hγ : ∀ t, HasDerivAt γ (γ' t) t)
    (hgc : Continuous gradV) (hγ'c : Continuous γ') :
    V (γ T) - V (γ 0) ≤ action gradV γ γ' T := by
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
  rw [← integral_eq_climb V gradV γ γ' T hV hγ hgc hγ'c, action]
  apply intervalIntegral.integral_mono_on hT
  · exact ((hgc.comp hγc).inner hγ'c).intervalIntegrable 0 T
  · exact (((hγ'c.add (hgc.comp hγc)).norm.pow 2).div_const 4).intervalIntegrable 0 T
  · intro t _
    have key := inner_le_norm_add_sq_div_four (gradV (γ t)) (γ' t)
    rwa [add_comm (gradV (γ t))] at key

/-- **Escaping a well costs at least the barrier.** A path that starts at the bottom `m` of a well
and reaches the point `s` has action at least `V s - V m`. -/
theorem escape_cost_ge_barrier (V : E → ℝ) (gradV : E → E) (γ γ' : ℝ → E) (T : ℝ) (m s : E)
    (hT : 0 ≤ T) (hV : ∀ x, HasGradientAt V (gradV x) x) (hγ : ∀ t, HasDerivAt γ (γ' t) t)
    (hgc : Continuous gradV) (hγ'c : Continuous γ') (hstart : γ 0 = m) (hend : γ T = s) :
    V s - V m ≤ action gradV γ γ' T := by
  rw [← hstart, ← hend]
  exact climb_le_action V gradV γ γ' T hT hV hγ hgc hγ'c

/-- **The bound is sharp.** A path that goes straight uphill (`γ' = ∇V(γ)`) pays exactly the
height it climbs. -/
theorem action_eq_climb_of_uphill (V : E → ℝ) (gradV : E → E) (γ γ' : ℝ → E) (T : ℝ)
    (hV : ∀ x, HasGradientAt V (gradV x) x) (hγ : ∀ t, HasDerivAt γ (γ' t) t)
    (hgc : Continuous gradV) (hγ'c : Continuous γ') (hup : ∀ t, γ' t = gradV (γ t)) :
    action gradV γ γ' T = V (γ T) - V (γ 0) := by
  rw [← integral_eq_climb V gradV γ γ' T hV hγ hgc hγ'c, action]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have h := norm_add_sq_real (gradV (γ t)) (gradV (γ t))
  simp only [hup t]
  rw [real_inner_self_eq_norm_sq] at h ⊢
  linarith

end LargeDeviations.Multi

end
