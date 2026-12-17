module

public import Mathlib

/-!
# A ring of minima under a non-gradient flow

Consider the drift `b = -K ∇U`, where `K` is a linear map whose symmetric part is positive
semidefinite (`⟪v, K v⟫ ≥ 0` for every `v`), but `K` itself need not be symmetric. Such a drift is
not a gradient, and the system is out of equilibrium, yet `U` still controls the noiseless flow.

Take the potential `U = ½ F² w` with `w > 0`. It is zero exactly on the zero set `{F = 0}`, which
can be a curve, for example an ellipse: a whole **ring of minima** instead of a single point.

* `potential_antitone`: along every solution of `ẋ = -K ∇U(x)`, the potential `U` never
  increases. So `U` is a Lyapunov function, and the flow runs downhill towards the minima.
* `hasGradientAt_zero_of_eq_zero`: the gradient of `U = ½ F² w` vanishes at every point where
  `F = 0`. So every point of the ring is an equilibrium of the drift `-K ∇U`.

## References

* M. I. Freidlin and A. D. Wentzell, *Random Perturbations of Dynamical Systems*, Springer.
-/

@[expose] public section

namespace LargeDeviations

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **The potential never increases along the flow.** If `x` solves `ẋ = -K ∇U(x)` and
`⟪v, K v⟫ ≥ 0` for every `v`, then `t ↦ U (x t)` is antitone. -/
theorem potential_antitone (U : E → ℝ) (gradU : E → E) (K : E →L[ℝ] E) (x : ℝ → E)
    (hU : ∀ y, HasGradientAt U (gradU y) y) (hK : ∀ v, 0 ≤ ⟪v, K v⟫)
    (hx : ∀ t, HasDerivAt x (-K (gradU (x t))) t) :
    Antitone (U ∘ x) := by
  refine antitone_of_hasDerivAt_nonpos
    (f' := fun t => ⟪gradU (x t), -K (gradU (x t))⟫)
    (fun t => (hU (x t)).hasFDerivAt.comp_hasDerivAt t (hx t)) fun t => ?_
  simp only [Pi.zero_apply, inner_neg_right, neg_nonpos]
  exact hK _

/-- **Every point of the ring is an equilibrium.** The gradient of `U = ½ F² w` is zero wherever
`F = 0`, so the drift `-K ∇U` vanishes there too. -/
theorem hasGradientAt_zero_of_eq_zero {F w : E → ℝ} {F' w' : StrongDual ℝ E} {x : E}
    (hF : HasFDerivAt F F' x) (hw : HasFDerivAt w w' x) (h0 : F x = 0) :
    HasGradientAt (fun y => F y ^ 2 * w y / 2) 0 x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_zero]
  have h := ((hF.pow 2).mul hw).mul_const (1 / 2 : ℝ)
  convert h using 1
  · funext y
    simp only [Pi.mul_apply]
    ring
  · simp [h0]

end LargeDeviations

end
