module

public import Mathlib

/-!
# Saddles and stable points of planar systems

Near an equilibrium `x*` of a planar system `ẋ = b(x)`, the flow is governed by the
linearisation `ẏ = A y`, where `A` is the `2 × 2` Jacobian matrix of `b` at `x*`. Its type
is read off from the trace and the determinant of `A`:

* `saddle_of_det_neg`: if `det A < 0`, then `A` has a negative and a positive real eigenvalue,
  so the equilibrium is a **saddle**: one direction attracts and one repels. Saddles are the
  mountain passes that noise-driven paths cross when they escape a well.
* `stable_of_det_pos_of_trace_neg`: if `det A > 0` and `trace A < 0`, then every eigenvalue
  of `A`, real or complex, has negative real part, so the equilibrium is **stable**
  (a stable node or a stable focus).

Both follow from `hasEigenvalue_iff_fin_two`: the eigenvalues of a `2 × 2` matrix are the roots
of `μ² - (trace A) μ + det A`.

This file proves the linear algebra only. Passing from the linearisation to the nonlinear
system is the Hartman–Grobman theorem, which is not formalized here.

## References

* M. W. Hirsch, S. Smale and R. L. Devaney, *Differential Equations, Dynamical Systems, and an
  Introduction to Chaos*, Academic Press, Chapter 4.
-/

@[expose] public section

namespace LargeDeviations

open Matrix

/-- The eigenvalues of a `2 × 2` matrix over a field are the roots of
`μ² - (trace A) μ + det A`. -/
theorem hasEigenvalue_iff_fin_two {K : Type*} [Field K] (A : Matrix (Fin 2) (Fin 2) K) (μ : K) :
    Module.End.HasEigenvalue A.mulVecLin μ ↔ μ ^ 2 - A.trace * μ + A.det = 0 := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, charpoly_mulVecLin, charpoly_fin_two]
  simp

/-- **Negative determinant gives a saddle.** If `det A < 0`, then `A` has a negative real
eigenvalue and a positive real eigenvalue. -/
theorem saddle_of_det_neg (A : Matrix (Fin 2) (Fin 2) ℝ) (hdet : A.det < 0) :
    ∃ μ₁ μ₂ : ℝ, μ₁ < 0 ∧ 0 < μ₂ ∧
      Module.End.HasEigenvalue A.mulVecLin μ₁ ∧ Module.End.HasEigenvalue A.mulVecLin μ₂ := by
  set t := A.trace
  set d := A.det
  -- The two roots are `(t ± s) / 2`, where `s = √(t² - 4d) > |t|`.
  set s := Real.sqrt (t ^ 2 - 4 * d)
  have hs : s ^ 2 = t ^ 2 - 4 * d := Real.sq_sqrt (by nlinarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hts : t < s := by nlinarith
  have hts' : -t < s := by nlinarith
  refine ⟨(t - s) / 2, (t + s) / 2, by linarith, by linarith, ?_, ?_⟩
  · rw [hasEigenvalue_iff_fin_two]
    linear_combination hs / 4
  · rw [hasEigenvalue_iff_fin_two]
    linear_combination hs / 4

/-- **Positive determinant and negative trace give a stable point.** If `det A > 0` and
`trace A < 0`, then every complex eigenvalue of `A` has negative real part. -/
theorem stable_of_det_pos_of_trace_neg (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : 0 < A.det) (htr : A.trace < 0) (μ : ℂ)
    (hμ : Module.End.HasEigenvalue (A.map ((↑) : ℝ → ℂ)).mulVecLin μ) :
    μ.re < 0 := by
  rw [hasEigenvalue_iff_fin_two, trace_fin_two, det_fin_two] at hμ
  rw [trace_fin_two] at htr
  rw [det_fin_two] at hdet
  set t := A 0 0 + A 1 1
  set d := A 0 0 * A 1 1 - A 0 1 * A 1 0
  -- Split `μ² - t μ + d = 0` into its real and imaginary parts.
  have hre : μ.re ^ 2 - μ.im ^ 2 - t * μ.re + d = 0 := by
    have := congrArg Complex.re hμ
    simp [pow_two] at this
    linear_combination this
  have him : μ.im * (2 * μ.re - t) = 0 := by
    have := congrArg Complex.im hμ
    simp [pow_two] at this
    linear_combination this
  rcases mul_eq_zero.1 him with h | h
  · -- A real eigenvalue: if it were `≥ 0`, then `μ² - t μ + d > 0`.
    rw [h] at hre
    by_contra hpos
    nlinarith
  · -- A complex eigenvalue: its real part is `t / 2 < 0`.
    linarith

end LargeDeviations

end
