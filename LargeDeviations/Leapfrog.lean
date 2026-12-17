module

public import Mathlib
public import LargeDeviations.PlanarEquilibria

/-!
# The Störmer–Verlet (leapfrog) map

For a step size `h`, the Störmer–Verlet method for `x'' = f(x)` produces positions with
`x_{n+1} - 2 x_n + x_{n-1} = h² f(x_n)`. With the scaled velocity `y_n = (x_n - x_{n-1}) / h`,
one step is the map

  `y' = y + h f(x)`,   `x' = x + h y'`.

This file proves the basic structure of this map:

* `step_step_sub`: it reproduces the recurrence `x_{n+1} - 2 x_n + x_{n-1} = h² f(x_n)`.
* `step_bijective`: it is invertible, with an explicit inverse `stepInv`.
* `measurePreserving_step`: it **preserves area** (Lebesgue measure on the plane), for every
  measurable force `f`. This is why it is called a symplectic integrator.
* `unstable_eigenvalue` and `one_lt_unstable_eigenvalue`: for `f(x) = x` (the linear part at a
  saddle), the map is linear and has eigenvalue `λ = 1 + h²/2 + h √(1 + h²/4) > 1`, so the
  origin is a saddle of the map too.

Area preservation is what makes the separatrices of the map split by an exponentially small
amount instead of drifting apart; computing that splitting is a hard problem in exponential
asymptotics that this file does not attempt.

## References

* E. Hairer, C. Lubich and G. Wanner, *Geometric Numerical Integration*, Springer.
* V. F. Lazutkin, *Splitting of separatrices for the Chirikov standard map*,
  J. Math. Sci. 128 (2005).
-/

@[expose] public section

namespace LargeDeviations.Leapfrog

open MeasureTheory Matrix

/-- One step of the Störmer–Verlet method for `x'' = f(x)` with step size `h`:
`(x, y) ↦ (x + h (y + h f x), y + h f x)`. -/
def step (h : ℝ) (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + h * (p.2 + h * f p.1), p.2 + h * f p.1)

/-- The inverse step: `(x', y') ↦ (x' - h y', y' - h f (x' - h y'))`. -/
def stepInv (h : ℝ) (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 - h * p.2, p.2 - h * f (p.1 - h * p.2))

/-- **The map reproduces the Störmer–Verlet recurrence.** If `x₀, x₁, x₂` are the positions of
three consecutive points, then `x₂ - 2 x₁ + x₀ = h² f(x₁)`. -/
theorem step_step_sub (h : ℝ) (f : ℝ → ℝ) (p : ℝ × ℝ) :
    (step h f (step h f p)).1 - 2 * (step h f p).1 + p.1 = h ^ 2 * f (step h f p).1 := by
  simp only [step]
  ring

theorem stepInv_step (h : ℝ) (f : ℝ → ℝ) (p : ℝ × ℝ) : stepInv h f (step h f p) = p := by
  obtain ⟨x, y⟩ := p
  simp only [step, stepInv]
  have hx : x + h * (y + h * f x) - h * (y + h * f x) = x := by ring
  rw [hx, Prod.mk.injEq]
  constructor <;> ring

theorem step_stepInv (h : ℝ) (f : ℝ → ℝ) (p : ℝ × ℝ) : step h f (stepInv h f p) = p := by
  obtain ⟨x, y⟩ := p
  simp only [step, stepInv, Prod.mk.injEq]
  constructor <;> ring

/-- **The map is invertible.** -/
theorem step_bijective (h : ℝ) (f : ℝ → ℝ) : Function.Bijective (step h f) :=
  Function.bijective_iff_has_inverse.2 ⟨stepInv h f, stepInv_step h f, step_stepInv h f⟩

/-- A vertical shear `(x, y) ↦ (x, y + g x)` preserves area. -/
theorem measurePreserving_shear {g : ℝ → ℝ} (hg : Measurable g) :
    MeasurePreserving (fun p : ℝ × ℝ => (p.1, p.2 + g p.1)) volume volume :=
  (MeasurePreserving.id volume).skew_product (g := fun x y => y + g x)
    (measurable_snd.add (hg.comp measurable_fst))
    (Filter.Eventually.of_forall fun x => map_add_right_eq_self volume (g x))

/-- **The map preserves area.** For every measurable force `f`, one Störmer–Verlet step preserves
Lebesgue measure on the plane. -/
theorem measurePreserving_step (h : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    MeasurePreserving (step h f) volume volume := by
  -- The "kick" `(x, y) ↦ (x, y + h f x)` is a vertical shear.
  have kick := measurePreserving_shear (measurable_const.mul hf : Measurable fun x => h * f x)
  -- The "drift" `(x, y) ↦ (x + h y, y)` is a horizontal shear: swap, shear, swap back.
  have drift : MeasurePreserving (fun p : ℝ × ℝ => (p.1 + h * p.2, p.2)) volume volume :=
    (Measure.measurePreserving_swap.comp
      (measurePreserving_shear (measurable_const.mul measurable_id : Measurable fun x => h * x))).comp
      Measure.measurePreserving_swap
  exact drift.comp kick

/-- For the linear force `f(x) = x`, one step is the linear map with matrix
`!![1 + h², h; h, 1]`. -/
theorem step_linear (h x y : ℝ) :
    step h (fun x => x) (x, y) = ((1 + h ^ 2) * x + h * y, h * x + y) := by
  simp only [step, Prod.mk.injEq]
  constructor <;> ring

/-- **The saddle of the map.** The linear map `!![1 + h², h; h, 1]` has the eigenvalue
`λ = 1 + h²/2 + h √(1 + h²/4)`. Its determinant is `1`, so the other eigenvalue is `1 / λ`. -/
theorem unstable_eigenvalue (h : ℝ) :
    Module.End.HasEigenvalue (!![1 + h ^ 2, h; h, 1] : Matrix (Fin 2) (Fin 2) ℝ).mulVecLin
      (1 + h ^ 2 / 2 + h * Real.sqrt (1 + h ^ 2 / 4)) := by
  rw [hasEigenvalue_iff_fin_two, trace_fin_two, det_fin_two]
  have hs : Real.sqrt (1 + h ^ 2 / 4) ^ 2 = 1 + h ^ 2 / 4 := Real.sq_sqrt (by positivity)
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
  linear_combination h ^ 2 * hs

/-- For a positive step size, the eigenvalue `λ` is larger than `1`: the map stretches along one
direction and, since the determinant is `1`, shrinks along the other. -/
theorem one_lt_unstable_eigenvalue {h : ℝ} (hh : 0 < h) :
    1 < 1 + h ^ 2 / 2 + h * Real.sqrt (1 + h ^ 2 / 4) := by
  have : 0 < h * Real.sqrt (1 + h ^ 2 / 4) := mul_pos hh (Real.sqrt_pos.2 (by positivity))
  nlinarith [sq_nonneg h]

theorem det_step_matrix (h : ℝ) : (!![1 + h ^ 2, h; h, 1] : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
  rw [det_fin_two_of]
  ring

end LargeDeviations.Leapfrog

end
