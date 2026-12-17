# Large deviations in Lean 4

Formal proofs, in Lean 4 with Mathlib, of results from the small-noise theory of stochastic dynamics (Freidlin–Wentzell theory) and the geometry of the flows behind it.

## Background

These proofs grew out of work on numerical solvers for small-noise asymptotics of planar diffusions $dX_t = b(X_t)\,dt + \sqrt{2\varepsilon}\,S\,dW_t$:

- switching times between stable states,
- exit times from a region and first passage to a target set,
- networks of several stable states,
- ring-shaped valleys of minima,
- the separatrix splitting of the leapfrog integrator.

The solvers compute barriers and prefactors numerically. This repository proves in Lean the exact mathematical facts those computations rest on, in the settings where Mathlib makes that possible today.

## Overview

All results are fully proved: there is no `sorry`, and `#print axioms` shows only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

| # | Topic | File | Main results |
|---|---|---|---|
| 1 | Energy barrier, one dimension | [`GradientBarrier.lean`](LargeDeviations/GradientBarrier.lean) | `climb_le_action`, `escape_cost_ge_barrier`, `action_eq_climb_of_uphill` |
| 2 | Energy barrier, several dimensions | [`GradientBarrierMulti.lean`](LargeDeviations/GradientBarrierMulti.lean) | `Multi.climb_le_action`, `Multi.escape_cost_ge_barrier`, `Multi.action_eq_climb_of_uphill` |
| 3 | Exit and first-passage problems | [`DomainExit.lean`](LargeDeviations/DomainExit.lean) | `Multi.exit_cost_ge`, `Multi.reach_cost_ge`, `frontier_inter_nonempty` |
| 4 | Competing escape routes | [`LowestBarrier.lean`](LargeDeviations/LowestBarrier.lean) | `lowest_barrier_dominates`, `mean_time_barrier` |
| 5 | Saddles and stable points | [`PlanarEquilibria.lean`](LargeDeviations/PlanarEquilibria.lean) | `hasEigenvalue_iff_fin_two`, `saddle_of_det_neg`, `stable_of_det_pos_of_trace_neg` |
| 6 | The leapfrog map | [`Leapfrog.lean`](LargeDeviations/Leapfrog.lean) | `Leapfrog.step_step_sub`, `Leapfrog.step_bijective`, `Leapfrog.measurePreserving_step`, `Leapfrog.unstable_eigenvalue` |
| 7 | A ring of minima | [`RingOfMinima.lean`](LargeDeviations/RingOfMinima.lean) | `potential_antitone`, `hasGradientAt_zero_of_eq_zero` |

All names live in the namespace `LargeDeviations`. [`LargeDeviations.lean`](LargeDeviations.lean) imports everything.

## What is proved

### 1. The energy barrier in one dimension

For the diffusion $dX_t = -V'(X_t)\,dt + \sqrt{2\varepsilon}\,dW_t$, the Freidlin–Wentzell action of a path $\gamma$ on $[0, T]$ is

$$S_T(\gamma) = \frac14 \int_0^T \bigl(\gamma'(t) + V'(\gamma(t))\bigr)^2\,dt .$$

For $V$ and $\gamma$ with continuous derivatives:

| Theorem | Statement |
|---|---|
| `climb_le_action` | $V(\gamma(T)) - V(\gamma(0)) \le S_T(\gamma)$: every path pays at least the height it climbs. |
| `escape_cost_ge_barrier` | A path from the bottom $m$ of a well to the top $s$ has $S_T(\gamma) \ge V(s) - V(m)$. |
| `action_eq_climb_of_uphill` | Equality holds for paths that go straight uphill, $\gamma' = V'(\gamma)$, so the bound is sharp. |

Together these give the lower half of the classical fact that the escape barrier of a gradient system is the depth of the well. The proof uses $ab \le (a+b)^2/4$, the chain rule and the fundamental theorem of calculus.

### 2. The energy barrier in several dimensions

The same three theorems, in namespace `LargeDeviations.Multi`, for $dX_t = -\nabla V(X_t)\,dt + \sqrt{2\varepsilon}\,dW_t$ in any complete real inner product space (for example $\mathbb{R}^n$), with action

$$S_T(\gamma) = \frac14 \int_0^T \bigl\lVert\gamma'(t) + \nabla V(\gamma(t))\bigr\rVert^2\,dt .$$

The algebra step becomes $\langle a, b\rangle \le \lVert a+b\rVert^2/4$.

### 3. Exit and first-passage problems

How long until the process leaves a region $D$ around a stable point? How long until it first reaches a target set $Q$, such as the quadrant $\{x \ge q_1,\ y \ge q_2\}$ where two quantities both exceed their thresholds? In both cases the cost is set by the cheapest point on the boundary.

| Theorem | Statement |
|---|---|
| `Multi.exit_cost_ge` | If $V \ge c$ on the boundary of $D$, a path that starts in $D$ and ends outside it has $S_T(\gamma) \ge c - V(\gamma(0))$. |
| `Multi.reach_cost_ge` | If $V \ge c$ on the boundary of $Q$, a path that starts outside $Q$ and ends in it has $S_T(\gamma) \ge c - V(\gamma(0))$. |
| `frontier_inter_nonempty` | A connected set that meets both $D$ and its complement meets the boundary of $D$. So a continuous path that leaves $D$ crosses its boundary. |

### 4. Competing escape routes

When a system can escape over two saddles, or along two routes of a network of stable states, the rates $C_i e^{-\Phi_i/\varepsilon}$ add. For $C_1, C_2 > 0$:

| Theorem | Statement |
|---|---|
| `lowest_barrier_dominates` | $\varepsilon \log\bigl(C_1 e^{-\Phi_1/\varepsilon} + C_2 e^{-\Phi_2/\varepsilon}\bigr) \to -\min(\Phi_1, \Phi_2)$ as $\varepsilon \to 0^+$. |
| `mean_time_barrier` | The mean time $\tau(\varepsilon) = 1/\bigl(C_1 e^{-\Phi_1/\varepsilon} + C_2 e^{-\Phi_2/\varepsilon}\bigr)$ satisfies $\varepsilon \log \tau(\varepsilon) \to \min(\Phi_1, \Phi_2)$. |

Only the lowest barrier survives in the limit. At any fixed noise level, though, the higher route still contributes, which is why close routes must be separated before fitting a single barrier to data.

### 5. Saddles and stable points of planar systems

Near an equilibrium of $\dot x = b(x)$ in the plane, the flow is governed by the $2 \times 2$ Jacobian matrix $A$:

| Theorem | Statement |
|---|---|
| `hasEigenvalue_iff_fin_two` | $\mu$ is an eigenvalue of $A$ exactly when $\mu^2 - (\operatorname{tr} A)\,\mu + \det A = 0$ (over any field). |
| `saddle_of_det_neg` | If $\det A < 0$, then $A$ has a negative and a positive real eigenvalue: the equilibrium is a **saddle**. |
| `stable_of_det_pos_of_trace_neg` | If $\det A > 0$ and $\operatorname{tr} A < 0$, every complex eigenvalue of $A$ has negative real part: the equilibrium is **stable**. |

### 6. The Störmer–Verlet (leapfrog) map

One step of the leapfrog method for $x'' = f(x)$ with step size $h$ is the map $y' = y + h f(x)$, $x' = x + h y'$:

| Theorem | Statement |
|---|---|
| `Leapfrog.step_step_sub` | Consecutive positions satisfy $x_{n+1} - 2x_n + x_{n-1} = h^2 f(x_n)$. |
| `Leapfrog.step_bijective` | The map is invertible, with an explicit inverse. |
| `Leapfrog.measurePreserving_step` | For every measurable $f$, the map **preserves area** (Lebesgue measure on the plane). |
| `Leapfrog.unstable_eigenvalue` | At a saddle ($f(x) = x$), the map has eigenvalue $\lambda = 1 + h^2/2 + h\sqrt{1 + h^2/4}$, and $\lambda > 1$ for $h > 0$. |

### 7. A ring of minima under a non-gradient flow

Take the drift $b = -K\nabla U$, where $K$ need not be symmetric but $\langle v, Kv\rangle \ge 0$ for all $v$, and $U = \tfrac12 F^2 w$ with $w > 0$, so $U$ vanishes on the whole curve $\{F = 0\}$:

| Theorem | Statement |
|---|---|
| `potential_antitone` | Along every solution of $\dot x = -K\nabla U(x)$, $U$ never increases: it is a Lyapunov function. |
| `hasGradientAt_zero_of_eq_zero` | $\nabla U = 0$ wherever $F = 0$, so every point of the ring is an equilibrium. |

## What is not formalized

Mathlib defines Brownian motion but does not yet have stochastic integrals or stochastic differential equations, so the probabilistic statements (that the mean switching time really grows like $e^{\Phi/\varepsilon}/C$) are out of reach. The proofs here are the deterministic parts. Also not covered:

- quasi-potentials of non-gradient drifts and Eyring–Kramers prefactors;
- limit cycles and Floquet theory;
- the Hartman–Grobman theorem, which links a Jacobian to the nonlinear flow;
- the exponentially small asymptotics of separatrix splitting.

## Building

Install [elan](https://github.com/leanprover/elan), then:

```bash
lake exe cache get   # download prebuilt Mathlib
lake build
```

The project is pinned to Lean `v4.37.0-rc2` and Mathlib commit `871701f`.

## Using it in another project

Add to your `lakefile.toml`:

```toml
[[require]]
name = "LargeDeviations"
git = "https://github.com/digvijay2003/lean4-proofs.git"
rev = "main"
```

Run `lake update LargeDeviations`, then:

```lean
import LargeDeviations
open LargeDeviations

#check lowest_barrier_dominates
#check Leapfrog.measurePreserving_step
```

Your project must use a Mathlib version compatible with the one pinned here.

## References

- M. I. Freidlin and A. D. Wentzell, *Random Perturbations of Dynamical Systems*, Springer.
- N. Berglund, *Kramers' law: validity, derivations and generalisations*, Markov Processes Relat. Fields 19 (2013).
- M. W. Hirsch, S. Smale and R. L. Devaney, *Differential Equations, Dynamical Systems, and an Introduction to Chaos*, Academic Press.
- E. Hairer, C. Lubich and G. Wanner, *Geometric Numerical Integration*, Springer.
- V. F. Lazutkin, *Splitting of separatrices for the Chirikov standard map*, J. Math. Sci. 128 (2005).

## License

[Apache 2.0](LICENSE), the same license as Mathlib.
