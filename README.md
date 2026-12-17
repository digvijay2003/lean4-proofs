# Large deviations in Lean 4

Formal proofs, in Lean 4 with Mathlib, of results from the small-noise theory of stochastic dynamics (Freidlin–Wentzell theory) and the stability of planar systems.

## What is proved

### 1. The energy barrier in one dimension

Consider the one-dimensional diffusion in a potential $V$:

$$dX_t = -V'(X_t)\,dt + \sqrt{2\varepsilon}\,dW_t .$$

The Freidlin–Wentzell action of a path $\gamma$ on $[0, T]$ is

$$S_T(\gamma) = \frac14 \int_0^T \bigl(\gamma'(t) + V'(\gamma(t))\bigr)^2\,dt .$$

For $V$ and $\gamma$ with continuous derivatives:

| Theorem | Statement |
|---|---|
| `climb_le_action` | $V(\gamma(T)) - V(\gamma(0)) \le S_T(\gamma)$: every path pays at least the height it climbs. |
| `escape_cost_ge_barrier` | A path from the bottom $m$ of a well to the top $s$ has $S_T(\gamma) \ge V(s) - V(m)$. |
| `action_eq_climb_of_uphill` | Equality holds for paths that go straight uphill, $\gamma' = V'(\gamma)$, so the bound is sharp. |

Together these give the lower half of the classical fact that the escape barrier of a gradient system is the depth of the well, $V(s) - V(m)$. The proof uses $ab \le (a+b)^2/4$, the chain rule and the fundamental theorem of calculus.

### 2. The energy barrier in several dimensions

The same three theorems, in namespace `LargeDeviations.Multi`, for the diffusion $dX_t = -\nabla V(X_t)\,dt + \sqrt{2\varepsilon}\,dW_t$ in any complete real inner product space (for example $\mathbb{R}^n$), with action

$$S_T(\gamma) = \frac14 \int_0^T \bigl\lVert\gamma'(t) + \nabla V(\gamma(t))\bigr\rVert^2\,dt .$$

The algebra step becomes $\langle a, b\rangle \le \lVert a+b\rVert^2/4$.

### 3. Saddles and stable points of planar systems

Near an equilibrium of $\dot x = b(x)$ in the plane, the flow is governed by the $2 \times 2$ Jacobian matrix $A$. For a real $2 \times 2$ matrix $A$:

| Theorem | Statement |
|---|---|
| `hasEigenvalue_iff_fin_two` | $\mu$ is an eigenvalue of $A$ exactly when $\mu^2 - (\operatorname{tr} A)\,\mu + \det A = 0$ (over any field). |
| `saddle_of_det_neg` | If $\det A < 0$, then $A$ has a negative and a positive real eigenvalue: the equilibrium is a **saddle**. |
| `stable_of_det_pos_of_trace_neg` | If $\det A > 0$ and $\operatorname{tr} A < 0$, then every complex eigenvalue of $A$ has negative real part: the equilibrium is **stable**. |

Saddles are the mountain passes that noise-driven paths cross when they escape a well. This part proves the linear algebra only; passing from the Jacobian to the nonlinear system (the Hartman–Grobman theorem) is not formalized.

There is no `sorry` anywhere: `#print axioms` shows only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Layout

| File | Contents |
|---|---|
| [`LargeDeviations/GradientBarrier.lean`](LargeDeviations/GradientBarrier.lean) | Section 1: the action and the barrier theorems in one dimension |
| [`LargeDeviations/GradientBarrierMulti.lean`](LargeDeviations/GradientBarrierMulti.lean) | Section 2: the same in several dimensions |
| [`LargeDeviations/PlanarEquilibria.lean`](LargeDeviations/PlanarEquilibria.lean) | Section 3: classifying the equilibria of planar systems |
| [`LargeDeviations.lean`](LargeDeviations.lean) | Imports the whole library |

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

#check climb_le_action
```

Your project must use a Mathlib version compatible with the one pinned here.

## References

- M. I. Freidlin and A. D. Wentzell, *Random Perturbations of Dynamical Systems*, Springer.
- N. Berglund, *Kramers' law: validity, derivations and generalisations*, Markov Processes Relat. Fields 19 (2013).
- M. W. Hirsch, S. Smale and R. L. Devaney, *Differential Equations, Dynamical Systems, and an Introduction to Chaos*, Academic Press.

## License

[Apache 2.0](LICENSE), the same license as Mathlib.
