# Large deviations in Lean 4

Formal proofs, in Lean 4 with Mathlib, of results from the small-noise theory of stochastic dynamics (Freidlin–Wentzell theory).

## What is proved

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

There is no `sorry`: `#print axioms` shows only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Layout

| File | Contents |
|---|---|
| [`LargeDeviations/GradientBarrier.lean`](LargeDeviations/GradientBarrier.lean) | The action and the three theorems above |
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

## License

[Apache 2.0](LICENSE), the same license as Mathlib.
