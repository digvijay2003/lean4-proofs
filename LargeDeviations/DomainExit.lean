module

public import Mathlib
public import LargeDeviations.GradientBarrierMulti

/-!
# Leaving a region, and reaching a target set

Two classical small-noise questions are the **exit problem** (how long until the process leaves a
region `D` around a stable point?) and the **first-passage problem** (how long until it first
reaches a target set `Q`, for example a quadrant `{x ≥ q₁, y ≥ q₂}` where two quantities both
exceed their thresholds?). In both cases the exponential rate is set by the cheapest way to reach
the boundary of the region.

For the gradient diffusion `dX = -∇V(X) dt + √(2ε) dW`, this file proves the lower bound:

* `exit_cost_ge`: a path that starts in `D` and ends outside `D` has action at least
  `c - V(start)`, where `c` is any lower bound for `V` on the boundary of `D`.
* `reach_cost_ge`: a path that starts outside `Q` and ends in `Q` has action at least
  `c - V(start)`, where `c` is any lower bound for `V` on the boundary of `Q`.

The topological step is `frontier_inter_nonempty`: a connected set that meets both `D` and its
complement meets the boundary of `D`. So a continuous path that leaves `D` crosses its boundary,
and the action up to that moment already pays for the climb.

## References

* M. I. Freidlin and A. D. Wentzell, *Random Perturbations of Dynamical Systems*, Springer,
  Chapter 4.
-/

@[expose] public section

namespace LargeDeviations

open Set

/-- A preconnected set that meets both `D` and its complement meets the frontier of `D`. -/
theorem frontier_inter_nonempty {X : Type*} [TopologicalSpace X] {s D : Set X}
    (hs : IsPreconnected s) (h₁ : (s ∩ D).Nonempty) (h₂ : (s \ D).Nonempty) :
    (s ∩ frontier D).Nonempty := by
  by_contra h
  -- Otherwise `s` lies in the union of the two disjoint open sets `interior D` and
  -- `interior Dᶜ`, and meets both.
  have hsub : s ⊆ interior D ∪ interior Dᶜ := by
    intro z hz
    rw [interior_compl]
    by_cases hc : z ∈ closure D
    · left
      by_contra hi
      exact h ⟨z, hz, hc, hi⟩
    · right
      exact hc
  obtain ⟨x, hxs, hxD⟩ := h₁
  obtain ⟨y, hys, hyD⟩ := h₂
  have hx : x ∈ interior D := (hsub hxs).resolve_right fun hx => interior_subset hx hxD
  have hy : y ∈ interior Dᶜ := (hsub hys).resolve_left fun hy => hyD (interior_subset hy)
  obtain ⟨z, -, hz₁, hz₂⟩ :=
    hs _ _ isOpen_interior isOpen_interior hsub ⟨x, hxs, hx⟩ ⟨y, hys, hy⟩
  exact interior_subset hz₂ (interior_subset hz₁)

namespace Multi

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- The action only grows with the length of the time interval. -/
theorem action_mono (gradV : E → E) (γ γ' : ℝ → E) {τ T : ℝ} (hτ : 0 ≤ τ) (hτT : τ ≤ T)
    (hgc : Continuous gradV) (hγc : Continuous γ) (hγ'c : Continuous γ') :
    action gradV γ γ' τ ≤ action gradV γ γ' T := by
  apply intervalIntegral.integral_mono_interval le_rfl hτ hτT
  · exact Filter.Eventually.of_forall fun t => by
      simp only [Pi.zero_apply]
      positivity
  · exact (((hγ'c.add (hgc.comp hγc)).norm.pow 2).div_const 4).intervalIntegrable 0 T

/-- **Leaving a region costs at least the lowest boundary height.** A path that starts in `D` and
ends outside `D` has action at least `c - V(γ 0)`, if `V ≥ c` on the boundary of `D`. -/
theorem exit_cost_ge (V : E → ℝ) (gradV : E → E) (γ γ' : ℝ → E) (T : ℝ) (D : Set E) (c : ℝ)
    (hT : 0 ≤ T) (hV : ∀ x, HasGradientAt V (gradV x) x) (hγ : ∀ t, HasDerivAt γ (γ' t) t)
    (hgc : Continuous gradV) (hγ'c : Continuous γ')
    (hin : γ 0 ∈ D) (hout : γ T ∉ D) (hc : ∀ x ∈ frontier D, c ≤ V x) :
    c - V (γ 0) ≤ action gradV γ γ' T := by
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
  -- The path crosses the boundary of `D` at some time `τ ∈ [0, T]`.
  obtain ⟨_, ⟨τ, hτ, rfl⟩, hfr⟩ := frontier_inter_nonempty
    (isPreconnected_Icc.image γ hγc.continuousOn)
    ⟨γ 0, ⟨0, ⟨le_rfl, hT⟩, rfl⟩, hin⟩ ⟨γ T, ⟨T, ⟨hT, le_rfl⟩, rfl⟩, hout⟩
  calc c - V (γ 0) ≤ V (γ τ) - V (γ 0) := by linarith [hc _ hfr]
    _ ≤ action gradV γ γ' τ := climb_le_action V gradV γ γ' τ hτ.1 hV hγ hgc hγ'c
    _ ≤ action gradV γ γ' T := action_mono gradV γ γ' hτ.1 hτ.2 hgc hγc hγ'c

/-- **Reaching a target set costs at least the lowest height on its boundary.** A path that starts
outside `Q` and ends in `Q` has action at least `c - V(γ 0)`, if `V ≥ c` on the boundary of `Q`. -/
theorem reach_cost_ge (V : E → ℝ) (gradV : E → E) (γ γ' : ℝ → E) (T : ℝ) (Q : Set E) (c : ℝ)
    (hT : 0 ≤ T) (hV : ∀ x, HasGradientAt V (gradV x) x) (hγ : ∀ t, HasDerivAt γ (γ' t) t)
    (hgc : Continuous gradV) (hγ'c : Continuous γ')
    (hstart : γ 0 ∉ Q) (hreach : γ T ∈ Q) (hc : ∀ x ∈ frontier Q, c ≤ V x) :
    c - V (γ 0) ≤ action gradV γ γ' T :=
  exit_cost_ge V gradV γ γ' T Qᶜ c hT hV hγ hgc hγ'c hstart (not_not.2 hreach)
    (by rwa [frontier_compl])

end Multi

end LargeDeviations

end
