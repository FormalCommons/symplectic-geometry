/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Frame
import TauCeti.Geometry.Manifold.Morse.Stable.Transversality

/-!
# The velocity on a stable manifold has no normal coordinates

Let `X` be a pseudo-gradient adapted to `f`, linear in a Morse chart `φ` of `f` at a critical
point `x`. Along `W^s(x)`, Tau Ceti's stable frame splits each tangent vector into its coordinates
along the stable manifold and its normal coordinates
(`TauCeti.IsAdaptedPseudoGradient.stableNormal`). Since `W^s(x)` is invariant under the flow of
`X`, the velocity `X y` at a point `y` of `W^s(x)` is tangent to it, so its normal coordinates
vanish.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.stableNormal_apply_eq_zero_of_mem_stableSet`: at a point `y` of
  `W^s(x)`, the normal coordinates of `X y` vanish.
* `TauCeti.IsAdaptedPseudoGradient.map_ker_mvfderiv_stableNormal_eq_top`: at a point `y` of
  `W^s(x)`, the normal coordinates map the kernel of `df_y` onto all coordinates of negative
  weight.

The first is a step of the proof of Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.surjective_trajectoryComparison`, stated on its own. The proof of
the second corrects a vector along the velocity `X y`, as the proof of that theorem does.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 4.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X)

/-- **The velocity has no normal coordinates.** If `X` is linear in a Morse chart `φ` of `f` at
`x`, then at each point `y` of `W^s(x)` the normal coordinates of `X y` vanish. -/
theorem stableNormal_apply_eq_zero_of_mem_stableSet {x : M} {φ : MorseChart E f x}
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {y : M} (hy : y ∈ hX.flow.stableSet x) :
    hX.stableNormal φ y (X y) = 0 :=
  (stableNormal_eq_zero_iff hφ hy _).2 (Submodule.subset_span
    (hX.mem_mtangentConeAt_of_isInvariant (Flow.isInvariant_stableSet hX.flow x) hy))

/-- **The stable normal coordinates map the level onto the normal space.** If `X` is linear in a
Morse chart `φ` of `f` at `x`, then at a point `y` of `W^s(x)` the stable normal coordinates at
`y` send the kernel of `df_y` onto all of the coordinates of negative weight. They kill `X y`;
where `df_y ≠ 0`, `f` strictly decreases along `X y`, so `ker df_y` and `X y` span `T_y M`, and
where `df_y = 0`, `ker df_y` is all of `T_y M`. -/
theorem map_ker_mvfderiv_stableNormal_eq_top {x : M} {φ : MorseChart E f x}
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {y : M} (hy : y ∈ hX.flow.stableSet x) :
    ((mvfderiv 𝓘(ℝ, E) f y).ker : Submodule ℝ (TangentSpace 𝓘(ℝ, E) y)).map
      (hX.stableNormal φ y : TangentSpace 𝓘(ℝ, E) y →ₗ[ℝ] ({i // φ.weight i < 0} → ℝ)) = ⊤ := by
  rw [eq_top_iff]
  rintro w -
  obtain ⟨v, rfl⟩ := surjective_stableNormal_of_mem hφ hy w
  simp only [Submodule.mem_map, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  by_cases hd : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y = 0
  · refine ⟨v, ?_, rfl⟩
    simp [mvfderiv_eq_zero_iff.2 hd]
  · have hd₀ : mvfderiv 𝓘(ℝ, E) f y (X y) ≠ 0 := (hX.mvfderiv_apply_lt_zero y hd).ne
    -- Correct `v` along the velocity, which the stable normal coordinates kill.
    refine ⟨v - (mvfderiv 𝓘(ℝ, E) f y v / mvfderiv 𝓘(ℝ, E) f y (X y)) • X y, ?_, ?_⟩
    · rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hd₀, sub_self]
    · rw [map_sub, map_smul, hX.stableNormal_apply_eq_zero_of_mem_stableSet hφ hy, smul_zero,
        sub_zero]

end IsAdaptedPseudoGradient

end TauCeti

end
