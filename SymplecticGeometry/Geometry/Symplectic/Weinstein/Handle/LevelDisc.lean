/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.StableDisc
import SymplecticGeometry.Geometry.Manifold.Flow.Radial
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.AttachingSphere

/-!
# The stable disc of a Weinstein structure as the flow-out of a radial core

Let `(ω, X, f)` be a Weinstein structure on a Hausdorff manifold `M`, and let `j : F → M` be a
map from a real normed space, differentiable on the ball `ball 0 r₀`, along which the Liouville
field is the radial field `v ↦ -a • v` pushed forward by `j`: `X (j v) = dj_v (-a • v)` for
`v ∈ ball 0 r₀`. Then the flow moves `j v` along the ray `s ↦ j (e^{-a s} • v)` as long as
`e^{-a s} • v` stays in the ball, and when `0 < a` the image `j '' ball 0 r₀` lies in the stable
set of `j 0`.

These are the general facts of `SymplecticGeometry.Geometry.Manifold.Flow.Radial` about Tau
Ceti's `TauCeti.globalFlow`, for the flow of the Liouville field.

If moreover `f (j v) = f p - ‖v‖ ^ 2` on the ball and `f` has no critical point in
`f ⁻¹' Ico c' (f p)`, then for `v ≠ 0` the orbit of `j v` meets every level `ℓ ∈ Ioo c' (f p)`:
backwards by `IsWeinsteinStructure.exists_nonpos_flow_apply_eq` when `ℓ ≤ f (j v)`, and along
the ray of `v` otherwise, by `TauCeti.exists_globalFlow_apply_eq_apply_smul_of_sub_lt_sq`.
When `f p - ℓ < r₀ ^ 2`, the point where it crosses that level is `j ((√(f p - ℓ) / ‖v‖) • v)`,
by the uniqueness of the crossing time (`IsWeinsteinStructure.eq_levelCrossingTime_iff_of_mem_Ioo`).

## Main declarations

* `SymplecticGeometry.IsWeinsteinStructure.flow_apply_eq_apply_exp_smul`: the flow moves `j v`
  at time `t` to `j (e^{-a t} • v)`, whenever `e^{-a t} ‖v‖ < r₀`.
* `SymplecticGeometry.IsWeinsteinStructure.image_ball_subset_stableSet`: for `0 < a`, the image
  `j '' ball 0 r₀` lies in the stable set of `j 0`.
* `SymplecticGeometry.IsWeinsteinStructure.exists_flow_apply_eq_of_mem_Ioo`: the orbit of
  `j v`, for `v ≠ 0`, meets each level in `Ioo c' (f p)`.
* `SymplecticGeometry.IsWeinsteinStructure.flow_levelCrossingTime_eq_apply_smul`: where
  `f p - ℓ < r₀ ^ 2`, it crosses the level `ℓ` at `j ((√(f p - ℓ) / ‖v‖) • v)`.

## References

* [J. Milnor, *Morse Theory*], §3
* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  the proof of Proposition 13.12
-/

public section

open Metric Set TauCeti
open scoped Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M]
  [T2Space M]
  {ω : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace IsWeinsteinStructure

variable (hW : IsWeinsteinStructure ω X f) {j : F → M} {r₀ a : ℝ}

/-- **The flow along a radial core.** Let `j : F → M` be differentiable on `ball 0 r₀`, and let
the Liouville field at `j v` be the image under `dj_v` of `-a • v`, for `v ∈ ball 0 r₀`. For
`v ∈ ball 0 r₀` and a time `t` with `e^{-a t} ‖v‖ < r₀`, the flow moves `j v` at time `t` to
`j (e^{-a t} • v)`. -/
theorem flow_apply_eq_apply_exp_smul
    (hj : MDifferentiableOn 𝓘(ℝ, F) 𝓘(ℝ, E) j (ball 0 r₀))
    (hjX : ∀ v ∈ ball (0 : F) r₀, X (j v) = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) j v (-a • v))
    {v : F} (hv : v ∈ ball (0 : F) r₀) {t : ℝ} (ht : Real.exp (-a * t) * ‖v‖ < r₀) :
    hW.flow t (j v) = j (Real.exp (-a * t) • v) := by
  rw [hW.flow_def]
  exact globalFlow_apply_eq_apply_exp_smul _ _ hj hjX hv ht

variable {p : M} {c' ℓ : ℝ}

/-- **The orbits of a radial core meet the levels below the top.** Let `j` be a radial core as
in `flow_apply_eq_apply_exp_smul`, with `a ≠ 0`, on which `f (j v) = f p - ‖v‖ ^ 2`, and let
`f` have no critical point in `f ⁻¹' Ico c' (f p)`. For `v ∈ ball 0 r₀` with `v ≠ 0`, the orbit
of `j v` meets every level `f ⁻¹' {ℓ}` with `ℓ ∈ Ioo c' (f p)`. -/
theorem exists_flow_apply_eq_of_mem_Ioo
    (hj : MDifferentiableOn 𝓘(ℝ, F) 𝓘(ℝ, E) j (ball 0 r₀))
    (hjX : ∀ v ∈ ball (0 : F) r₀, X (j v) = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) j v (-a • v))
    (hjf : ∀ v ∈ ball (0 : F) r₀, f (j v) = f p - ‖v‖ ^ 2) (ha : a ≠ 0)
    (hc : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ico c' (f p) = ∅) {v : F}
    (hv : v ∈ ball (0 : F) r₀) (hv0 : v ≠ 0) (hℓ : ℓ ∈ Ioo c' (f p)) :
    ∃ t, f (hW.flow t (j v)) = ℓ := by
  rcases le_or_gt ℓ (f (j v)) with hle | hlt
  · -- Below `j v`, follow the orbit backwards to the level.
    have hjv : f (j v) < f p := by
      rw [hjf v hv, sub_lt_self_iff]
      exact pow_pos (norm_pos_iff.2 hv0) 2
    obtain ⟨t, -, ht⟩ := hW.exists_nonpos_flow_apply_eq
      (subset_empty_iff.1 (hc ▸ inter_subset_inter_right _
        (preimage_mono (Ico_subset_Ico_left hℓ.1.le)))) ⟨hle, hjv⟩
    exact ⟨t, ht⟩
  · -- Above `j v`, the orbit meets the level on the ray of `v` in the core.
    have hvr := mem_ball_zero_iff.1 hv
    rw [hjf v hv] at hlt
    obtain ⟨t, -, ht⟩ := exists_globalFlow_apply_eq_apply_smul_of_sub_lt_sq
      (hW.contMDiff_field.of_le (by simp)) hW.isCompleteVectorField hj hjX hjf ha hv hv0 hℓ.2
      (by nlinarith [norm_nonneg v])
    exact ⟨t, by rwa [hW.flow_def]⟩

/-- **The crossing of a level along a radial core.** Let `j` be a radial core as in
`flow_apply_eq_apply_exp_smul`, with `a ≠ 0`, on which `f (j v) = f p - ‖v‖ ^ 2`, and let `f`
have no critical point in `f ⁻¹' Ico c' (f p)`. For `v ∈ ball 0 r₀` with `v ≠ 0` and a level
`ℓ ∈ Ioo c' (f p)` with `f p - ℓ < r₀ ^ 2`, the orbit of `j v` crosses the level `f ⁻¹' {ℓ}`
at the point `j ((√(f p - ℓ) / ‖v‖) • v)` of the ray of `v`. -/
theorem flow_levelCrossingTime_eq_apply_smul
    (hj : MDifferentiableOn 𝓘(ℝ, F) 𝓘(ℝ, E) j (ball 0 r₀))
    (hjX : ∀ v ∈ ball (0 : F) r₀, X (j v) = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) j v (-a • v))
    (hjf : ∀ v ∈ ball (0 : F) r₀, f (j v) = f p - ‖v‖ ^ 2) (ha : a ≠ 0)
    (hc : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ico c' (f p) = ∅) {v : F}
    (hv : v ∈ ball (0 : F) r₀) (hv0 : v ≠ 0) (hℓ : ℓ ∈ Ioo c' (f p))
    (hℓr : f p - ℓ < r₀ ^ 2) :
    hW.flow (Flow.levelCrossingTime hW.flow f ℓ (j v)) (j v) =
      j ((√(f p - ℓ) / ‖v‖) • v) := by
  obtain ⟨t, hteq, ht⟩ := exists_globalFlow_apply_eq_apply_smul_of_sub_lt_sq
    (hW.contMDiff_field.of_le (by simp)) hW.isCompleteVectorField hj hjX hjf ha hv hv0 hℓ.2 hℓr
  rw [← hW.flow_def] at hteq ht
  rwa [← (hW.eq_levelCrossingTime_iff_of_mem_Ioo
    (subset_empty_iff.1 (hc ▸ inter_subset_inter_right _ (preimage_mono Ioo_subset_Ico_self)))
    hℓ ⟨t, ht⟩).2 ht]

/-- **A radial core lies in the stable set.** Let `j : F → M` be differentiable on `ball 0 r₀`,
with `j 0 = p`, and let the Liouville field at `j v` be the image under `dj_v` of `-a • v`, for
`v ∈ ball 0 r₀`, with `0 < a`. Then `j '' ball 0 r₀` lies in the stable set of `p`. -/
theorem image_ball_subset_stableSet
    (hj : MDifferentiableOn 𝓘(ℝ, F) 𝓘(ℝ, E) j (ball 0 r₀))
    (hjX : ∀ v ∈ ball (0 : F) r₀, X (j v) = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) j v (-a • v))
    {p : M} (hjp : j 0 = p) (ha : 0 < a) :
    j '' ball 0 r₀ ⊆ hW.flow.stableSet p := by
  rw [hW.flow_def]
  exact image_ball_subset_stableSet_globalFlow _ _ hj hjX hjp ha

end IsWeinsteinStructure

end SymplecticGeometry

end
