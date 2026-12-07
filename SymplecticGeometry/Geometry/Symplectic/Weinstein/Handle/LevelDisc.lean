/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.Model
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.StableDisc
import SymplecticGeometry.Geometry.Manifold.Flow.Radial
import SymplecticGeometry.Geometry.Manifold.Morse.CriticalPoints
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.AttachingSphere
import SymplecticGeometry.Analysis.SpecialFunctions.SmoothTransition.Basic
import SymplecticGeometry.Analysis.Normed.Module.Normalize
import SymplecticGeometry.Geometry.Manifold.Flow.Basic
import SymplecticGeometry.Analysis.InnerProductSpace.Normalize
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.Radial
import TauCeti.Analysis.InnerProductSpace.Normalize
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import SymplecticGeometry.Geometry.Manifold.VectorField.Pullback
import SymplecticGeometry.Dynamics.Flow.Stable
import SymplecticGeometry.Geometry.Manifold.IntegralCurve.Tangent
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import SymplecticGeometry.Geometry.Manifold.VectorField.Immersion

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

These orbits sweep out the part of the stable disc above `c'`, and a profile `κ : ℝ → ℝ` turns
them into a map from `F`. For `0 < ρ < r₀`, the level parametrization
`IsWeinsteinStructure.levelDisc j ρ c κ` sends `0` to `p` and `x ≠ 0` to the point where the
orbit of `j (ρ • normalize x)` crosses the level `f p + (c - f p) * κ (‖x‖ ^ 2)`, with
`normalize = NormedSpace.normalize`. When `κ` is
strictly increasing with `κ 0 = 0` and keeps these levels above `c'`, the map has
`f (levelDisc x) = f p + (c - f p) * κ (‖x‖ ^ 2)`, so `f` decreases strictly along each ray from
`0`, and it lies in the stable set of `p`. If `j` is injective on the core, distinct directions
give distinct orbits, and on one orbit the level tells points apart, so the map is injective.
Where the level is reached inside the core, the crossing formula above writes it as `j` along
the ray of `x`; if `κ` is the identity near `0`, this makes it
`x ↦ j (√(f p - c) • x)` near `0`. Away from `0` it is the crossing point of a moving level,
which is smooth in the point and the level
(`IsWeinsteinStructure.contMDiffOn_flow_levelCrossingTime_prod`), so for a smooth `κ` the map is
smooth on `F`. A profile with positive derivative that is the identity on `(-∞, r ^ 2]` for some
`1 < r` (`Real.exists_contDiff_strictMono_eqOn_id_Iic_lt_deriv_pos`) then gives
`f (levelDisc x) = f p + (c - f p) * ‖x‖ ^ 2` on `ball 0 r`.

If moreover `0 < deriv κ` and `dj` is injective on the ball, the level parametrization is an
immersion. At `0` this is the injectivity of `dj_0`, since there the map is `j` rescaled. Away from
`0` the map is `y ↦ φ (τ y) (j (ρ • n y))`, with `n = NormedSpace.normalize` and `τ` the
crossing time, so `TauCeti.mfderiv_flowOf_comp_prodMk_apply_eq_mfderiv_flowOf_apply`
(`Geometry/Manifold/Flow/Basic.lean`) gives its derivative as
`w ↦ dφ_{τ x} (dτ(w) • X + dj (ρ • dn w))`. As `dφ_{τ x}` is bijective
(`TauCeti.bijective_mfderiv_flowOf`), `dj` is injective and `X` is `dj` of a radial vector, a
vector `w` in the kernel has `dn w` a multiple of `x`. The levels give `⟪x, w⟫ = 0`, since `f`
changes in the radial direction, and then `w = 0`
(`NormedSpace.eq_zero_of_hasFDerivAt_normalize_of_inner_eq_zero_of_mem_span_singleton`). The
argument follows the library's `TauCeti.injective_mfderiv_globalFlow_timeChange`
(`Geometry/Manifold/Flow/TimeChange.lean`), whose flow starts at `z` itself instead of
`j (ρ • n z)`.

For `F` finite-dimensional and `j` injective on the core, the level parametrization is then an
injective immersion, so a radial reparametrization of it, the identity on a given ball, is a
smooth embedding of all of `F` (`SymplecticGeometry.exists_isSmoothEmbedding_eqOn_ball_of_injOn`,
whose first stage, embedding an open set around a compact ball, is also used by the library's
`TauCeti.MorseChart.exists_isSmoothEmbedding_globalFlow_toChart_symm` in
`Morse/Core/FlowOut.lean` for the flow-out of a ball). As the reparametrization moves each ray
from `0` forwards along itself, `f` still decreases strictly along the rays of the embedding.

Suppose finally that every point of the stable set of `p` close enough to `p` lies in the core.
A point `y ≠ p` of the stable set with `c ≤ f y` then flows forwards into the core, at a point
`j v` with `v ≠ 0`, so it lies on the orbit of `j (ρ • normalize v)`. Its level is
`f p + (c - f p) * σ ^ 2` for a unique `0 < σ ≤ 1`, and the uniqueness of the crossing time makes
`y` the value of the level parametrization at `σ • normalize v`. So the part of the stable set
on or above the level `c` is the image of the closed unit ball. Putting everything together
gives `IsWeinsteinStructure.exists_isSmoothEmbedding_apply_eq_add_sub_mul_norm_sq`.

That hypothesis holds where the structure is the point model near `p`: when a map
`j : ℂᵏ × ℂᵐ → M` sends the handle field `modelHandleField k m` to `X` near `0`, with
`f ∘ j = f p + modelHandle k m a b` there, `0 < a` and `0 < b`, and `j` maps the
neighbourhoods of `0` to neighbourhoods of `p`. Write a point as
`(x + i y, w)`, with shape coordinates `s = |x|²` and `t = |y|² + |w|²`. While the linear orbit of
a point `w₀` stays in a ball `ball 0 δ` where `j` is the model, the flow moves `j w₀` along
`j` of that orbit (`ContinuousLinearMap.globalFlow_apply_eq_apply_flow`), on which `s` contracts
and `t` grows at least like `e^{τ}` (`shape_fst_modelHandleField_flow`,
`shape_snd_modelHandleField_flow`). So if `t ≠ 0` at a point `w₀` close to `0`, the orbit
first reaches the sphere of radius `δ / 2` (`exists_norm_modelHandleField_flow_eq`) at a
time where `s` is still small and `t` is not, where `modelHandle k m a b > 0` and `f > f p`; a
point of the stable set has no such time (`IsWeinsteinStructure.apply_le_of_mem_stableSet`).
Hence the stable points near `p` are `j` of points with `t = 0`, which are those of the real
core `modelDisc k m` (`IsWeinsteinStructure.eventually_mem_image_modelDisc_of_mem_stableSet`).
This is the argument of the library's
`TauCeti.MorseChart.unstableSet_inter_lt_subset_descendingCell` (`Morse/UnstableSet.lean`),
there for the unstable set and a Morse chart. A chart `e` of `M` and `L : E ≃L[ℝ] ℂᵏ × ℂᵐ` in
which the coordinate field of `X` and the function `f` are the model near `e p` give the case
`j w = e.symm (e p + L⁻¹ w)`
(`IsWeinsteinStructure.eventually_mem_image_modelDisc_of_mpullback_eventuallyEq`).
Taking for the radial core the real core `v ↦ e.symm (e p + L⁻¹ (ι₀ (L₀ v / √a)))`, for a
linear isometry `L₀ : F ≃ₗᵢ[ℝ] ℝᵏ`, on which the handle field is `v ↦ -v` and `f` is
`f p - ‖v‖ ^ 2`, the hypothesis on the stable set holds, and the level parametrization describes
the part of the stable set on or above `c` with no further hypothesis
(`IsWeinsteinStructure.exists_isSmoothEmbedding_stableSet_inter_preimage_Ici_eq_image_closedBall`).

The forward flow keeps such a disc, and each smaller concentric disc in it. Let `ι` be `C²` with
injective differential on `ball 0 r`, with `ι '' ball 0 r` in the stable set of `p`, levels
`f (ι x) = f p + (c - f p) * ‖x‖ ^ 2` there and `c < f p`, and let `finrank ℝ F` be the Morse
index of `p`. Then `X` is tangent to the disc
(`IsWeinsteinStructure.mem_range_mfderiv_of_image_subset_stableSet`), `f` increases along `X`, and
its only zero on the disc is `p`. For `z` in the ball, the points `x` of the ball with
`f (ι z) ≤ f (ι x)` form the compact ball `closedBall 0 ‖z‖`, so
`SymplecticGeometry.exists_isMIntegralCurveOn_Ici_tendsto_of_mem_range_mfderiv` gives a forward
integral curve of `X` from `ι z` inside `ι '' closedBall 0 ‖z‖`. By uniqueness of integral curves
it is the orbit of `ι z` (`IsWeinsteinStructure.flow_apply_mem_image_closedBall_norm`).

Backwards, the orbits leave the unit disc along the disc. Suppose that the part of the stable
set on or above `c` is `ι '' closedBall 0 1`, and let `y` be a point of the stable set with
`f p + (c - f p) * s ^ 2 < f y < c`, for some `1 < s ≤ r`. Its forward orbit reaches the level
`c` at a time `t > 0`, at a point `ι u` of the unit disc. The field `X` pulls back to a `C¹`
field on `ball 0 r` (`IsOpen.exists_vectorField_mfderiv_eq`); its maximal integral curve from
`u`, carried by `ι`, is the orbit of `ι u`. So up to time `-t` it stays where `f ∘ ι ≥ f y`,
a closed ball of radius less than `s`, and by the escape criterion
(`mem_maximalIntegralCurveInterval_of_isCompact_of_mapsTo_Ioc`) it is defined at `-t`, where
`ι` sends it to `y` (`IsWeinsteinStructure.stableSet_inter_preimage_Ioi_subset_image_ball`).

Following the orbits through a sphere of a radial chart up to a level, for a time given by the
crossing time and smooth by the implicit function theorem, is how the library's
`TauCeti.MorseChart.exists_radial_extension_levelCrossingTime` (`Morse/Core/CrossingTime.lean`)
and `TauCeti.MorseChart.contMDiffOn_globalFlow_toChart_symm` (`Morse/Core/FlowOut.lean`) build
the chart of an unstable set; here the level moves with the radius instead of the time being
extended radially.

## Main declarations

* `SymplecticGeometry.IsWeinsteinStructure.flow_apply_eq_apply_exp_smul`: the flow moves `j v`
  at time `t` to `j (e^{-a t} • v)`, whenever `e^{-a t} ‖v‖ < r₀`.
* `SymplecticGeometry.IsWeinsteinStructure.image_ball_subset_stableSet`: for `0 < a`, the image
  `j '' ball 0 r₀` lies in the stable set of `j 0`.
* `SymplecticGeometry.IsWeinsteinStructure.exists_flow_apply_eq_of_mem_Ioo`: the orbit of
  `j v`, for `v ≠ 0`, meets each level in `Ioo c' (f p)`.
* `SymplecticGeometry.IsWeinsteinStructure.flow_levelCrossingTime_eq_apply_smul`: where
  `f p - ℓ < r₀ ^ 2`, it crosses the level `ℓ` at `j ((√(f p - ℓ) / ‖v‖) • v)`.
* `SymplecticGeometry.IsWeinsteinStructure.levelDisc`: the level parametrization, with
  `levelDisc_zero` and `levelDisc_of_ne_zero`.
* `SymplecticGeometry.IsWeinsteinStructure.apply_levelDisc`,
  `SymplecticGeometry.IsWeinsteinStructure.strictAntiOn_apply_levelDisc_smul`: its levels, and
  the decrease of `f` along its rays.
* `SymplecticGeometry.IsWeinsteinStructure.range_levelDisc_subset_stableSet`: it lies in the
  stable set of `p`.
* `SymplecticGeometry.IsWeinsteinStructure.levelDisc_injective`: it is injective when `j` is
  injective on `ball 0 r₀`.
* `SymplecticGeometry.IsWeinsteinStructure.flow_apply_eq_levelDisc_of_apply_eq`: the point of
  the orbit of `j (ρ • normalize x)` on the level of `x` is its value at `x`.
* `SymplecticGeometry.IsWeinsteinStructure.levelDisc_eq_apply_smul`,
  `SymplecticGeometry.IsWeinsteinStructure.levelDisc_eventuallyEq`: it is `j` along rays where the
  level is reached in the core, and `x ↦ j (√(f p - c) • x)` near `0`.
* `SymplecticGeometry.IsWeinsteinStructure.contMDiff_levelDisc`: it is smooth.
* `SymplecticGeometry.IsWeinsteinStructure.injective_mfderiv_levelDisc`: it is an immersion.
* `SymplecticGeometry.IsWeinsteinStructure.exists_isSmoothEmbedding_eqOn_levelDisc`: a smooth
  embedding of `F` that agrees with it on a given ball, has range in its range, and along whose
  rays `f` decreases strictly.
* `SymplecticGeometry.IsWeinsteinStructure.exists_levelDisc`: a profile `κ` and a radius `1 < r`
  for which it has all these properties and the levels `f p + (c - f p) * ‖x‖ ^ 2` on
  `ball 0 r`.
* `IsWeinsteinStructure.stableSet_inter_preimage_Ici_eq_image_levelDisc_closedBall`:
  when the stable set near `p` lies in the core, its part on or above the level `c` is the image
  of the closed unit ball.
* `SymplecticGeometry.IsWeinsteinStructure.exists_isSmoothEmbedding_apply_eq_add_sub_mul_norm_sq`:
  a smooth embedding `ι` of `F` with `ι 0 = p`, `f (ι x) = f p + (c - f p) * ‖x‖ ^ 2` near the
  closed unit ball, `f` strictly decreasing along its rays, and, when the stable set near `p` lies
  in the core, the part of the stable set on or above `c` equal to `ι '' closedBall 0 1`.
* `SymplecticGeometry.eventually_apply_symm_eq_modelHandle_of_mpullback_eventuallyEq`: where
  the coordinate field of `X` and the function `f` are the point model in a chart `e`, near
  `e p` the field `X` along `e.symm` and the function `f ∘ e.symm` read as the model.
* `SymplecticGeometry.IsWeinsteinStructure.eventually_mem_image_modelDisc_of_mem_stableSet`,
  `IsWeinsteinStructure.eventually_mem_image_modelDisc_of_mpullback_eventuallyEq`:
  where the structure is the point model near `p`, the stable set near `p` lies in the real
  core of the model.
* `IsWeinsteinStructure.exists_isSmoothEmbedding_stableSet_inter_preimage_Ici_eq_image_closedBall`:
  for the point model read in a chart, a smooth embedding `ι` as above with
  `stableSet p ∩ f ⁻¹' Ici c = ι '' closedBall 0 1`.
* `SymplecticGeometry.IsWeinsteinStructure.flow_apply_mem_image_closedBall_norm`,
  `SymplecticGeometry.IsWeinsteinStructure.flow_apply_mem_image_ball`: for a disc in the stable
  set with these levels, the forward flow moves `ι z` into `ι '' closedBall 0 ‖z‖`, and keeps
  `ι '' ball 0 s` for every `s ≤ r`.
* `SymplecticGeometry.IsWeinsteinStructure.stableSet_inter_preimage_Ioi_subset_image_ball`: when
  the part of the stable set on or above `c` is `ι '' closedBall 0 1`, its part above the level
  `f p + (c - f p) * s ^ 2`, for `s ∈ (1, r]`, lies in `ι '' ball 0 s`.

## References

* [J. Milnor, *Morse Theory*], §3
* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  the proof of Proposition 13.12, and Chapter 9 (gradient-like vector fields), for the forward
  invariance of the smaller discs
-/

public section

open Function Metric Set TauCeti
open scoped Manifold InnerProductSpace Topology

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M]
  [T2Space M]
  {ω : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ}

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M] [T2Space M] in
/-- **The point model read in a chart.** Let `e` be a chart of the `C¹` maximal atlas of `M`
with `p` in its source, and `L : E ≃L[ℝ] ℂᵏ × ℂᵐ` such that, near `e p`, the coordinate field of
`X` in `e` is `z ↦ L⁻¹ (A (L (z - e p)))` for the handle field `A = modelHandleField k m`, and
near `p`, `f x = f p + modelHandle k m a b (L (e x - e p))`. Then every point `z` near `e p` lies
in `e.target`, `X (e.symm z)` is the image of `L⁻¹ (A (L (z - e p)))` under the derivative of
`e.symm` at `z`, and `f (e.symm z) = f p + modelHandle k m a b (L (z - e p))`. -/
theorem eventually_apply_symm_eq_modelHandle_of_mpullback_eventuallyEq {k m : ℕ} {a b : ℝ}
    {p : M} {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hpe : p ∈ e.source) (L : E ≃L[ℝ] EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
    (hX : VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm X =ᶠ[𝓝 (e p)]
      fun z ↦ L.symm (modelHandleField k m (L (z - e p))))
    (hf : ∀ᶠ x in 𝓝 p, f x = f p + modelHandle k m a b (L (e x - e p))) :
    ∀ᶠ z in 𝓝 (e p), z ∈ e.target ∧
      X (e.symm z) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm z
        (L.symm (modelHandleField k m (L (z - e p)))) ∧
      f (e.symm z) = f p + modelHandle k m a b (L (z - e p)) := by
  filter_upwards [e.open_target.mem_nhds (e.map_source hpe), hX,
    (e.tendsto_symm hpe).eventually hf] with z hzt hzX hzf
  refine ⟨hzt, ((VectorField.mpullback_apply_eq_iff (isInvertible_mfderiv_chart_symm he hzt) X
    _).1 hzX).symm, ?_⟩
  rw [hzf, e.right_inv hzt]

namespace IsWeinsteinStructure

section RadialCore

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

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
      (criticalPoints_inter_preimage_eq_empty_of_subset (Ico_subset_Ico_left hℓ.1.le) hc)
      ⟨hle, hjv⟩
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
    (criticalPoints_inter_preimage_eq_empty_of_subset Ioo_subset_Ico_self hc)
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

end RadialCore

/-! ### The level parametrization of the stable disc -/

section LevelDisc

variable (hW : IsWeinsteinStructure ω X f) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

open scoped Classical in
/-- **The level parametrization of the stable disc.** For a map `j : F → M` (a radial core), a
radius `ρ`, a level `c` and a profile `κ : ℝ → ℝ`, the map that sends `0` to `p = j 0` and a
vector `x ≠ 0` to the point where the orbit of `j (ρ • normalize x)` crosses the level
`f p + (c - f p) * κ (‖x‖ ^ 2)`. -/
noncomputable def levelDisc (j : F → M) (ρ c : ℝ) (κ : ℝ → ℝ) (x : F) : M :=
  if x = 0 then j 0 else
    hW.flow (Flow.levelCrossingTime hW.flow f (f (j 0) + (c - f (j 0)) * κ (‖x‖ ^ 2))
      (j (ρ • NormedSpace.normalize x))) (j (ρ • NormedSpace.normalize x))

variable {j : F → M} {ρ c : ℝ} {κ : ℝ → ℝ}

/-- The level parametrization sends `0` to `j 0`. -/
@[simp]
theorem levelDisc_zero : hW.levelDisc j ρ c κ 0 = j 0 := by simp [levelDisc]

/-- For `x ≠ 0`, the level parametrization follows the orbit of `j (ρ • normalize x)` to the
level `f (j 0) + (c - f (j 0)) * κ (‖x‖ ^ 2)`. -/
theorem levelDisc_of_ne_zero {x : F} (hx : x ≠ 0) :
    hW.levelDisc j ρ c κ x =
      hW.flow (Flow.levelCrossingTime hW.flow f (f (j 0) + (c - f (j 0)) * κ (‖x‖ ^ 2))
        (j (ρ • NormedSpace.normalize x))) (j (ρ • NormedSpace.normalize x)) := by
  simp [levelDisc, hx]

variable {r₀ a c' : ℝ} {p : M}

omit [TopologicalSpace M] [T2Space M] [NormedSpace ℝ F] in
/-- For `x ≠ 0`, the level `f p + (c - f p) * κ (‖x‖ ^ 2)` lies in `Ioo c' (f p)`, when `κ` is
strictly increasing with `κ 0 = 0`, `c < f p`, and the levels of `κ` stay above `c'`. -/
private theorem level_mem_Ioo (hcp : c < f p) (hκ : StrictMono κ) (hκ0 : κ 0 = 0)
    (hκc : ∀ s, c' < f p + (c - f p) * κ s) {x : F} (hx : x ≠ 0) :
    f p + (c - f p) * κ (‖x‖ ^ 2) ∈ Ioo c' (f p) := by
  have h := hκ (pow_pos (norm_pos_iff.2 hx) 2)
  rw [hκ0] at h
  exact ⟨hκc _, by nlinarith⟩

section Admissible

/-! In this section, `j` is a differentiable radial core on `ball 0 r₀` through `p`, with
`f (j v) = f p - ‖v‖ ^ 2` there, `0 < ρ < r₀`, `c < f p` with no critical point of `f` in
`f ⁻¹' Ico c' (f p)`, and `κ` is strictly increasing with `κ 0 = 0` and keeps the levels
`f p + (c - f p) * κ s` above `c'`. -/

variable (hj : MDifferentiableOn 𝓘(ℝ, F) 𝓘(ℝ, E) j (ball 0 r₀))
  (hjX : ∀ v ∈ ball (0 : F) r₀, X (j v) = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) j v (-a • v))
  (hjf : ∀ v ∈ ball (0 : F) r₀, f (j v) = f p - ‖v‖ ^ 2) (hjp : j 0 = p) (ha : 0 < a)
  (hc : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ico c' (f p) = ∅) (hρ : 0 < ρ) (hρr : ρ < r₀)
  (hcp : c < f p) (hκ : StrictMono κ) (hκ0 : κ 0 = 0) (hκc : ∀ s, c' < f p + (c - f p) * κ s)

include hj hjX hjf hjp ha hc hρ hρr hcp hκ hκ0 hκc

omit hjp in
/-- For `x ≠ 0`, the orbit of `j (ρ • normalize x)` meets the level of `x`. -/
private theorem exists_flow_apply_eq_level {x : F} (hx : x ≠ 0) :
    ∃ t, f (hW.flow t (j (ρ • NormedSpace.normalize x))) = f p + (c - f p) * κ (‖x‖ ^ 2) := by
  have hv := NormedSpace.smul_normalize_mem_sphere hρ.le hx
  exact hW.exists_flow_apply_eq_of_mem_Ioo hj hjX hjf ha.ne' hc (sphere_subset_ball hρr hv)
    (ne_of_mem_sphere hv hρ.ne') (level_mem_Ioo hcp hκ hκ0 hκc hx)

/-- **The levels of the level parametrization.** `f (levelDisc x) = f p + (c - f p) * κ (‖x‖²)`
for every `x`. -/
theorem apply_levelDisc (x : F) :
    f (hW.levelDisc j ρ c κ x) = f p + (c - f p) * κ (‖x‖ ^ 2) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [hjp, hκ0]
  · subst hjp
    rw [hW.levelDisc_of_ne_zero hx]
    exact Flow.apply_flow_levelCrossingTime
      (hW.exists_flow_apply_eq_level hj hjX hjf ha hc hρ hρr hcp hκ hκ0 hκc hx)

omit hjf hc hcp hκ hκ0 hκc in
/-- **The level parametrization lies in the stable set.** -/
theorem levelDisc_mem_stableSet (x : F) : hW.levelDisc j ρ c κ x ∈ hW.flow.stableSet p := by
  have hcore := hW.image_ball_subset_stableSet hj hjX hjp ha
  rcases eq_or_ne x 0 with rfl | hx
  · rw [levelDisc_zero]
    exact hcore ⟨0, mem_ball_self (hρ.trans hρr), rfl⟩
  · rw [hW.levelDisc_of_ne_zero hx]
    exact Flow.isInvariant_stableSet _ _ _
      (hcore ⟨_, sphere_subset_ball hρr (NormedSpace.smul_normalize_mem_sphere hρ.le hx), rfl⟩)

omit hjf hc hcp hκ hκ0 hκc in
/-- **The range of the level parametrization lies in the stable set.** -/
theorem range_levelDisc_subset_stableSet :
    range (hW.levelDisc j ρ c κ) ⊆ hW.flow.stableSet p := by
  rintro _ ⟨x, rfl⟩
  exact hW.levelDisc_mem_stableSet hj hjX hjp ha hρ hρr x

/-- **`f` decreases along the rays of the level parametrization.** For `x ≠ 0`,
`s ↦ f (levelDisc (s • x))` is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_apply_levelDisc_smul {x : F} (hx : x ≠ 0) :
    StrictAntiOn (fun s : ℝ ↦ f (hW.levelDisc j ρ c κ (s • x))) (Ici 0) := by
  intro s hs t ht hst
  simp only [hW.apply_levelDisc hj hjX hjf hjp ha hc hρ hρr hcp hκ hκ0 hκc, norm_smul,
    Real.norm_of_nonneg (mem_Ici.1 hs), Real.norm_of_nonneg (mem_Ici.1 ht), mul_pow]
  have hlt := hκ (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hst (mem_Ici.1 hs) two_ne_zero)
    (pow_pos (norm_pos_iff.2 hx) 2))
  nlinarith

/-- **The level parametrization on the core.** For `x ≠ 0` with
`(f p - c) * κ (‖x‖ ^ 2) < r₀ ^ 2`, the level parametrization is `j` on the ray of `x`:
`levelDisc x = j ((√((f p - c) * κ (‖x‖ ^ 2)) / ‖x‖) • x)`. -/
theorem levelDisc_eq_apply_smul {x : F} (hx : x ≠ 0) (hr : (f p - c) * κ (‖x‖ ^ 2) < r₀ ^ 2) :
    hW.levelDisc j ρ c κ x = j ((√((f p - c) * κ (‖x‖ ^ 2)) / ‖x‖) • x) := by
  subst hjp
  have hv := NormedSpace.smul_normalize_mem_sphere hρ.le hx
  have hsub : f (j 0) - (f (j 0) + (c - f (j 0)) * κ (‖x‖ ^ 2)) =
      (f (j 0) - c) * κ (‖x‖ ^ 2) := by ring
  rw [hW.levelDisc_of_ne_zero hx, hW.flow_levelCrossingTime_eq_apply_smul hj hjX hjf ha.ne' hc
    (sphere_subset_ball hρr hv) (ne_of_mem_sphere hv hρ.ne') (level_mem_Ioo hcp hκ hκ0 hκc hx)
    (hsub ▸ hr), mem_sphere_zero_iff_norm.1 hv, hsub, smul_smul,
    NormedSpace.normalize.eq_1, smul_smul]
  congr 2
  field_simp

omit hκ0 in
/-- **The level parametrization near `0`.** If `κ` is the identity on `(-∞, A]` for some
`0 < A`, then near `0` the level parametrization is `x ↦ j (√(f p - c) • x)`. -/
theorem levelDisc_eventuallyEq {A : ℝ} (hA : 0 < A) (hκA : EqOn κ id (Iic A)) :
    hW.levelDisc j ρ c κ =ᶠ[𝓝 0] fun x ↦ j (√(f p - c) • x) := by
  have hκ0 : κ 0 = 0 := hκA (mem_Iic.2 hA.le)
  have hT : Filter.Tendsto (fun x : F ↦ ‖x‖ ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_norm (E := F)).tendsto 0).pow 2
  have hfc : 0 < f p - c := sub_pos.2 hcp
  filter_upwards [hT.eventually (gt_mem_nhds hA),
    hT.eventually (gt_mem_nhds (div_pos (pow_pos (hρ.trans hρr) 2) hfc))] with x h1 h2
  rcases eq_or_ne x 0 with rfl | hx
  · simp [hjp]
  · have hκx : κ (‖x‖ ^ 2) = ‖x‖ ^ 2 := hκA (mem_Iic.2 h1.le)
    rw [hW.levelDisc_eq_apply_smul hj hjX hjf hjp ha hc hρ hρr hcp hκ hκ0 hκc hx
      (by rw [hκx]; exact (lt_div_iff₀' hfc).1 h2), hκx, Real.sqrt_mul hfc.le,
      Real.sqrt_sq (norm_nonneg x), mul_div_assoc, div_self (norm_ne_zero_iff.2 hx), mul_one]

omit hjf hjp hc hcp hκ hκ0 hκc in
/-- Two points of the sphere of radius `ρ` of a radial core, one of which the flow moves to the
other in nonnegative time, are equal, when `j` is injective on the core. -/
private theorem eq_of_flow_apply_eq (hjinj : InjOn j (ball 0 r₀)) {v v' : F} (hv : ‖v‖ = ρ)
    (hv' : ‖v'‖ = ρ) {s : ℝ} (hs : 0 ≤ s) (h : hW.flow s (j v) = j v') : v = v' := by
  have he : Real.exp (-a * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hvb : v ∈ ball (0 : F) r₀ := mem_ball_zero_iff.2 (hv ▸ hρr)
  have hev : ‖Real.exp (-a * s) • v‖ = Real.exp (-a * s) * ρ := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hv]
  have hlt : Real.exp (-a * s) * ρ < r₀ := (mul_le_of_le_one_left hρ.le he).trans_lt hρr
  rw [hW.flow_apply_eq_apply_exp_smul hj hjX hvb (hv ▸ hlt)] at h
  have heq := hjinj (mem_ball_zero_iff.2 (hev ▸ hlt)) (mem_ball_zero_iff.2 (hv' ▸ hρr)) h
  have h1 : Real.exp (-a * s) = 1 := by
    have := congrArg norm heq
    rw [hev, hv'] at this
    exact (mul_eq_right₀ hρ.ne').1 this
  rwa [h1, one_smul] at heq

/-- **The level parametrization is injective**, when `j` is injective on `ball 0 r₀`. -/
theorem levelDisc_injective (hjinj : InjOn j (ball 0 r₀)) :
    Function.Injective (hW.levelDisc j ρ c κ) := by
  have hl := hW.apply_levelDisc hj hjX hjf hjp ha hc hρ hρr hcp hκ hκ0 hκc
  have hnorm {x x' : F} (h : hW.levelDisc j ρ c κ x = hW.levelDisc j ρ c κ x') :
      ‖x‖ = ‖x'‖ := by
    have hf := congrArg f h
    rw [hl, hl, add_right_inj] at hf
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
      (hκ.injective (mul_left_cancel₀ (sub_ne_zero.2 hcp.ne) hf))
  -- On one orbit through the sphere of radius `ρ`, points are equal.
  have horbit {v v' : F} (hv : ‖v‖ = ρ) (hv' : ‖v'‖ = ρ) {t t' : ℝ}
      (h : hW.flow t (j v) = hW.flow t' (j v')) : v = v' := by
    rcases le_total t' t with htt | htt
    · refine hW.eq_of_flow_apply_eq hj hjX ha hρ hρr hjinj hv hv' (sub_nonneg.2 htt) ?_
      rw [sub_eq_neg_add, Flow.map_add, h, Flow.map_neg_apply_map]
    · refine (hW.eq_of_flow_apply_eq hj hjX ha hρ hρr hjinj hv' hv (sub_nonneg.2 htt) ?_).symm
      rw [sub_eq_neg_add, Flow.map_add, ← h, Flow.map_neg_apply_map]
  intro x x' h
  have hn := hnorm h
  rcases eq_or_ne x 0 with rfl | hx
  · exact (norm_eq_zero.1 (hn.symm.trans norm_zero)).symm
  rcases eq_or_ne x' 0 with rfl | hx'
  · exact norm_eq_zero.1 (hn.trans norm_zero)
  rw [hW.levelDisc_of_ne_zero hx, hW.levelDisc_of_ne_zero hx', ← hn] at h
  have hv := mem_sphere_zero_iff_norm.1 (NormedSpace.smul_normalize_mem_sphere hρ.le hx)
  have hv' := mem_sphere_zero_iff_norm.1 (NormedSpace.smul_normalize_mem_sphere hρ.le hx')
  have hxx' := smul_right_injective F hρ.ne' (horbit hv hv' h)
  calc x = ‖x‖ • NormedSpace.normalize x := (NormedSpace.norm_smul_normalize x).symm
    _ = ‖x'‖ • NormedSpace.normalize x' := by rw [hn, hxx']
    _ = x' := NormedSpace.norm_smul_normalize x'

omit hj hjX hjf ha hρ hρr in
/-- **The level parametrization from a crossing.** For `x ≠ 0`, a point of the orbit of
`j (ρ • normalize x)` on the level `f p + (c - f p) * κ (‖x‖ ^ 2)` is `levelDisc x`. -/
theorem flow_apply_eq_levelDisc_of_apply_eq {x : F} (hx : x ≠ 0) {t : ℝ}
    (ht : f (hW.flow t (j (ρ • NormedSpace.normalize x))) = f p + (c - f p) * κ (‖x‖ ^ 2)) :
    hW.flow t (j (ρ • NormedSpace.normalize x)) = hW.levelDisc j ρ c κ x := by
  subst hjp
  rw [hW.levelDisc_of_ne_zero hx, ← (hW.eq_levelCrossingTime_iff_of_mem_Ioo
    (criticalPoints_inter_preimage_eq_empty_of_subset Ioo_subset_Ico_self hc)
    (level_mem_Ioo hcp hκ hκ0 hκc hx) ⟨t, ht⟩).2 ht]

omit hκ0 in
/-- **The stable set above a level.** If, near `p`, every point of the stable set of `p` lies
in the core `j '' ball 0 r₀`, and `κ` is the identity on `(-∞, 1]`, then the part of the stable
set of `p` on or above the level `c` is the image under the level parametrization of the closed
unit ball. -/
theorem stableSet_inter_preimage_Ici_eq_image_levelDisc_closedBall (hκ1 : EqOn κ id (Iic 1))
    (hcore : ∀ᶠ y in 𝓝 p, y ∈ hW.flow.stableSet p → y ∈ j '' ball 0 r₀) :
    hW.flow.stableSet p ∩ f ⁻¹' Ici c = hW.levelDisc j ρ c κ '' closedBall 0 1 := by
  have hκ0 : κ 0 = 0 := hκ1 (mem_Iic.2 zero_le_one)
  have hfc : 0 < f p - c := sub_pos.2 hcp
  refine Subset.antisymm ?_ ?_
  · rintro y ⟨hys, hyc⟩
    rcases eq_or_ne y p with rfl | hyp
    · exact ⟨0, mem_closedBall_self zero_le_one, by rw [levelDisc_zero, hjp]⟩
    have hyl : f y < f p := hW.apply_lt_of_mem_stableSet hys hyp
    -- Forwards, the orbit of `y` enters the core, at a point `j v` with `v ≠ 0`.
    obtain ⟨t, v, hv, hvt⟩ : ∃ t, ∃ v ∈ ball (0 : F) r₀, j v = hW.flow t y := by
      obtain ⟨t, ht⟩ := ((Flow.mem_stableSet.1 hys).eventually hcore).exists
      obtain ⟨v, hv, hvt⟩ := ht ((Flow.apply_mem_stableSet_iff _ t).2 hys)
      exact ⟨t, v, hv, hvt⟩
    have hv0 : v ≠ 0 := by
      rintro rfl
      exact Flow.apply_ne_of_mem_stableSet hys hyp t (hjp ▸ hvt).symm
    have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv0
    set u := NormedSpace.normalize v
    have hu : ‖u‖ = 1 := NormedSpace.norm_normalize hv0
    -- The point `j v` lies on the orbit of `j (ρ • u)`.
    obtain ⟨s, hjv⟩ : ∃ s, hW.flow s (j (ρ • u)) = j v := by
      have hw : ρ • u ∈ sphere (0 : F) ρ := NormedSpace.smul_normalize_mem_sphere hρ.le hv0
      refine ⟨-Real.log (‖v‖ / ρ) / a, ?_⟩
      rw [hW.flow_def, globalFlow_neg_log_div_apply_eq_apply_smul
        (hW.contMDiff_field.of_le (by simp)) hW.isCompleteVectorField hj hjX ha.ne'
        (sphere_subset_ball hρr hw) (div_pos hvn hρ)
        (by rw [mem_sphere_zero_iff_norm.1 hw, div_mul_cancel₀ _ hρ.ne']
            exact mem_ball_zero_iff.1 hv),
        smul_smul, div_mul_cancel₀ _ hρ.ne', NormedSpace.norm_smul_normalize]
    have hy : y = hW.flow (-t + s) (j (ρ • u)) := by
      rw [Flow.map_add, hjv, hvt, Flow.map_neg_apply_map]
    -- The point of the ray of `u` at which the level parametrization reaches `f y`.
    set σ := √((f p - f y) / (f p - c))
    have hσ : 0 < σ := Real.sqrt_pos.2 (div_pos (sub_pos.2 hyl) hfc)
    have hσ1 : σ ≤ 1 :=
      Real.sqrt_le_one.2 ((div_le_one hfc).2 (by linarith [mem_Ici.1 (mem_preimage.1 hyc)]))
    have hσ2 : σ ^ 2 = (f p - f y) / (f p - c) :=
      Real.sq_sqrt (div_nonneg (sub_pos.2 hyl).le hfc.le)
    have hx : ‖σ • u‖ = σ := by rw [norm_smul, hu, Real.norm_of_nonneg hσ.le, mul_one]
    have hx0 : σ • u ≠ 0 := norm_ne_zero_iff.1 (by rw [hx]; exact hσ.ne')
    refine ⟨σ • u, mem_closedBall_zero_iff.2 (by rw [hx]; exact hσ1), ?_⟩
    have hlev : f p + (c - f p) * κ (‖σ • u‖ ^ 2) = f y := by
      rw [hx, hκ1 (mem_Iic.2 (by nlinarith)), id, hσ2]
      field_simp
      ring
    have hdir : ρ • NormedSpace.normalize (σ • u) = ρ • u := by
      rw [NormedSpace.normalize_smul_of_pos hσ, NormedSpace.normalize_normalize]
    have hyf : f (hW.flow (-t + s) (j (ρ • NormedSpace.normalize (σ • u)))) =
        f p + (c - f p) * κ (‖σ • u‖ ^ 2) := by rw [hdir, ← hy, hlev]
    rw [← hW.flow_apply_eq_levelDisc_of_apply_eq hjp hc hcp hκ hκ0 hκc hx0 hyf, hdir, ← hy]
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨hW.levelDisc_mem_stableSet hj hjX hjp ha hρ hρr x, mem_Ici.2 ?_⟩
    have hx1 : ‖x‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg x) (mem_closedBall_zero_iff.1 hx)
    rw [hW.apply_levelDisc hj hjX hjf hjp ha hc hρ hρr hcp hκ hκ0 hκc, hκ1 (mem_Iic.2 hx1), id]
    nlinarith

end Admissible

end LevelDisc

/-! ### Smoothness of the level parametrization -/

section Smooth

variable (hW : IsWeinsteinStructure ω X f) {F : Type*} [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] {j : F → M} {ρ c : ℝ} {κ : ℝ → ℝ} {r₀ a c' : ℝ} {p : M}

/-- The orbit of `j (ρ • normalize y)`, for `y ≠ 0`, meets the level of `y`, which lies in
`Ioo c' (f (j 0))`. -/
private theorem mapsTo_prodMk_level
    (hj : MDifferentiableOn 𝓘(ℝ, F) 𝓘(ℝ, E) j (ball 0 r₀))
    (hjX : ∀ v ∈ ball (0 : F) r₀, X (j v) = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) j v (-a • v))
    (hjf : ∀ v ∈ ball (0 : F) r₀, f (j v) = f (j 0) - ‖v‖ ^ 2) (ha : 0 < a)
    (hc : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ico c' (f (j 0)) = ∅) (hρ : 0 < ρ) (hρr : ρ < r₀)
    (hcp : c < f (j 0)) (hκ : StrictMono κ) (hκ0 : κ 0 = 0)
    (hκc : ∀ s, c' < f (j 0) + (c - f (j 0)) * κ s) :
    MapsTo (fun y ↦ (j (ρ • NormedSpace.normalize y), f (j 0) + (c - f (j 0)) * κ (‖y‖ ^ 2)))
      {y | y ≠ 0} {q | q.2 ∈ Ioo c' (f (j 0)) ∧ ∃ t, f (hW.flow t q.1) = q.2} := fun _ hy ↦
  ⟨level_mem_Ioo hcp hκ hκ0 hκc hy,
    hW.exists_flow_apply_eq_level hj hjX hjf ha hc hρ hρr hcp hκ hκ0 hκc hy⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M] [T2Space M] in
/-- The pair of the point `j (ρ • normalize y)` of the sphere of radius `ρ` and the level
`f p + (c - f p) * κ (‖y‖ ^ 2)` is smooth in `y ≠ 0`. -/
private theorem contMDiffOn_prodMk_level
    (hj : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) (⊤ : ℕ∞) j (ball 0 r₀)) (hρ : 0 < ρ) (hρr : ρ < r₀)
    (hκs : ContDiff ℝ (⊤ : ℕ∞) κ) :
    ContMDiffOn 𝓘(ℝ, F) (𝓘(ℝ, E).prod 𝓘(ℝ)) (⊤ : ℕ∞)
      (fun y ↦ (j (ρ • NormedSpace.normalize y), f p + (c - f p) * κ (‖y‖ ^ 2))) {y | y ≠ 0} := by
  intro y hy
  have hy' : y ≠ 0 := hy
  have hjy : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) (⊤ : ℕ∞) j (ρ • NormedSpace.normalize y) :=
    hj.contMDiffAt (isOpen_ball.mem_nhds
      (sphere_subset_ball hρr (NormedSpace.smul_normalize_mem_sphere hρ.le hy')))
  have hsc : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : F ↦ ρ • NormedSpace.normalize z) y :=
    contDiffAt_const.smul (NormedSpace.contDiffAt_normalize hy')
  refine ContMDiffAt.contMDiffWithinAt (ContMDiffAt.prodMk (hjy.comp y hsc.contMDiffAt) ?_)
  exact (contDiff_const.add (contDiff_const.mul
    (hκs.comp (contDiff_norm_sq ℝ)))).contMDiff.contMDiffAt

/-- **The level parametrization is smooth.** If `κ` is smooth and is the identity on
`(-∞, A]` for some `0 < A`, the level parametrization is smooth on `F`. -/
theorem contMDiff_levelDisc (hj : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) (⊤ : ℕ∞) j (ball 0 r₀))
    (hjX : ∀ v ∈ ball (0 : F) r₀, X (j v) = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) j v (-a • v))
    (hjf : ∀ v ∈ ball (0 : F) r₀, f (j v) = f p - ‖v‖ ^ 2) (hjp : j 0 = p) (ha : 0 < a)
    (hc : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ico c' (f p) = ∅) (hρ : 0 < ρ) (hρr : ρ < r₀)
    (hcp : c < f p) (hκ : StrictMono κ) (hκc : ∀ s, c' < f p + (c - f p) * κ s)
    (hκs : ContDiff ℝ (⊤ : ℕ∞) κ) {A : ℝ} (hA : 0 < A)
    (hκA : EqOn κ id (Iic A)) :
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) (⊤ : ℕ∞) (hW.levelDisc j ρ c κ) := by
  have hκ0 : κ 0 = 0 := hκA (mem_Iic.2 hA.le)
  have hj' : MDifferentiableOn 𝓘(ℝ, F) 𝓘(ℝ, E) j (ball 0 r₀) := hj.mdifferentiableOn (by simp)
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · -- Near `0`, the map is `j` rescaled.
    have hj0 : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) (⊤ : ℕ∞) j (√(f p - c) • (0 : F)) :=
      hj.contMDiffAt (isOpen_ball.mem_nhds (by simpa using hρ.trans hρr))
    exact (hj0.comp 0 (contDiff_const_smul _).contMDiff.contMDiffAt).congr_of_eventuallyEq
      (hW.levelDisc_eventuallyEq hj' hjX hjf hjp ha hc hρ hρr hcp hκ hκc hA hκA)
  · -- Away from `0`, it follows the orbits of the sphere of radius `ρ` to a moving level.
    subst hjp
    have hab : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ioo c' (f (j 0)) = ∅ :=
      criticalPoints_inter_preimage_eq_empty_of_subset Ioo_subset_Ico_self hc
    refine (((hW.contMDiffOn_flow_levelCrossingTime_prod hab).comp
      (contMDiffOn_prodMk_level hj hρ hρr hκs)
      (hW.mapsTo_prodMk_level hj' hjX hjf ha hc hρ hρr hcp hκ hκ0 hκc)).contMDiffAt
      (isOpen_ne.mem_nhds hx)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    rw [hW.levelDisc_of_ne_zero hy, comp_apply]

/-- The derivative of the level parametrization at `x` kills only vectors orthogonal to `x`,
since `f ∘ levelDisc` is `y ↦ f p + (c - f p) * κ (‖y‖ ^ 2)` and `0 < deriv κ`. -/
private theorem inner_eq_zero_of_mfderiv_levelDisc_apply_eq_zero
    (hj : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) (⊤ : ℕ∞) j (ball 0 r₀))
    (hjX : ∀ v ∈ ball (0 : F) r₀, X (j v) = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) j v (-a • v))
    (hjf : ∀ v ∈ ball (0 : F) r₀, f (j v) = f p - ‖v‖ ^ 2) (hjp : j 0 = p) (ha : 0 < a)
    (hc : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ico c' (f p) = ∅) (hρ : 0 < ρ) (hρr : ρ < r₀)
    (hcp : c < f p) (hκc : ∀ s, c' < f p + (c - f p) * κ s)
    (hκs : ContDiff ℝ (⊤ : ℕ∞) κ) (hκd : ∀ s, 0 < deriv κ s) {A : ℝ} (hA : 0 < A)
    (hκA : EqOn κ id (Iic A)) {x v : F}
    (hv : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) (hW.levelDisc j ρ c κ) x v = 0) : ⟪x, v⟫_ℝ = 0 := by
  have hκ : StrictMono κ := strictMono_of_deriv_pos hκd
  have hL : HasFDerivAt (fun y : F ↦ f p + (c - f p) * κ (‖y‖ ^ 2))
      ((c - f p) • deriv κ (‖x‖ ^ 2) • (2 • innerSL ℝ x)) x :=
    (((hκs.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt x
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul _).const_add _
  have h := mfderiv_comp_apply x
    (hW.isGeneralizedMorse.contMDiff.mdifferentiable (by simp) (hW.levelDisc j ρ c κ x))
    ((hW.contMDiff_levelDisc hj hjX hjf hjp ha hc hρ hρr hcp hκ hκc hκs hA
      hκA).mdifferentiable (by simp) x) v
  rw [hv, map_zero, show f ∘ hW.levelDisc j ρ c κ = fun y ↦ f p + (c - f p) * κ (‖y‖ ^ 2) from
    funext (hW.apply_levelDisc (hj.mdifferentiableOn (by simp)) hjX hjf hjp ha hc hρ hρr hcp hκ
      (hκA (mem_Iic.2 hA.le)) hκc),
    hL.hasMFDerivAt.mfderiv] at h
  -- `h` applies the derivative of the levels, a linear form on `F`, to `v`.
  have h' : ((c - f p) • deriv κ (‖x‖ ^ 2) • (2 • innerSL ℝ x) : F →L[ℝ] ℝ) v = 0 := h
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at h'
  simpa [sub_ne_zero.2 hcp.ne, (hκd (‖x‖ ^ 2)).ne'] using h'

omit [InnerProductSpace ℝ F] in
/-- Near `0` the level parametrization is `j` rescaled by `√(f p - c) > 0`, so its derivative at
`0` is injective since that of `j` at `0` is. -/
private theorem injective_mfderiv_levelDisc_zero [NormedSpace ℝ F]
    (hj : MDifferentiableOn 𝓘(ℝ, F) 𝓘(ℝ, E) j (ball 0 r₀))
    (hjd : ∀ v ∈ ball (0 : F) r₀, Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) j v))
    (hjX : ∀ v ∈ ball (0 : F) r₀, X (j v) = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) j v (-a • v))
    (hjf : ∀ v ∈ ball (0 : F) r₀, f (j v) = f p - ‖v‖ ^ 2) (hjp : j 0 = p) (ha : 0 < a)
    (hc : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ico c' (f p) = ∅) (hρ : 0 < ρ) (hρr : ρ < r₀)
    (hcp : c < f p) (hκ : StrictMono κ) (hκc : ∀ s, c' < f p + (c - f p) * κ s) {A : ℝ}
    (hA : 0 < A) (hκA : EqOn κ id (Iic A)) :
    Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) (hW.levelDisc j ρ c κ) 0) := by
  have hs : 0 < √(f p - c) := Real.sqrt_pos.2 (sub_pos.2 hcp)
  have h0 : (√(f p - c) • ContinuousLinearMap.id ℝ F) 0 ∈ ball (0 : F) r₀ := by
    simpa using hρ.trans hρr
  rw [(hW.levelDisc_eventuallyEq hj hjX hjf hjp ha hc hρ hρr hcp hκ hκc hA hκA).mfderiv_eq]
  refine injective_mfderiv_comp (f := √(f p - c) • ContinuousLinearMap.id ℝ F) (hjd _ h0) ?_
  rw [ContinuousLinearMap.mfderiv_eq]
  exact smul_right_injective F hs.ne'

/-- Away from `0` the level parametrization is `y ↦ φ (τ y) (j (ρ • n y))`, with `n` the
normalization and `τ` the time to the level of `y`. Its derivative is
`dφ_{τ x} (dτ(w) • X + dj (ρ • dn w))`, and
`dφ_{τ x}` and `dj` are injective, so a vector `w` in its kernel has `dn w` a multiple of `x`;
with `w ⊥ x`, this forces `w = 0`. -/
private theorem injective_mfderiv_levelDisc_of_ne_zero
    (hj : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) (⊤ : ℕ∞) j (ball 0 r₀))
    (hjd : ∀ v ∈ ball (0 : F) r₀, Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) j v))
    (hjX : ∀ v ∈ ball (0 : F) r₀, X (j v) = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) j v (-a • v))
    (hjf : ∀ v ∈ ball (0 : F) r₀, f (j v) = f (j 0) - ‖v‖ ^ 2) (ha : 0 < a)
    (hc : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ico c' (f (j 0)) = ∅) (hρ : 0 < ρ) (hρr : ρ < r₀)
    (hcp : c < f (j 0)) (hκc : ∀ s, c' < f (j 0) + (c - f (j 0)) * κ s)
    (hκs : ContDiff ℝ (⊤ : ℕ∞) κ) (hκd : ∀ s, 0 < deriv κ s) {A : ℝ} (hA : 0 < A)
    (hκA : EqOn κ id (Iic A)) {x : F} (hx : x ≠ 0) :
    Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) (hW.levelDisc j ρ c κ) x) := by
  have hκ : StrictMono κ := strictMono_of_deriv_pos hκd
  have hj' : MDifferentiableOn 𝓘(ℝ, F) 𝓘(ℝ, E) j (ball 0 r₀) := hj.mdifferentiableOn (by simp)
  have hub : ρ • NormedSpace.normalize x ∈ ball (0 : F) r₀ :=
    sphere_subset_ball hρr (NormedSpace.smul_normalize_mem_sphere hρ.le hx)
  -- The derivative `dn` of `normalize`, and that of the map `y ↦ ρ • normalize y` onto the
  -- sphere of radius `ρ`.
  obtain ⟨dn, hnD⟩ : ∃ dn, HasFDerivAt (NormedSpace.normalize : F → F) dn x :=
    ⟨_, ((NormedSpace.contDiffAt_normalize (n := 1) hx).differentiableAt one_ne_zero).hasFDerivAt⟩
  have hρD : HasFDerivAt (fun y : F ↦ ρ • NormedSpace.normalize y) (ρ • dn) x :=
    hnD.const_smul ρ
  -- The time `τ y` that the orbit of `j (ρ • normalize y)` takes to reach the level of `y`.
  set τ : F → ℝ := fun y ↦ Flow.levelCrossingTime hW.flow f
    (f (j 0) + (c - f (j 0)) * κ (‖y‖ ^ 2)) (j (ρ • NormedSpace.normalize y))
  have hτ : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ) τ x :=
    (((hW.contMDiffOn_levelCrossingTime_prod (criticalPoints_inter_preimage_eq_empty_of_subset
      Ioo_subset_Ico_self hc)).comp (contMDiffOn_prodMk_level hj hρ hρr hκs)
      (hW.mapsTo_prodMk_level hj' hjX hjf ha hc hρ hρr hcp hκ (hκA (mem_Iic.2 hA.le))
        hκc)).contMDiffAt (isOpen_ne.mem_nhds hx)).mdifferentiableAt (by simp)
  have hjn := hj'.mdifferentiableAt (isOpen_ball.mem_nhds hub)
  have hσd : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, E) (fun y : F ↦ j (ρ • NormedSpace.normalize y)) x :=
    hjn.comp x hρD.hasMFDerivAt.mdifferentiableAt
  have hσ (w : TangentSpace 𝓘(ℝ, F) x) :
      mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) (fun y : F ↦ j (ρ • NormedSpace.normalize y)) x w =
        mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) j (ρ • NormedSpace.normalize x) ((ρ • dn) w) := by
    rw [show (fun y : F ↦ j (ρ • NormedSpace.normalize y)) =
        j ∘ fun y : F ↦ ρ • NormedSpace.normalize y from rfl,
      mfderiv_comp_apply (f := fun y : F ↦ ρ • NormedSpace.normalize y) x hjn
        hρD.hasMFDerivAt.mdifferentiableAt,
      hρD.hasMFDerivAt.mfderiv]
    -- The two sides differ only in reading `(ρ • dn) w` in `F` or in the tangent space at
    -- `ρ • normalize x`.
    rfl
  have hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (T% X) := hW.contMDiff_field.of_le (by simp)
  have hdom := hW.isCompleteVectorField.mem_flowDomain (τ x) (j (ρ • NormedSpace.normalize x))
  have heq : hW.levelDisc j ρ c κ =ᶠ[𝓝 x]
      fun y ↦ flowOf X (τ y) (j (ρ • NormedSpace.normalize y)) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    rw [hW.levelDisc_of_ne_zero hy, hW.flowOf_eq_flow]
  refine (injective_iff_map_eq_zero _).2 fun w hw ↦ ?_
  -- The same tangent vector `w` at `x`, as a vector of `F`.
  obtain ⟨v, hv⟩ : ∃ v : F, w = v := ⟨w, rfl⟩
  have hinner : ⟪x, v⟫_ℝ = 0 :=
    hW.inner_eq_zero_of_mfderiv_levelDisc_apply_eq_zero hj hjX hjf rfl ha hc hρ hρr hcp hκc hκs
      hκd hA hκA (hv ▸ hw)
  -- The derivative of the flow-out is `dφ_{τ x} (dτ(w) • X + dj (ρ • dn w))`.
  rw [heq.mfderiv_eq, ContinuousLinearMap.coe_comp, comp_apply, ContinuousLinearEquiv.coe_coe,
    map_eq_zero_iff _ (tangentSpaceCast _ _ _).injective,
    mfderiv_flowOf_comp_prodMk_apply_eq_mfderiv_flowOf_apply hX hτ hσd hdom, hσ] at hw
  have h0 := (injective_iff_map_eq_zero _).1 (bijective_mfderiv_flowOf hX hdom).1 _ hw
  set s := mvfderiv 𝓘(ℝ, F) τ x w
  rw [hjX _ hub, hv] at h0
  -- Read the derivative of `j` at `ρ • normalize x` as a linear map from `F` to `E`.
  have hinj := hjd _ hub
  obtain ⟨L, hL⟩ : ∃ L : F →L[ℝ] E, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) j (ρ • NormedSpace.normalize x) = L :=
    ⟨_, rfl⟩
  rw [hL] at h0 hinj
  have h0' : L (s • (-a • ρ • NormedSpace.normalize x) + ρ • dn v) = 0 := by
    rw [map_add, map_smul]
    exact h0
  have h1 : s • (-a • ρ • NormedSpace.normalize x) + ρ • dn v = 0 :=
    (injective_iff_map_eq_zero _).1 hinj _ h0'
  -- So `dn v = (s * a) • normalize x`, a multiple of `x`.
  have h2 : dn v = (s * a) • NormedSpace.normalize x :=
    smul_right_injective F hρ.ne' (by linear_combination (norm := module) h1)
  rw [hv]
  refine NormedSpace.eq_zero_of_hasFDerivAt_normalize_of_inner_eq_zero_of_mem_span_singleton hx hnD
    hinner ?_
  rw [h2, NormedSpace.normalize.eq_1, smul_smul]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)

/-- **The level parametrization is an immersion.** Under the hypotheses of
`contMDiff_levelDisc`, with `0 < deriv κ` in place of `StrictMono κ` and with `j` of injective
derivative on `ball 0 r₀`, the level parametrization has injective derivative at every point. -/
theorem injective_mfderiv_levelDisc (hj : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) (⊤ : ℕ∞) j (ball 0 r₀))
    (hjd : ∀ v ∈ ball (0 : F) r₀, Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) j v))
    (hjX : ∀ v ∈ ball (0 : F) r₀, X (j v) = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) j v (-a • v))
    (hjf : ∀ v ∈ ball (0 : F) r₀, f (j v) = f p - ‖v‖ ^ 2) (hjp : j 0 = p) (ha : 0 < a)
    (hc : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ico c' (f p) = ∅) (hρ : 0 < ρ) (hρr : ρ < r₀)
    (hcp : c < f p) (hκc : ∀ s, c' < f p + (c - f p) * κ s)
    (hκs : ContDiff ℝ (⊤ : ℕ∞) κ) (hκd : ∀ s, 0 < deriv κ s) {A : ℝ} (hA : 0 < A)
    (hκA : EqOn κ id (Iic A)) (x : F) :
    Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) (hW.levelDisc j ρ c κ) x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact hW.injective_mfderiv_levelDisc_zero (hj.mdifferentiableOn (by simp)) hjd hjX hjf hjp ha
      hc hρ hρr hcp (strictMono_of_deriv_pos hκd) hκc hA hκA
  · subst hjp
    exact hW.injective_mfderiv_levelDisc_of_ne_zero hj hjd hjX hjf ha hc hρ hρr hcp hκc hκs hκd hA
      hκA hx

/-- **The level parametrization gives a smooth embedding of `F`.** Under the hypotheses of
`injective_mfderiv_levelDisc`, with `F` finite-dimensional and `j` injective on `ball 0 r₀`, for
every radius `r` there is a smooth embedding `ι : F → M` that agrees with the level
parametrization on `ball 0 r`, whose range lies in the range of the level parametrization, and
along whose rays from `0` the function `f` is strictly decreasing. -/
theorem exists_isSmoothEmbedding_eqOn_levelDisc [FiniteDimensional ℝ F]
    (hj : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) (⊤ : ℕ∞) j (ball 0 r₀)) (hjinj : InjOn j (ball 0 r₀))
    (hjd : ∀ v ∈ ball (0 : F) r₀, Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) j v))
    (hjX : ∀ v ∈ ball (0 : F) r₀, X (j v) = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) j v (-a • v))
    (hjf : ∀ v ∈ ball (0 : F) r₀, f (j v) = f p - ‖v‖ ^ 2) (hjp : j 0 = p) (ha : 0 < a)
    (hc : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ico c' (f p) = ∅) (hρ : 0 < ρ) (hρr : ρ < r₀)
    (hcp : c < f p) (hκc : ∀ s, c' < f p + (c - f p) * κ s)
    (hκs : ContDiff ℝ (⊤ : ℕ∞) κ) (hκd : ∀ s, 0 < deriv κ s) {A : ℝ} (hA : 0 < A)
    (hκA : EqOn κ id (Iic A)) (r : ℝ) :
    ∃ ι : F → M, Manifold.IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) (⊤ : ℕ∞) ι ∧
      EqOn ι (hW.levelDisc j ρ c κ) (ball 0 r) ∧ range ι ⊆ range (hW.levelDisc j ρ c κ) ∧
      ∀ x, x ≠ 0 → StrictAntiOn (fun s : ℝ ↦ f (ι (s • x))) (Ici 0) := by
  have hκ : StrictMono κ := strictMono_of_deriv_pos hκd
  have hκ0 : κ 0 = 0 := hκA (mem_Iic.2 hA.le)
  have hj' : MDifferentiableOn 𝓘(ℝ, F) 𝓘(ℝ, E) j (ball 0 r₀) := hj.mdifferentiableOn (by simp)
  -- The level parametrization, reparametrized radially, embeds `F`.
  obtain ⟨σ, -, -, hσr, hι, g, hg, hg0, hσg⟩ := exists_isSmoothEmbedding_eqOn_ball_of_injOn
    isOpen_univ
    (hW.contMDiff_levelDisc hj hjX hjf hjp ha hc hρ hρr hcp hκ hκc hκs hA hκA).contMDiffOn
    (by positivity) (lt_add_of_le_of_pos (le_abs_self r) one_pos) (subset_univ _)
    (hW.levelDisc_injective hj' hjX hjf hjp ha hc hρ hρr hcp hκ hκ0 hκc hjinj).injOn
    fun x _ ↦ hW.injective_mfderiv_levelDisc hj hjd hjX hjf hjp ha hc hρ hρr hcp hκc hκs hκd hA
      hκA x
  refine ⟨_, hι, fun x hx ↦ by rw [comp_apply, hσr hx, id], range_comp_subset_range _ _,
    fun x hx ↦ ?_⟩
  -- On the ray of `x`, the embedding is the level parametrization at `(g (s * ‖x‖) / ‖x‖) • x`.
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hray (s : ℝ) (hs : 0 ≤ s) :
      (hW.levelDisc j ρ c κ ∘ σ) (s • x) = hW.levelDisc j ρ c κ ((g (s * ‖x‖) / ‖x‖) • x) := by
    rw [comp_apply, hσg, smul_smul, norm_smul, Real.norm_of_nonneg hs]
    rcases hs.eq_or_lt with rfl | hs
    · simp [hg0]
    · congr 2
      field_simp
  intro s hs t ht hst
  simp only [hray s hs, hray t ht]
  refine hW.strictAntiOn_apply_levelDisc_smul hj' hjX hjf hjp ha hc hρ hρr hcp hκ hκ0 hκc hx
    ?_ ?_ (div_lt_div_of_pos_right (hg (mul_lt_mul_of_pos_right hst hx')) hx')
  · exact mem_Ici.2 (div_nonneg (hg0 ▸ hg.monotone (mul_nonneg hs hx'.le)) hx'.le)
  · exact mem_Ici.2 (div_nonneg (hg0 ▸ hg.monotone (mul_nonneg ht hx'.le)) hx'.le)

/-- **The level parametrization of the stable disc.** Let `j` be a smooth radial core on
`ball 0 r₀` with `j 0 = p`, `f (j v) = f p - ‖v‖ ^ 2` and `X (j v) = dj_v (-a • v)` there, with
`0 < a`, let `0 < ρ < r₀`, and let `c' < c < f p` with no critical point of `f` in
`f ⁻¹' Ico c' (f p)`. There are a smooth profile `κ` with positive derivative and a radius
`1 < r` such that `κ` is the identity on `(-∞, r ^ 2]`, the levels `f p + (c - f p) * κ s` stay
above `c'`, and the level parametrization `levelDisc j ρ c κ` is smooth, sends `0` to `p`, lies
in the stable set of `p`, satisfies `f (levelDisc x) = f p + (c - f p) * ‖x‖ ^ 2` on `ball 0 r`,
strictly decreases `f` along each ray from `0`, and near `0` is `x ↦ j (√(f p - c) • x)`. -/
theorem exists_levelDisc (hj : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) (⊤ : ℕ∞) j (ball 0 r₀))
    (hjX : ∀ v ∈ ball (0 : F) r₀, X (j v) = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) j v (-a • v))
    (hjf : ∀ v ∈ ball (0 : F) r₀, f (j v) = f p - ‖v‖ ^ 2) (hjp : j 0 = p) (ha : 0 < a)
    (hc : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ico c' (f p) = ∅) (hρ : 0 < ρ) (hρr : ρ < r₀)
    (hcc : c' < c) (hcp : c < f p) :
    ∃ (κ : ℝ → ℝ) (r : ℝ), ContDiff ℝ (⊤ : ℕ∞) κ ∧ StrictMono κ ∧ (∀ s, 0 < deriv κ s) ∧
      (∀ s, c' < f p + (c - f p) * κ s) ∧ 1 < r ∧ EqOn κ id (Iic (r ^ 2)) ∧
      ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) (⊤ : ℕ∞) (hW.levelDisc j ρ c κ) ∧
      hW.levelDisc j ρ c κ 0 = p ∧ range (hW.levelDisc j ρ c κ) ⊆ hW.flow.stableSet p ∧
      (∀ x ∈ ball (0 : F) r, f (hW.levelDisc j ρ c κ x) = f p + (c - f p) * ‖x‖ ^ 2) ∧
      (∀ x : F, x ≠ 0 →
        StrictAntiOn (fun s : ℝ ↦ f (hW.levelDisc j ρ c κ (s • x))) (Ici 0)) ∧
      hW.levelDisc j ρ c κ =ᶠ[𝓝 0] fun x ↦ j (√(f p - c) • x) := by
  have hj' : MDifferentiableOn 𝓘(ℝ, F) 𝓘(ℝ, E) j (ball 0 r₀) := hj.mdifferentiableOn (by simp)
  have hfc : 0 < f p - c := sub_pos.2 hcp
  set q := (f p - c') / (f p - c)
  have hq : 1 < q := (one_lt_div hfc).2 (by linarith)
  set r := √((1 + q) / 2)
  have hr2 : r ^ 2 = (1 + q) / 2 := Real.sq_sqrt (by linarith)
  have hr1 : 1 < r := (Real.lt_sqrt zero_le_one).2 (by linarith)
  obtain ⟨κ, hκs, hκ, hκA, hκB, hκd⟩ :=
    Real.exists_contDiff_strictMono_eqOn_id_Iic_lt_deriv_pos (A := r ^ 2) (B := q)
      (by rw [hr2]; linarith)
  have hκ0 : κ 0 = 0 := hκA (mem_Iic.2 (sq_nonneg r))
  have hκc (s : ℝ) : c' < f p + (c - f p) * κ s := by
    have h1 : (f p - c) * q = f p - c' := mul_div_cancel₀ _ hfc.ne'
    have h2 := mul_lt_mul_of_pos_left (hκB s) hfc
    linarith
  have hA : 0 < r ^ 2 := pow_pos (zero_lt_one.trans hr1) 2
  refine ⟨κ, r, hκs, hκ, hκd, hκc, hr1, hκA,
    hW.contMDiff_levelDisc hj hjX hjf hjp ha hc hρ hρr hcp hκ hκc hκs hA hκA,
    by rw [levelDisc_zero, hjp], hW.range_levelDisc_subset_stableSet hj' hjX hjp ha hρ hρr,
    fun x hx ↦ ?_,
    fun x hx ↦ hW.strictAntiOn_apply_levelDisc_smul hj' hjX hjf hjp ha hc hρ hρr hcp hκ hκ0 hκc hx,
    hW.levelDisc_eventuallyEq hj' hjX hjf hjp ha hc hρ hρr hcp hκ hκc hA hκA⟩
  rw [hW.apply_levelDisc hj' hjX hjf hjp ha hc hρ hρr hcp hκ hκ0 hκc,
    hκA (mem_Iic.2 (pow_le_pow_left₀ (norm_nonneg x) (mem_ball_zero_iff.1 hx).le 2)), id]

/-- **The stable disc as the flow-out of a radial core, parametrized by the level.** Let `j` be a
smooth radial core on `ball 0 r₀`, injective with injective derivative there, with `j 0 = p`,
`f (j v) = f p - ‖v‖ ^ 2` and `X (j v) = dj_v (-a • v)` on the ball, with `0 < a`, and let
`c' < c < f p` with no critical point of `f` in `f ⁻¹' Ico c' (f p)`. There are a smooth
embedding `ι : F → M` with `ι 0 = p` and a radius `1 < r` such that `ι '' ball 0 r` lies in the
stable set of `p`, `f (ι x) = f p + (c - f p) * ‖x‖ ^ 2` on `ball 0 r`, and `f ∘ ι` is strictly
decreasing along each ray from `0`. If moreover, near `p`, every point of the stable set of `p`
lies in `j '' ball 0 r₀`, then the part of the stable set on or above the level `c` is
`ι '' closedBall 0 1`. -/
theorem exists_isSmoothEmbedding_apply_eq_add_sub_mul_norm_sq [FiniteDimensional ℝ F]
    (hj : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) (⊤ : ℕ∞) j (ball 0 r₀)) (hjinj : InjOn j (ball 0 r₀))
    (hjd : ∀ v ∈ ball (0 : F) r₀, Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) j v))
    (hjX : ∀ v ∈ ball (0 : F) r₀, X (j v) = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) j v (-a • v))
    (hjf : ∀ v ∈ ball (0 : F) r₀, f (j v) = f p - ‖v‖ ^ 2) (hjp : j 0 = p) (hr₀ : 0 < r₀)
    (ha : 0 < a) (hc : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ico c' (f p) = ∅) (hcc : c' < c)
    (hcp : c < f p) :
    ∃ (ι : F → M) (r : ℝ), Manifold.IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) (⊤ : ℕ∞) ι ∧ ι 0 = p ∧
      1 < r ∧
      ι '' ball 0 r ⊆ hW.flow.stableSet p ∧
      (∀ x ∈ ball (0 : F) r, f (ι x) = f p + (c - f p) * ‖x‖ ^ 2) ∧
      (∀ x, x ≠ 0 → StrictAntiOn (fun s : ℝ ↦ f (ι (s • x))) (Ici 0)) ∧
      ((∀ᶠ y in 𝓝 p, y ∈ hW.flow.stableSet p → y ∈ j '' ball 0 r₀) →
        hW.flow.stableSet p ∩ f ⁻¹' Ici c = ι '' closedBall 0 1) := by
  have hρ : 0 < r₀ / 2 := half_pos hr₀
  have hρr : r₀ / 2 < r₀ := half_lt_self hr₀
  have hj' : MDifferentiableOn 𝓘(ℝ, F) 𝓘(ℝ, E) j (ball 0 r₀) := hj.mdifferentiableOn (by simp)
  obtain ⟨κ, r, hκs, hκ, hκd, hκc, hr1, hκA, -, -, hrange, hlev, -, -⟩ :=
    hW.exists_levelDisc hj hjX hjf hjp ha hc hρ hρr hcc hcp
  have hA : 0 < r ^ 2 := pow_pos (zero_lt_one.trans hr1) 2
  obtain ⟨ι, hι, hιeq, hιrange, hanti⟩ := hW.exists_isSmoothEmbedding_eqOn_levelDisc hj hjinj hjd
    hjX hjf hjp ha hc hρ hρr hcp hκc hκs hκd hA hκA r
  refine ⟨ι, r, hι, ?_, hr1, (image_subset_range _ _).trans (hιrange.trans hrange),
    fun x hx ↦ hιeq hx ▸ hlev x hx, hanti, fun hcore ↦ ?_⟩
  · rw [hιeq (mem_ball_self (zero_lt_one.trans hr1)), levelDisc_zero, hjp]
  · rw [(hιeq.mono (closedBall_subset_ball hr1)).image_eq]
    exact hW.stableSet_inter_preimage_Ici_eq_image_levelDisc_closedBall hj' hjX hjf hjp ha hc hρ
      hρr hcp hκ hκc (hκA.mono (Iic_subset_Iic.2 (one_le_pow₀ hr1.le))) hcore

end Smooth

/-! ### The stable set near the critical point of the point model -/

section PointModel

variable (hW : IsWeinsteinStructure ω X f) {k m : ℕ}
  {j : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) → M} {p : M} {a b δ : ℝ}

/-- A point `j w` near `p` off the core of the point model flows, while its linear orbit stays in
the ball `ball 0 δ` on which `j` reads the structure as the point model, to a point above the
level of `p`. -/
private theorem exists_lt_apply_flow (hδ : 0 < δ)
    (hj : MDifferentiableOn 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) 𝓘(ℝ, E) j
      (ball 0 δ))
    (hjX : ∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) δ,
      X (j w) = mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) 𝓘(ℝ, E) j w
        (modelHandleField k m w))
    (hjf : ∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) δ,
      f (j w) = f p + modelHandle k m a b w)
    (ha : 0 < a) (hb : 0 < b) {w : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)}
    (hw : ‖w‖ ≤ δ * b / (4 * (a + b))) (hT : 0 < (shape w).2) :
    ∃ t, f p < f (hW.flow t (j w)) := by
  set A := modelHandleField k m
  have hab : 0 < a + b := add_pos ha hb
  have hw4 : ‖w‖ ≤ δ / 4 := hw.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith)
  -- The first time `T₀ > 0` at which the linear orbit of `w` reaches the sphere of radius `δ / 2`.
  obtain ⟨T₀, hT₀pos, hT₀, hlt⟩ := exists_norm_modelHandleField_flow_eq (r := δ / 2)
    (mem_ball_zero_iff.2 (hw4.trans_lt (by linarith))) hT
  -- Up to `T₀` the linear orbit stays in `ball 0 δ`, so the flow is read there as the linear one.
  have hmem (s : ℝ) (hs : s ∈ uIcc 0 T₀) : A.flow s w ∈ ball 0 δ := by
    rw [uIcc_of_le hT₀pos.le] at hs
    rcases hs.2.lt_or_eq with h | rfl
    · exact ball_subset_ball (half_le_self hδ.le) (hlt s ⟨hs.1, h⟩)
    · rw [mem_ball_zero_iff, hT₀]
      exact half_lt_self hδ
  have hflow : hW.flow T₀ (j w) = j (A.flow T₀ w) := by
    rw [hW.flow_def]
    exact A.globalFlow_apply_eq_apply_flow _ _ isOpen_ball hj hjX hmem
  refine ⟨T₀, ?_⟩
  rw [hflow, hjf _ (hmem T₀ right_mem_uIcc), lt_add_iff_pos_right, modelHandle_def]
  -- There `s` is at most `‖w‖ ^ 2`, and `s + t` is at least `(δ / 2) ^ 2`.
  have hs : (shape (A.flow T₀ w)).1 ≤ ‖w‖ ^ 2 := by
    rw [shape_fst_modelHandleField_flow]
    have h1 : Real.exp (-T₀) ^ 2 ≤ 1 :=
      pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by linarith))
    nlinarith [shape_fst_nonneg w, shape_fst_le_sq_norm w]
  have hst : (δ / 2) ^ 2 ≤ (shape (A.flow T₀ w)).1 + (shape (A.flow T₀ w)).2 := by
    rw [← hT₀]
    exact sq_norm_le_shape_fst_add_shape_snd _
  have hw2 : (a + b) * ‖w‖ ^ 2 ≤ δ * b / 4 * (δ / 4) := by
    have h1 : (a + b) * ‖w‖ ≤ δ * b / 4 := by
      rw [le_div_iff₀ (by positivity)] at hw
      linarith
    calc (a + b) * ‖w‖ ^ 2 = (a + b) * ‖w‖ * ‖w‖ := by ring
      _ ≤ δ * b / 4 * (δ / 4) := mul_le_mul h1 hw4 (norm_nonneg _) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hst hb.le, mul_le_mul_of_nonneg_left hs hab.le,
    mul_pos hb (pow_pos hδ 2)]

/-- **Near the critical point of the point model, the stable set lies in the core.** Let
`j : ℂᵏ × ℂᵐ → M` read the Weinstein structure as the point model on a neighbourhood `U` of `0`:
there `j` is differentiable, sends the handle field `modelHandleField k m` to `X`, and
`f ∘ j = f p + modelHandle k m a b` with `0 < a` and `0 < b`; and suppose that the image under
`j` of every neighbourhood of `0` is a neighbourhood of `p`. Then for every `r₀ > 0`, every
point of the stable set of `p` close enough to `p` is `j (ι₀ x)` for a point `x` of `ball 0 r₀`,
where `ι₀ = modelDisc k m` is the inclusion of the real core. -/
theorem eventually_mem_image_modelDisc_of_mem_stableSet
    {U : Set (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))} (hU : U ∈ 𝓝 0)
    (hj : MDifferentiableOn 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) 𝓘(ℝ, E) j U)
    (hjX : ∀ w ∈ U, X (j w) =
      mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) 𝓘(ℝ, E) j w
        (modelHandleField k m w))
    (hjf : ∀ w ∈ U, f (j w) = f p + modelHandle k m a b w) (hjp : 𝓝 p ≤ Filter.map j (𝓝 0))
    (ha : 0 < a) (hb : 0 < b) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∀ᶠ y in 𝓝 p, y ∈ hW.flow.stableSet p → y ∈ (fun x ↦ j (modelDisc k m x)) '' ball 0 r₀ := by
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 hU
  set ε := min r₀ (δ * b / (4 * (a + b)))
  have hε : 0 < ε := lt_min hr₀ (by positivity)
  filter_upwards [hjp (Filter.image_mem_map (ball_mem_nhds 0 hε))] with y ⟨w, hw, hwy⟩ hys
  subst hwy
  rw [mem_ball_zero_iff] at hw
  -- Off the core, `j w` would flow above the level of `p`, which no stable point does.
  have hT : (shape w).2 = 0 := by
    refine le_antisymm (not_lt.1 fun hT ↦ ?_) (shape_snd_nonneg w)
    obtain ⟨t, ht⟩ := hW.exists_lt_apply_flow hδ (hj.mono hδU) (fun w hw ↦ hjX w (hδU hw))
      (fun w hw ↦ hjf w (hδU hw)) ha hb (hw.le.trans (min_le_right _ _)) hT
    exact ht.not_ge (hW.apply_le_of_mem_stableSet ((Flow.apply_mem_stableSet_iff _ t).2 hys))
  refine ⟨modelDiscProj k m w, mem_ball_zero_iff.2 ((norm_modelDiscProj_le w).trans_lt
    ((norm_fst_le w).trans_lt (hw.trans_le (min_le_left _ _)))), ?_⟩
  have h := norm_sub_modelDisc_modelDiscProj_sq_le w
  rw [hT] at h
  dsimp only
  rw [← sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm h (sq_nonneg _))))]

/-- **Near the critical point of the point model, the stable set lies in the core**, for the
point model read in a chart. Let `e` be a chart of the `C¹` maximal atlas of `M` with `p` in
its source, and `L : E ≃L[ℝ] ℂᵏ × ℂᵐ` such that, near `e p`, the coordinate field of `X` in `e`
is `z ↦ L⁻¹ (A (L (z - e p)))` for the handle field `A = modelHandleField k m`, and near `p`,
`f x = f p + modelHandle k m a b (L (e x - e p))`, with `0 < a` and `0 < b`. Then for every
`r₀ > 0`, every point of the stable set of `p` close enough to `p` is `e.symm (e p + L⁻¹ (ι₀ x))`
for a point `x` of `ball 0 r₀`. -/
theorem eventually_mem_image_modelDisc_of_mpullback_eventuallyEq
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hpe : p ∈ e.source) (L : E ≃L[ℝ] EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
    (hX : VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm X =ᶠ[𝓝 (e p)]
      fun z ↦ L.symm (modelHandleField k m (L (z - e p))))
    (hf : ∀ᶠ x in 𝓝 p, f x = f p + modelHandle k m a b (L (e x - e p))) (ha : 0 < a)
    (hb : 0 < b) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∀ᶠ y in 𝓝 p, y ∈ hW.flow.stableSet p →
      y ∈ (fun x ↦ e.symm (e p + L.symm (modelDisc k m x))) '' ball 0 r₀ := by
  -- The affine map `h w = e p + L⁻¹ w`, sending `0` to `e p`.
  set h : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) ≃ₜ E :=
    L.symm.toHomeomorph.trans (Homeomorph.addLeft (e p))
  have hh (w : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) : h w = e p + L.symm w :=
    rfl
  have hU := h.continuous.continuousAt.preimage_mem_nhds (by
    rw [hh, map_zero, add_zero]
    exact eventually_apply_symm_eq_modelHandle_of_mpullback_eventuallyEq he hpe L hX hf)
  have hhd (w : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
      HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) 𝓘(ℝ, E) h w
        (L.symm : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) →L[ℝ] E) := by
    rw [show (h : _ → E) = fun w ↦ e p + L.symm w from funext hh]
    exact ((L.symm : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) →L[ℝ] E).hasFDerivAt
      |>.const_add (e p)).hasMFDerivAt
  refine hW.eventually_mem_image_modelDisc_of_mem_stableSet (j := e.symm ∘ h) hU
    (fun w hw ↦ ((mdifferentiableAt_symm_of_mem_maximalAtlas he hw.1).comp w
      (hhd w).mdifferentiableAt).mdifferentiableWithinAt) (fun w hw ↦ ?_)
    (fun w hw ↦ by rw [Function.comp_apply, hw.2.2, hh, add_sub_cancel_left, L.apply_symm_apply])
    ?_ ha hb hr₀
  · obtain ⟨hwt, hwX, -⟩ := hw
    rw [hh, add_sub_cancel_left, L.apply_symm_apply] at hwX
    rw [((mdifferentiableAt_symm_of_mem_maximalAtlas he hwt).hasMFDerivAt.comp w (hhd w)).mfderiv]
    simp only [Function.comp_apply]
    -- `h w` is `e p + L⁻¹ w` by definition (`hh`), the point at which `hwX` is stated.
    exact hwX
  · rw [← Filter.map_map, h.map_nhds_eq, hh, map_zero, add_zero, e.symm_map_nhds_eq hpe]

/-- In a chart in which the structure is the point model, the core read through a linear isometry
`L : F ≃ₗᵢ[ℝ] ℝᵏ` and rescaled by `1 / √a`, `v ↦ e.symm (e p + L'⁻¹ (ι₀ (L v / √a)))`, is a radial
core around `p` for the field `v ↦ -v`, on which `f` reads as `f p - ‖v‖ ^ 2`, and near `p` the
stable set of `p` lies in it. -/
private theorem exists_radialCore_of_mpullback_eventuallyEq
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) (⊤ : ℕ∞) M)
    (hpe : p ∈ e.source) (L' : E ≃L[ℝ] EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
    (hX : VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm X =ᶠ[𝓝 (e p)]
      fun z ↦ L'.symm (modelHandleField k m (L' (z - e p))))
    (hf : ∀ᶠ x in 𝓝 p, f x = f p + modelHandle k m a b (L' (e x - e p))) (ha : 0 < a)
    (hb : 0 < b) (L : F ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)) :
    ∃ (j : F → M) (r₀ : ℝ), 0 < r₀ ∧ ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) (⊤ : ℕ∞) j (ball 0 r₀) ∧
      InjOn j (ball 0 r₀) ∧ (∀ v ∈ ball (0 : F) r₀, Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) j v)) ∧
      (∀ v ∈ ball (0 : F) r₀, X (j v) = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) j v (-(1 : ℝ) • v)) ∧
      (∀ v ∈ ball (0 : F) r₀, f (j v) = f p - ‖v‖ ^ 2) ∧ j 0 = p ∧
      ∀ᶠ y in 𝓝 p, y ∈ hW.flow.stableSet p → y ∈ j '' ball 0 r₀ := by
  have he1 : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by norm_cast) he
  have hsa : 0 < √a := Real.sqrt_pos.2 ha
  -- The core, rescaled so that `f` reads as `f p - ‖v‖ ^ 2` on it: `ℓ v = L'⁻¹ (ι₀ (L v / √a))`.
  set ℓ : F →L[ℝ] E := (L'.symm : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) →L[ℝ] E) ∘L
    modelDisc k m ∘L ((√a)⁻¹ • (L.toContinuousLinearEquiv : F →L[ℝ] EuclideanSpace ℝ (Fin k)))
  have hℓ (v : F) : L' (ℓ v) = modelDisc k m ((√a)⁻¹ • L v) := by simp [ℓ]
  have hℓinj : Injective ℓ := fun v v' h ↦ by
    have h' := congrArg L' h
    rw [hℓ, hℓ] at h'
    exact L.injective (smul_right_injective _ (inv_ne_zero hsa.ne') (modelDisc_injective h'))
  have hℓf (v : F) : modelHandle k m a b (L' (ℓ v)) = -‖v‖ ^ 2 := by
    rw [hℓ, modelHandle_modelDisc, norm_smul, L.norm_map, norm_inv, Real.norm_of_nonneg hsa.le,
      mul_pow, inv_pow, Real.sq_sqrt ha.le, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  -- The points near `e p` where the structure reads as the point model, pulled back to `F`.
  have hU : (fun v ↦ e p + ℓ v) ⁻¹' _ ∈ 𝓝 0 :=
    (continuous_const.add ℓ.continuous).continuousAt.preimage_mem_nhds
    ((congrArg 𝓝 (by simp : e p + ℓ 0 = e p)).le
      (eventually_apply_symm_eq_modelHandle_of_mpullback_eventuallyEq he1 hpe L' hX hf))
  obtain ⟨r₀, hr₀, hr₀U⟩ := Metric.mem_nhds_iff.1 hU
  set j : F → M := fun v ↦ e.symm (e p + ℓ v)
  have hjd' (v : F) (hv : v ∈ ball (0 : F) r₀) : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, E) j v
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e p + ℓ v)).comp ℓ) :=
    (mdifferentiableAt_symm_of_mem_maximalAtlas he1 (hr₀U hv).1).hasMFDerivAt.comp v
      ((ℓ.hasFDerivAt.const_add (e p)).hasMFDerivAt)
  have hj : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) (⊤ : ℕ∞) j (ball 0 r₀) :=
    (contMDiffOn_symm_of_mem_maximalAtlas he).comp
      (contDiff_const.add ℓ.contDiff).contMDiff.contMDiffOn fun v hv ↦ (hr₀U hv).1
  have hjinj : InjOn j (ball 0 r₀) := fun v hv v' hv' h ↦
    hℓinj (add_left_cancel (e.symm.injOn (by rw [e.symm_source]; exact (hr₀U hv).1)
      (by rw [e.symm_source]; exact (hr₀U hv').1) h))
  have hjd (v : F) (hv : v ∈ ball (0 : F) r₀) :
      Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) j v) := by
    rw [(hjd' v hv).mfderiv, ContinuousLinearMap.coe_comp]
    exact (isInvertible_mfderiv_chart_symm he1 (hr₀U hv).1).injective.comp hℓinj
  have hjX (v : F) (hv : v ∈ ball (0 : F) r₀) :
      X (j v) = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) j v (-(1 : ℝ) • v) := by
    obtain ⟨-, hvX, -⟩ := hr₀U hv
    rw [add_sub_cancel_left, hℓ, modelHandleField_modelDisc, ← map_neg, ← smul_neg, ← map_neg,
      ← hℓ, L'.symm_apply_apply] at hvX
    rw [(hjd' v hv).mfderiv, neg_one_smul, ContinuousLinearMap.comp_apply]
    exact hvX
  have hjf (v : F) (hv : v ∈ ball (0 : F) r₀) : f (j v) = f p - ‖v‖ ^ 2 := by
    rw [(hr₀U hv).2.2, add_sub_cancel_left, hℓf, ← sub_eq_add_neg]
  have hjp : j 0 = p := by simp [j, e.left_inv hpe]
  -- Near `p` the stable set lies in the core.
  have hcore : ∀ᶠ y in 𝓝 p, y ∈ hW.flow.stableSet p → y ∈ j '' ball 0 r₀ := by
    filter_upwards [hW.eventually_mem_image_modelDisc_of_mpullback_eventuallyEq he1 hpe L' hX hf
      ha hb (div_pos hr₀ hsa)] with y hy hys
    obtain ⟨x, hx, rfl⟩ := hy hys
    refine ⟨√a • L.symm x, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hsa.le, L.symm.norm_map]
      rw [mem_ball_zero_iff, lt_div_iff₀ hsa] at hx
      linarith
    · have : ℓ (√a • L.symm x) = L'.symm (modelDisc k m x) := by
        rw [L'.eq_symm_apply, hℓ, L.map_smul, smul_smul, inv_mul_cancel₀ hsa.ne', one_smul,
          L.apply_symm_apply]
      simp only [j, this]
  exact ⟨j, r₀, hr₀, hj, hjinj, hjd, hjX, hjf, hjp, hcore⟩

/-- **The level parametrization of the stable disc of the point model.** Let `e` be a smooth
chart of `M` with `p` in its source, and `L' : E ≃L[ℝ] ℂᵏ × ℂᵐ` such that, near `e p`, the
coordinate field of `X` in `e` is `z ↦ L'⁻¹ (A (L' (z - e p)))` for the handle field
`A = modelHandleField k m`, and near `p`, `f x = f p + modelHandle k m a b (L' (e x - e p))`,
with `0 < a` and `0 < b`. Let `L : F ≃ₗᵢ[ℝ] ℝᵏ` be a linear isometry, and let `c' < c < f p`
with no critical point of `f` in `f ⁻¹' Ico c' (f p)`. There are a smooth embedding `ι : F → M`
with `ι 0 = p` and a radius `1 < r` such that `ι '' ball 0 r` lies in the stable set of `p`,
`f (ι x) = f p + (c - f p) * ‖x‖ ^ 2` on `ball 0 r`, `f ∘ ι` is strictly decreasing along each
ray from `0`, and the part of the stable set of `p` on or above the level `c` is
`ι '' closedBall 0 1`. -/
theorem exists_isSmoothEmbedding_stableSet_inter_preimage_Ici_eq_image_closedBall
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) (⊤ : ℕ∞) M)
    (hpe : p ∈ e.source) (L' : E ≃L[ℝ] EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
    (hX : VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm X =ᶠ[𝓝 (e p)]
      fun z ↦ L'.symm (modelHandleField k m (L' (z - e p))))
    (hf : ∀ᶠ x in 𝓝 p, f x = f p + modelHandle k m a b (L' (e x - e p))) (ha : 0 < a)
    (hb : 0 < b) (L : F ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)) {c c' : ℝ}
    (hc : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ico c' (f p) = ∅) (hcc : c' < c) (hcp : c < f p) :
    ∃ (ι : F → M) (r : ℝ), Manifold.IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) (⊤ : ℕ∞) ι ∧ ι 0 = p ∧
      1 < r ∧ ι '' ball 0 r ⊆ hW.flow.stableSet p ∧
      (∀ x ∈ ball (0 : F) r, f (ι x) = f p + (c - f p) * ‖x‖ ^ 2) ∧
      (∀ x, x ≠ 0 → StrictAntiOn (fun s : ℝ ↦ f (ι (s • x))) (Ici 0)) ∧
      hW.flow.stableSet p ∩ f ⁻¹' Ici c = ι '' closedBall 0 1 := by
  have : FiniteDimensional ℝ F := L.symm.toLinearEquiv.finiteDimensional
  obtain ⟨j, r₀, hr₀, hj, hjinj, hjd, hjX, hjf, hjp, hcore⟩ :=
    hW.exists_radialCore_of_mpullback_eventuallyEq he hpe L' hX hf ha hb L
  obtain ⟨ι, r, hι, hι0, hr1, hιs, hιf, hanti, hιc⟩ :=
    hW.exists_isSmoothEmbedding_apply_eq_add_sub_mul_norm_sq hj hjinj hjd hjX hjf hjp hr₀
      one_pos hc hcc hcp
  exact ⟨ι, r, hι, hι0, hr1, hιs, hιf, hanti, hιc hcore⟩

end PointModel

/-! ### The forward flow keeps the smaller discs of a level disc -/

section ForwardInvariance

variable (hW : IsWeinsteinStructure ω X f) {p : M}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ι : F → M} {c r : ℝ}

/-- **The forward flow keeps the superlevel discs of a level disc.** Let `p` be a nondegenerate
critical point of the function of a Weinstein structure `(ω, X, f)`, `F` a finite-dimensional
space whose dimension is the Morse index of `p`, and `ι : F → M` a `C²` map with injective
differential on `ball 0 r`, with `ι '' ball 0 r` in the stable set of `p` and
`f (ι x) = f p + (c - f p) * ‖x‖ ^ 2` on `ball 0 r`, where `c < f p`. Then for `z ∈ ball 0 r`
and `t ≥ 0`, the flow moves `ι z` at time `t` into `ι '' closedBall 0 ‖z‖`. -/
theorem flow_apply_mem_image_closedBall_norm
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hk : Module.finrank ℝ F = manifoldMorseIndex 𝓘(ℝ, E) f p)
    (hι : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) 2 ι (ball 0 r))
    (hιd : ∀ x ∈ ball (0 : F) r, Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x))
    (hιp : ι '' ball 0 r ⊆ hW.flow.stableSet p)
    (hιf : ∀ x ∈ ball (0 : F) r, f (ι x) = f p + (c - f p) * ‖x‖ ^ 2) (hcp : c < f p)
    {z : F} (hz : z ∈ ball (0 : F) r) {t : ℝ} (ht : 0 ≤ t) :
    hW.flow t (ι z) ∈ ι '' closedBall 0 ‖z‖ := by
  have hzr : ‖z‖ < r := mem_ball_zero_iff.1 hz
  have hιU (y : F) (hy : y ∈ ball (0 : F) r) : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) 2 ι y :=
    hι.contMDiffAt (isOpen_ball.mem_nhds hy)
  -- Since `c < f p`, the closed ball of radius `‖z‖` is the part of `ball 0 r` on which
  -- `f ∘ ι` is at least `f (ι z)`.
  have hKU : closedBall (0 : F) ‖z‖ = ball (0 : F) r ∩ {y | f (ι z) ≤ f (ι y)} := by
    ext y
    simp only [mem_closedBall_zero_iff, mem_inter_iff, mem_ofPred_eq, mem_ball_zero_iff]
    refine ⟨fun hy ↦ ⟨hy.trans_lt hzr, ?_⟩, fun ⟨hyr, hle⟩ ↦ ?_⟩
    · rw [hιf z hz, hιf y (mem_ball_zero_iff.2 (hy.trans_lt hzr))]
      nlinarith [pow_le_pow_left₀ (norm_nonneg y) hy 2]
    · rw [hιf z hz, hιf y (mem_ball_zero_iff.2 hyr)] at hle
      exact (pow_le_pow_iff_left₀ (norm_nonneg y) (norm_nonneg z) two_ne_zero).1
        (by nlinarith)
  -- The only zero of `X` on the disc is `p`, the image of `0`.
  have h0 (y : F) (hy : y ∈ closedBall (0 : F) ‖z‖) (hX0 : X (ι y) = 0) : y = 0 := by
    have hyU : y ∈ ball (0 : F) r := (hKU ▸ hy).1
    have hyp : ι y = p := by
      by_contra hne
      exact hW.notMem_criticalPoints_of_mem_stableSet (hιp ⟨y, hyU, rfl⟩) hne
        (hW.isGradientLike.eq_zero_iff.1 hX0)
    have hy0 : (c - f p) * ‖y‖ ^ 2 = 0 := by linarith [hιf y hyU, congrArg f hyp]
    simpa [sub_ne_zero.2 hcp.ne] using hy0
  have hf (y : F) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) f (ι y) :=
    hW.isGeneralizedMorse.contMDiff.mdifferentiable (by simp) _
  obtain ⟨γ, hγ0, hγ, hmaps, -⟩ := exists_isMIntegralCurveOn_Ici_tendsto_of_mem_range_mfderiv
    isOpen_ball hιU
    (fun y hy ↦ ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional (hιd y hy))
    (fun y _ ↦ (hW.contMDiff_field (ι y)).of_le (by simp))
    (fun y hy ↦ LinearMap.mem_range.2 (hW.mem_range_mfderiv_of_image_subset_stableSet hp hk
      ((hιU y hy).mdifferentiableAt two_ne_zero) (hιd y hy) (isOpen_ball.mem_nhds hy) hιp))
    (isCompact_closedBall _ _) hKU (fun y _ ↦ hf y)
    (fun _ _ h ↦ hW.isGradientLike.mvfderiv_apply_pos_of_ne_zero h) h0
    (mem_closedBall_zero_iff.2 le_rfl)
  -- By uniqueness of integral curves, this curve is the orbit of `ι z`.
  have heq : EqOn γ (fun s ↦ hW.flow s (ι z)) (Ici 0) :=
    IsMIntegralCurveOn.eqOn_of_isPreconnected hγ
      ((hW.isMIntegralCurve_flow (ι z)).isMIntegralCurveOn _)
      isPreconnected_Ici (mem_Ici.2 le_rfl)
      (fun s _ ↦ (hW.contMDiff_field (γ s)).of_le (by simp))
      (by rw [hγ0, Flow.map_zero_apply])
  obtain ⟨y, hy, hyt⟩ := hmaps (mem_Ici.2 ht)
  exact ⟨y, hy, hyt.trans (heq (mem_Ici.2 ht))⟩

/-- **The forward flow keeps every smaller disc of a level disc.** Under the hypotheses of
`IsWeinsteinStructure.flow_apply_mem_image_closedBall_norm`, for every `s ≤ r` the flow maps
`ι '' ball 0 s` into itself at every time `t ≥ 0`. -/
theorem flow_apply_mem_image_ball
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hk : Module.finrank ℝ F = manifoldMorseIndex 𝓘(ℝ, E) f p)
    (hι : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) 2 ι (ball 0 r))
    (hιd : ∀ x ∈ ball (0 : F) r, Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x))
    (hιp : ι '' ball 0 r ⊆ hW.flow.stableSet p)
    (hιf : ∀ x ∈ ball (0 : F) r, f (ι x) = f p + (c - f p) * ‖x‖ ^ 2) (hcp : c < f p)
    {s : ℝ} (hs : s ≤ r) :
    ∀ z ∈ ball (0 : F) s, ∀ t, 0 ≤ t → hW.flow t (ι z) ∈ ι '' ball 0 s := fun _ hz _ ht ↦
  image_mono (closedBall_subset_ball (mem_ball_zero_iff.1 hz))
    (hW.flow_apply_mem_image_closedBall_norm hp hk hι hιd hιp hιf hcp (ball_subset_ball hs hz) ht)

/-- **The stable set just below the level of the sphere lies on the level disc.** Under the
hypotheses of `IsWeinsteinStructure.flow_apply_mem_image_closedBall_norm`, suppose moreover that
the part of the stable set of `p` on which `f ≥ c` is the image of the closed unit ball. Then for
every `s ∈ (1, r]`, the points of the stable set at which `f > f p + (c - f p) * s ^ 2` lie in
`ι '' ball 0 s`. -/
theorem stableSet_inter_preimage_Ioi_subset_image_ball
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hk : Module.finrank ℝ F = manifoldMorseIndex 𝓘(ℝ, E) f p)
    (hι : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) 2 ι (ball 0 r))
    (hιd : ∀ x ∈ ball (0 : F) r, Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x))
    (hιp : ι '' ball 0 r ⊆ hW.flow.stableSet p)
    (hιf : ∀ x ∈ ball (0 : F) r, f (ι x) = f p + (c - f p) * ‖x‖ ^ 2) (hcp : c < f p)
    (hS : hW.flow.stableSet p ∩ f ⁻¹' Ici c = ι '' closedBall 0 1) {s : ℝ} (hs : s ∈ Ioc 1 r) :
    hW.flow.stableSet p ∩ f ⁻¹' Ioi (f p + (c - f p) * s ^ 2) ⊆ ι '' ball 0 s := by
  rintro y ⟨hyS, hys⟩
  rw [mem_preimage, mem_Ioi] at hys
  rcases le_or_gt c (f y) with hyc | hyc
  · exact image_mono (closedBall_subset_ball hs.1) (hS ▸ ⟨hyS, hyc⟩)
  -- The forward orbit of `y` meets the level `c`, at a point `ι u` of the closed unit disc.
  have hfc : Continuous f := hW.isGeneralizedMorse.contMDiff.continuous
  obtain ⟨T, hT0, hT⟩ : ∃ T, 0 ≤ T ∧ c < f (hW.flow T y) :=
    ((((hfc.tendsto p).comp (Flow.mem_stableSet.1 hyS)).eventually (lt_mem_nhds hcp)).and
      (Filter.eventually_ge_atTop 0)).exists.imp fun _ h ↦ ⟨h.2, h.1⟩
  obtain ⟨t, ⟨ht0, -⟩, ht⟩ := intermediate_value_Icc hT0
    (hfc.comp (hW.flow.continuous_eval_const y)).continuousOn
    ⟨by simpa using hyc.le, hT.le⟩
  obtain ⟨u, hu, hut⟩ : hW.flow t y ∈ ι '' closedBall 0 1 :=
    hS ▸ ⟨(Flow.apply_mem_stableSet_iff _ t).2 hyS, by simp [← ht]⟩
  have hyu : hW.flow (-t) (ι u) = y := by
    rw [hut, ← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]
  -- On the disc, `f ∘ ι ≥ f y` cuts out the closed ball of radius `ρ < s`.
  set ρ := √((f p - f y) / (f p - c))
  have hρs : ρ < s := (Real.sqrt_lt' (zero_lt_one.trans hs.1)).2 <| by
    rw [div_lt_iff₀ (sub_pos.2 hcp)]; linarith
  have hρ (x : F) (hx : x ∈ ball (0 : F) r) (hxy : f y ≤ f (ι x)) : ‖x‖ ≤ ρ := by
    rw [hιf x hx] at hxy
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ (sub_pos.2 hcp)]
    linarith
  have hKU : closedBall (0 : F) ρ ⊆ ball 0 r := closedBall_subset_ball (hρs.trans_le hs.2)
  -- The Liouville field pulls back to a `C¹` field on `ball 0 r`, tangent to the disc.
  have hιU (x : F) (hx : x ∈ ball (0 : F) r) : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) 2 ι x :=
    hι.contMDiffAt (isOpen_ball.mem_nhds hx)
  obtain ⟨Y, hY, hYX⟩ := isOpen_ball.exists_vectorField_mfderiv_eq (m := 1) hιU (by norm_num)
    (fun x hx ↦ ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional (hιd x hx))
    (fun x _ ↦ (hW.contMDiff_field (ι x)).of_le (by simp))
    (fun x hx ↦ LinearMap.mem_range.2 (hW.mem_range_mfderiv_of_image_subset_stableSet hp hk
      ((hιU x hx).mdifferentiableAt two_ne_zero) (hιd x hx) (isOpen_ball.mem_nhds hx) hιp))
  -- Follow the maximal integral curve of that field through `u`, on the open ball, backwards.
  set B : TopologicalSpace.Opens F := ⟨ball 0 r, isOpen_ball⟩
  have hB (x : B) : (x : F) ∈ ball (0 : F) r := TopologicalSpace.Opens.mem_mk.1 x.property
  have hYB : CMDiff 1 (fun x : B ↦ (⟨x, Y x⟩ : TangentBundle 𝓘(ℝ, F) B)) := fun x ↦ by
    simpa using TauCeti.Manifold.contMDiffAt_restrictOpen_vectorField (hY x (hB x))
  set x₀ : B := ⟨u, TopologicalSpace.Opens.mem_mk.2
    (closedBall_subset_ball hs.1 |>.trans (ball_subset_ball hs.2) hu)⟩
  set γ := maximalIntegralCurve (I := 𝓘(ℝ, F)) (fun x : B ↦ Y x) x₀
  set J := maximalIntegralCurveInterval (I := 𝓘(ℝ, F)) (fun x : B ↦ Y x) x₀
  have hγ := isMIntegralCurveOn_maximalIntegralCurve (x := x₀) hYB
  -- Carried to `M` by `ι`, it is the orbit of `ι u`.
  have hιγ : IsMIntegralCurveOn (ι ∘ Subtype.val ∘ γ) X J :=
    (hγ.map_of_mfderiv_eq (fun _ _ ↦ (contMDiff_subtypeVal (n := 1)).mdifferentiableAt
      one_ne_zero) (fun _ _ ↦ TauCeti.Manifold.mfderiv_subtype_val_apply _ _)).map_of_mfderiv_eq
      (fun τ _ ↦ (hιU _ (hB (γ τ))).mdifferentiableAt two_ne_zero)
      (fun τ _ ↦ hYX _ (hB (γ τ)))
  have h0 : (0 : ℝ) ∈ J := zero_mem_maximalIntegralCurveInterval hYB.contMDiffAt
  have heq : EqOn (ι ∘ Subtype.val ∘ γ) (fun τ ↦ hW.flow τ (ι u)) J :=
    hιγ.eqOn_of_isPreconnected ((hW.isMIntegralCurve_flow (ι u)).isMIntegralCurveOn _)
      isPreconnected_maximalIntegralCurveInterval h0
      (fun τ _ ↦ (hW.contMDiff_field _).of_le (by simp))
      (by rw [comp_apply, comp_apply, show γ 0 = x₀ from maximalIntegralCurve_zero,
        Flow.map_zero_apply])
  -- Until time `-t` the curve stays where `f ∘ ι ≥ f y`, so in the compact ball of radius `ρ`.
  have hmem (τ : ℝ) (hτ : τ ∈ J) (htτ : -t ≤ τ) : ((γ τ : B) : F) ∈ closedBall 0 ρ := by
    refine mem_closedBall_zero_iff.2 (hρ _ (hB (γ τ)) ?_)
    have := heq hτ
    simp only [comp_apply] at this
    rw [this, ← hyu]
    exact hW.monotone_comp_flow (ι u) htτ
  have hK : IsCompact (Subtype.val ⁻¹' closedBall (0 : F) ρ : Set B) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' (isCompact_closedBall _ _)
      (by rw [Subtype.range_coe, TopologicalSpace.Opens.coe_mk]; exact hKU)
  have ht' : -t ∈ J := mem_maximalIntegralCurveInterval_of_isCompact_of_mapsTo_Ioc hYB hK
    (neg_nonpos.2 ht0) fun τ hτ ↦ hmem τ hτ.1 hτ.2.1.le
  exact ⟨γ (-t), closedBall_subset_ball hρs (hmem _ ht' le_rfl), (heq ht').trans hyu⟩

end ForwardInvariance

end IsWeinsteinStructure

end SymplecticGeometry

end
