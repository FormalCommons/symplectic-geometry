/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Dynamics.Flow.LevelCrossing
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.MorseSmale
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.Trajectory
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.StableManifold
public import TauCeti.Dynamics.Flow.LevelCrossing
import Mathlib.LinearAlgebra.Transvection.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Trajectory
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Transversality
import TauCeti.Geometry.Manifold.TangentCone.Basic
import TauCeti.LinearAlgebra.Orientation.Basic

/-!
# The flow between two level slices on tangent spaces

Let the negative gradient of `f` be Morse–Smale for `g`, let `p ≠ q` be nondegenerate critical
points of `f`, and write `φ = negGradientFlow g hf`. For a value `c'` with `f q < c' < f p`, the
map `ψ y = φ (τ y) y`, with `τ = Flow.levelCrossingTime φ f c'`, follows each orbit to the level
`{f = c'}`. Let `z` lie on the level slice `Σ_c = W^u(p) ∩ W^s(q) ∩ f ⁻¹' {c}`, so that `ψ z`
lies on `Σ_{c'}`. Tangent spaces of subsets of `M` are spans of tangent cones, as in
`SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Transversality`; no manifold structure on
the slices is used.

This file shows that the derivative of `ψ` at `z` restricts to a linear isomorphism from the
tangent space of `Σ_c` at `z` onto that of `Σ_{c'}` at `ψ z`. It maps the first into the second
because `ψ` is differentiable at `z` and maps `Σ_c` into `Σ_{c'}`
(`Continuous.mapsTo_flow_levelCrossingTime_unstableSet_inter_stableSet`), and Tau Ceti's
`HasMFDerivWithinAt.map_span_mtangentConeAt_le` carries tangent cones along. It is injective
there because the kernel of the derivative is the line through the velocity `-∇f z`
(`SymplecticGeometry.ker_mfderiv_negGradientFlow_levelCrossingTime`), on which `df_z` does not
vanish, while `df_z` vanishes on the tangent space of `Σ_c`
(`SymplecticGeometry.IsMorseSmaleGradient.span_mtangentConeAt_unstableSet_inter_stableSet_level`).
Both slices have dimension `ind p - ind q - 1`
(`finrank_span_mtangentConeAt_unstableSet_inter_stableSet_level_eq`, in the namespace
`SymplecticGeometry.IsMorseSmaleGradient`), so it is an isomorphism.

When `ind p = k + 1 + ind q`, this isomorphism carries the orientation
`unstableSetInterStableSetLevelOrientation` of the slice at `z` to that of the slice at `ψ z`.
Write `T` for the crossing time of `z`, `X = -∇f` and `w = ψ z`. By
`SymplecticGeometry.mfderiv_negGradientFlow_levelCrossingTime_apply`, the derivative of `ψ` is
`u ↦ dτ u • X w + Dφ_T u`. On the tangent space of `W^u(p) ∩ W^s(q)` at `z`, the map
`e = Dφ_T ∘ (id + ν(·) • X z)`, with `ν = dτ - df_z / ‖∇f z‖²`, agrees with the derivative of `ψ`
on the slice, where `df_z` vanishes, and multiplies `-df` by `‖∇f w‖² / ‖∇f z‖² > 0`. Since
`dτ (X z) = -1`, `ν (X z) = 0`, so `id + ν(·) • X z` is a transvection
(`LinearEquiv.transvection`), of determinant one, and `e` changes orientations as `Dφ_T` does.
The orientation of `W^u(p) ∩ W^s(q)` splits into that of the slice and the standard orientation of
`ℝ` read through `-df`
(`SymplecticGeometry.IsMorseSmaleGradient.shortExact_unstableSetInterStableSetLevelOrientation_eq`),
and `Dφ_T` carries it along the orbit
(`SymplecticGeometry.IsMorseSmaleGradient.orientationMap_unstableSetInterStableSetOrientation`),
so Tau Ceti's `Orientation.map_shortExact` gives the claim.

## Main definitions

* `SymplecticGeometry.IsMorseSmaleGradient.levelSliceTangentEquiv`: the derivative of `ψ` at
  `z`, as an isomorphism of the tangent spaces of the two level slices.

## Main results

* `SymplecticGeometry.map_span_mtangentConeAt_level_le_negGradientFlow_levelCrossingTime`: the
  derivative of `ψ` maps the tangent space of `Σ_c` at `z` into that of `Σ_{c'}` at `ψ z`.

In the namespace `SymplecticGeometry.IsMorseSmaleGradient`:

* `disjoint_span_mtangentConeAt_level_ker_mfderiv`: it is injective there;
* `coe_levelSliceTangentEquiv_apply`: the isomorphism is the derivative of `ψ` on vectors;
* `orientationMap_levelSliceTangentEquiv`: it carries the orientations of the level slices.

## References

* [J. Weber, *The Morse–Witten complex via dynamical systems*, Expo. Math. 24 (2006),
  127–159][Weber2006], §3.4 (orientations of the connecting manifolds).
* [M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*][Hutchings2002], 2002, §2.3 (orientations of the spaces of
  trajectories).
-/

public section

open Bundle Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {p q z : M} {c c' : ℝ}

/-- **Following the flow maps level tangent spaces to level tangent spaces.** For `z` on the level
slice `W^u(p) ∩ W^s(q) ∩ f ⁻¹' {c}` with `p ≠ q`, and `f q < c' < f p`, the derivative at `z` of
the map `y ↦ φ (Flow.levelCrossingTime φ f c' y) y` to the level `{f = c'}` maps the tangent space
of that slice at `z` into the tangent space of `W^u(p) ∩ W^s(q) ∩ f ⁻¹' {c'}` at the image of
`z`. -/
theorem map_span_mtangentConeAt_level_le_negGradientFlow_levelCrossingTime (hpq : p ≠ q)
    (hc' : f q < c' ∧ c' < f p)
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
      f ⁻¹' {c}) :
    (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
          f ⁻¹' {c}) z)).map
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y ↦ negGradientFlow g hf
          (Flow.levelCrossingTime (negGradientFlow g hf) f c' y) y) z :
          E →L[ℝ] E).toLinearMap ≤
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
          f ⁻¹' {c'})
        (negGradientFlow g hf (Flow.levelCrossingTime (negGradientFlow g hf) f c' z) z)) := by
  have hψ := (contMDiffAt_negGradientFlow_levelCrossingTime g hf (n := 1) le_rfl hf hpq hz.1
    hc').mdifferentiableAt one_ne_zero
  refine (hψ.hasMFDerivAt.hasMFDerivWithinAt.map_span_mtangentConeAt_le).trans
    (Submodule.span_mono (mtangentConeAt_mono ?_ _))
  exact ((hf.continuous.mapsTo_flow_levelCrossingTime_unstableSet_inter_stableSet hc').mono_left
    inter_subset_left).image_subset

namespace IsMorseSmaleGradient

variable (h : IsMorseSmaleGradient g f) (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
  (hq : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f q)

include h hp hq in
/-- **Following the flow is injective on a level tangent space.** Under the hypotheses of
`SymplecticGeometry.map_span_mtangentConeAt_level_le_negGradientFlow_levelCrossingTime`, for a
Morse–Smale gradient and nondegenerate `p` and `q`, the tangent space of the level slice at `z`
meets the kernel of the derivative of the map to the level `{f = c'}` only in `0`. -/
theorem disjoint_span_mtangentConeAt_level_ker_mfderiv (hpq : p ≠ q)
    (hc' : f q < c' ∧ c' < f p)
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
      f ⁻¹' {c}) :
    Disjoint (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
          f ⁻¹' {c}) z))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y ↦ negGradientFlow g hf
        (Flow.levelCrossingTime (negGradientFlow g hf) f c' y) y) z :
        E →L[ℝ] E).toLinearMap.ker := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  rw [ker_mfderiv_negGradientFlow_levelCrossingTime g hf hpq hz.1 hc',
    h.span_mtangentConeAt_unstableSet_inter_stableSet_level hf hp hq hpq hz]
  -- `df_z` vanishes on the slice but not on the velocity `-∇f z`.
  have hX : mgradient 𝓘(ℝ, E) f z ≠ 0 := by
    rw [ne_eq, mgradient_eq_zero_iff, mvfderiv_eq_zero_iff]
    exact mfderiv_ne_zero_of_mem_unstableSet_inter_stableSet_negGradientFlow g hf hpq hz.1
  refine (Submodule.disjoint_span_singleton' (neg_ne_zero.2 hX)).2 fun hv ↦ hX ?_
  -- Stated with `mvfderiv` itself: membership in the kernel reads it through its coercion to a
  -- linear map on `E`, while the gradient lies in the tangent space with the metric's norm.
  have h0 : mvfderiv 𝓘(ℝ, E) f z (-mgradient 𝓘(ℝ, E) f z) = 0 := LinearMap.mem_ker.1 hv.2
  rwa [mvfderiv_apply_neg_mgradient, neg_eq_zero, pow_eq_zero_iff two_ne_zero,
    norm_eq_zero] at h0

/-- **The flow between two level slices on tangent spaces.** Let the negative gradient of `f` be
Morse–Smale, `p ≠ q` nondegenerate critical points, `f q < c' < f p`, and `z` a point of the level
slice `W^u(p) ∩ W^s(q) ∩ f ⁻¹' {c}`. The derivative at `z` of the map
`y ↦ φ (Flow.levelCrossingTime φ f c' y) y`, which follows each orbit of the negative gradient
flow `φ` to the level `{f = c'}`, restricts to a linear isomorphism from the tangent space of
this slice at `z` onto that of `W^u(p) ∩ W^s(q) ∩ f ⁻¹' {c'}` at the image of `z`
(`SymplecticGeometry.IsMorseSmaleGradient.coe_levelSliceTangentEquiv_apply`). -/
noncomputable def levelSliceTangentEquiv (hpq : p ≠ q) (hc' : f q < c' ∧ c' < f p)
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
      f ⁻¹' {c}) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
          f ⁻¹' {c}) z) ≃ₗ[ℝ]
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
          f ⁻¹' {c'})
        (negGradientFlow g hf (Flow.levelCrossingTime (negGradientFlow g hf) f c' z) z)) :=
  let L : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
          f ⁻¹' {c}) z) →ₗ[ℝ]
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
          f ⁻¹' {c'})
        (negGradientFlow g hf (Flow.levelCrossingTime (negGradientFlow g hf) f c' z) z)) :=
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y ↦ negGradientFlow g hf
      (Flow.levelCrossingTime (negGradientFlow g hf) f c' y) y) z :
      E →L[ℝ] E).toLinearMap.restrict
    (Submodule.map_le_iff_le_comap.1
      (map_span_mtangentConeAt_level_le_negGradientFlow_levelCrossingTime hf hpq hc' hz))
  have hinj : Function.Injective L := (LinearMap.injective_restrict_iff _).2
    (h.disjoint_span_mtangentConeAt_level_ker_mfderiv hf hp hq hpq hc' hz)
  L.linearEquivOfInjective hinj
    (h.finrank_span_mtangentConeAt_unstableSet_inter_stableSet_level_eq hf hp hq hpq hz
      (hf.continuous.mapsTo_flow_levelCrossingTime_unstableSet_inter_stableSet hc' hz.1))

/-- `SymplecticGeometry.IsMorseSmaleGradient.levelSliceTangentEquiv` is the derivative at `z` of
the map `y ↦ φ (Flow.levelCrossingTime φ f c' y) y` on the tangent vectors of the level slice. -/
@[simp]
theorem coe_levelSliceTangentEquiv_apply (hpq : p ≠ q) (hc' : f q < c' ∧ c' < f p)
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
      f ⁻¹' {c})
    (u : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
      ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
        f ⁻¹' {c}) z)) :
    (h.levelSliceTangentEquiv hf hp hq hpq hc' hz u : E) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y ↦ negGradientFlow g hf
        (Flow.levelCrossingTime (negGradientFlow g hf) f c' y) y) z (u : E) :=
  (rfl)

variable (op : Orientation ℝ (unstableTangent g hf p) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
  (oq : Orientation ℝ (unstableTangent g hf q) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q))) {k : ℕ}
  (hk₁ : manifoldMorseIndex 𝓘(ℝ, E) f p = k + 1 + manifoldMorseIndex 𝓘(ℝ, E) f q)

include h hp hq in
/-- **The flow between two level slices carries their orientations.** Let the negative gradient
of `f` be Morse–Smale, `p` and `q` nondegenerate critical points with `ind p = k + 1 + ind q`,
`op`, `oq` orientations of their unstable tangent spaces, `f q < c' < f p`, and `z` a point of
the level slice `W^u(p) ∩ W^s(q) ∩ f ⁻¹' {c}`. Then the derivative at `z` of the map
`y ↦ φ (Flow.levelCrossingTime φ f c' y) y` to the level `{f = c'}`, as the isomorphism
`levelSliceTangentEquiv` of the tangent spaces of the two slices, carries the orientation
`unstableSetInterStableSetLevelOrientation` of the slice at `z` to that of the slice
`W^u(p) ∩ W^s(q) ∩ f ⁻¹' {c'}` at the image of `z`. -/
theorem orientationMap_levelSliceTangentEquiv (hc' : f q < c' ∧ c' < f p)
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
      f ⁻¹' {c}) :
    Orientation.map (Fin k)
        (h.levelSliceTangentEquiv hf hp hq (ne_of_manifoldMorseIndex_eq_add_one_add hk₁) hc' hz)
        (h.unstableSetInterStableSetLevelOrientation hf hp hq op oq hk₁ hz) =
      h.unstableSetInterStableSetLevelOrientation hf hp hq op oq hk₁
        (hf.continuous.mapsTo_flow_levelCrossingTime_unstableSet_inter_stableSet hc' hz.1) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hpq := ne_of_manifoldMorseIndex_eq_add_one_add hk₁
  have hw := hf.continuous.mapsTo_flow_levelCrossingTime_unstableSet_inter_stableSet hc' hz.1
  set T := Flow.levelCrossingTime (negGradientFlow g hf) f c' z
  -- The gradient vanishes at neither end.
  have hX0 : ‖mgradient 𝓘(ℝ, E) f z‖ ^ 2 ≠ 0 := by
    rw [ne_eq, pow_eq_zero_iff two_ne_zero, norm_eq_zero, mgradient_eq_zero_iff,
      mvfderiv_eq_zero_iff]
    exact mfderiv_ne_zero_of_mem_unstableSet_inter_stableSet_negGradientFlow g hf hpq hz.1
  have hY0 : ‖mgradient 𝓘(ℝ, E) f (negGradientFlow g hf T z)‖ ^ 2 ≠ 0 := by
    rw [ne_eq, pow_eq_zero_iff two_ne_zero, norm_eq_zero, mgradient_eq_zero_iff,
      mvfderiv_eq_zero_iff]
    exact mfderiv_ne_zero_of_mem_unstableSet_inter_stableSet_negGradientFlow g hf hpq hw.1
  -- The derivative of the time-`T` map carries the velocity at `z` to the velocity at `w`.
  have hDX : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf T) z (-mgradient 𝓘(ℝ, E) f z) =
      -mgradient 𝓘(ℝ, E) f (negGradientFlow g hf T z) := by
    have := mfderiv_flowOf_apply_self (contMDiff_neg_mgradient_one hf)
      ((isCompleteVectorField_of_compactSpace (contMDiff_neg_mgradient_one hf)).mem_flowDomain
        T z)
    rwa [flowOf_neg_mgradient_eq_negGradientFlow g hf] at this
  set D := Flow.spanMTangentConeAtEquiv
    (contMDiff_negGradientFlow_apply g hf (n := 1) le_rfl hf) (by simp)
    (Flow.isInvariant_unstableSet_inter_stableSet _ p q) T z
  set xz : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
      ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) z) :=
    ⟨_, neg_mgradient_mem_span_mtangentConeAt_unstableSet_inter_stableSet g hf hz.1⟩
  have hxz : (xz : E) = -mgradient 𝓘(ℝ, E) f z := rfl
  -- The linear form `ν = dτ - df_z / ‖∇f z‖²` vanishes on the velocity.
  set ν : Module.Dual ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
      ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) z)) :=
    ((mvfderiv 𝓘(ℝ, E) (Flow.levelCrossingTime (negGradientFlow g hf) f c') z :
        E →L[ℝ] ℝ).toLinearMap -
      (‖mgradient 𝓘(ℝ, E) f z‖ ^ 2)⁻¹ • (mvfderiv 𝓘(ℝ, E) f z : E →L[ℝ] ℝ).toLinearMap) ∘ₗ
      Submodule.subtype _
  have hνu (u : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
      ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) z)) :
      ν u = mvfderiv 𝓘(ℝ, E) (Flow.levelCrossingTime (negGradientFlow g hf) f c') z (u : E) -
        (‖mgradient 𝓘(ℝ, E) f z‖ ^ 2)⁻¹ * mvfderiv 𝓘(ℝ, E) f z (u : E) := by
    rfl
  have hν : ν xz = 0 := by
    have h1 := mvfderiv_levelCrossingTime_negGradientFlow_apply_neg_mgradient g hf hpq hz.1 hc'
    have h2 := mvfderiv_apply_neg_mgradient (I := 𝓘(ℝ, E)) (f := f) (x := z)
    rw [hνu, h1, h2, mul_neg, inv_mul_cancel₀ hX0]
    ring
  -- The isomorphism `e = Dφ_T ∘ (id + ν(·) • (-∇f z))` of the tangent spaces of `W^u(p) ∩ W^s(q)`
  -- changes orientations as `Dφ_T` does.
  set e := (LinearEquiv.transvection hν).trans D
  have he (u : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
      ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) z)) :
      (e u : E) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf T) z (u : E) +
        ν u • -mgradient 𝓘(ℝ, E) f (negGradientFlow g hf T z) := by
    rw [LinearEquiv.trans_apply, LinearEquiv.transvection.apply, map_add, map_smul,
      Submodule.coe_add, Submodule.coe_smul, Flow.spanMTangentConeAtEquiv_apply,
      Flow.spanMTangentConeAtEquiv_apply, hxz, hDX]
    -- The two sides differ only in the instances of the scalar action on the tangent space.
    rfl
  set L' := h.levelSliceTangentEquiv hf hp hq hpq hc' hz
  -- On the tangent space of the slice, where `df_z` vanishes, `e` is the derivative of the map to
  -- the level.
  have h₁ : Submodule.inclusion
        (span_mtangentConeAt_unstableSet_inter_stableSet_level_le hf (c := c')) ∘ₗ
        L'.toLinearMap =
      e.toLinearMap ∘ₗ
        Submodule.inclusion (span_mtangentConeAt_unstableSet_inter_stableSet_level_le hf) := by
    refine LinearMap.ext fun u ↦ Subtype.ext ?_
    have hu : mvfderiv 𝓘(ℝ, E) f z (u : E) = 0 :=
      ((h.span_mtangentConeAt_unstableSet_inter_stableSet_level hf hp hq hpq hz).le u.property).2
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_toLinearMap, Submodule.coe_inclusion, coe_levelSliceTangentEquiv_apply, he,
      hνu, Submodule.coe_inclusion, hu, mul_zero, sub_zero]
    exact (mfderiv_negGradientFlow_levelCrossingTime_apply g hf hpq hz.1 hc' _).trans
      (add_comm _ _)
  -- Read through `-df`, `e` multiplies by `r = ‖∇f w‖² / ‖∇f z‖² > 0`.
  have hr : 0 < ‖mgradient 𝓘(ℝ, E) f (negGradientFlow g hf T z)‖ ^ 2 /
      ‖mgradient 𝓘(ℝ, E) f z‖ ^ 2 :=
    div_pos (lt_of_le_of_ne (sq_nonneg _) hY0.symm) (lt_of_le_of_ne (sq_nonneg _) hX0.symm)
  -- The maps `v ↦ -df v` of the tangent spaces of `W^u(p) ∩ W^s(q)` at the two ends.
  set gz := (LinearMap.fst ℝ ℝ _ ∘ₗ negGradientTrajectoryComparison g hf p q z) ∘ₗ
    Submodule.inclusion
      (span_mtangentConeAt_unstableSet_inter_stableSet_le_unstableSet hf (p := p) (q := q)
        (z := z)) with hgz_def
  set gw := (LinearMap.fst ℝ ℝ _ ∘ₗ negGradientTrajectoryComparison g hf p q
      (negGradientFlow g hf T z)) ∘ₗ
    Submodule.inclusion
      (span_mtangentConeAt_unstableSet_inter_stableSet_le_unstableSet hf (p := p) (q := q)
        (z := negGradientFlow g hf T z)) with hgw_def
  have hgz (u : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
      ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) z)) :
      gz u = -mvfderiv 𝓘(ℝ, E) f z (u : E) := by
    rw [hgz_def, LinearMap.comp_apply, LinearMap.comp_apply, negGradientTrajectoryComparison_apply,
      LinearMap.fst_apply, Submodule.coe_inclusion]
  have hgw (u : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
      ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q)
      (negGradientFlow g hf T z))) :
      gw u = -mvfderiv 𝓘(ℝ, E) f (negGradientFlow g hf T z) (u : E) := by
    rw [hgw_def, LinearMap.comp_apply, LinearMap.comp_apply, negGradientTrajectoryComparison_apply,
      LinearMap.fst_apply, Submodule.coe_inclusion]
  have hexz := h.exact_inclusion_fst_negGradientTrajectoryComparison_comp_inclusion hf hp hq hpq hz
  have hexw := h.exact_inclusion_fst_negGradientTrajectoryComparison_comp_inclusion hf hp hq hpq hw
  have h₂ : gw ∘ₗ e.toLinearMap = (LinearEquiv.smulOfNeZero ℝ ℝ _ hr.ne').toLinearMap ∘ₗ gz := by
    refine LinearMap.ext fun u ↦ ?_
    -- Split `u` into a tangent vector of the slice and a multiple of the velocity.
    set a := -mvfderiv 𝓘(ℝ, E) f z (u : E) / ‖mgradient 𝓘(ℝ, E) f z‖ ^ 2
    have hXz : -mvfderiv 𝓘(ℝ, E) f z (xz : E) = ‖mgradient 𝓘(ℝ, E) f z‖ ^ 2 := by
      rw [hxz, mvfderiv_apply_neg_mgradient, neg_neg]
    have hXw : -mvfderiv 𝓘(ℝ, E) f (negGradientFlow g hf T z)
        (-mgradient 𝓘(ℝ, E) f (negGradientFlow g hf T z)) =
        ‖mgradient 𝓘(ℝ, E) f (negGradientFlow g hf T z)‖ ^ 2 := by
      rw [mvfderiv_apply_neg_mgradient, neg_neg]
    obtain ⟨s, hs⟩ := (hexz (u - a • xz)).1 (by
      rw [map_sub, map_smul, hgz, hgz, hXz, smul_eq_mul, div_mul_cancel₀ _ hX0, sub_self])
    rw [eq_sub_iff_add_eq] at hs
    have h1s : e (Submodule.inclusion
        (span_mtangentConeAt_unstableSet_inter_stableSet_level_le hf) s) =
        Submodule.inclusion (span_mtangentConeAt_unstableSet_inter_stableSet_level_le hf)
          (L' s) := by
      have := LinearMap.congr_fun h₁ s
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.coe_toLinearMap] at this
      exact this.symm
    have hexs := (hexw (Submodule.inclusion
      (span_mtangentConeAt_unstableSet_inter_stableSet_level_le hf) (L' s))).2 ⟨_, rfl⟩
    have hexs' := (hexz (Submodule.inclusion
      (span_mtangentConeAt_unstableSet_inter_stableSet_level_le hf) s)).2 ⟨_, rfl⟩
    have hexz' : (e xz : E) = -mgradient 𝓘(ℝ, E) f (negGradientFlow g hf T z) := by
      rw [he, hν, zero_smul, add_zero, hxz, hDX]
    rw [LinearMap.comp_apply gw, LinearMap.comp_apply _ gz, LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_toLinearMap, LinearEquiv.smulOfNeZero_apply, ← hs, map_add e, map_smul e,
      h1s, map_add gw, map_smul gw, map_add gz, map_smul gz, hexs, hexs', hgw, hgz, hexz', hXw,
      hXz]
    simp only [smul_eq_mul, zero_add]
    rw [mul_left_comm, div_mul_cancel₀ _ hX0]
  rw [← Orientation.shortExact_inj_left (Submodule.inclusion_injective _) hexw
      (surjective_fst_negGradientTrajectoryComparison_comp_inclusion hf hpq hw.1)
      (h.finrank_span_mtangentConeAt_unstableSet_inter_stableSet_level hf hp hq hk₁ hw)
      (Module.finrank_self ℝ) (Module.Basis.singleton (Fin 1) ℝ).orientation,
    h.shortExact_unstableSetInterStableSetLevelOrientation_eq hf hp hq op oq hk₁ hw,
    ← Orientation.map_smulOfNeZero_of_pos (Module.Basis.singleton (Fin 1) ℝ).orientation hr,
    ← Orientation.map_shortExact (Submodule.inclusion_injective _) hexz
      (surjective_fst_negGradientTrajectoryComparison_comp_inclusion hf hpq hz.1)
      (h.finrank_span_mtangentConeAt_unstableSet_inter_stableSet_level hf hp hq hk₁ hz)
      (Module.finrank_self ℝ) (Submodule.inclusion_injective _) hexw
      (surjective_fst_negGradientTrajectoryComparison_comp_inclusion hf hpq hw.1) L' e _ h₁ h₂,
    h.shortExact_unstableSetInterStableSetLevelOrientation_eq hf hp hq op oq hk₁ hz,
    Orientation.map_trans, (Orientation.map_eq_iff_det_pos _ _ (by
      rw [Fintype.card_fin,
        h.finrank_span_mtangentConeAt_unstableSet_inter_stableSet hf hp hq hk₁ hz.1])).2 (by
      rw [LinearEquiv.transvection.coe_toLinearMap, LinearMap.transvection.det, hν, add_zero]
      exact one_pos)]
  exact h.orientationMap_unstableSetInterStableSetOrientation hf hp hq op oq hk₁ hz.1 T

end IsMorseSmaleGradient

end SymplecticGeometry

end
