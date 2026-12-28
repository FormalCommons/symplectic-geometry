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
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Trajectory
public import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.TangentCone
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Transversality
import SymplecticGeometry.LinearAlgebra.Orientation.Transvection
import TauCeti.Geometry.Manifold.TangentCone.Basic
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.Orientation.Basic

/-!
# The flow between two level slices on tangent spaces

Let the negative gradient of `f` be Morse–Smale for `g`, let `p ≠ q` be nondegenerate critical
points of `f`, and write `φ = negGradientFlow g hf`. For a value `c'` with `f q < c' < f p`, the
map `ψ y = φ (τ y) y`, with `τ = Flow.levelCrossingTime φ f c'`, follows each orbit to the level
`{f = c'}`. Let `z` lie on the level slice `Σ_c = W^u(p) ∩ W^s(q) ∩ f ⁻¹' {c}`, so that `ψ z`
lies on `Σ_{c'}`. Tangent spaces of subsets of `M` are spans of tangent cones, as in
`SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Transversality`; until the last theorem, no
manifold structure on the slices is used.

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
`u ↦ dτ u • X w + Dφ_T u`. For vectors tangent to `W^u(p) ∩ W^s(q)` at `z`, the map
`e = Dφ_T ∘ (id + ν(·) • X z)`, with `ν = dτ - df_z / ‖∇f z‖²`, agrees with the derivative of `ψ`
on the slice, where `df_z` vanishes, and multiplies `-df` by `‖∇f w‖² / ‖∇f z‖² > 0`
(`IsMorseSmaleGradient.fst_negGradientTrajectoryComparison_comp_inclusion_comp_eq_smul`,
as `e` sends `X z` to `X w` by `SymplecticGeometry.mfderiv_negGradientFlow_apply_neg_mgradient`).
Since `dτ (X z) = -1`, `ν (X z) = 0`, so `id + ν(·) • X z` is a transvection
(`LinearEquiv.transvection`), which preserves orientations (`Orientation.map_transvection`), and
`e` changes orientations as `Dφ_T` does.
The orientation of `W^u(p) ∩ W^s(q)` splits into that of the slice and the standard orientation of
`ℝ` read through `-df`
(`SymplecticGeometry.IsMorseSmaleGradient.shortExact_unstableSetInterStableSetLevelOrientation_eq`),
and `Dφ_T` carries it along the orbit
(`SymplecticGeometry.IsMorseSmaleGradient.orientationMap_unstableSetInterStableSetOrientation`),
so Tau Ceti's `Orientation.map_shortExact` gives the claim.

Finally, give the two slices `C^n` manifold structures without boundary for which their
inclusions into `M` are smooth embeddings, so that following the flow is the diffeomorphism
`SymplecticGeometry.negGradientFlowLevelSliceDiffeomorph` between them. The differential of an
inclusion is an isomorphism onto the span of the tangent cone of the slice
(`Manifold.IsSmoothEmbedding.mfderivEquivSpanMTangentConeAt`). Through these isomorphisms, the
derivative of the diffeomorphism is the derivative of `ψ`, by the chain rule, and so it also
carries the orientations.

## Main definitions

* `SymplecticGeometry.IsMorseSmaleGradient.levelSliceTangentEquiv`: the derivative of `ψ` at
  `z`, as an isomorphism of the tangent spaces of the two level slices.

## Main results

* `SymplecticGeometry.map_span_mtangentConeAt_level_le_negGradientFlow_levelCrossingTime`: the
  derivative of `ψ` maps the tangent space of `Σ_c` at `z` into that of `Σ_{c'}` at `ψ z`.

In the namespace `SymplecticGeometry.IsMorseSmaleGradient`:

* `disjoint_span_mtangentConeAt_level_ker_mfderiv`: it is injective there;
* `coe_levelSliceTangentEquiv_apply`: the isomorphism is the derivative of `ψ` on vectors;
* `fst_negGradientTrajectoryComparison_comp_inclusion_comp_eq_smul`: a linear map between the
  tangent spaces of `W^u(p) ∩ W^s(q)` at two points of level slices, which sends the velocity to
  the velocity and the tangent space of one slice into that of the other, multiplies `-df` by
  the ratio of the squared norms of the gradient;
* `orientationMap_levelSliceTangentEquiv`: it carries the orientations of the level slices;
* `orientationMap_mfderiv_negGradientFlowLevelSliceDiffeomorph`: so does the derivative of the
  diffeomorphism between two level slices, read in `M` through their inclusions.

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

include h hp hq in
/-- **A map that keeps the velocity and the level slices rescales `-df`.** Let the negative
gradient of `f` be Morse–Smale, `p ≠ q` nondegenerate critical points, `z` a point of the level
slice `W^u(p) ∩ W^s(q) ∩ f ⁻¹' {c}` and `w` one of `W^u(p) ∩ W^s(q) ∩ f ⁻¹' {c'}`. Let `e` be a
linear map from the tangent space of `W^u(p) ∩ W^s(q)` at `z` to that at `w`, which sends the
velocity `-∇f z`, as the tangent vector `x`, to `-∇f w`, and the tangent space of the slice at
`z` into that of the slice at `w`. Then, read through the first components `v ↦ -df v` of the
comparison maps at `w` and `z`, `e` is multiplication by `‖∇f w‖² / ‖∇f z‖²`. -/
theorem fst_negGradientTrajectoryComparison_comp_inclusion_comp_eq_smul (hpq : p ≠ q)
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
      f ⁻¹' {c}) {w : M}
    (hw : w ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
      f ⁻¹' {c'})
    (e : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) z) →ₗ[ℝ]
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) w))
    (x : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
      ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) z))
    (hx : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (x : E) = -mgradient 𝓘(ℝ, E) f z)
    (hex : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (e x : E) = -mgradient 𝓘(ℝ, E) f w)
    (hes : ∀ s : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
          f ⁻¹' {c}) z),
      (e (Submodule.inclusion (span_mtangentConeAt_unstableSet_inter_stableSet_level_le hf) s) :
        E) ∈ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
          ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
            f ⁻¹' {c'}) w)) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ((LinearMap.fst ℝ ℝ _ ∘ₗ negGradientTrajectoryComparison g hf p q w) ∘ₗ
        Submodule.inclusion (span_mtangentConeAt_unstableSet_inter_stableSet_le_unstableSet hf)) ∘ₗ
        e =
      (‖mgradient 𝓘(ℝ, E) f w‖ ^ 2 / ‖mgradient 𝓘(ℝ, E) f z‖ ^ 2) •
        ((LinearMap.fst ℝ ℝ _ ∘ₗ negGradientTrajectoryComparison g hf p q z) ∘ₗ
          Submodule.inclusion
            (span_mtangentConeAt_unstableSet_inter_stableSet_le_unstableSet hf)) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hexz := h.exact_inclusion_fst_negGradientTrajectoryComparison_comp_inclusion hf hp hq hpq hz
  have hexw := h.exact_inclusion_fst_negGradientTrajectoryComparison_comp_inclusion hf hp hq hpq hw
  -- Read through `-df`, `e` vanishes on the tangent space of the slice at `z`, the kernel of
  -- `-df_z`, so it is a multiple of `-df_z`, read off on `x`.
  have hker : LinearMap.ker ((LinearMap.fst ℝ ℝ _ ∘ₗ negGradientTrajectoryComparison g hf p q z) ∘ₗ
        Submodule.inclusion (span_mtangentConeAt_unstableSet_inter_stableSet_le_unstableSet hf)) ≤
      LinearMap.ker (((LinearMap.fst ℝ ℝ _ ∘ₗ negGradientTrajectoryComparison g hf p q w) ∘ₗ
        Submodule.inclusion (span_mtangentConeAt_unstableSet_inter_stableSet_le_unstableSet hf)) ∘ₗ
        e) := fun u hu ↦ by
    obtain ⟨s, rfl⟩ := (hexz u).1 (LinearMap.mem_ker.1 hu)
    rw [LinearMap.mem_ker, LinearMap.comp_apply (g := e)]
    exact (hexw _).2 ⟨⟨_, hes s⟩, Subtype.ext (Submodule.coe_inclusion _ _)⟩
  refine LinearMap.ext fun u ↦ ?_
  have := Module.Dual.mul_apply_eq_mul_apply_of_ker_le_ker hker x u
  rw [LinearMap.comp_apply (g := e), LinearMap.comp_apply (g := e)] at this
  rw [LinearMap.comp_apply (g := e)]
  simp only [fst_negGradientTrajectoryComparison_comp_inclusion_apply, LinearMap.smul_apply,
    smul_eq_mul] at this ⊢
  rw [hx, hex, mvfderiv_apply_neg_mgradient, mvfderiv_apply_neg_mgradient, neg_neg, neg_neg] at this
  have hX0 : ‖mgradient 𝓘(ℝ, E) f z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2
    (mgradient_ne_zero_of_mem_unstableSet_inter_stableSet_negGradientFlow g hf hpq hz.1))
  rw [div_mul_eq_mul_div, eq_div_iff hX0]
  linarith

variable (op : Orientation ℝ (unstableTangent g hf p) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
  (oq : Orientation ℝ (unstableTangent g hf q) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q))) {k : ℕ}
  (hk₁ : manifoldMorseIndex 𝓘(ℝ, E) f p = k + 1 + manifoldMorseIndex 𝓘(ℝ, E) f q)

include h hp hq in
/-- An isomorphism of the tangent spaces of `W^u(p) ∩ W^s(q)` at `z` and at the image `w` of `z`
on the level `{f = c'}` that carries the orientation of the first to that of the second, extends
`levelSliceTangentEquiv` and sends the velocity `-∇f z` to `-∇f w`: the derivative of the time-`T`
map composed with a transvection, `T` being the crossing time of `z`. -/
private theorem exists_linearEquiv_extend_levelSliceTangentEquiv (hc' : f q < c' ∧ c' < f p)
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
      f ⁻¹' {c}) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∃ e : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) z) ≃ₗ[ℝ]
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q)
        (negGradientFlow g hf (Flow.levelCrossingTime (negGradientFlow g hf) f c' z) z)),
      Orientation.map _ e (h.unstableSetInterStableSetOrientation hf hp hq op oq hk₁ hz.1) =
        h.unstableSetInterStableSetOrientation hf hp hq op oq hk₁
          (hf.continuous.mapsTo_flow_levelCrossingTime_unstableSet_inter_stableSet hc' hz.1).1 ∧
      Submodule.inclusion
          (span_mtangentConeAt_unstableSet_inter_stableSet_level_le hf (c := c')) ∘ₗ
          (h.levelSliceTangentEquiv hf hp hq (ne_of_manifoldMorseIndex_eq_add_one_add hk₁) hc'
            hz).toLinearMap =
        e.toLinearMap ∘ₗ
          Submodule.inclusion (span_mtangentConeAt_unstableSet_inter_stableSet_level_le hf) ∧
      ∀ x : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
          ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) z),
        (x : E) = -mgradient 𝓘(ℝ, E) f z →
          (e x : E) = -mgradient 𝓘(ℝ, E) f
            (negGradientFlow g hf (Flow.levelCrossingTime (negGradientFlow g hf) f c' z) z) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hpq := ne_of_manifoldMorseIndex_eq_add_one_add hk₁
  set T := Flow.levelCrossingTime (negGradientFlow g hf) f c' z
  have hX0 := mgradient_ne_zero_of_mem_unstableSet_inter_stableSet_negGradientFlow g hf hpq hz.1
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
    rw [hνu, h1, h2, mul_neg, inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hX0))]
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
      Flow.spanMTangentConeAtEquiv_apply, hxz, mfderiv_negGradientFlow_apply_neg_mgradient]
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
  refine ⟨e, ?_, h₁, fun x hx ↦ ?_⟩
  · rw [Orientation.map_trans, Orientation.map_transvection (by
      rw [Fintype.card_fin,
        h.finrank_span_mtangentConeAt_unstableSet_inter_stableSet hf hp hq hk₁ hz.1])]
    exact h.orientationMap_unstableSetInterStableSetOrientation hf hp hq op oq hk₁ hz.1 T
  · rw [show x = xz from Subtype.ext hx, he, hν, zero_smul, add_zero, hxz,
      mfderiv_negGradientFlow_apply_neg_mgradient]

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
  obtain ⟨e, he, h₁, hX⟩ := h.exists_linearEquiv_extend_levelSliceTangentEquiv hf hp hq op oq hk₁
    hc' hz
  set L' := h.levelSliceTangentEquiv hf hp hq hpq hc' hz
  have hexz := h.exact_inclusion_fst_negGradientTrajectoryComparison_comp_inclusion hf hp hq hpq hz
  have hexw := h.exact_inclusion_fst_negGradientTrajectoryComparison_comp_inclusion hf hp hq hpq hw
  -- Read through `-df`, `e` multiplies by `r = ‖∇f w‖² / ‖∇f z‖² > 0`.
  have hr : 0 < ‖mgradient 𝓘(ℝ, E) f
      (negGradientFlow g hf (Flow.levelCrossingTime (negGradientFlow g hf) f c' z) z)‖ ^ 2 /
      ‖mgradient 𝓘(ℝ, E) f z‖ ^ 2 :=
    div_pos (pow_pos (norm_pos_iff.2
      (mgradient_ne_zero_of_mem_unstableSet_inter_stableSet_negGradientFlow g hf hpq hw.1)) 2)
      (pow_pos (norm_pos_iff.2
        (mgradient_ne_zero_of_mem_unstableSet_inter_stableSet_negGradientFlow g hf hpq hz.1)) 2)
  have h₂ := h.fst_negGradientTrajectoryComparison_comp_inclusion_comp_eq_smul hf hp hq hpq hz hw
    e.toLinearMap ⟨_, neg_mgradient_mem_span_mtangentConeAt_unstableSet_inter_stableSet g hf hz.1⟩
    rfl (hX _ rfl) (fun s ↦ by
      rw [← LinearMap.comp_apply e.toLinearMap, ← h₁, LinearMap.comp_apply,
        Submodule.coe_inclusion]
      exact (L' s).property)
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
      (surjective_fst_negGradientTrajectoryComparison_comp_inclusion hf hpq hw.1) L' e
      (LinearEquiv.smulOfNeZero ℝ ℝ _ hr.ne') h₁ (h₂.trans (LinearMap.ext fun u ↦ by
        simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearEquiv.smulOfNeZero_apply])),
    h.shortExact_unstableSetInterStableSetLevelOrientation_eq hf hp hq op oq hk₁ hz, he]

section LevelSliceDiffeomorph

variable {F F' H H' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] [TopologicalSpace H] [TopologicalSpace H'] {I : ModelWithCorners ℝ F H}
  {J : ModelWithCorners ℝ F' H'} [I.Boundaryless] [J.Boundaryless] {n : ℕ∞}

include h hp hq in
/-- **The flow diffeomorphism between two level slices carries their orientations.** Let the
negative gradient of `f` be Morse–Smale, `p` and `q` nondegenerate critical points with
`ind p = k + 1 + ind q`, `op`, `oq` orientations of their unstable tangent spaces, `f` of class
`C^(n+1)` with `1 ≤ n`, and `c`, `c'` two values strictly between `f q` and `f p`. Give the level
slices at `c` and `c'` `C^n` manifold structures without boundary for which their inclusions
`ι`, `ι'` into `M` are `C^n` smooth embeddings, and let `Ψ` be the diffeomorphism
`negGradientFlowLevelSliceDiffeomorph` between them. For `y` on the slice at `c`, read the
derivative of `Ψ` at `y` in `M`, from the tangent space of the slice at `c` at `y` to that of the
slice at `c'` at `Ψ y`, the spans of the tangent cones, through the differentials of `ι` and `ι'`
(`Manifold.IsSmoothEmbedding.mfderivEquivSpanMTangentConeAt`). It carries the orientation
`unstableSetInterStableSetLevelOrientation` at `y` to the same orientation at `Ψ y`. -/
theorem orientationMap_mfderiv_negGradientFlowLevelSliceDiffeomorph (hn : 1 ≤ n)
    (hfn : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (n + 1) f) (hc : f q < c ∧ c < f p)
    (hc' : f q < c' ∧ c' < f p)
    [ChartedSpace H ↥((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
      {x | f x = c})]
    [ChartedSpace H' ↥((negGradientFlow g hf).unstableSet p ∩
      (negGradientFlow g hf).stableSet q ∩ {x | f x = c'})]
    [IsManifold I n ↥((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
      {x | f x = c})]
    [IsManifold J n ↥((negGradientFlow g hf).unstableSet p ∩
      (negGradientFlow g hf).stableSet q ∩ {x | f x = c'})]
    (hι : Manifold.IsSmoothEmbedding I 𝓘(ℝ, E) n
      (Subtype.val : ↥((negGradientFlow g hf).unstableSet p ∩
        (negGradientFlow g hf).stableSet q ∩ {x | f x = c}) → M))
    (hι' : Manifold.IsSmoothEmbedding J 𝓘(ℝ, E) n
      (Subtype.val : ↥((negGradientFlow g hf).unstableSet p ∩
        (negGradientFlow g hf).stableSet q ∩ {x | f x = c'}) → M))
    (y : ↥((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
      {x | f x = c})) :
    Orientation.map (Fin k)
        (((hι.mfderivEquivSpanMTangentConeAt
              (by exact_mod_cast (zero_lt_one.trans_le hn).ne') y).trans
          (LinearEquiv.ofEq _ _ (by rw [Subtype.range_coe, preimage_singleton]))).symm.trans
          ((((negGradientFlowLevelSliceDiffeomorph g hf hn hfn
              (ne_of_manifoldMorseIndex_eq_add_one_add hk₁) hc hc' hι
                hι').mfderivToContinuousLinearEquiv
              (by exact_mod_cast (zero_lt_one.trans_le hn).ne') y).toLinearEquiv.trans
            (hι'.mfderivEquivSpanMTangentConeAt
              (by exact_mod_cast (zero_lt_one.trans_le hn).ne') _)).trans
            (LinearEquiv.ofEq _ _ (by rw [Subtype.range_coe, preimage_singleton]))))
        (h.unstableSetInterStableSetLevelOrientation hf hp hq op oq hk₁ y.property) =
      h.unstableSetInterStableSetLevelOrientation hf hp hq op oq hk₁
        (negGradientFlowLevelSliceDiffeomorph g hf hn hfn
          (ne_of_manifoldMorseIndex_eq_add_one_add hk₁) hc hc' hι hι' y).property := by
  have hpq := ne_of_manifoldMorseIndex_eq_add_one_add hk₁
  have hn0 : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hn).ne'
  set Ψ := negGradientFlowLevelSliceDiffeomorph g hf hn hfn hpq hc hc' hι hι'
  -- `Ψ` read in `M` is the map `ψ` to the level `{f = c'}`, so by the chain rule the derivative of
  -- `Ψ` read through the inclusions is the derivative of `ψ`.
  have hcomp : Subtype.val ∘ Ψ = (fun x ↦ negGradientFlow g hf
      (Flow.levelCrossingTime (negGradientFlow g hf) f c' x) x) ∘ Subtype.val :=
    funext (coe_negGradientFlowLevelSliceDiffeomorph_apply g hf hn hfn hpq hc hc' hι hι')
  have hD (v : TangentSpace I y) :
      mfderiv J 𝓘(ℝ, E) Subtype.val (Ψ y) (mfderiv I J Ψ y v) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x ↦ negGradientFlow g hf
          (Flow.levelCrossingTime (negGradientFlow g hf) f c' x) x) y
          (mfderiv I 𝓘(ℝ, E) Subtype.val y v) := by
    rw [← mfderiv_comp_apply y ((hι'.contMDiff _).mdifferentiableAt hn0)
      ((Ψ.contMDiff _).mdifferentiableAt hn0), hcomp, mfderiv_comp_apply y
      ((contMDiffAt_negGradientFlow_levelCrossingTime g hf (n := 1) le_rfl hf hpq y.property.1
        hc').mdifferentiableAt one_ne_zero) ((hι.contMDiff _).mdifferentiableAt hn0)]
  -- Any isomorphism of the tangent spaces of the slices that is the derivative of `ψ` on vectors is
  -- `levelSliceTangentEquiv`, which carries the orientations.
  have key (w : M) (hw : negGradientFlow g hf
        (Flow.levelCrossingTime (negGradientFlow g hf) f c' y) y = w)
      (hmem : w ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
        f ⁻¹' {c'})
      (B : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
          ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
            f ⁻¹' {c}) y) ≃ₗ[ℝ]
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
          ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
            f ⁻¹' {c'}) w))
      (hB : ∀ u, (B u : E) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x ↦ negGradientFlow g hf
        (Flow.levelCrossingTime (negGradientFlow g hf) f c' x) x) y (u : E)) :
      Orientation.map (Fin k) B
          (h.unstableSetInterStableSetLevelOrientation hf hp hq op oq hk₁ y.property) =
        h.unstableSetInterStableSetLevelOrientation hf hp hq op oq hk₁ hmem := by
    subst hw
    rw [show B = h.levelSliceTangentEquiv hf hp hq hpq hc' y.property from
      LinearEquiv.ext fun u ↦ Subtype.ext ((hB u).trans
        (h.coe_levelSliceTangentEquiv_apply hf hp hq hpq hc' y.property u).symm)]
    exact h.orientationMap_levelSliceTangentEquiv hf hp hq op oq hk₁ hc' y.property
  refine key _ (coe_negGradientFlowLevelSliceDiffeomorph_apply g hf hn hfn hpq hc hc' hι hι' y).symm
    _ _ fun u ↦ ?_
  set v := (hι.mfderivEquivSpanMTangentConeAt hn0 y).symm
    ((LinearEquiv.ofEq _ _ (by rw [Subtype.range_coe, preimage_singleton])).symm u)
  have hΨ : Ψ.mfderivToContinuousLinearEquiv hn0 y v = mfderiv I J Ψ y v := by
    rw [← ContinuousLinearEquiv.coe_coe, Diffeomorph.mfderivToContinuousLinearEquiv_coe]
  have hv : mfderiv I 𝓘(ℝ, E) Subtype.val y v = (u : E) := by
    rw [Manifold.IsSmoothEmbedding.mfderiv_mfderivEquivSpanMTangentConeAt_symm_apply,
      LinearEquiv.ofEq_symm, LinearEquiv.coe_ofEq_apply]
  simp only [LinearEquiv.trans_symm, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    Manifold.IsSmoothEmbedding.coe_mfderivEquivSpanMTangentConeAt_apply,
    ContinuousLinearEquiv.coe_toLinearEquiv]
  rw [← hv]
  exact (congrArg _ hΨ).trans (hD v)

end LevelSliceDiffeomorph

end IsMorseSmaleGradient

end SymplecticGeometry

end
