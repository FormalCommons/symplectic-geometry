/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.Trajectory
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Trajectory
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Transversality
import TauCeti.Geometry.Manifold.TangentCone.Basic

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
because `ψ` is differentiable at `z` and maps `Σ_c` into `Σ_{c'}`, and Tau Ceti's
`HasMFDerivWithinAt.map_span_mtangentConeAt_le` carries tangent cones along. It is injective
there because the kernel of the derivative is the line through the velocity `-∇f z`
(`SymplecticGeometry.ker_mfderiv_negGradientFlow_levelCrossingTime`), on which `df_z` does not
vanish, while `df_z` vanishes on the tangent space of `Σ_c`
(`SymplecticGeometry.IsMorseSmaleGradient.span_mtangentConeAt_unstableSet_inter_stableSet_level`).
Both slices have dimension `ind p - ind q - 1`
(`finrank_span_mtangentConeAt_unstableSet_inter_stableSet_level_add_manifoldMorseIndex`, in the
namespace `SymplecticGeometry.IsMorseSmaleGradient`), so it is an isomorphism.

## Main definitions

* `SymplecticGeometry.IsMorseSmaleGradient.levelSliceTangentEquiv`: the derivative of `ψ` at
  `z`, as an isomorphism of the tangent spaces of the two level slices.

## Main results

* `SymplecticGeometry.map_span_mtangentConeAt_level_le_negGradientFlow_levelCrossingTime`: the
  derivative of `ψ` maps the tangent space of `Σ_c` at `z` into that of `Σ_{c'}` at `ψ z`.

In the namespace `SymplecticGeometry.IsMorseSmaleGradient`:

* `disjoint_span_mtangentConeAt_level_ker_mfderiv`: it is injective there;
* `finrank_span_mtangentConeAt_unstableSet_inter_stableSet_level_eq`: any two level slices
  between `q` and `p` have tangent spaces of the same dimension;
* `coe_levelSliceTangentEquiv_apply`: the isomorphism is the derivative of `ψ` on vectors.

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
  -- The map to the level carries the slice at `c` into the slice at `c'`.
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨(negGradientFlow g hf).isInvariant_unstableSet_inter_stableSet p q _ hy.1,
    Flow.apply_flow_levelCrossingTime
      (existsUnique_negGradientFlow_eq_of_mem_unstableSet_inter_stableSet g hf hpq hy.1
        hc').exists⟩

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

include h hp hq in
/-- **Level slices between two critical points have the same dimension.** For a Morse–Smale
gradient and nondegenerate critical points `p ≠ q`, the tangent spaces of the level slices
`W^u(p) ∩ W^s(q) ∩ f ⁻¹' {c}` at `z` and `W^u(p) ∩ W^s(q) ∩ f ⁻¹' {c'}` at `z'` have the same
dimension. -/
theorem finrank_span_mtangentConeAt_unstableSet_inter_stableSet_level_eq (hpq : p ≠ q) {z' : M}
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
      f ⁻¹' {c})
    (hz' : z' ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
      f ⁻¹' {c'}) :
    Module.finrank ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
          f ⁻¹' {c}) z)) =
      Module.finrank ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
          f ⁻¹' {c'}) z')) := by
  have h₁ := h.finrank_span_mtangentConeAt_unstableSet_inter_stableSet_level_add_manifoldMorseIndex
    hf hp hq hpq hz
  have h₂ := h.finrank_span_mtangentConeAt_unstableSet_inter_stableSet_level_add_manifoldMorseIndex
    hf hp hq hpq hz'
  omega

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
  have hw : negGradientFlow g hf (Flow.levelCrossingTime (negGradientFlow g hf) f c' z) z ∈
      (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
        f ⁻¹' {c'} :=
    ⟨(negGradientFlow g hf).isInvariant_unstableSet_inter_stableSet p q _ hz.1,
      Flow.apply_flow_levelCrossingTime
        (existsUnique_negGradientFlow_eq_of_mem_unstableSet_inter_stableSet g hf hpq hz.1
          hc').exists⟩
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
  LinearEquiv.ofBijective L ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (h.finrank_span_mtangentConeAt_unstableSet_inter_stableSet_level_eq hf hp hq hpq hz hw)).1
    hinj⟩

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

end IsMorseSmaleGradient

end SymplecticGeometry

end
