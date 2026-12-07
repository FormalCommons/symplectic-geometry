/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Implant

import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.NearDisc
import SymplecticGeometry.Geometry.Manifold.Diffeomorph.Radial

/-!
# The J-convex surrounding of an attached disc and its new critical point

Let `M` be a Hausdorff complex manifold, `φ : M → ℝ` smooth with `0` a regular value and strictly
plurisubharmonic on `W = {φ ≤ 0}`, and `ι : F → M` a disc `ι '' closedBall 0 1` with totally
real tangent images, attached J-orthogonally to `W` along its boundary sphere. For every open
`U ⊇ ι '' closedBall 0 1`, `SymplecticGeometry.IsJOrthogonallyAttached.exists_surround` gives a
smooth `ψ` that is strictly plurisubharmonic on `{ψ ≤ 0}`, has `0` as a regular value and is
negative on the disc, and agrees near every point outside `U` with `h ∘ φ`, for a smooth convex
`h` with `h 0 = 0` and `h' > 0`. So `{ψ ≤ 0}` has J-convex boundary, contains the disc in its
interior, agrees with `W` outside `U` and lies in `W ∪ U`.

The theorem keeps the first part of the conclusion of
`SymplecticGeometry.IsJOrthogonallyAttached.exists_surround_comp_modelChart_symm`
(`Surround/NearDisc.lean`), which also describes `ψ` near the disc through a chart along it. That
proof does the assembly: the disc is read on `ℝᵏ`, `k = dim F`, through a linear isometry,
`SymplecticGeometry.IsJOrthogonallyAttached.exists_modelSurround_implant` gives `f` and `h`, and
`ψ = h ∘ f`.

`SymplecticGeometry.IsJOrthogonallyAttached.exists_surround_critical` adds what the surrounding
does to the critical points. Every critical point of `ψ` in `{ψ ≤ 0}` is either `ι 0` or a
critical point of `φ` near which `ψ = h ∘ φ`, a field of the `SymplecticGeometry.SurroundNearDisc`
that the chart theorem gives. Near `ι 0 = Φ 0` the function is
`k₁ ∘ modelHandle k m 1 64 ∘ Φ.symm` with `k₁' > 0`, so `ι 0` is a nondegenerate critical point
of index `k`, by
`SymplecticGeometry.isManifoldNondegenerateCriticalPoint_comp_modelHandle_comp` and
`SymplecticGeometry.manifoldMorseIndex_comp_modelHandle_comp` along the local diffeomorphism
`Φ.symm` at `Φ 0`, and Tau Ceti's
`TauCeti.IsManifoldNondegenerateCriticalPoint.congr_of_eventuallyEq` and
`TauCeti.manifoldMorseIndex_congr_of_eventuallyEq`. On the disc,
`ψ (ι (L (σ z))) = k₁ (-‖z‖ ^ 2)` (`SymplecticGeometry.modelHandle_modelDisc`), and the radial
rescaling `σ z = τ z • z` moves points of a radius `[0, 1] • u` of the unit ball increasingly along
it (`SymplecticGeometry.strictMono_mul_apply_smul_of_injective`), so `ψ ∘ ι` decreases along
each radius.

This is the form of Cieliebak–Eliashberg's surrounding (their Theorem 8.4, proved through the
construction of Theorem 8.5) that this library proves. It is weaker on containment: Theorem 8.4
also has `W` inside the new domain, while here only `{ψ ≤ 0} ⊆ W ∪ U` and
`{ψ ≤ 0} \ U = W \ U` hold.

## Main results

* `SymplecticGeometry.IsJOrthogonallyAttached.exists_surround`: the J-convex surrounding of a
  J-orthogonally attached totally real disc.
* `SymplecticGeometry.IsJOrthogonallyAttached.exists_surround_critical`: moreover, the only new
  critical point of `ψ` in `{ψ ≤ 0}` is the centre of the disc, nondegenerate of index `dim F`,
  and `ψ` decreases along the radii of the disc.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Theorems 8.4 and 8.5.
-/

public section

open Manifold Set Filter Metric TauCeti TauCeti.SmoothAlmostComplexStructure
open scoped ContDiff Topology TauCeti.ComplexManifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

namespace IsJOrthogonallyAttached

/-- **The J-convex surrounding of an attached disc.** Let `M` be a Hausdorff complex manifold,
`φ : M → ℝ` smooth, strictly plurisubharmonic at every point of `{φ ≤ 0}` and with `0` a regular
value, and `ι : F → M` a smooth embedding of a finite-dimensional real inner product space with
totally real tangent images, attached J-orthogonally to `{φ ≤ 0}`. For every open set `U`
containing the disc `ι '' closedBall 0 1` there are a smooth `h : ℝ → ℝ` with `h 0 = 0`,
`h' > 0` and `h'' ≥ 0`, and a smooth `ψ : M → ℝ` such that

* `ψ` agrees with `h ∘ φ` near every point outside `U`;
* `ψ` is strictly plurisubharmonic at every point of `{ψ ≤ 0}`;
* `0` is a regular value of `ψ`;
* `ψ < 0` on the disc.

So `{ψ ≤ 0}` has J-convex boundary, contains the disc in its interior, agrees with `{φ ≤ 0}`
outside `U`, and lies in `{φ ≤ 0} ∪ U`. Unlike Cieliebak–Eliashberg's Theorem 8.4, this does not
say that `{φ ≤ 0}` lies in `{ψ ≤ 0}`. -/
theorem exists_surround {φ : M → ℝ} (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ)
    (hφs : ∀ x, φ x ≤ 0 → IsManifoldStrictlyPlurisubharmonicAt E φ x)
    (hφ0 : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) φ 0) {ι : F → M}
    (hι : IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι)
    (hιR : ∀ x, IsTotallyReal ((ofComplexManifold E M).toEndomorphism (ι x)).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x).toLinearMap))
    (hA : IsJOrthogonallyAttached E φ ι) {U : Set M} (hU : IsOpen U)
    (hιU : ι '' closedBall 0 1 ⊆ U) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ h 0 = 0 ∧ (∀ y, 0 < deriv h y) ∧
      (∀ y, 0 ≤ iteratedDeriv 2 h y) ∧
    ∃ ψ : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ ∧ (∀ x ∉ U, ψ =ᶠ[𝓝 x] h ∘ φ) ∧
      (∀ x, ψ x ≤ 0 → IsManifoldStrictlyPlurisubharmonicAt E ψ x) ∧
      IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) ψ 0 ∧ ι '' closedBall 0 1 ⊆ {x | ψ x < 0} := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl
    (Submodule.span ℂ (range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι 0) : Set E))
  obtain ⟨_, D, hU'⟩ :=
    hA.exists_surround_comp_modelChart_symm hφ hφs hφ0 hι hιR hC one_pos
  obtain ⟨S⟩ := hU' U hU hιU U hU ((image_mono sphere_subset_closedBall).trans hιU)
  exact ⟨S.convexReparam, S.contDiff_convexReparam, S.convexReparam_zero,
    S.deriv_convexReparam_pos, S.iteratedDeriv_two_convexReparam_nonneg, S.surround,
    S.contMDiff_surround, S.surround_eventuallyEq, S.isManifoldStrictlyPlurisubharmonicAt_surround,
    S.isRegularValue_surround, S.image_closedBall_subset_surround_neg⟩

/-- **The J-convex surrounding with one new critical point.** In the setting of
`SymplecticGeometry.IsJOrthogonallyAttached.exists_surround`, the function `ψ` and the convex
reparametrization `h` can be chosen so that, besides the conclusions there,

* every critical point `x` of `ψ` with `ψ x ≤ 0` is the centre `ι 0` of the disc, or a critical
  point of `φ` near which `ψ = h ∘ φ`;
* `ι 0` is a nondegenerate critical point of `ψ`, of Morse index `finrank ℝ F`;
* `ψ ∘ ι` is strictly decreasing along each radius `t ↦ t • x`, `t ∈ [0, 1]`, `‖x‖ = 1`, of the
  disc.

So the critical points of `ψ` in `{ψ ≤ 0}` are critical points of `φ`, near which `ψ = h ∘ φ`,
and the one new point `ι 0`, whose index is the dimension of the disc. -/
theorem exists_surround_critical {φ : M → ℝ} (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ)
    (hφs : ∀ x, φ x ≤ 0 → IsManifoldStrictlyPlurisubharmonicAt E φ x)
    (hφ0 : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) φ 0) {ι : F → M}
    (hι : IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι)
    (hιR : ∀ x, IsTotallyReal ((ofComplexManifold E M).toEndomorphism (ι x)).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x).toLinearMap))
    (hA : IsJOrthogonallyAttached E φ ι) {U : Set M} (hU : IsOpen U)
    (hιU : ι '' closedBall 0 1 ⊆ U) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ h 0 = 0 ∧ (∀ y, 0 < deriv h y) ∧
      (∀ y, 0 ≤ iteratedDeriv 2 h y) ∧
    ∃ ψ : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ ∧ (∀ x ∉ U, ψ =ᶠ[𝓝 x] h ∘ φ) ∧
      (∀ x, ψ x ≤ 0 → IsManifoldStrictlyPlurisubharmonicAt E ψ x) ∧
      IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) ψ 0 ∧ ι '' closedBall 0 1 ⊆ {x | ψ x < 0} ∧
      (∀ x ∈ criticalPoints 𝓘(ℝ, E) ψ, ψ x ≤ 0 →
        x = ι 0 ∨ x ∈ criticalPoints 𝓘(ℝ, E) φ ∧ ψ =ᶠ[𝓝 x] h ∘ φ) ∧
      IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) ψ (ι 0) ∧
      manifoldMorseIndex 𝓘(ℝ, E) ψ (ι 0) = Module.finrank ℝ F ∧
      ∀ x : F, ‖x‖ = 1 → StrictAntiOn (fun t : ℝ ↦ ψ (ι (t • x))) (Icc 0 1) := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl
    (Submodule.span ℂ (range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι 0) : Set E))
  obtain ⟨m, P, hU'⟩ := hA.exists_surround_comp_modelChart_symm hφ hφs hφ0 hι hιR hC one_pos
  obtain ⟨S⟩ := hU' U hU hιU U hU ((image_mono sphere_subset_closedBall).trans hιU)
  set D := P.toRadialModelChart
  have hD0 : D.chart 0 = ι 0 := P.chart_zero
  have hsrc := D.isHolomorphicToOrderAlongCore_chart.range_modelDisc_subset_source
  -- The centre of the disc is `Φ 0`, and near it `ψ = k₁ ∘ Ψst ∘ Φ.symm`.
  have h0src : (0 : EuclideanSpace ℂ (Fin (Module.finrank ℝ F)) × EuclideanSpace ℂ (Fin m)) ∈
      D.chart.source := hsrc ⟨0, map_zero _⟩
  have hψ0 : S.surround =ᶠ[𝓝 (D.chart 0)]
      S.handleReparam ∘ modelHandle _ m 1 64 ∘ D.chart.symm :=
    Filter.eventuallyEq_of_mem
      (S.isOpen_discNbhd.mem_nhds
        (hD0 ▸ S.image_closedBall_subset_discNbhd ⟨0, by simp, rfl⟩))
      S.eqOn_surround
  -- `Φ.symm` is a local diffeomorphism at `Φ 0`, which it sends to `0`.
  have hsymm := D.chart.symm.isLocalDiffeomorphAt _ _ _ (D.chart.map_source h0src)
  have hsymm0 : D.chart.symm (D.chart 0) = 0 := D.chart.left_inv h0src
  refine ⟨S.convexReparam, S.contDiff_convexReparam, S.convexReparam_zero,
    S.deriv_convexReparam_pos, S.iteratedDeriv_two_convexReparam_nonneg, S.surround,
    S.contMDiff_surround, S.surround_eventuallyEq, S.isManifoldStrictlyPlurisubharmonicAt_surround,
    S.isRegularValue_surround, S.image_closedBall_subset_surround_neg,
    S.eq_or_mem_criticalPoints_of_surround_nonpos, ?_, ?_, fun x hx ↦ ?_⟩
  · exact hD0 ▸ (isManifoldNondegenerateCriticalPoint_comp_modelHandle_comp hsymm (by simp)
      hsymm0 one_pos (by norm_num) (S.contDiff_handleReparam.contDiffAt.of_le (by simp))
      (S.deriv_handleReparam_pos 0).ne').congr_of_eventuallyEq hψ0.symm
  · rw [← hD0, manifoldMorseIndex_congr_of_eventuallyEq hψ0]
    exact manifoldMorseIndex_comp_modelHandle_comp hsymm (by simp) hsymm0 one_pos (by norm_num)
      (S.contDiff_handleReparam.contDiffAt.of_le (by simp)) (S.deriv_handleReparam_pos 0)
  -- Along the radius through `x = L u`, `σ (s • u) = g s • u` with `g` strictly increasing on
  -- `[0, 1]`, `g 0 = 0` and `g 1 = 1`, and `ψ (ι (L (σ (s • u)))) = k₁ (-s ^ 2)`.
  set u := P.isometryEquiv.symm x
  have hu : ‖u‖ = 1 := by simpa [u] using hx
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)
  have hτu : D.radialFactor u = 1 := D.radialFactor_eq_one u hu
  set g : ℝ → ℝ := fun s ↦ s * D.radialFactor (s • u)
  have hg : StrictMono g := strictMono_mul_apply_smul_of_injective
    D.contDiff_radialFactor.continuous
    (fun a b hab ↦ D.reparam.injective (by simpa [D.reparam_apply] using hab)) hu0
    (hτu ▸ one_pos)
  have hgψ : ∀ s ∈ Icc (0 : ℝ) 1, S.surround (ι (g s • x)) = S.handleReparam (-s ^ 2) := by
    intro s hs
    have hgs : ι (g s • x) = D.chart (modelDisc _ m (s • u)) := by
      rw [D.chart_modelDisc, Function.comp_apply, D.reparam_apply, smul_smul, mul_comm,
        ← map_smul, Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
    have hmem : ι (g s • x) ∈ S.discNbhd := S.image_closedBall_subset_discNbhd ⟨g s • x, by
      rw [mem_closedBall_zero_iff, norm_smul, hx, mul_one, Real.norm_of_nonneg
        ((hg.monotone hs.1).trans_eq' (by simp [g]))]
      exact (hg.monotone hs.2).trans_eq (by simp [g, hτu]), rfl⟩
    have hl : D.chart.symm (D.chart (modelDisc _ m (s • u))) = modelDisc _ m (s • u) :=
      D.chart.left_inv (hsrc ⟨_, rfl⟩)
    rw [S.eqOn_surround hmem, hgs]
    simp only [Function.comp_apply]
    rw [hl, modelHandle_modelDisc, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs, one_mul]
  have hgsurj : Icc (0 : ℝ) 1 ⊆ g '' Icc 0 1 := by
    simpa [g, hτu] using intermediate_value_Icc zero_le_one
      (show ContinuousOn g (Icc 0 1) by have := D.contDiff_radialFactor.continuous; fun_prop)
  intro t₁ ht₁ t₂ ht₂ ht
  obtain ⟨s₁, hs₁, rfl⟩ := hgsurj ht₁
  obtain ⟨s₂, hs₂, rfl⟩ := hgsurj ht₂
  have hs : s₁ < s₂ := hg.lt_iff_lt.1 ht
  simp only [hgψ s₁ hs₁, hgψ s₂ hs₂]
  exact strictMono_of_deriv_pos S.deriv_handleReparam_pos (by nlinarith [hs₁.1])

end IsJOrthogonallyAttached

end SymplecticGeometry

end
