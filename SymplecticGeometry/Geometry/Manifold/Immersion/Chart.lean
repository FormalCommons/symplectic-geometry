/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Immersion.Basic

/-!
# An immersion and its derivative in its normal-form charts

Let `f : M → N` be a `C^n` immersion at `x`. Read in its normal-form charts `φ` on `M` and `ψ` on
`N`, `f` is the inclusion `u ↦ L (u, 0)` of `E` into `E''`, through a linear equivalence
`L : E × F ≃ E''`; equivalently, `L⁻¹ (ψ (f y)) = (φ y, 0)` on the source of `φ`. For `n ≠ 0`,
differentiating this identity gives `dψ ∘ df = L (·, 0) ∘ dφ` at every point `y` of the source of
`φ`. Since the chart derivatives are invertible, a tangent vector `v` at `f y` is in the range of
`df` exactly when the `F`-component of `L⁻¹ (dψ v)` vanishes.

The slice point `f (φ⁻¹ s)` over a coordinate `s` of `φ` is a `C^n` function of `s` on the target
of `φ`.

The *tangential coordinate* `p ↦ (L⁻¹ (ψ p)).1`, the *normal coordinate* `p ↦ (L⁻¹ (ψ p)).2`
and the *normal map* `u ↦ (L⁻¹ (dψ_p u)).2` at a point `p` of `N` read the slice chart `ψ` in the
splitting `E × F`; for `n ≠ 0`, the normal map is the derivative of the normal coordinate. Along
`f`, the tangential coordinate is the domain chart, the normal coordinate vanishes and, for
`n ≠ 0`, the kernel of the normal map is the range of `df`.

The proof of the derivative identity follows Tau Ceti's
`Manifold.IsSubmersionAtOfComplement.mfderiv_extend_comp_mfderiv`, in
`TauCeti/Geometry/Manifold/Submersion/Basic.lean`, its analogue for submersions.

## Main results

* `Manifold.IsImmersionAtOfComplement.equiv_symm_codChart_extend_apply`: an immersion in its
  normal-form charts.
* `Manifold.IsImmersionAtOfComplement.mfderiv_extend_comp_mfderiv`: the derivative of an
  immersion in its normal-form charts.
* `Manifold.IsImmersionAtOfComplement.mfderiv_extend_mfderiv_apply` and
  `Manifold.IsImmersionAtOfComplement.equiv_symm_mfderiv_extend_mfderiv_apply`: the same identity,
  applied to a tangent vector.
* `Manifold.IsImmersionAtOfComplement.contMDiffOn_comp_domChart_extend_symm`: the slice point over
  a coordinate of the domain chart depends smoothly on it.
* `Manifold.IsImmersionAtOfComplement.tangentialCoord` and
  `Manifold.IsImmersionAtOfComplement.normalMap`: the tangential coordinate and the normal map of
  the slice chart.
* `Manifold.IsImmersionAtOfComplement.normalCoord`: the normal coordinate of the slice chart.
* `Manifold.IsImmersionAtOfComplement.tangentialCoord_eq_domChart_extend` and
  `Manifold.IsImmersionAtOfComplement.normalCoord_eq_zero`: along the immersion, the tangential
  coordinate is the domain chart and the normal coordinate vanishes.
* `Manifold.IsImmersionAtOfComplement.hasMFDerivAt_normalCoord`: the normal map is the derivative
  of the normal coordinate.
* `Manifold.IsImmersionAtOfComplement.normalMap_eq_zero_iff` and
  `Manifold.IsImmersionAtOfComplement.ker_normalMap`: along the immersion, the kernel of the
  normal map is the range of the derivative.

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], second edition, Springer GTM 218 (2013),
  Chapter 4 (the rank theorem).
-/

public section

open Set Function Filter Manifold
open scoped ContDiff Manifold Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 E'' G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n : WithTop ℕ∞} {f : M → N} {x : M}

namespace Manifold.IsImmersionAtOfComplement

variable (h : IsImmersionAtOfComplement F I J n f x)
include h

/-- In the coordinates `E × F` of the codomain chart, read through `h.equiv`, an immersion is the
inclusion `u ↦ (u, 0)` of the coordinates of the domain chart. -/
theorem equiv_symm_codChart_extend_apply {y : M} (hy : y ∈ h.domChart.source) :
    h.equiv.symm (h.codChart.extend J (f y)) = (h.domChart.extend I y, 0) := by
  have hy' : y ∈ (h.domChart.extend I).source := by rwa [h.domChart.extend_source]
  have := (h.mem_codChart_source_and_extend_eq ((h.domChart.extend I).map_source hy')).2.1
  rw [(h.domChart.extend I).left_inv hy'] at this
  rw [this, ContinuousLinearEquiv.symm_apply_apply]

/-- An immersion in its normal-form charts: the point with coordinates `(φ y, 0)` in `E × F`, read
through `h.equiv`, is the image of `f y` in the codomain chart. -/
theorem equiv_domChart_extend_apply {y : M} (hy : y ∈ h.domChart.source) :
    h.equiv (h.domChart.extend I y, 0) = h.codChart.extend J (f y) := by
  rw [← h.equiv_symm_codChart_extend_apply hy, ContinuousLinearEquiv.apply_symm_apply]

/-- **The derivative of an immersion in its normal-form charts.** On the source of the domain
chart `φ`, the derivative of `f` followed by the derivative of the codomain chart `ψ` is the
derivative of `φ` followed by the inclusion `u ↦ L (u, 0)`, where `L = h.equiv`. -/
theorem mfderiv_extend_comp_mfderiv (hn : n ≠ 0) {y : M} (hy : y ∈ h.domChart.source) :
    (mfderiv J 𝓘(𝕜, E'') (h.codChart.extend J) (f y)).comp (mfderiv I J f y) =
      ((h.equiv : E × F →L[𝕜] E'').comp (ContinuousLinearMap.inl 𝕜 E F)).comp
        (mfderiv I 𝓘(𝕜, E) (h.domChart.extend I) y) := by
  have hfy : f y ∈ h.codChart.source := h.source_subset_preimage_source hy
  have hψ : MDifferentiableAt J 𝓘(𝕜, E'') (h.codChart.extend J) (f y) :=
    (h.codChart.contMDiffAt_extend h.codChart_mem_maximalAtlas hfy).mdifferentiableAt hn
  have hφ : MDifferentiableAt I 𝓘(𝕜, E) (h.domChart.extend I) y :=
    (h.domChart.contMDiffAt_extend h.domChart_mem_maximalAtlas hy).mdifferentiableAt hn
  have hf : MDifferentiableAt I J f y :=
    ((h.contMDiffOn y hy).contMDiffAt (h.domChart.open_source.mem_nhds hy)).mdifferentiableAt hn
  -- On the source of `φ`, `ψ ∘ f` is `L (·, 0) ∘ φ`.
  have heq : h.codChart.extend J ∘ f =ᶠ[𝓝 y]
      ((h.equiv : E × F →L[𝕜] E'').comp (ContinuousLinearMap.inl 𝕜 E F)) ∘
        h.domChart.extend I := by
    refine eventually_of_mem (h.domChart.open_source.mem_nhds hy) fun z hz ↦ ?_
    rw [comp_apply, ← h.equiv.apply_symm_apply (h.codChart.extend J (f z)),
      h.equiv_symm_codChart_extend_apply hz]
    simp
  exact hasMFDerivAt_unique (hψ.hasMFDerivAt.comp y hf.hasMFDerivAt)
    ((ContinuousLinearMap.hasMFDerivAt _).comp y hφ.hasMFDerivAt |>.congr_of_eventuallyEq_abuse
      heq)

/-- The derivative of an immersion in its normal-form charts, applied to a tangent vector `v` at
`y`: `dψ (df v) = L (dφ v, 0)`, where `φ` and `ψ` are the extended domain and codomain charts and
`L = h.equiv`. -/
theorem mfderiv_extend_mfderiv_apply (hn : n ≠ 0) {y : M} (hy : y ∈ h.domChart.source)
    (v : TangentSpace I y) :
    mfderiv J 𝓘(𝕜, E'') (h.codChart.extend J) (f y) (mfderiv I J f y v) =
      h.equiv (mfderiv I 𝓘(𝕜, E) (h.domChart.extend I) y v, 0) :=
  congr($(h.mfderiv_extend_comp_mfderiv hn hy) v)

/-- The derivative of an immersion in its normal-form charts, applied to a tangent vector `v` at
`y` and read through `L = h.equiv`: `L⁻¹ (dψ (df v)) = (dφ v, 0)`, where `φ` and `ψ` are the
extended domain and codomain charts. -/
theorem equiv_symm_mfderiv_extend_mfderiv_apply (hn : n ≠ 0) {y : M}
    (hy : y ∈ h.domChart.source) (v : TangentSpace I y) :
    h.equiv.symm (mfderiv J 𝓘(𝕜, E'') (h.codChart.extend J) (f y) (mfderiv I J f y v)) =
      (mfderiv I 𝓘(𝕜, E) (h.domChart.extend I) y v, 0) := by
  rw [h.mfderiv_extend_mfderiv_apply hn hy]
  -- `symm_apply_apply` read in `TangentSpace 𝓘(𝕜, E) _ × F`, which is `E × F` by definition.
  exact h.equiv.symm_apply_apply _

/-- The point over `s` of the slice of an immersion: on the target of the extended domain chart
`φ`, the map `s ↦ f (φ⁻¹ s)` is `C^n`. -/
theorem contMDiffOn_comp_domChart_extend_symm :
    ContMDiffOn 𝓘(𝕜, E) J n (f ∘ (h.domChart.extend I).symm) (h.domChart.extend I).target := by
  refine h.contMDiffOn.comp ?_ fun s hs ↦ ?_
  · rw [h.domChart.extend_target']
    exact contMDiffOn_extend_symm h.domChart_mem_maximalAtlas
  · simpa using (h.domChart.extend I).map_target hs

/-! ### The tangential coordinate and the normal map of the slice chart -/

/-- The *tangential coordinate* of the slice chart of an immersion: the `E`-component
`(L⁻¹ (ψ p)).1` of a point `p` of `N`, where `ψ` is the extended codomain chart and
`L = h.equiv`. -/
noncomputable def tangentialCoord (p : N) : E :=
  (h.equiv.symm (h.codChart.extend J p)).1

theorem tangentialCoord_def (p : N) :
    h.tangentialCoord p = (h.equiv.symm (h.codChart.extend J p)).1 :=
  (rfl)

/-- The *normal coordinate* of the slice chart of an immersion: the `F`-component
`(L⁻¹ (ψ p)).2` of a point `p` of `N`, where `ψ` is the extended codomain chart and
`L = h.equiv`. -/
noncomputable def normalCoord (p : N) : F :=
  (h.equiv.symm (h.codChart.extend J p)).2

theorem normalCoord_def (p : N) :
    h.normalCoord p = (h.equiv.symm (h.codChart.extend J p)).2 :=
  (rfl)

/-- The slice chart, read through `L⁻¹`, has the tangential coordinate and the normal coordinate
as its components. -/
theorem equiv_symm_codChart_extend_eq_prodMk (p : N) :
    h.equiv.symm (h.codChart.extend J p) = (h.tangentialCoord p, h.normalCoord p) := by
  rw [tangentialCoord_def, normalCoord_def]

/-- The *normal map* of the slice chart of an immersion at a point `p` of `N`: the linear map
`u ↦ (L⁻¹ (dψ_p u)).2` from the tangent space at `p` to the complement `F`, where `ψ` is the
extended codomain chart and `L = h.equiv`. -/
noncomputable def normalMap (p : N) : TangentSpace J p →L[𝕜] F :=
  (ContinuousLinearMap.snd 𝕜 E F).comp
    ((h.equiv.symm : E'' →L[𝕜] E × F).comp (mfderiv J 𝓘(𝕜, E'') (h.codChart.extend J) p))

theorem normalMap_def (p : N) :
    h.normalMap p = (ContinuousLinearMap.snd 𝕜 E F).comp
      ((h.equiv.symm : E'' →L[𝕜] E × F).comp (mfderiv J 𝓘(𝕜, E'') (h.codChart.extend J) p)) :=
  (rfl)

theorem normalMap_apply (p : N) (u : TangentSpace J p) :
    h.normalMap p u = (h.equiv.symm (mfderiv J 𝓘(𝕜, E'') (h.codChart.extend J) p u)).2 :=
  (rfl)

/-- Along the immersion, the tangential coordinate of the slice chart is the extended domain
chart: `s (f y) = φ y` for `y` in the source of `φ`. -/
theorem tangentialCoord_eq_domChart_extend {y : M} (hy : y ∈ h.domChart.source) :
    h.tangentialCoord (f y) = h.domChart.extend I y := by
  rw [tangentialCoord_def, h.equiv_symm_codChart_extend_apply hy]

/-- The tangential coordinate of the slice chart is `C^n` on the source of the codomain chart. -/
theorem contMDiffOn_tangentialCoord :
    ContMDiffOn J 𝓘(𝕜, E) n h.tangentialCoord h.codChart.source := by
  have hc : ContDiff 𝕜 n fun z : E'' ↦ (h.equiv.symm z).1 :=
    contDiff_fst.comp h.equiv.symm.contDiff
  exact hc.contMDiff.comp_contMDiffOn (h.codChart.contMDiffOn_extend h.codChart_mem_maximalAtlas)

/-- The tangential coordinate of the slice chart is continuous on the source of the codomain
chart. -/
theorem continuousOn_tangentialCoord : ContinuousOn h.tangentialCoord h.codChart.source :=
  h.contMDiffOn_tangentialCoord.continuousOn

/-- Along the immersion, the normal coordinate of the slice chart vanishes at `f y` for `y` in
the source of the domain chart. -/
theorem normalCoord_eq_zero {y : M} (hy : y ∈ h.domChart.source) : h.normalCoord (f y) = 0 := by
  rw [normalCoord_def, h.equiv_symm_codChart_extend_apply hy]

/-- The normal coordinate of the slice chart is `C^n` on the source of the codomain chart. -/
theorem contMDiffOn_normalCoord :
    ContMDiffOn J 𝓘(𝕜, F) n h.normalCoord h.codChart.source := by
  have hc : ContDiff 𝕜 n fun z : E'' ↦ (h.equiv.symm z).2 :=
    contDiff_snd.comp h.equiv.symm.contDiff
  exact hc.contMDiff.comp_contMDiffOn (h.codChart.contMDiffOn_extend h.codChart_mem_maximalAtlas)

/-- The normal coordinate of the slice chart is continuous on the source of the codomain chart. -/
theorem continuousOn_normalCoord : ContinuousOn h.normalCoord h.codChart.source :=
  h.contMDiffOn_normalCoord.continuousOn

/-- For `n ≠ 0`, the normal map of the slice chart at a point `p` of the source of the codomain
chart is the derivative of the normal coordinate at `p`. -/
theorem hasMFDerivAt_normalCoord (hn : n ≠ 0) {p : N} (hp : p ∈ h.codChart.source) :
    HasMFDerivAt J 𝓘(𝕜, F) h.normalCoord p (h.normalMap p) := by
  have hψ := ((h.codChart.contMDiffAt_extend h.codChart_mem_maximalAtlas hp).mdifferentiableAt
    hn).hasMFDerivAt
  rw [normalMap_def]
  exact h.equiv.symm.hasFDerivAt.snd.hasMFDerivAt.comp p hψ

/-- **The kernel of the normal map.** For `n ≠ 0` and `y` in the source of the domain chart, the
normal map of the slice chart at `f y` vanishes on a tangent vector `v` exactly when `v` is in
the range of the derivative of `f` at `y`. -/
theorem normalMap_eq_zero_iff (hn : n ≠ 0) {y : M} (hy : y ∈ h.domChart.source)
    (v : TangentSpace J (f y)) :
    h.normalMap (f y) v = 0 ↔ v ∈ LinearMap.range (mfderiv I J f y).toLinearMap := by
  rw [normalMap_apply]
  have h1 : 1 ≤ n := ENat.one_le_iff_ne_zero_withTop.2 hn
  constructor
  · intro h0
    obtain ⟨Lφ, hLφ⟩ := isInvertible_mfderiv_extend
      (IsManifold.maximalAtlas_subset_of_le h1 h.domChart_mem_maximalAtlas) hy
    obtain ⟨Lψ, hLψ⟩ := isInvertible_mfderiv_extend
      (IsManifold.maximalAtlas_subset_of_le h1 h.codChart_mem_maximalAtlas)
      (h.source_subset_preimage_source hy)
    have hsurj : Surjective (mfderiv I 𝓘(𝕜, E) (h.domChart.extend I) y) := hLφ ▸ Lφ.surjective
    have hinj : Injective (mfderiv J 𝓘(𝕜, E'') (h.codChart.extend J) (f y)) :=
      hLψ ▸ Lψ.injective
    obtain ⟨w, hw⟩ := hsurj (h.equiv.symm (mfderiv J 𝓘(𝕜, E'') (h.codChart.extend J) (f y) v)).1
    refine ⟨w, hinj ?_⟩
    rw [ContinuousLinearMap.coe_coe, h.mfderiv_extend_mfderiv_apply hn hy, hw, ← h0, Prod.mk.eta]
    -- `apply_symm_apply` read in `TangentSpace 𝓘(𝕜, E'') _`, which is `E''` by definition.
    exact h.equiv.apply_symm_apply _
  · rintro ⟨w, rfl⟩
    rw [ContinuousLinearMap.coe_coe, h.equiv_symm_mfderiv_extend_mfderiv_apply hn hy]

/-- For `n ≠ 0` and `y` in the source of the domain chart, the kernel of the normal map of the
slice chart at `f y` is the range of the derivative of `f` at `y`. -/
theorem ker_normalMap (hn : n ≠ 0) {y : M} (hy : y ∈ h.domChart.source) :
    LinearMap.ker (h.normalMap (f y)).toLinearMap =
      LinearMap.range (mfderiv I J f y).toLinearMap := by
  ext v
  exact h.normalMap_eq_zero_iff hn hy v

/-- For `n ≠ 0`, the normal map of the slice chart at `f y` kills the image of the derivative of
`f` at a point `y` of the source of the domain chart. -/
theorem normalMap_mfderiv_apply (hn : n ≠ 0) {y : M} (hy : y ∈ h.domChart.source)
    (v : TangentSpace I y) : h.normalMap (f y) (mfderiv I J f y v) = 0 :=
  (h.normalMap_eq_zero_iff hn hy _).2 (LinearMap.mem_range_self _ v)

/-- For `n ≠ 0` and `y` in the source of the domain chart, the normal map of the slice chart at
`f y`, composed with the derivative of `f` at `y`, is zero. -/
theorem normalMap_comp_mfderiv (hn : n ≠ 0) {y : M} (hy : y ∈ h.domChart.source) :
    (h.normalMap (f y)).comp (mfderiv I J f y) = 0 :=
  ContinuousLinearMap.ext (h.normalMap_mfderiv_apply hn hy)

end Manifold.IsImmersionAtOfComplement
