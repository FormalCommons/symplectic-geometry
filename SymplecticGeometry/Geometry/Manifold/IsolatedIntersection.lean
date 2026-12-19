/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Transverse intersection points in complementary dimension are isolated

Let `u : A → M` be a map and `ι : N → M` a topological embedding of manifolds with corners over
`ℝ`, where the model dimensions of `A` and `N` add up to that of `M`. If `u` and `ι` are
differentiable at `z` and `y` with `u z = ι y`, and the images of their differentials together
span the tangent space of `M` at `u z`, then `z` is an isolated point of `u ⁻¹' range ι`
(`MDifferentiableAt.eventually_notMem_range`).

By the dimension count, the map `(a, b) ↦ du a - dι b` from the product of the tangent spaces is
a linear isomorphism onto the tangent space of `M`. Read in extended charts, the difference
`(w, y') ↦ φ (u w) - φ (ι y')` therefore has an injective derivative at `(z, y)`, so it does not
vanish at nearby points other than `(z, y)` (Mathlib's `HasFDerivWithinAt.eventually_ne`). Since
`ι` is an embedding, a point `y'` with `ι y' = u w` for `w` near `z` lies near `y`.

## Main results

* `MDifferentiableAt.eventually_notMem_range`: a transverse intersection point of a map with an
  embedding of complementary dimension is isolated.

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], Chapter 6, *Transversality*.
-/

public section

open Set Filter Module Topology
open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- **Transverse intersection points in complementary dimension are isolated.** Let `u : A → M`
be differentiable at `z`, and `ι : N → M` a topological embedding differentiable at `y`, with
`u z = ι y`. If the model dimensions of `A` and `N` add up to that of `M` and the images of
`du_z` and `dι_y` together span `T_{u z} M`, then no point `w ≠ z` near `z` is sent by `u` into
the range of `ι`. -/
theorem MDifferentiableAt.eventually_notMem_range {u : A → M} {ι : N → M} {z : A} {y : N}
    (hu : MDifferentiableAt IA I u z) (hι : IsEmbedding ι) (hιy : MDifferentiableAt J I ι y)
    (hy : ι y = u z) (hdim : finrank ℝ EA + finrank ℝ F = finrank ℝ E)
    (h : (mfderiv IA I u z).range ⊔ (mfderiv J I ι y).range = ⊤) :
    ∀ᶠ w in 𝓝[≠] z, u w ∉ range ι := by
  -- The differentials, read in the model spaces.
  set dU : EA →L[ℝ] E := tangentSpaceCastModel I (u z) ∘L mfderiv IA I u z ∘L
    (tangentSpaceCastModel IA z).symm
  set dI : F →L[ℝ] E := tangentSpaceCastModel I (ι y) ∘L mfderiv J I ι y ∘L
    (tangentSpaceCastModel J y).symm
  set L : EA × F →L[ℝ] E := dU.comp (.fst ℝ EA F) - dI.comp (.snd ℝ EA F)
  let f : EA × F → E := fun p ↦ writtenInExtChartAt IA I z u p.1 - writtenInExtChartAt J I y ι p.2
  have hf : HasFDerivWithinAt f L (range IA ×ˢ range J) (extChartAt IA z z, extChartAt J y y) :=
    (HasFDerivWithinAt.comp (extChartAt IA z z, extChartAt J y y) (f := Prod.fst)
      hu.hasMFDerivAt.2 (hasFDerivWithinAt_fst (s := range IA ×ˢ range J)) fun _ hp ↦ hp.1).sub
      (HasFDerivWithinAt.comp (extChartAt IA z z, extChartAt J y y) (f := Prod.snd)
        hιy.hasMFDerivAt.2 (hasFDerivWithinAt_snd (s := range IA ×ˢ range J)) fun _ hp ↦ hp.2)
  have hsurj : Function.Surjective L := by
    intro v
    have hv : (tangentSpaceCastModel I (u z)).symm v ∈
        (mfderiv IA I u z).range ⊔ (mfderiv J I ι y).range := by
      rw [h]
      exact Submodule.mem_top
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hab⟩ := Submodule.mem_sup.1 hv
    refine ⟨(tangentSpaceCastModel IA z a, -tangentSpaceCastModel J y b), ?_⟩
    -- What remains is `hab`, since the casts between tangent spaces and model spaces are the
    -- identity by definition.
    simp only [L, dU, dI, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearMap.coe_snd', map_neg, sub_neg_eq_add]
    exact hab
  have : FiniteDimensional ℝ E := Module.Finite.of_surjective (L : EA × F →ₗ[ℝ] E) hsurj
  have hinj : Function.Injective (L : EA × F →ₗ[ℝ] E) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_prod, hdim])).2 hsurj
  obtain ⟨K, -, hK⟩ := (L : EA × F →ₗ[ℝ] E).injective_iff_antilipschitz.1 hinj
  have hev := hf.eventually_ne (c := 0) ⟨K, hK⟩
  rw [eventually_nhdsWithin_iff, nhds_prod_eq, eventually_prod_iff] at hev
  obtain ⟨pa, hpa, pb, hpb, hp⟩ := hev
  have hm : ∀ᶠ m in 𝓝 (u z), ∀ y', ι y' = m →
      y' ∈ (extChartAt J y).source ∧ pb (extChartAt J y y') := by
    rw [← hy, ← eventually_comap, ← hι.isInducing.nhds_eq_comap]
    exact Eventually.and (extChartAt_source_mem_nhds y) ((continuousAt_extChartAt y).eventually hpb)
  have hw : ∀ᶠ w in 𝓝 z, w ∈ (extChartAt IA z).source ∧ pa (extChartAt IA z w) ∧
      ∀ y', ι y' = u w → y' ∈ (extChartAt J y).source ∧ pb (extChartAt J y y') :=
    Eventually.and (extChartAt_source_mem_nhds z)
      (((continuousAt_extChartAt z).eventually hpa).and (hu.continuousAt.eventually hm))
  filter_upwards [nhdsWithin_le_nhds hw, self_mem_nhdsWithin] with w ⟨hws, hwa, hwy⟩ hwz ⟨y', hy'⟩
  obtain ⟨hy's, hy'b⟩ := hwy y' hy'
  refine hp hwa hy'b ⟨⟨extChartAt_target_subset_range z ((extChartAt IA z).map_source hws),
    extChartAt_target_subset_range y ((extChartAt J y).map_source hy's)⟩,
    fun he ↦ hwz ((extChartAt IA z).injOn hws (mem_extChartAt_source z) (congrArg Prod.fst he))⟩ ?_
  simp only [f, writtenInExtChartAt, Function.comp_apply]
  rw [(extChartAt IA z).left_inv hws, (extChartAt J y).left_inv hy's, hy', hy, sub_self]
