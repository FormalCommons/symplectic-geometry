/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.ZeroSet.Lift
import SymplecticGeometry.Geometry.Manifold.Boundary.Charts
public import SymplecticGeometry.Geometry.Manifold.Boundary.Model
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Atlas
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Chart

/-!
# Transversality of the thickened section in a chart

Let `B` be a manifold over a model `IB : ModelWithCorners ℝ EB HB`, `V → B` a vector bundle with
model fibre `F`, and `s` a section of `V`. Fix `b ∈ B`, a finite set `J` of indices of the atlas
of `s` whose domains contain `b`, the extended chart `φ` of `B` at `b` and the trivialization `e`
of `V` at `b`. In these coordinates the thickened section `s_J` is the map
`f_J (y, v) = e(s_J(φ⁻¹ y, v))` on `EB × ∏_(α ∈ J) ℝ^{n_α}`, which is
`SectionThickeningIndex.thickenedSectionInChart s J b`, and the points of `B` go to
`range IB ×ˢ univ`. This file computes the derivative of `f_J` within that set and shows that,
together with the projection `P (y, v) = v_(J \ I)`, it is onto at the points of `Z_IJ` whose
footprint is transverse. These are hypotheses of the implicit function theorems that give the
charts of `X_J`.

For `B` modelled on the half-space `𝓡∂ (d + 1)`, the set `range IB ×ˢ univ` is the half-space
`0 ≤ ℓ` of `ℓ (y, v) = y₀` (`SymplecticGeometry.euclideanHalfSpaceProdFunctional`,
`range_modelWithCornersEuclideanHalfSpace_prod_univ`), and the file derives from the general
statements the hypotheses of the implicit function theorem on a half-space,
`ContDiffOn.exists_openPartialHomeomorph_zeroSet_halfSpace`, with `P` as second map.

## Main results

* `SectionThickeningIndex.exists_contDiffOn_thickenedSectionInChart`:
  for a section `C¹` at `b`, `f_J` is `C¹` on the part of a neighbourhood of `(φ b, v)` in
  `range IB ×ˢ univ`.
* `SectionThickeningIndex.hasFDerivWithinAt_thickenedSectionInChart`:
  the derivative of `f_J` within `range IB ×ˢ univ` is that of the fibre coordinate of `s_J`.
* `SectionThickeningIndex.surjective_prod_sdiffL_of_footprintMap_mem_transverseLocus`:
  at a point `(b, v)` of `Z_IJ` whose footprint is a transverse point of `X_I`, `(f', P)` is
  onto, for the derivative `f'` of `f_J` within `range IB ×ˢ univ`. It is the case `K = EB` of
  `SectionThickeningIndex.surjective_prod_sdiffL_comp_subtypeL_of_hasFDerivWithinAt`, the same
  statement on `K × ∏_(α ∈ J) ℝ^{n_α}` for a subspace `K` of `EB`.
* `SectionThickeningIndex.exists_contDiffOn_thickenedSectionInChart_halfSpace` and
  `SectionThickeningIndex.hasFDerivWithinAt_thickenedSectionInChart_halfSpace`: the first two
  results on the half-space.
* `SectionThickeningIndex.surjective_prod_sdiffL_of_footprintMap_mem_regLocus`:
  on the half-space, at a point `(b, v)` of `Z_IJ` whose footprint is a regular point of `X_I`,
  `(f', P)` is onto, and, if `b` lies in the boundary of `B`, so is its restriction to `ker ℓ`.
* `SectionThickeningIndex.zeroSetInChart_eq_halfSpace`: on the half-space, the zero set of `f_J`
  in `range IB ×ˢ univ` (`SectionThickeningIndex.zeroSetInChart`) is the zero set of `f_J` in the
  half-space `0 ≤ ℓ`.

The boundary clause rests on the condition over the boundary in `SectionThickeningIndex.regLocus`:
in the chart at `b`, the tangent space of the boundary is the hyperplane `y₀ = 0`
(Tau Ceti's `TauCeti.boundaryTangentSpace_eq_euclideanHalfSpaceBoundary`). Its linear algebra,
`TauCeti.ImplicitAtlas.ThickeningData.surjective_prod_sdiffL_comp_subtypeL`, adapts the proof of
Tau Ceti's `TauCeti.ImplicitAtlas.ThickeningData.surjective_fderiv_prod_sdiffL`, for a map on an
open subset of a vector space, to the restriction to a subspace `K × ∏_(α ∈ J) ℝ^{n_α}`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], proof of Proposition 5.3.4.
-/

public section

open Set Function Topology Bundle
open scoped Manifold ContDiff

namespace TauCeti.ImplicitAtlas.ThickeningData

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {A : Type*} [DecidableEq A] {E : A → Type*} [∀ α, NormedAddCommGroup (E α)]
  [∀ α, NormedSpace ℝ (E α)] {I J : Finset A}

/-- Let `I` and `J` be finite sets of indices, `L : X × ∏_(α ∈ J) E_α → F` a continuous linear map
and `K` a subspace of `X`. If `L` composed with the extension by zero
`X × ∏_(α ∈ I) E_α → X × ∏_(α ∈ J) E_α` is onto on `K × ∏_(α ∈ I) E_α`, then `L` together with
the projection `sdiffL I J` onto the coordinates indexed by `J \ I` is onto on
`K × ∏_(α ∈ J) E_α`. For `K = X` this is the linear algebra of Tau Ceti's
`TauCeti.ImplicitAtlas.ThickeningData.surjective_fderiv_prod_sdiffL`. -/
theorem surjective_prod_sdiffL_comp_subtypeL (L : (X × ((α : J) → E α)) →L[ℝ] F)
    (K : Submodule ℝ X)
    (hL : Surjective ((L ∘L extendL J) ∘L (K.prod (⊤ : Submodule ℝ ((α : I) → E α))).subtypeL)) :
    Surjective ((L.prod (sdiffL I J)) ∘L
      (K.prod (⊤ : Submodule ℝ ((α : J) → E α))).subtypeL) := by
  rintro ⟨f, ε⟩
  have hw : sdiffL I J ((0 : X), Finset.extendByZero₂ J ε) = ε := funext fun α ↦ by
    rw [sdiffL_apply]
    exact Finset.extendByZero₂_of_mem (t := J) ε ⟨α, Finset.sdiff_subset α.property⟩ α.property
  obtain ⟨⟨u, hu⟩, hfu⟩ := hL (f - L (0, Finset.extendByZero₂ J ε))
  refine ⟨⟨(0, Finset.extendByZero₂ J ε) + extendL J u,
    Submodule.add_mem _ ⟨K.zero_mem, Submodule.mem_top⟩
      ⟨by simpa using (Submodule.mem_prod.1 hu).1, Submodule.mem_top⟩⟩, Prod.ext ?_ ?_⟩
  · simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      ContinuousLinearMap.prod_apply, map_add] at hfu ⊢
    rw [Prod.fst_add, hfu, add_sub_cancel]
  · simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      ContinuousLinearMap.prod_apply, map_add, Prod.snd_add, sdiffL_extendL, add_zero, hw]

end TauCeti.ImplicitAtlas.ThickeningData

namespace SymplecticGeometry

namespace SectionThickeningIndex

section AnyModel

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : B → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]
  [∀ b, TopologicalSpace (V b)] [FiberBundle F V] [VectorBundle ℝ F V] {s : (b : B) → V b}

/-- **The thickened section in a chart is `C¹`.** Let `b ∈ U_α` for every `α ∈ J`, and let `s` be
`C¹` at `b`. With `φ` the extended chart of `B` at `b` and `e` the trivialization of `V` at `b`,
the map `f_J (y, v) = e(s_J(φ⁻¹ y, v))` (`thickenedSectionInChart s J b`) is `C¹` on the part of a
neighbourhood of `(φ b, v)` in `range IB ×ˢ univ`. -/
theorem exists_contDiffOn_thickenedSectionInChart
    {J : Finset (SectionThickeningIndex IB F V)} {b : B} (hb : ∀ α : J, b ∈ α.val.domain)
    (hs : ContMDiffAt IB (IB.prod 𝓘(ℝ, F)) 1 (fun b' ↦ TotalSpace.mk' F b' (s b')) b)
    (v : (α : J) → Obstruction α.val) :
    ∃ U ∈ 𝓝 (extChartAt IB b b, v),
      ContDiffOn ℝ 1 (thickenedSectionInChart s J b) (U ∩ range IB ×ˢ univ) := by
  have h := (contMDiffAt_trivializationAt_thickenedSection (mod_cast le_top) (p := (b, v)) hb
    hs).exists_contDiffOn_comp_extChartAt_symm_prodMap
  rw [ModelWithCorners.range_prod, modelWithCornersSelf_coe, range_id] at h
  rw [thickenedSectionInChart_eq_comp]
  exact h

/-- **The derivative of the thickened section in a chart.** Let `b ∈ U_α` for every `α ∈ J`, and
let `s` be differentiable at `b`. With `φ` the extended chart of `B` at `b` and `e` the
trivialization of `V` at `b`, the derivative of `f_J (y, v) = e(s_J(φ⁻¹ y, v))`
(`thickenedSectionInChart s J b`) at `(φ b, v)` within `range IB ×ˢ univ` is the derivative of the
fibre coordinate `q ↦ e(s_J q)` of the thickened section at `(b, v)`. -/
theorem hasFDerivWithinAt_thickenedSectionInChart
    {J : Finset (SectionThickeningIndex IB F V)} {b : B} (hb : ∀ α : J, b ∈ α.val.domain)
    (hs : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) (fun b' ↦ TotalSpace.mk' F b' (s b')) b)
    (v : (α : J) → Obstruction α.val) :
    HasFDerivWithinAt (thickenedSectionInChart s J b)
      (mvfderiv (IB.prod 𝓘(ℝ, (α : J) → Obstruction α.val))
        (fun q ↦ (trivializationAt F V b ⟨q.1, thickenedSection s J q⟩).2) (b, v) :
          (EB × ((α : J) → Obstruction α.val)) →L[ℝ] F)
      (range IB ×ˢ univ) (extChartAt IB b b, v) := by
  have h := (mdifferentiableAt_trivializationAt_thickenedSection (p := (b, v)) hb
    hs).hasFDerivWithinAt_comp_extChartAt_symm_prodMap
  rw [ModelWithCorners.range_prod, modelWithCornersSelf_coe, range_id] at h
  rw [thickenedSectionInChart_eq_comp]
  exact h

/-- Let `I ⊆ J`, let `x = (b, v)` be a point of `Z_IJ` and let `s` be differentiable at `b`.
The fibre coordinate `q ↦ e(s_I q)` of the thickened section in the trivialization `e` of `V` at
`b` is differentiable at the footprint `(b, v|_I)` of `x`. -/
theorem mdifferentiableAt_trivializationAt_thickenedSection_footprintMap
    {I J : Finset (SectionThickeningIndex IB F V)} (h : I ⊆ J)
    (x : TauCeti.kuranishiZeroSet (kuranishi s) I J)
    (hs : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) (fun b' ↦ TotalSpace.mk' F b' (s b'))
      x.val.val.1) :
    MDifferentiableAt (IB.prod 𝓘(ℝ, (α : I) → Obstruction α.val)) 𝓘(ℝ, F)
      (fun q ↦ (trivializationAt F V x.val.val.1 ⟨q.1, thickenedSection s I q⟩).2)
      (footprintMap s h x : B × ((α : I) → Obstruction α.val)) := by
  rw [coe_footprintMap]
  exact mdifferentiableAt_trivializationAt_thickenedSection (p := (x.val.val.1, _))
    (fun α ↦ (mem_thickening.1 x.val.property).1 ⟨α.val, h α.property⟩) hs

/-- **Transversality of the thickened section in a chart, along a subspace.** Let `I ⊆ J`, let
`x = (b, v)` be a point of `Z_IJ` and let `s` be differentiable at `b`. With `φ` the extended chart
of `B` at `b` and `e` the trivialization of `V` at `b`, let `f'` be a derivative of
`f_J (y, v) = e(s_J(φ⁻¹ y, v))` (`thickenedSectionInChart s J b`) at `(φ b, v)` within
`range IB ×ˢ univ`, and let `P` be the projection `(y, v) ↦ v_(J \ I)` (Tau Ceti's
`TauCeti.ImplicitAtlas.ThickeningData.sdiffL`). If `K` is a subspace of `EB` such that the
derivative at the footprint `(b, v|_I)` of the fibre coordinate `q ↦ e(s_I q)` is onto `F` on
`K × ∏_(α ∈ I) ℝ^{n_α}`, then `(f', P)` is onto on `K × ∏_(α ∈ J) ℝ^{n_α}`. -/
theorem surjective_prod_sdiffL_comp_subtypeL_of_hasFDerivWithinAt
    [DecidableEq (SectionThickeningIndex IB F V)]
    {I J : Finset (SectionThickeningIndex IB F V)} (h : I ⊆ J)
    (x : TauCeti.kuranishiZeroSet (kuranishi s) I J)
    (hs : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) (fun b' ↦ TotalSpace.mk' F b' (s b'))
      x.val.val.1)
    {f' : (EB × ((α : J) → Obstruction α.val)) →L[ℝ] F}
    (hf' : HasFDerivWithinAt (thickenedSectionInChart s J x.val.val.1) f' (range IB ×ˢ univ)
      (extChartAt IB x.val.val.1 x.val.val.1, x.val.val.2))
    (K : Submodule ℝ EB)
    (hK : Surjective ((mvfderiv (IB.prod 𝓘(ℝ, (α : I) → Obstruction α.val))
      (fun q ↦ (trivializationAt F V x.val.val.1 ⟨q.1, thickenedSection s I q⟩).2)
      (footprintMap s h x : B × ((α : I) → Obstruction α.val))) ∘L
        (K.prod (⊤ : Submodule ℝ ((α : I) → Obstruction α.val))).subtypeL)) :
    Surjective ((f'.prod (TauCeti.ImplicitAtlas.ThickeningData.sdiffL I J)) ∘L
      (K.prod (⊤ : Submodule ℝ ((α : J) → Obstruction α.val))).subtypeL) := by
  rw [coe_footprintMap] at hK
  obtain ⟨⟨⟨b, v⟩, hxJ⟩, hxZ⟩ := x
  have hbJ := (mem_thickening.1 hxJ).1
  -- `f'` is the derivative of the fibre coordinate of `s_J`, read in the chart.
  have hU : UniqueDiffOn ℝ (range IB ×ˢ (univ : Set ((α : J) → Obstruction α.val))) :=
    IB.uniqueDiffOn.prod uniqueDiffOn_univ
  have hf'eq := (hU _ ⟨extChartAt_target_subset_range b (mem_extChartAt_target b),
    mem_univ v⟩).eq hf' (hasFDerivWithinAt_thickenedSectionInChart hbJ hs v)
  subst hf'eq
  have hz : ∀ α : J, α.val ∉ I → v α = 0 := fun α hα ↦ by
    simpa using TauCeti.mem_kuranishiZeroSet.1 hxZ α hα
  -- The derivative of the fibre coordinate of `s_I` at the footprint is that of `s_J` along the
  -- extension by zero.
  have hrel := mvfderiv_trivializationAt_thickenedSection_restrict₂_apply h (q := (b, v)) hbJ hz
    (mem_thickening.1 hxJ).2 hs
  refine TauCeti.ImplicitAtlas.ThickeningData.surjective_prod_sdiffL_comp_subtypeL _ K
    fun w ↦ ?_
  obtain ⟨t, ht⟩ := hK w
  -- The derivatives are typed on tangent spaces, so `comp_apply` does not rewrite the
  -- composites; they unfold to the values compared by `hrel`.
  exact ⟨t, (hrel t.val).symm.trans ht⟩

/-- **Transversality of the thickened section in a chart.** Let `I ⊆ J`, let `x = (b, v)` be a
point of `Z_IJ` whose footprint is a transverse point of `X_I`, and let `s` be differentiable at
`b`. With `φ` the extended chart of `B` at `b` and `e` the trivialization of `V` at `b`, let `f'`
be a derivative of `f_J (y, v) = e(s_J(φ⁻¹ y, v))` (`thickenedSectionInChart s J b`) at `(φ b, v)`
within `range IB ×ˢ univ`, and let `P` be the projection `(y, v) ↦ v_(J \ I)` (Tau Ceti's
`TauCeti.ImplicitAtlas.ThickeningData.sdiffL`). Then `(f', P)` is onto. -/
theorem surjective_prod_sdiffL_of_footprintMap_mem_transverseLocus
    [DecidableEq (SectionThickeningIndex IB F V)]
    {I J : Finset (SectionThickeningIndex IB F V)} (h : I ⊆ J)
    (x : TauCeti.kuranishiZeroSet (kuranishi s) I J)
    (hx : footprintMap s h x ∈ transverseLocus s I)
    (hs : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) (fun b' ↦ TotalSpace.mk' F b' (s b'))
      x.val.val.1)
    {f' : (EB × ((α : J) → Obstruction α.val)) →L[ℝ] F}
    (hf' : HasFDerivWithinAt (thickenedSectionInChart s J x.val.val.1) f' (range IB ×ˢ univ)
      (extChartAt IB x.val.val.1 x.val.val.1, x.val.val.2)) :
    Surjective (f'.prod (TauCeti.ImplicitAtlas.ThickeningData.sdiffL I J)) := by
  rw [mem_transverseLocus_iff_of_mem_baseSet (x := footprintMap s h x)
    (trivializationAt F V x.val.val.1)
    (by rw [coe_footprintMap]; exact mem_baseSet_trivializationAt F V _)
    (mdifferentiableAt_trivializationAt_thickenedSection_footprintMap h x hs)] at hx
  have hK := surjective_prod_sdiffL_comp_subtypeL_of_hasFDerivWithinAt h x hs hf' ⊤ fun w ↦ by
    obtain ⟨t, ht⟩ := hx w
    exact ⟨⟨t, Submodule.mem_prod.2 ⟨Submodule.mem_top, Submodule.mem_top⟩⟩, ht⟩
  intro w
  obtain ⟨t, ht⟩ := hK w
  exact ⟨t.val, ht⟩

end AnyModel

section HalfSpace

variable {d : ℕ} {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace (d + 1)) B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : B → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]
  [∀ b, TopologicalSpace (V b)] [FiberBundle F V] [VectorBundle ℝ F V] {s : (b : B) → V b}

/-- **The thickened section in a chart is `C¹` on the half-space.** The form of
`exists_contDiffOn_thickenedSectionInChart` for `B` modelled on `𝓡∂ (d + 1)`: the map
`f_J (y, v) = e(s_J(φ⁻¹ y, v))` (`thickenedSectionInChart s J b`) is `C¹` on the part of a
neighbourhood of `(φ b, v)` in the half-space `{(y, v) | 0 ≤ y₀}`. -/
theorem exists_contDiffOn_thickenedSectionInChart_halfSpace
    {J : Finset (SectionThickeningIndex (𝓡∂ (d + 1)) F V)} {b : B}
    (hb : ∀ α : J, b ∈ α.val.domain)
    (hs : ContMDiffAt (𝓡∂ (d + 1)) ((𝓡∂ (d + 1)).prod 𝓘(ℝ, F)) 1
      (fun b' ↦ TotalSpace.mk' F b' (s b')) b) (v : (α : J) → Obstruction α.val) :
    ∃ U ∈ 𝓝 (extChartAt (𝓡∂ (d + 1)) b b, v),
      ContDiffOn ℝ 1 (thickenedSectionInChart s J b)
        (U ∩ {p | 0 ≤ euclideanHalfSpaceProdFunctional d _ p}) := by
  rw [← range_modelWithCornersEuclideanHalfSpace_prod_univ]
  exact exists_contDiffOn_thickenedSectionInChart hb hs v

/-- **The derivative of the thickened section in a chart on the half-space.** The form of
`hasFDerivWithinAt_thickenedSectionInChart` for `B` modelled on `𝓡∂ (d + 1)`: the derivative of
`f_J (y, v) = e(s_J(φ⁻¹ y, v))` (`thickenedSectionInChart s J b`) at `(φ b, v)` within the
half-space `{(y, v) | 0 ≤ y₀}` is the derivative of the fibre coordinate `q ↦ e(s_J q)` of the
thickened section at `(b, v)`. -/
theorem hasFDerivWithinAt_thickenedSectionInChart_halfSpace
    {J : Finset (SectionThickeningIndex (𝓡∂ (d + 1)) F V)} {b : B}
    (hb : ∀ α : J, b ∈ α.val.domain)
    (hs : MDifferentiableAt (𝓡∂ (d + 1)) ((𝓡∂ (d + 1)).prod 𝓘(ℝ, F))
      (fun b' ↦ TotalSpace.mk' F b' (s b')) b) (v : (α : J) → Obstruction α.val) :
    HasFDerivWithinAt (thickenedSectionInChart s J b)
      (mvfderiv ((𝓡∂ (d + 1)).prod 𝓘(ℝ, (α : J) → Obstruction α.val))
        (fun q ↦ (trivializationAt F V b ⟨q.1, thickenedSection s J q⟩).2) (b, v) :
          (EuclideanSpace ℝ (Fin (d + 1)) × ((α : J) → Obstruction α.val)) →L[ℝ] F)
      {p | 0 ≤ euclideanHalfSpaceProdFunctional d _ p}
      (extChartAt (𝓡∂ (d + 1)) b b, v) := by
  rw [← range_modelWithCornersEuclideanHalfSpace_prod_univ]
  exact hasFDerivWithinAt_thickenedSectionInChart hb hs v

/-- **Transversality of the thickened section in a chart on the half-space.** Let `I ⊆ J`, let
`x = (b, v)` be a point of `Z_IJ` whose footprint is a regular point of `X_I`, and let `s` be
differentiable at `b`. With `φ` the extended chart of `B` at `b` and `e` the trivialization of `V`
at `b`, let `f'` be a derivative of `f_J (y, v) = e(s_J(φ⁻¹ y, v))`
(`thickenedSectionInChart s J b`) at `(φ b, v)` within the half-space `{(y, v) | 0 ≤ y₀}`, and let
`P` be the projection `(y, v) ↦ v_(J \ I)` (Tau Ceti's
`TauCeti.ImplicitAtlas.ThickeningData.sdiffL`). Then `(f', P)` is onto, and, when `b` lies in the
boundary of `B`, so is its restriction to the hyperplane `y₀ = 0`.

The second statement is the surjectivity hypothesis of
`ContDiffOn.exists_openPartialHomeomorph_zeroSet_halfSpace` for `f_J`, `P` and `ℓ (y, v) = y₀`. -/
theorem surjective_prod_sdiffL_of_footprintMap_mem_regLocus
    [DecidableEq (SectionThickeningIndex (𝓡∂ (d + 1)) F V)]
    {I J : Finset (SectionThickeningIndex (𝓡∂ (d + 1)) F V)} (h : I ⊆ J)
    (x : TauCeti.kuranishiZeroSet (kuranishi s) I J) (hx : footprintMap s h x ∈ regLocus s I)
    (hs : MDifferentiableAt (𝓡∂ (d + 1)) ((𝓡∂ (d + 1)).prod 𝓘(ℝ, F))
      (fun b' ↦ TotalSpace.mk' F b' (s b')) x.val.val.1)
    {f' : (EuclideanSpace ℝ (Fin (d + 1)) × ((α : J) → Obstruction α.val)) →L[ℝ] F}
    (hf' : HasFDerivWithinAt (thickenedSectionInChart s J x.val.val.1) f'
      {p | 0 ≤ euclideanHalfSpaceProdFunctional d _ p}
      (extChartAt (𝓡∂ (d + 1)) x.val.val.1 x.val.val.1, x.val.val.2)) :
    Surjective (f'.prod (TauCeti.ImplicitAtlas.ThickeningData.sdiffL I J)) ∧
      ∀ _ : x.val.val.1 ∈ (𝓡∂ (d + 1)).boundary B,
        Surjective ((f'.prod (TauCeti.ImplicitAtlas.ThickeningData.sdiffL I J)) ∘L
          (euclideanHalfSpaceProdFunctional d _).ker.subtypeL) := by
  rw [← range_modelWithCornersEuclideanHalfSpace_prod_univ] at hf'
  refine ⟨surjective_prod_sdiffL_of_footprintMap_mem_transverseLocus h x
    (regLocus_subset_transverseLocus I hx) hs hf', fun hb ↦ ?_⟩
  rw [mem_regLocus_iff_of_mem_baseSet (x := footprintMap s h x)
    (trivializationAt F V x.val.val.1)
    (by rw [coe_footprintMap]; exact mem_baseSet_trivializationAt F V _)
    (mdifferentiableAt_trivializationAt_thickenedSection_footprintMap h x hs)] at hx
  have hbd := hx.2 (by rwa [coe_footprintMap])
  rw [TauCeti.boundaryTangentSpace_eq_euclideanHalfSpaceBoundary] at hbd
  rw [ker_euclideanHalfSpaceProdFunctional]
  exact surjective_prod_sdiffL_comp_subtypeL_of_hasFDerivWithinAt h x hs hf' _ hbd

omit [VectorBundle ℝ F V] in
variable (s) in
/-- For the half-space `𝓡∂ (d + 1)`, the zero set of `f_J` in `range (𝓡∂ (d + 1)) ×ˢ univ` is its
zero set in the half-space `{(y, v) | 0 ≤ y₀}`, written with the functional
`euclideanHalfSpaceProdFunctional`. -/
theorem zeroSetInChart_eq_halfSpace (J : Finset (SectionThickeningIndex (𝓡∂ (d + 1)) F V))
    (b₀ : B) :
    zeroSetInChart s J b₀ =
      {p | 0 ≤ euclideanHalfSpaceProdFunctional d _ p ∧ thickenedSectionInChart s J b₀ p = 0} := by
  ext p
  simp [range_modelWithCornersEuclideanHalfSpace]

end HalfSpace

end SectionThickeningIndex

end SymplecticGeometry

end
