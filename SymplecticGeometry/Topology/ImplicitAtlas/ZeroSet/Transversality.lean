/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.ZeroSet.RegLocus
public import TauCeti.Topology.ImplicitAtlas.ZeroSet

/-!
# Transversality of the thickened section in a boundary chart

Let `B` be a manifold modelled on the half-space `𝓡∂ (d + 1)`, `V → B` a vector bundle with model
fibre `F`, and `s` a section of `V`. Fix `b ∈ B`, a finite set `J` of indices of the atlas of `s`
whose domains contain `b`, the extended chart `φ` of `B` at `b` and the trivialization `e` of `V`
at `b`. In these coordinates the thickened section `s_J` is the map
`f_J (y, v) = e(s_J(φ⁻¹ y, v))` on `ℝ^{d+1} × ∏_(α ∈ J) ℝ^{n_α}`, and the points of `B` go to the
half-space `{(y, v) | 0 ≤ y₀}`. This file checks, for `f_J`, the hypotheses of the implicit
function theorem on a half-space, `ContDiffOn.exists_openPartialHomeomorph_zeroSet_halfSpace`,
with the projection `P (y, v) = v_(J \ I)` as second map and `ℓ (y, v) = y₀`.

## Main results

* `SectionThickeningIndex.exists_contDiffOn_trivializationAt_thickenedSection_extChartAt_symm`:
  for a section `C¹` at `b`, `f_J` is `C¹` on the part of a neighbourhood of `(φ b, v)` in the
  half-space.
* `SectionThickeningIndex.hasFDerivWithinAt_trivializationAt_thickenedSection_extChartAt_symm`:
  the derivative of `f_J` within the half-space is that of the fibre coordinate of `s_J`.
* `SectionThickeningIndex.surjective_prod_sdiffL_of_footprintMap_mem_regLocus`:
  at a point `(b, v)` of `Z_IJ` whose footprint is a regular point of `X_I`, the derivative `f'`
  of `f_J` within the half-space satisfies: `(f', P)` is onto, and, if `b` lies in the boundary
  of `B`, so is its restriction to `ker ℓ`.

The last result rests on the condition over the boundary in `SectionThickeningIndex.regLocus`:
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


section Chart

variable {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {EQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {g : M × EQ → G} {x : M × EQ}

/-- Let `g : M × EQ → G` be differentiable at `x`. In the chart `(y, v) ↦ (φ⁻¹ y, v)`, where `φ` is
the extended chart of `M` at `x.1`, the derivative of `g` within the range of the model at the
image of `x` is `mvfderiv` of `g` at `x`. -/
theorem MDifferentiableAt.hasFDerivWithinAt_comp_extChartAt_symm_prodMap
    (hg : MDifferentiableAt (IM.prod 𝓘(ℝ, EQ)) 𝓘(ℝ, G) g x) :
    HasFDerivWithinAt (fun p : EM × EQ ↦ g ((extChartAt IM x.1).symm p.1, p.2))
      (mvfderiv (IM.prod 𝓘(ℝ, EQ)) g x : EM × EQ →L[ℝ] G) (range (IM.prod 𝓘(ℝ, EQ)))
      (extChartAt IM x.1 x.1, x.2) := by
  have h := hg.differentiableWithinAt_writtenInExtChartAt.hasFDerivWithinAt
  rw [← hg.mvfderiv] at h
  have hw : writtenInExtChartAt (IM.prod 𝓘(ℝ, EQ)) 𝓘(ℝ, G) x g =
      fun p : EM × EQ ↦ g ((extChartAt IM x.1).symm p.1, p.2) := by
    ext p
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, extChartAt_prod,
      PartialEquiv.prod_symm, PartialEquiv.prod_coe, PartialEquiv.refl_coe, PartialEquiv.refl_symm,
      comp_apply, id_eq]
  rwa [hw, extChartAt_prod, PartialEquiv.prod_coe, extChartAt_model_space_eq_id] at h

/-- Let `g : M × EQ → G` be `C¹` at `x`. In the chart `(y, v) ↦ (φ⁻¹ y, v)`, where `φ` is the
extended chart of `M` at `x.1`, `g` is `C¹` on the part of a neighbourhood of the image of `x` in
the range of the model. -/
theorem ContMDiffAt.exists_contDiffOn_comp_extChartAt_symm_prodMap
    (hg : ContMDiffAt (IM.prod 𝓘(ℝ, EQ)) 𝓘(ℝ, G) 1 g x) :
    ∃ U ∈ 𝓝 (extChartAt IM x.1 x.1, x.2),
      ContDiffOn ℝ 1 (fun p : EM × EQ ↦ g ((extChartAt IM x.1).symm p.1, p.2))
        (U ∩ range (IM.prod 𝓘(ℝ, EQ))) := by
  have h := contMDiffWithinAt_iff_contDiffWithinAt.1 (contMDiffAt_iff_source.1 hg)
  obtain ⟨u, hu, hxu, hu'⟩ := h.contDiffOn' le_rfl (by simp)
  have hg' : g ∘ (extChartAt (IM.prod 𝓘(ℝ, EQ)) x).symm =
      fun p : EM × EQ ↦ g ((extChartAt IM x.1).symm p.1, p.2) := by
    ext p
    simp only [extChartAt_prod, extChartAt_model_space_eq_id, PartialEquiv.prod_symm,
      PartialEquiv.prod_coe, PartialEquiv.refl_symm, PartialEquiv.refl_coe, comp_apply, id_eq]
  rw [insert_eq_of_mem (extChartAt_target_subset_range x (mem_extChartAt_target x)), hg',
    inter_comm] at hu'
  rw [extChartAt_prod, PartialEquiv.prod_coe, extChartAt_model_space_eq_id] at hxu
  exact ⟨u, hu.mem_nhds hxu, hu'⟩

/-- The range of the model `𝓡∂ (d + 1) × EQ` is the half-space `{(y, v) | 0 ≤ y₀}`, written with
the continuous linear functional `(y, v) ↦ y₀`. -/
theorem range_modelWithCornersEuclideanHalfSpace_prod {d : ℕ} (EQ : Type*)
    [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] :
    range ((𝓡∂ (d + 1)).prod 𝓘(ℝ, EQ)) = {p | 0 ≤ ((EuclideanSpace.proj (0 : Fin (d + 1))).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (d + 1))) EQ)) p} := by
  rw [ModelWithCorners.range_prod, range_modelWithCornersEuclideanHalfSpace,
    modelWithCornersSelf_coe, range_id]
  ext p
  simp

end Chart

namespace SymplecticGeometry

namespace SectionThickeningIndex

variable {d : ℕ} {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace (d + 1)) B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : B → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]
  [∀ b, TopologicalSpace (V b)] [FiberBundle F V] [VectorBundle ℝ F V] {s : (b : B) → V b}

/-- **The thickened section in a chart is `C¹` on the half-space.** Let `b ∈ U_α` for every
`α ∈ J`, and let `s` be `C¹` at `b`. With `φ` the extended chart of `B` at `b` and `e` the
trivialization of `V` at `b`, the map `f_J (y, v) = e(s_J(φ⁻¹ y, v))` is `C¹` on the part of a
neighbourhood of `(φ b, v)` in the half-space `{(y, v) | 0 ≤ y₀}`. -/
theorem exists_contDiffOn_trivializationAt_thickenedSection_extChartAt_symm
    {J : Finset (SectionThickeningIndex (𝓡∂ (d + 1)) F V)} {b : B}
    (hb : ∀ α : J, b ∈ α.val.domain)
    (hs : ContMDiffAt (𝓡∂ (d + 1)) ((𝓡∂ (d + 1)).prod 𝓘(ℝ, F)) 1
      (fun b' ↦ TotalSpace.mk' F b' (s b')) b) (v : (α : J) → Obstruction α.val) :
    ∃ U ∈ 𝓝 (extChartAt (𝓡∂ (d + 1)) b b, v),
      ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin (d + 1)) × ((α : J) → Obstruction α.val) ↦
        (trivializationAt F V b ⟨(extChartAt (𝓡∂ (d + 1)) b).symm p.1,
          thickenedSection s J ((extChartAt (𝓡∂ (d + 1)) b).symm p.1, p.2)⟩).2)
        (U ∩ {p | 0 ≤ ((EuclideanSpace.proj (0 : Fin (d + 1))).comp
          (ContinuousLinearMap.fst ℝ _ _)) p}) := by
  rw [← range_modelWithCornersEuclideanHalfSpace_prod]
  exact (contMDiffAt_trivializationAt_thickenedSection (mod_cast le_top) (p := (b, v)) hb
    hs).exists_contDiffOn_comp_extChartAt_symm_prodMap

/-- **The derivative of the thickened section in a chart.** Let `b ∈ U_α` for every `α ∈ J`, and
let `s` be differentiable at `b`. With `φ` the extended chart of `B` at `b` and `e` the
trivialization of `V` at `b`, the derivative of `f_J (y, v) = e(s_J(φ⁻¹ y, v))` at `(φ b, v)`
within the half-space `{(y, v) | 0 ≤ y₀}` is the derivative of the fibre coordinate
`q ↦ e(s_J q)` of the thickened section at `(b, v)`. -/
theorem hasFDerivWithinAt_trivializationAt_thickenedSection_extChartAt_symm
    {J : Finset (SectionThickeningIndex (𝓡∂ (d + 1)) F V)} {b : B}
    (hb : ∀ α : J, b ∈ α.val.domain)
    (hs : MDifferentiableAt (𝓡∂ (d + 1)) ((𝓡∂ (d + 1)).prod 𝓘(ℝ, F))
      (fun b' ↦ TotalSpace.mk' F b' (s b')) b) (v : (α : J) → Obstruction α.val) :
    HasFDerivWithinAt
      (fun p : EuclideanSpace ℝ (Fin (d + 1)) × ((α : J) → Obstruction α.val) ↦
        (trivializationAt F V b ⟨(extChartAt (𝓡∂ (d + 1)) b).symm p.1,
          thickenedSection s J ((extChartAt (𝓡∂ (d + 1)) b).symm p.1, p.2)⟩).2)
      (mvfderiv ((𝓡∂ (d + 1)).prod 𝓘(ℝ, (α : J) → Obstruction α.val))
        (fun q ↦ (trivializationAt F V b ⟨q.1, thickenedSection s J q⟩).2) (b, v) :
          (EuclideanSpace ℝ (Fin (d + 1)) × ((α : J) → Obstruction α.val)) →L[ℝ] F)
      {p | 0 ≤ ((EuclideanSpace.proj (0 : Fin (d + 1))).comp (ContinuousLinearMap.fst ℝ _ _)) p}
      (extChartAt (𝓡∂ (d + 1)) b b, v) := by
  rw [← range_modelWithCornersEuclideanHalfSpace_prod]
  exact (mdifferentiableAt_trivializationAt_thickenedSection (p := (b, v)) hb
    hs).hasFDerivWithinAt_comp_extChartAt_symm_prodMap

/-- **Transversality of the thickened section in a chart.** Let `I ⊆ J`, let `x = (b, v)` be a
point of `Z_IJ` whose footprint is a regular point of `X_I`, and let `s` be differentiable at `b`.
With `φ` the extended chart of `B` at `b` and `e` the trivialization of `V` at `b`, let `f'` be the
derivative of `f_J (y, v) = e(s_J(φ⁻¹ y, v))` at `(φ b, v)` within the half-space
`{(y, v) | 0 ≤ y₀}`, and let `P` be the projection `(y, v) ↦ v_(J \ I)` (Tau Ceti's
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
    (hf' : HasFDerivWithinAt
      (fun p : EuclideanSpace ℝ (Fin (d + 1)) × ((α : J) → Obstruction α.val) ↦
        (trivializationAt F V x.val.val.1 ⟨(extChartAt (𝓡∂ (d + 1)) x.val.val.1).symm p.1,
          thickenedSection s J ((extChartAt (𝓡∂ (d + 1)) x.val.val.1).symm p.1, p.2)⟩).2) f'
      {p | 0 ≤ ((EuclideanSpace.proj (0 : Fin (d + 1))).comp (ContinuousLinearMap.fst ℝ _ _)) p}
      (extChartAt (𝓡∂ (d + 1)) x.val.val.1 x.val.val.1, x.val.val.2)) :
    Surjective (f'.prod (TauCeti.ImplicitAtlas.ThickeningData.sdiffL I J)) ∧
      ∀ _ : x.val.val.1 ∈ (𝓡∂ (d + 1)).boundary B,
        Surjective ((f'.prod (TauCeti.ImplicitAtlas.ThickeningData.sdiffL I J)) ∘L
          ((EuclideanSpace.proj (0 : Fin (d + 1))).comp
            (ContinuousLinearMap.fst ℝ _ ((α : J) → Obstruction α.val))).ker.subtypeL) := by
  obtain ⟨⟨⟨b, v⟩, hxJ⟩, hxZ⟩ := x
  set e := trivializationAt F V b
  have hbe : b ∈ e.baseSet := mem_baseSet_trivializationAt F V b
  have hbJ := (mem_thickening.1 hxJ).1
  have hbI : ∀ α : I, b ∈ α.val.domain := fun α ↦ hbJ ⟨α.val, h α.property⟩
  have hgJ := mdifferentiableAt_trivializationAt_thickenedSection (I := J) (p := (b, v)) hbJ hs
  have hgI := mdifferentiableAt_trivializationAt_thickenedSection (I := I)
    (p := (b, Finset.restrict₂ h v)) hbI hs
  -- `f'` is the derivative of the fibre coordinate of `s_J`, read in the chart.
  have hD := hasFDerivWithinAt_trivializationAt_thickenedSection_extChartAt_symm hbJ hs v
  have h0 : 0 ≤ (extChartAt (𝓡∂ (d + 1)) b b) 0 := by
    have := extChartAt_target_subset_range (I := 𝓡∂ (d + 1)) b (mem_extChartAt_target b)
    rwa [range_modelWithCornersEuclideanHalfSpace] at this
  have hU := ModelWithCorners.uniqueDiffOn
    ((𝓡∂ (d + 1)).prod 𝓘(ℝ, (α : J) → Obstruction α.val)) (extChartAt (𝓡∂ (d + 1)) b b, v)
    (by rw [range_modelWithCornersEuclideanHalfSpace_prod]; simpa using h0)
  rw [range_modelWithCornersEuclideanHalfSpace_prod] at hU
  have hf'eq := hU.eq hf' hD
  subst hf'eq
  -- The derivative of the fibre coordinate of `s_I` at the footprint is that of `s_J` along the
  -- extension by zero.
  have hz : ∀ α : J, α.val ∉ I → v α = 0 := fun α hα ↦ by
    simpa using TauCeti.mem_kuranishiZeroSet.1 hxZ α hα
  have hJ0 := (mem_thickening.1 hxJ).2
  -- Name the footprint `(b, v|_I)` by its coordinates.
  have hy := coe_footprintMap h ⟨⟨(b, v), hxJ⟩, hxZ⟩
  generalize footprintMap s h ⟨⟨(b, v), hxJ⟩, hxZ⟩ = y at hx hy
  obtain ⟨y, hyI⟩ := y
  obtain rfl : y = (b, Finset.restrict₂ h v) := hy
  have hI0 := (mem_thickening.1 hyI).2
  have hrel : ∀ t : EuclideanSpace ℝ (Fin (d + 1)) × ((α : I) → Obstruction α.val),
      mvfderiv ((𝓡∂ (d + 1)).prod 𝓘(ℝ, (α : I) → Obstruction α.val))
        (fun q ↦ (e ⟨q.1, thickenedSection s I q⟩).2) (b, Finset.restrict₂ h v) t =
      mvfderiv ((𝓡∂ (d + 1)).prod 𝓘(ℝ, (α : J) → Obstruction α.val))
        (fun q ↦ (e ⟨q.1, thickenedSection s J q⟩).2) (b, v)
        (TauCeti.ImplicitAtlas.ThickeningData.extendL J t) := by
    intro t
    have key := sectionLinearization_thickenedSection_restrict₂_apply h (q := (b, v)) hbJ hz hs
      t.1 t.2
    rw [TauCeti.sectionLinearization_eq_symmL_comp continuousAt_fst hbe hgI hI0,
      TauCeti.sectionLinearization_eq_symmL_comp continuousAt_fst hbe hgJ hJ0,
      ← e.symm_continuousLinearEquivAt_eq' hbe] at key
    rw [TauCeti.ImplicitAtlas.ThickeningData.extendL_apply]
    exact (e.continuousLinearEquivAt ℝ b hbe).symm.injective key
  rw [mem_regLocus_iff_of_mem_baseSet e (x := ⟨_, hyI⟩) hbe hgI]
    at hx
  have hK : ∀ K : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))),
      Surjective ((mvfderiv ((𝓡∂ (d + 1)).prod 𝓘(ℝ, (α : I) → Obstruction α.val))
        (fun q ↦ (e ⟨q.1, thickenedSection s I q⟩).2) (b, Finset.restrict₂ h v)) ∘L
          (K.prod (⊤ : Submodule ℝ ((α : I) → Obstruction α.val))).subtypeL) →
      Surjective (((mvfderiv ((𝓡∂ (d + 1)).prod 𝓘(ℝ, (α : J) → Obstruction α.val))
        (fun q ↦ (e ⟨q.1, thickenedSection s J q⟩).2) (b, v) :
          (EuclideanSpace ℝ (Fin (d + 1)) × ((α : J) → Obstruction α.val)) →L[ℝ] F).prod
            (TauCeti.ImplicitAtlas.ThickeningData.sdiffL I J)) ∘L
          (K.prod (⊤ : Submodule ℝ ((α : J) → Obstruction α.val))).subtypeL) := by
    intro K hK
    refine TauCeti.ImplicitAtlas.ThickeningData.surjective_prod_sdiffL_comp_subtypeL _ K
      fun w ↦ ?_
    obtain ⟨t, ht⟩ := hK w
    -- The derivatives are typed on tangent spaces, so `comp_apply` does not rewrite the
    -- composites; they unfold to the values compared by `hrel`.
    exact ⟨t, (hrel t.val).symm.trans ht⟩
  refine ⟨fun w ↦ ?_, fun hb ↦ ?_⟩
  · have htop : Surjective ((mvfderiv ((𝓡∂ (d + 1)).prod 𝓘(ℝ, (α : I) → Obstruction α.val))
        (fun q ↦ (e ⟨q.1, thickenedSection s I q⟩).2) (b, Finset.restrict₂ h v)) ∘L
          ((⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))).prod
            (⊤ : Submodule ℝ ((α : I) → Obstruction α.val))).subtypeL) := fun w ↦ by
      obtain ⟨t, ht⟩ := hx.1 w
      exact ⟨⟨t, Submodule.mem_prod.2 ⟨Submodule.mem_top, Submodule.mem_top⟩⟩, ht⟩
    obtain ⟨t, ht⟩ := hK ⊤ htop w
    exact ⟨t.val, ht⟩
  · have hker : ((EuclideanSpace.proj (0 : Fin (d + 1))).comp
        (ContinuousLinearMap.fst ℝ _ ((α : J) → Obstruction α.val))).ker =
        (TauCeti.euclideanHalfSpaceBoundary d).prod ⊤ := by
      ext p
      simp [TauCeti.mem_euclideanHalfSpaceBoundary]
    have hbd := hx.2 hb
    rw [TauCeti.boundaryTangentSpace_eq_euclideanHalfSpaceBoundary] at hbd
    rw [hker]
    exact hK _ hbd

end SectionThickeningIndex

end SymplecticGeometry
