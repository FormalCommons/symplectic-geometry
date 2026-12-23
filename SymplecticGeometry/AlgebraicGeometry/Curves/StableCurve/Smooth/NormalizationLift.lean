/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.NodeChart.Family
public import TauCeti.LinearAlgebra.Complex.LinearPart
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.Quadruple.AffineChart
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Sigma
import TauCeti.Geometry.Manifold.ContMDiff.Sigma
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# The normalization of a stable tree, lifted into the smooth locus of the universal curve

For a stable tree of spheres `C`, the homeomorphism `fiberHomeomorph hC` identifies the glued
curve of `C` with the fibre of `proj : Moduli (Option L) → Moduli L` over the point of `C`, and it
sends the points off the nodes into the smooth locus `curveSmoothLocus L`
(`coe_fiberHomeomorph_mem_nodeLocus_iff`). This file defines the map
`normalizationLift hC` from the normalization `Σ v : C.V, OnePoint ℂ` of `C` to
`curveSmoothLocus L` which, off the flag points, is the quotient map followed by
`fiberHomeomorph hC`, and proves that it is smooth there, with a differential that is vertical
and complex linear for the complex structure `curveSmoothLocusVerticalStructure` of the fibres.

The proof is a computation in the product chart of `Smooth/UniversalCurve.lean` at the image
`y` of a point `⟨v, x₀⟩` that is not a flag point. The base coordinate of the image of `⟨v, x⟩`
is constant, since the whole fibre lies over the point of `C`. Near `x₀` the image stays in the
source of the chart of `y`, whose triple of labels `t` projects onto `v` at three distinct points
`a`, `b`, `c` (`TreeCurve.injective_pointToward_of_mem_fibreCoordChart_source`), and its fibre
coordinate is the affine reading of the cross ratio of `a`, `b`, `c` and `x`
(`crossRatios_addMark_snocNone`, `pointTowardPoint_mk_self`): a Möbius map of `x`. This map is
holomorphic (`OnePoint.contMDiffAt_affineChart_crossRatio` over `ℂ`), so its real differential
commutes with multiplication by `i` (`MDifferentiableAt.mfderiv_modelWithCornersSelf_smul`). Read
in the chart at `y`, the differential of the lift is therefore `w ↦ (0, φ' w)` with `φ'` complex
linear, which is a vertical vector on which the structure of the fibre is multiplication by `i`
in the second component (`curveSmoothLocusVerticalStructure_apply`).

The statements use the model `EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))` of `Moduli L`
from `Smooth/Moduli.lean`.

## Main definitions

* `SymplecticGeometry.StableCurve.normalizationLift`: the map from the normalization of a stable
  tree to the smooth locus of the universal curve.

## Main results

* `SymplecticGeometry.StableCurve.coe_normalizationLift`: off the flag points, the lift is the
  quotient map followed by `fiberHomeomorph`.
* `SymplecticGeometry.StableCurve.contMDiffAt_normalizationLift`: the lift is smooth at every
  point that is not a flag point.
* `SymplecticGeometry.StableCurve.mfderiv_normalizationLift_mem_verticalSpace` and
  `SymplecticGeometry.StableCurve.isComplexLinear_mfderiv_normalizationLift`: its differential
  there takes values in the vertical space of `nodalCurveFamily L` and is complex linear from
  multiplication by `i` to the complex structure of the fibre.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D, for the description of the space of stable curves by cross ratios.
-/

public section

open Set Filter Topology

namespace SymplecticGeometry.StableCurve

open TauCeti NodalGluing TreeCurve
open scoped Manifold ContDiff Moduli

variable {L : Type*} [Fintype L] [DecidableEq L] {C : TreeCurve L}

open scoped Classical in
/-- **The normalization of a stable tree, lifted into the smooth locus of the universal curve.**
For a stable tree of spheres `C`, the map from its normalization `Σ v : C.V, OnePoint ℂ` to
`curveSmoothLocus L` that sends a point `z` to the image under `fiberHomeomorph hC` of its class
in the glued curve, which lies off the node locus when `z` is not a flag point
(`coe_normalizationLift`). At a flag point, whose image is a node, it takes an arbitrary value of
the smooth locus. -/
noncomputable def normalizationLift (hC : C.IsStable) (z : Σ _ : C.V, OnePoint ℂ) :
    curveSmoothLocus L :=
  haveI : Nonempty L := Fintype.card_pos_iff.1 (by have := C.three_le_card_of_isStable hC; omega)
  if h : (fiberHomeomorph hC (Quotient.mk _ z) : Moduli (Option L)) ∈ nodeLocus L then
    markSectionSmoothLocus (Classical.arbitrary L) (C.toModuli hC)
  else ⟨_, h⟩

/-- Off the flag points, the lift of the normalization is the quotient map followed by
`fiberHomeomorph`. -/
theorem coe_normalizationLift (hC : C.IsStable) {z : Σ _ : C.V, OnePoint ℂ}
    (hz : z ∉ flagPointSet C.data) :
    (normalizationLift hC z : Moduli (Option L)) = fiberHomeomorph hC (Quotient.mk _ z) := by
  have h := (coe_fiberHomeomorph_mem_nodeLocus_iff hC _).not.2 (mk_mem_nodeSet_iff.not.2 hz)
  simp [normalizationLift, h]

/-- Near a point that is not a flag point, the points are not flag points either, and there the
lift of the normalization is the quotient map followed by `fiberHomeomorph`. -/
theorem eventually_coe_normalizationLift (hC : C.IsStable) {z₀ : Σ _ : C.V, OnePoint ℂ}
    (hz₀ : z₀ ∉ flagPointSet C.data) :
    ∀ᶠ z in 𝓝 z₀, z ∉ flagPointSet C.data ∧
      (normalizationLift hC z : Moduli (Option L)) = fiberHomeomorph hC (Quotient.mk _ z) := by
  filter_upwards [(flagPointSet_finite (d := C.data)).isClosed.isOpen_compl.mem_nhds hz₀]
    with z hz
  exact ⟨hz, coe_normalizationLift hC hz⟩

/-- The lift of the normalization is continuous at every point that is not a flag point. -/
theorem continuousAt_normalizationLift (hC : C.IsStable) {z₀ : Σ _ : C.V, OnePoint ℂ}
    (hz₀ : z₀ ∉ flagPointSet C.data) : ContinuousAt (normalizationLift hC) z₀ := by
  refine IsInducing.subtypeVal.continuousAt_iff.2 ?_
  refine ContinuousAt.congr ?_ ((eventually_coe_normalizationLift hC hz₀).mono fun z hz ↦ hz.2.symm)
  exact (continuous_subtypeVal.comp
    ((fiberHomeomorph hC).continuous.comp continuous_quotient_mk')).continuousAt

/-- The lift of the normalization stays in the fibre over the point of `C`. -/
theorem proj_normalizationLift (hC : C.IsStable) {z : Σ _ : C.V, OnePoint ℂ}
    (hz : z ∉ flagPointSet C.data) :
    proj (C.three_le_card_of_isStable hC) (normalizationLift hC z) = C.toModuli hC := by
  rw [coe_normalizationLift hC hz, proj_fiberHomeomorph]

/-- **The fibre coordinate of the lift is a Möbius map.** Let `⟨v, x₀⟩` be a point of the
normalization of a stable tree that is not a flag point, whose lift lies in the source of
`fibreCoordChart` for a triple `t`. Then the marks of `t` project onto `v` at pairwise distinct
points, and for `x` near `x₀` the lift of `⟨v, x⟩` stays in that source, with fibre coordinate the
cross ratio of these three points and `x`. -/
theorem eventually_snd_fibreCoordChart_normalizationLift (hC : C.IsStable) {t : Fin 3 ↪ L}
    {v : C.V} {x₀ : OnePoint ℂ} (hz₀ : (⟨v, x₀⟩ : Σ _ : C.V, OnePoint ℂ) ∉ flagPointSet C.data)
    (hs : (normalizationLift hC ⟨v, x₀⟩ : Moduli (Option L)) ∈
      (fibreCoordChart (C.three_le_card_of_isStable hC) t).source) :
    (Function.Injective fun k ↦ C.pointToward v (t k)) ∧
      ∀ᶠ x in 𝓝 x₀, (⟨v, x⟩ : Σ _ : C.V, OnePoint ℂ) ∉ flagPointSet C.data ∧
        (normalizationLift hC ⟨v, x⟩ : Moduli (Option L)) ∈
          (fibreCoordChart (C.three_le_card_of_isStable hC) t).source ∧
        ((fibreCoordChart (C.three_le_card_of_isStable hC) t
          (normalizationLift hC ⟨v, x⟩)).2 : OnePoint ℂ) =
          OnePoint.crossRatio (C.pointToward v (t 0)) (C.pointToward v (t 1))
            (C.pointToward v (t 2)) x := by
  have hinj : Function.Injective fun k ↦ C.pointToward v (t k) := by
    rw [coe_normalizationLift hC hz₀, fiberHomeomorph_apply, coe_toFiber] at hs
    exact TreeCurve.injective_pointToward_of_mem_fibreCoordChart_source _ t hC hz₀ hs
  have hc : ContinuousAt (fun x : OnePoint ℂ ↦ normalizationLift hC ⟨v, x⟩) x₀ :=
    (continuousAt_normalizationLift hC hz₀).comp continuous_sigmaMk.continuousAt
  refine ⟨hinj, ?_⟩
  filter_upwards [continuous_sigmaMk.continuousAt.preimage_mem_nhds
      (eventually_coe_normalizationLift hC hz₀),
    hc.preimage_mem_nhds ((isOpen_setOf_mem_fibreCoordChart_source _ t).mem_nhds hs)]
    with x ⟨hx, hxe⟩ hxs
  refine ⟨hx, hxs, ?_⟩
  rw [coe_snd_fibreCoordChart _ t hxs, hxe, fiberHomeomorph_apply, coe_toFiber, coe_toModuli,
    C.crossRatios_addMark_snocNone _ hinj, TreeCurve.pointTowardPoint_mk_self]

variable [hL : Fact (3 ≤ Fintype.card L)]

/-- **The fibre coordinate of the lift near a point.** For a point `⟨v, x₀⟩` of the normalization
of a stable tree `C`, the map that sends `x` to the fibre coordinate of the lift of `⟨v, x⟩` in
the product chart at the lift of `⟨v, x₀⟩`: the second component of `fibreCoordChart` for the
triple of labels of that chart. When `⟨v, x₀⟩` is not a flag point, it is, near `x₀`, the affine
reading of a Möbius map of `x` (`exists_eventually_normalizationLiftFibreCoord_eq`). -/
noncomputable def normalizationLiftFibreCoord (hC : C.IsStable) (v : C.V) (x₀ : OnePoint ℂ)
    (x : OnePoint ℂ) : ℂ :=
  (fibreCoordChart hL.out (curveSmoothLocusTriple (normalizationLift hC ⟨v, x₀⟩))
    (normalizationLift hC ⟨v, x⟩)).2

/-- The definition of `normalizationLiftFibreCoord`. -/
theorem normalizationLiftFibreCoord_def (hC : C.IsStable) (v : C.V) (x₀ x : OnePoint ℂ) :
    normalizationLiftFibreCoord hC v x₀ x =
      (fibreCoordChart hL.out (curveSmoothLocusTriple (normalizationLift hC ⟨v, x₀⟩))
        (normalizationLift hC ⟨v, x⟩)).2 :=
  (rfl)

/-- Near `x₀`, the fibre coordinate of the lift is the affine reading of a finite cross ratio
of `x` with three fixed points. -/
theorem exists_eventually_normalizationLiftFibreCoord_eq (hC : C.IsStable) {v : C.V}
    {x₀ : OnePoint ℂ}
    (hz₀ : (⟨v, x₀⟩ : Σ _ : C.V, OnePoint ℂ) ∉ flagPointSet C.data) :
    ∃ a b c : OnePoint ℂ, OnePoint.crossRatio a b c x₀ ≠ OnePoint.infty ∧
      ∀ᶠ x in 𝓝 x₀, (⟨v, x⟩ : Σ _ : C.V, OnePoint ℂ) ∉ flagPointSet C.data ∧
        (normalizationLift hC ⟨v, x⟩ : Moduli (Option L)) ∈ (fibreCoordChart hL.out
          (curveSmoothLocusTriple (normalizationLift hC ⟨v, x₀⟩))).source ∧
        normalizationLiftFibreCoord hC v x₀ x =
          OnePoint.affineChart (OnePoint.crossRatio a b c x) := by
  set t := curveSmoothLocusTriple (normalizationLift hC ⟨v, x₀⟩)
  obtain ⟨-, h⟩ := eventually_snd_fibreCoordChart_normalizationLift hC hz₀
    (mem_fibreCoordChart_curveSmoothLocusTriple_source _)
  refine ⟨C.pointToward v (t 0), C.pointToward v (t 1), C.pointToward v (t 2), ?_,
    h.mono fun x hx ↦ ⟨hx.1, hx.2.1, ?_⟩⟩
  · rw [← h.self_of_nhds.2.2]
    exact OnePoint.coe_ne_infty _
  · rw [normalizationLiftFibreCoord_def, ← hx.2.2, OnePoint.affineChart_coe]

/-- The fibre coordinate of the lift is holomorphic at `x₀`. -/
theorem mdifferentiableAt_normalizationLiftFibreCoord (hC : C.IsStable) {v : C.V} {x₀ : OnePoint ℂ}
    (hz₀ : (⟨v, x₀⟩ : Σ _ : C.V, OnePoint ℂ) ∉ flagPointSet C.data) :
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (normalizationLiftFibreCoord hC v x₀) x₀ := by
  obtain ⟨a, b, c, hfin, h⟩ := exists_eventually_normalizationLiftFibreCoord_eq hC hz₀
  refine ((OnePoint.contMDiffAt_affineChart_crossRatio (n := 1) hfin contMDiffAt_const
    contMDiffAt_const contMDiffAt_const contMDiffAt_id).congr_of_eventuallyEq
      (h.mono fun x hx ↦ hx.2.2)).mdifferentiableAt one_ne_zero

/-- The fibre coordinate of the lift is smooth at `x₀` for the real structures. -/
theorem contMDiffAt_normalizationLiftFibreCoord (hC : C.IsStable) {v : C.V} {x₀ : OnePoint ℂ}
    (hz₀ : (⟨v, x₀⟩ : Σ _ : C.V, OnePoint ℂ) ∉ flagPointSet C.data) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (normalizationLiftFibreCoord hC v x₀) x₀ := by
  obtain ⟨a, b, c, hfin, h⟩ := exists_eventually_normalizationLiftFibreCoord_eq hC hz₀
  exact (OnePoint.contMDiffAt_affineChart_crossRatio hfin contMDiffAt_const
    contMDiffAt_const contMDiffAt_const contMDiffAt_id).congr_of_eventuallyEq
      (h.mono fun x hx ↦ hx.2.2)

/-- **The lift of the normalization is smooth off the flag points.** For a stable tree `C`, the
map `normalizationLift hC` from the normalization of `C` to the smooth locus of the universal
curve is smooth at every point that is not a flag point. -/
theorem contMDiffAt_normalizationLift (hC : C.IsStable) {z : Σ _ : C.V, OnePoint ℂ}
    (hz : z ∉ flagPointSet C.data) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ)) ∞
      (normalizationLift hC) z := by
  obtain ⟨v, x₀⟩ := z
  obtain ⟨a, b, c, -, h⟩ := exists_eventually_normalizationLiftFibreCoord_eq hC hz
  rw [contMDiffAt_sigma_iff, ← contMDiffWithinAt_univ]
  refine contMDiffWithinAt_curveSmoothLocus_of_fibreCoordChart (n := ⊤) ?_ ?_ ?_
  · rw [nhdsWithin_univ]
    exact h.mono fun x hx ↦ hx.2.1
  · refine (contMDiffWithinAt_const (c := C.toModuli hC)).congr_of_eventuallyEq ?_
      (proj_normalizationLift hC hz)
    rw [nhdsWithin_univ]
    exact h.mono fun x hx ↦ proj_normalizationLift hC hx.1
  · exact (contMDiffAt_normalizationLiftFibreCoord hC hz).contMDiffWithinAt

/-- The differential of the lift of the normalization at a point `⟨v, x₀⟩` that is not a flag
point, read in the product chart at its image: it is zero on the base and the differential of the
fibre coordinate on the fibre. -/
theorem mfderiv_normalizationLift_eq (hC : C.IsStable) {v : C.V} {x₀ : OnePoint ℂ}
    (hz : (⟨v, x₀⟩ : Σ _ : C.V, OnePoint ℂ) ∉ flagPointSet C.data) :
    mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ))
      (normalizationLift hC) ⟨v, x₀⟩ =
      (0 : ℂ →L[ℝ] EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (normalizationLiftFibreCoord hC v x₀) x₀) := by
  set I := (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))).prod 𝓘(ℝ, ℂ)
  set y := normalizationLift hC ⟨v, x₀⟩
  set g : OnePoint ℂ → curveSmoothLocus L := fun x ↦ normalizationLift hC ⟨v, x⟩
  obtain ⟨a, b, c, -, h⟩ := exists_eventually_normalizationLiftFibreCoord_eq hC hz
  have hg : MDifferentiableAt 𝓘(ℝ, ℂ) I g x₀ :=
    (contMDiffAt_sigma_iff.1 (contMDiffAt_normalizationLift hC hz)).mdifferentiableAt
      (by simp)
  -- In the chart at `y`, `g` has constant base coordinate and fibre coordinate
  -- `normalizationLiftFibreCoord`.
  have heq : (extChartAt I y ∘ g) =ᶠ[𝓝 x₀] fun x ↦
      (chartAt (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) (proj hL.out y)
        (C.toModuli hC), normalizationLiftFibreCoord hC v x₀ x) := by
    filter_upwards [h] with x hx
    rw [Function.comp_apply, extChartAt_curveSmoothLocus_apply, curveSmoothLocusChart_apply]
    exact Prod.ext (congrArg
      (chartAt (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) (proj hL.out y))
      (proj_normalizationLift hC hx.1)) (normalizationLiftFibreCoord_def hC v x₀ x).symm
  have h1 := (hasMFDerivAt_extChartAt_self (I := I) y).comp x₀ hg.hasMFDerivAt
  have h2 := ((hasMFDerivAt_const (I := 𝓘(ℝ, ℂ))
    (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))))
    (chartAt (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) (proj hL.out y)
      (C.toModuli hC)) x₀).prodMk
    ((contMDiffAt_normalizationLiftFibreCoord hC hz).mdifferentiableAt (by simp)).hasMFDerivAt)
  have hu := hasMFDerivAt_unique h1 (h2.congr_of_eventuallyEq heq)
  rw [mfderiv_sigma]
  -- `ContinuousLinearMap.id` and `tangentSpaceCast` act as the identity of the model space.
  exact ContinuousLinearMap.ext fun w ↦ congr($hu w)

/-- **The differential of the lift of the normalization is vertical.** At a point that is not a
flag point, the differential of `normalizationLift hC` takes values in the vertical space of the
universal curve, the kernel of the differential of the projection. -/
theorem mfderiv_normalizationLift_mem_verticalSpace (hC : C.IsStable)
    {z : Σ _ : C.V, OnePoint ℂ} (hz : z ∉ flagPointSet C.data) (w : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ))
      (normalizationLift hC) z w ∈ (nodalCurveFamily L).verticalSpace (normalizationLift hC z) := by
  obtain ⟨v, x₀⟩ := z
  rw [nodalCurveFamily_verticalSpace, mem_ker_mfderiv_proj_curveSmoothLocus_iff,
    mfderiv_normalizationLift_eq hC hz]
  rfl

/-- **The differential of the lift of the normalization is complex linear.** At a point `z` that
is not a flag point, the differential of `normalizationLift hC`, as a map to the vertical space of
the universal curve, is complex linear from multiplication by `i` on the tangent space `ℂ` of the
normalization to the complex structure of the fibre (`curveSmoothLocusVerticalStructure`). -/
theorem isComplexLinear_mfderiv_normalizationLift (hC : C.IsStable)
    {z : Σ _ : C.V, OnePoint ℂ} (hz : z ∉ flagPointSet C.data) :
    IsComplexLinear (DistribSMul.toLinearMap ℝ ℂ Complex.I)
      ((nodalCurveFamily L).verticalStructure (normalizationLift hC z)).toLinearMap
      (LinearMap.codRestrict _
        (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ))
          (normalizationLift hC) z : TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] _)
        (mfderiv_normalizationLift_mem_verticalSpace hC hz)) := by
  obtain ⟨v, x₀⟩ := z
  refine isComplexLinear_of_apply fun w ↦ Subtype.ext ?_
  rw [nodalCurveFamily_verticalStructure_apply, curveSmoothLocusVerticalStructure_apply]
  have hs := (mdifferentiableAt_normalizationLiftFibreCoord hC hz).mfderiv_modelWithCornersSelf_smul
    ℝ Complex.I w
  -- The coercions of `codRestrict` and of `DistribSMul.toLinearMap` unfold to the differential
  -- and to multiplication by `i`, and the tangent spaces to `ℂ` and to the model space.
  change mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ))
      (normalizationLift hC) ⟨v, x₀⟩ (Complex.I • w) =
    ((0 : EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))), Complex.I *
      (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ))
        (normalizationLift hC) ⟨v, x₀⟩ w :
          EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) × ℂ).2)
  rw [mfderiv_normalizationLift_eq hC hz]
  have h0 : (0 : ℂ →L[ℝ] EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) (Complex.I • w) = 0 :=
    zero_apply _
  exact Prod.ext h0 hs

end SymplecticGeometry.StableCurve

end
