/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.UniversalCurve.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Geometry.Symplectic.AlmostComplex
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.Quadruple.AffineChart
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Chart
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Tangent.Coordinates
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# The complex structure of the fibres of the universal curve off the nodes

This file gives the complex structure of the fibres of the universal curve on its smooth locus
`curveSmoothLocus L` (`Smooth/UniversalCurve/Basic.lean`). In the product chart at a point `y` and
the chart of `Moduli L` at `proj y`, the projection is the first projection, so its differential at
`y` is the first projection (`mfderiv_proj_curveSmoothLocus`) and the vertical tangent vectors at
`y` are the vectors `(0, w)`. The structure `curveSmoothLocusVerticalStructure y` is multiplication
by `i` on `w`. For a fixed base point, a change of product chart is a cross ratio in the fibre
coordinate (`curveSmoothLocusChart_symm_trans_apply`, from the same formula for the charts with
values in `Moduli L × ℂ`), which is holomorphic, so its differential sends `(0, w)` to `(0, c * w)`
for a complex number `c` (`exists_tangentCoordChange_curveSmoothLocus_zero_prod`). Hence, near a
point `y₀`, the structure is the restriction of the endomorphism field whose reading in the
trivialization of the endomorphism bundle at `y₀` is the constant map that is zero on the base and
multiplication by `i` on the fibre. That field is smooth by Tau Ceti's
`Bundle.Trivialization.contMDiffOn_section_symmL`, and at a point `y` it is that map conjugated by
the tangent coordinate changes between the charts at `y` and at `y₀`
(`symmL_hom_trivializationAt_tangentSpace_apply`). The structure and this property are the data
`verticalStructure` and `exists_contMDiffOn_restrict` of a family of nodal curves
(`SymplecticGeometry.NodalCurveFamily`).

Along the fibre through a point `y`, read in the product chart at `y`, the base point is fixed and
the fibre coordinate of any triple `t` with `y` in its source is a Möbius map of the fibre
coordinate of the chart, with coefficients the normalized coordinates of the base point
(`eventually_proj_extChartAt_symm_eq_and_apply_snocNone_eq_crossRatio`). This is how holomorphy
along the fibres is read off for functions built from fibre coordinates.

## Main definitions

* `SymplecticGeometry.StableCurve.curveSmoothLocusVerticalStructure y`: the complex structure of
  the fibre on the vertical tangent space at a point `y` of the smooth locus.

## Main results

* `SymplecticGeometry.StableCurve.exists_tangentCoordChange_curveSmoothLocus_zero_prod`: the
  changes of product chart are complex linear on the vertical vectors.
* `SymplecticGeometry.StableCurve.mem_ker_mfderiv_proj_curveSmoothLocus_iff`: the vertical tangent
  vectors at `y` are those with vanishing first component in the product chart at `y`.
* `SymplecticGeometry.StableCurve.exists_contMDiffOn_restrict_curveSmoothLocusVerticalStructure`:
  near each point, the complex structures of the fibres are the restrictions of a smooth
  endomorphism field of the tangent bundle.
* `eventually_proj_extChartAt_symm_eq_and_apply_snocNone_eq_crossRatio`, in the namespace
  `SymplecticGeometry.StableCurve`: along the fibre through `y`, read in the product chart at
  `y`, the value at the quadruple of any triple is a finite cross ratio of the fibre coordinate
  of the chart.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D, for the description of the space of stable curves by cross ratios.
-/

public section

open Set Filter Topology

namespace SymplecticGeometry.StableCurve

open TauCeti NodalGluing Manifold Bundle

variable {L : Type*} [Fintype L]

open scoped Manifold ContDiff Moduli

variable [hL : Fact (3 ≤ Fintype.card L)]

/-! ### The complex structure of the fibres -/

/-- A point `q` of the source of the transition map from the product chart at `x` to the product
chart at `x'`, with its first coordinate carried back to `Moduli L` by the chart at `proj x`, is
in the source of the transition map from the chart at `x` with values in `Moduli L × ℂ` to the
one at `x'`. -/
theorem mem_curveSmoothLocusFibreChart_symm_trans_source {x x' : curveSmoothLocus L}
    {q : ModelProd (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) ℂ}
    (hq : q ∈ ((curveSmoothLocusChart x).symm ≫ₕ curveSmoothLocusChart x').source) :
    ((chartAt (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) (proj hL.out x)).symm q.1, q.2) ∈
      ((curveSmoothLocusFibreChart x).symm ≫ₕ curveSmoothLocusFibreChart x').source := by
  rw [OpenPartialHomeomorph.trans_source, Set.mem_inter_iff, Set.mem_preimage,
    OpenPartialHomeomorph.symm_source, curveSmoothLocusChart_target,
    curveSmoothLocusChart_symm_apply, curveSmoothLocusChart_source] at hq
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    curveSmoothLocusFibreChart_source]
  exact ⟨hq.1.2, hq.2.1⟩

/-- **The transition maps of the product charts.** On the source of the transition map from the
product chart at `x` to the product chart at `x'`, the first coordinate is the change of chart of
`Moduli L`, and the second is the change of fibre coordinate of
`curveSmoothLocusFibreChart_symm_trans_apply` at the base point. -/
theorem curveSmoothLocusChart_symm_trans_apply {x x' : curveSmoothLocus L}
    {q : ModelProd (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) ℂ}
    (hq : q ∈ ((curveSmoothLocusChart x).symm ≫ₕ curveSmoothLocusChart x').source) :
    ((curveSmoothLocusChart x).symm ≫ₕ curveSmoothLocusChart x') q =
      (chartAt (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) (proj hL.out x')
        ((chartAt (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) (proj hL.out x)).symm q.1),
        OnePoint.affineChart (OnePoint.crossRatio
          (normalizedCoords ((chartAt (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))
            (proj hL.out x)).symm q.1) (curveSmoothLocusTriple x) (curveSmoothLocusTriple x' 0))
          (normalizedCoords ((chartAt (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))
            (proj hL.out x)).symm q.1) (curveSmoothLocusTriple x) (curveSmoothLocusTriple x' 1))
          (normalizedCoords ((chartAt (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))
            (proj hL.out x)).symm q.1) (curveSmoothLocusTriple x) (curveSmoothLocusTriple x' 2))
          q.2)) := by
  have h := curveSmoothLocusFibreChart_symm_trans_apply
    (mem_curveSmoothLocusFibreChart_symm_trans_source hq)
  rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, curveSmoothLocusFibreChart_apply] at h
  rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, curveSmoothLocusChart_symm_apply,
    curveSmoothLocusChart_apply,
    ← fst_fibreCoordChart hL.out (curveSmoothLocusTriple x') ((curveSmoothLocusFibreChart x).symm
      ((chartAt (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) (proj hL.out x)).symm q.1, q.2) :
        Moduli (Option L)), h]

/-- **The changes of product chart preserve the vertical vectors, complex linearly.** At a point
`z` of the sources of the product charts at `x` and `x'`, the tangent coordinate change sends a
vector `(0, w)` to `(0, c * w)`, for a complex number `c` that does not depend on `w`. Indeed, the
first coordinate of the transition map depends only on the base coordinate, and for a fixed base
coordinate the second is a cross ratio of the fibre coordinate
(`curveSmoothLocusChart_symm_trans_apply`), which is holomorphic
(`OnePoint.differentiableAt_affineChart_crossRatio`). -/
theorem exists_tangentCoordChange_curveSmoothLocus_zero_prod {x x' z : curveSmoothLocus L}
    (hz : z ∈ (chartAt (ModelProd (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) ℂ) x).source ∩
      (chartAt (ModelProd (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) ℂ) x').source) :
    ∃ c : ℂ, ∀ w : ℂ, tangentCoordChange
      (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ)) x x' z (0, w) =
        (0, c * w) := by
  set T := (curveSmoothLocusChart x).symm ≫ₕ curveSmoothLocusChart x'
  set p := curveSmoothLocusChart x z
  set ψ := chartAt (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) (proj hL.out x)
  -- The transition map, as a map of the normed space `E × ℂ`, has derivative the tangent
  -- coordinate change at `p`.
  let f : EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) × ℂ →
      EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) × ℂ := fun q ↦ T q
  have hf : HasFDerivAt f (tangentCoordChange
      (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ)) x x' z) p := by
    have := hasFDerivWithinAt_tangentCoordChange
      (I := (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ)))
      (by simpa only [extChartAt_source] using hz)
    rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at this
    convert this using 1 <;>
      simp only [f, T, p, extChartAt_coe, extChartAt_coe_symm, modelWithCorners_prod_coe,
        modelWithCorners_prod_coe_symm, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        Prod.map_id, Function.id_comp, Function.comp_id, chartAt_curveSmoothLocus,
        OpenPartialHomeomorph.coe_trans]
  have hpT : p ∈ T.source := by
    simp only [T, p, mfld_simps]
    rw [chartAt_curveSmoothLocus, chartAt_curveSmoothLocus] at hz
    exact ⟨(curveSmoothLocusChart x).map_source hz.1, by
      rw [(curveSmoothLocusChart x).left_inv hz.1]; exact hz.2⟩
  -- Over the base point of `p`, the transition map is a cross ratio in the fibre coordinate.
  let m : ℂ → ℂ := fun ζ ↦ OnePoint.affineChart (OnePoint.crossRatio
    (normalizedCoords (ψ.symm p.1) (curveSmoothLocusTriple x) (curveSmoothLocusTriple x' 0))
    (normalizedCoords (ψ.symm p.1) (curveSmoothLocusTriple x) (curveSmoothLocusTriple x' 1))
    (normalizedCoords (ψ.symm p.1) (curveSmoothLocusTriple x) (curveSmoothLocusTriple x' 2)) ζ)
  have hm : HasDerivAt m (deriv m p.2) p.2 :=
    (OnePoint.differentiableAt_affineChart_crossRatio
      (crossRatio_normalizedCoords_curveSmoothLocusTriple_ne_infty
        (mem_curveSmoothLocusFibreChart_symm_trans_source hpT))).hasDerivAt
  have hcont : Continuous fun ζ : ℂ ↦
      ((p.1, ζ) : ModelProd (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) ℂ) :=
    continuous_const.prodMk continuous_id
  have heq : (fun ζ ↦ f (p.1, ζ)) =ᶠ[𝓝 p.2] fun ζ ↦ ((T p).1, m ζ) := by
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (T.open_source.mem_nhds hpT)] with ζ hζ
    simp only [f]
    rw [curveSmoothLocusChart_symm_trans_apply (q := (p.1, ζ)) hζ,
      curveSmoothLocusChart_symm_trans_apply hpT]
  -- Compare the two derivatives of `ζ ↦ f (p.1, ζ)` at `p.2`.
  have h1 := hf.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ)
    (p.1 : EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) p.2)
  have h2 := ((hasFDerivAt_const ((T p).1 : EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))
    p.2).prodMk (hm.hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq heq
  refine ⟨deriv m p.2, fun w ↦ ?_⟩
  simpa [mul_comm] using congrArg (· w) (h1.unique h2)

/-- The differential of the projection on the smooth locus, read in the product chart at `y` and
the chart of `Moduli L` at `proj y`, is the first projection. -/
theorem mfderiv_proj_curveSmoothLocus (y : curveSmoothLocus L) :
    mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))
      (proj hL.out ∘ ((↑) : curveSmoothLocus L → Moduli (Option L))) y =
      ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) ℂ := by
  refine (ContinuousAt.hasMFDerivAt_of_writtenInExtChartAt_eventuallyEq
    ((continuous_proj hL.out).comp continuous_subtypeVal).continuousAt _ ?_).mfderiv
  refine Filter.EventuallyEq.filter_mono ?_ nhdsWithin_le_nhds
  filter_upwards [extChartAt_target_mem_nhds y] with p hp
  simp only [writtenInExtChartAt, mfld_simps] at hp ⊢
  exact chartAt_proj_curveSmoothLocusChart_symm y hp

/-- **The vertical tangent vectors of the smooth locus.** A tangent vector at `y` is in the
kernel of the differential of the projection exactly when its first component in the product
chart at `y` vanishes. -/
theorem mem_ker_mfderiv_proj_curveSmoothLocus_iff {y : curveSmoothLocus L}
    {v : TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ)) y} :
    v ∈ (mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))
      (proj hL.out ∘ ((↑) : curveSmoothLocus L → Moduli (Option L))) y).ker ↔
      (v : EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) × ℂ).1 = 0 := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, mfderiv_proj_curveSmoothLocus]
  -- The left side compares with the zero of the tangent space of `Moduli L`, the right side with
  -- the zero of the model space; the two agree by definition.
  exact Iff.rfl

omit hL in
/-- The endomorphism of `E × ℂ` that is zero on `E` and multiplication by `i` on `ℂ`. -/
private noncomputable def fibreMulI :
    (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) × ℂ) →L[ℝ]
      (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) × ℂ) :=
  (0 : EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) →L[ℝ] _).prodMap
    (Complex.I • ContinuousLinearMap.id ℝ ℂ)

omit hL in
private theorem fibreMulI_apply (v : EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) × ℂ) :
    fibreMulI v = ((0 : EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))), Complex.I * v.2) :=
  (rfl)

/-- **The complex structure of the fibres of the universal curve off the nodes.** At a point `y`
of the smooth locus, the vertical tangent space, the kernel of the differential of the
projection, is the space of the vectors `(0, w)` of the product chart at `y`
(`mem_ker_mfderiv_proj_curveSmoothLocus_iff`), and the structure is multiplication by `i` on `w`
(`curveSmoothLocusVerticalStructure_apply`). Every product chart around `y` gives the same
structure, since the changes of product chart are complex linear on the vertical vectors
(`exists_tangentCoordChange_curveSmoothLocus_zero_prod`). -/
noncomputable def curveSmoothLocusVerticalStructure (y : curveSmoothLocus L) :
    AlmostComplexStructure (mfderiv
      (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))
      (proj hL.out ∘ ((↑) : curveSmoothLocus L → Moduli (Option L))) y).ker where
  toLinearMap := (fibreMulI (L := L)).toLinearMap.restrict fun v _ ↦
    mem_ker_mfderiv_proj_curveSmoothLocus_iff.2 (by
      rw [ContinuousLinearMap.coe_coe, fibreMulI_apply])
  square_neg := by
    ext ⟨v, hv⟩
    have h := mem_ker_mfderiv_proj_curveSmoothLocus_iff.1 hv
    simp only [LinearMap.neg_apply, LinearMap.id_apply, NegMemClass.coe_neg]
    refine (fibreMulI_apply _).trans (Prod.ext ?_ ?_)
    -- The negation of the tangent space is that of the model space only by definition.
    · change (0 : EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) = -v.1
      rw [h, neg_zero]
    · change Complex.I * (Complex.I * v.2) = -v.2
      rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]

/-- The complex structure of the fibre at a point `y` of the smooth locus sends a vertical
vector, read in the product chart at `y`, to `0` on the base and `i` times its fibre component
on the fibre. -/
theorem curveSmoothLocusVerticalStructure_apply (y : curveSmoothLocus L)
    (v : (mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))
      (proj hL.out ∘ ((↑) : curveSmoothLocus L → Moduli (Option L))) y).ker) :
    ((curveSmoothLocusVerticalStructure y v :
        TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ)) y) :
        EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) × ℂ) =
      ((0 : EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))), Complex.I *
        ((v : TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod
          𝓘(ℝ, ℂ)) y) : EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) × ℂ).2) :=
  fibreMulI_apply (L := L) v.val

/-- **The complex structures of the fibres vary smoothly.** Near each point `y₀` of the smooth
locus, they are the restrictions to the vertical tangent spaces of an endomorphism field of the
tangent bundle that is smooth there: on the source of the product chart at `y₀`, the field that
is zero on the base and multiplication by `i` on the fibre in that chart. In the trivialization
of the endomorphism bundle at `y₀` this field is constant. -/
theorem exists_contMDiffOn_restrict_curveSmoothLocusVerticalStructure (y₀ : curveSmoothLocus L) :
    ∃ U ∈ 𝓝 y₀, ∃ J : ∀ y : curveSmoothLocus L,
        TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ)) y →L[ℝ]
          TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ)) y,
      ContMDiffOn (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ))
        ((𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ)).prod
          𝓘(ℝ, (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) × ℂ) →L[ℝ]
            (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) × ℂ))) ∞
        (fun y ↦ TotalSpace.mk' ((EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) × ℂ) →L[ℝ]
            (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) × ℂ))
          (E := fun y : curveSmoothLocus L ↦
            TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ)) y
              →L[ℝ] TangentSpace
                (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ)) y)
          y (J y)) U ∧
      ∀ y ∈ U, ∀ v : (mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod
          𝓘(ℝ, ℂ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))
          (proj hL.out ∘ ((↑) : curveSmoothLocus L → Moduli (Option L))) y).ker,
        J y v = curveSmoothLocusVerticalStructure y v := by
  set I := (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ))
  set U := (chartAt (ModelProd (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) ℂ) y₀).source
  set Φ := trivializationAt ((EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) × ℂ) →L[ℝ]
    (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) × ℂ))
    (fun y : curveSmoothLocus L ↦ TangentSpace I y →L[ℝ] TangentSpace I y) y₀
  refine ⟨U, (chartAt _ y₀).open_source.mem_nhds (mem_chart_source _ y₀),
    fun y ↦ Φ.symmL ℝ y fibreMulI, ?_, ?_⟩
  · -- In the trivialization at `y₀`, the field is constantly `fibreMulI`.
    exact Φ.contMDiffOn_section_symmL (fun y hy ↦ by
      simpa only [Φ, hom_trivializationAt_baseSet, TangentBundle.trivializationAt_baseSet,
        inter_self] using hy) contMDiffOn_const
  · -- On a vertical vector, the change to the chart at `y₀` and back commutes with `fibreMulI`.
    intro y hy v
    obtain ⟨c, hc⟩ := exists_tangentCoordChange_curveSmoothLocus_zero_prod (x := y) (x' := y₀)
      ⟨mem_chart_source _ y, hy⟩
    have hy' : y ∈ (extChartAt I y).source ∩ (extChartAt I y₀).source ∩
        (extChartAt I y).source := by
      simp only [extChartAt_source]
      exact ⟨⟨mem_chart_source _ y, hy⟩, mem_chart_source _ y⟩
    have hv : (v.val : EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) × ℂ) =
        (0, (v.val : EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) × ℂ).2) :=
      Prod.ext (mem_ker_mfderiv_proj_curveSmoothLocus_iff.1 v.property) rfl
    have key : tangentCoordChange I y₀ y y (fibreMulI (tangentCoordChange I y y₀ y v.val)) =
        ((0 : EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))),
          Complex.I * (v.val : EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) × ℂ).2) := by
      rw [hv, hc, fibreMulI_apply, mul_left_comm, ← hc, tangentCoordChange_comp hy',
        tangentCoordChange_self hy'.2]
    exact (symmL_hom_trivializationAt_tangentSpace_apply I fibreMulI hy v.val).trans
      (key.trans (curveSmoothLocusVerticalStructure_apply y v).symm)

/-! ### The fibre through a point, in the product chart at that point -/

/-- **The fibre through a point, in the product chart at that point.** Let `p` be the image of a
point `y` of the smooth locus in the extended chart at `y`, and `t` a triple of labels such that
`y` lies in the source of `fibreCoordChart` for `t`. For `ζ` near `p.2`, the point with
coordinates `(p.1, ζ)` in that chart lies over `proj y`, and its value at the quadruple
`t.snocNone` is the cross ratio of `ζ` with the normalized coordinates of the marks of `t` on
`proj y` with respect to the marks of the triple of `y` (`coe_snd_fibreCoordChart_eq_crossRatio`),
and this value is finite. So along the fibre the fibre coordinate for `t` is a Möbius map of the
fibre coordinate of the chart. -/
theorem eventually_proj_extChartAt_symm_eq_and_apply_snocNone_eq_crossRatio
    (y : curveSmoothLocus L) {t : Fin 3 ↪ L}
    (ht : (y : Moduli (Option L)) ∈ (fibreCoordChart hL.out t).source) :
    ∀ᶠ ζ in 𝓝 (extChartAt (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ))
        y y).2,
      proj hL.out ((extChartAt (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod
        𝓘(ℝ, ℂ)) y).symm ((extChartAt (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod
          𝓘(ℝ, ℂ)) y y).1, ζ)) = proj hL.out y ∧
      (((extChartAt (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ))
        y).symm ((extChartAt (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod
          𝓘(ℝ, ℂ)) y y).1, ζ) : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ)
            t.snocNone =
        OnePoint.crossRatio
          (normalizedCoords (proj hL.out y) (curveSmoothLocusTriple y) (t 0))
          (normalizedCoords (proj hL.out y) (curveSmoothLocusTriple y) (t 1))
          (normalizedCoords (proj hL.out y) (curveSmoothLocusTriple y) (t 2)) ζ ∧
      (((extChartAt (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ))
        y).symm ((extChartAt (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod
          𝓘(ℝ, ℂ)) y y).1, ζ) : Moduli (Option L)) : (Fin 4 ↪ Option L) → OnePoint ℂ)
            t.snocNone ≠ OnePoint.infty := by
  set I := (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))).prod 𝓘(ℝ, ℂ)
  set e := extChartAt I y
  set p : EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) × ℂ := e y
  set ψ := chartAt (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) (proj hL.out y)
  have hp1 : p.1 = ψ (proj hL.out y) := by
    rw [show p = e y from rfl, extChartAt_curveSmoothLocus_apply, curveSmoothLocusChart_apply]
  have hpair : Continuous fun ζ : ℂ ↦
      ((p.1, ζ) : EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) × ℂ) :=
    continuous_const.prodMk continuous_id
  filter_upwards [hpair.continuousAt.preimage_mem_nhds (extChartAt_target_mem_nhds (I := I) y),
    (continuousAt_extChartAt_symm_slice (J := I) y).preimage_mem_nhds
      ((isOpen_setOf_mem_fibreCoordChart_source hL.out t).mem_nhds
        ((extChartAt_to_inv (I := I) y).symm ▸ ht))]
    with ζ hζ hζt
  have hsrc : e.symm (p.1, ζ) ∈ (curveSmoothLocusChart y).source := by
    have := e.map_target hζ
    rwa [extChartAt_source, chartAt_curveSmoothLocus] at this
  have hc : curveSmoothLocusChart y (e.symm (p.1, ζ)) = (p.1, ζ) := by
    rw [← extChartAt_curveSmoothLocus_apply]
    exact e.right_inv hζ
  rw [curveSmoothLocusChart_source] at hsrc
  rw [curveSmoothLocusChart_apply] at hc
  have hproj : proj hL.out (e.symm (p.1, ζ)) = proj hL.out y :=
    ψ.injOn hsrc.2 (mem_chart_source _ _) ((congrArg Prod.fst hc).trans hp1)
  refine ⟨hproj, ?_, ((mem_fibreCoordChart_source_iff _ t).1 hζt).2⟩
  have := coe_snd_fibreCoordChart_eq_crossRatio hL.out hsrc.1 hζt
  rw [hproj, congrArg Prod.snd hc] at this
  exact (coe_snd_fibreCoordChart hL.out t hζt).symm.trans this

end SymplecticGeometry.StableCurve

end
