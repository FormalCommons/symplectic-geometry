/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.NodeChart.Chart
public import SymplecticGeometry.Geometry.Symplectic.StableMap.NodalCurveFamily
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.FibreNodes

/-!
# The universal curve as a family of nodal curves

This file makes the universal curve `proj h : Moduli (Option L) → Moduli L` a family of nodal
curves over the manifold `Moduli L`, in the sense of `SymplecticGeometry.NodalCurveFamily`, with
smooth locus `curveSmoothLocus L`, the complement of the node locus, and inclusion `Subtype.val`.

The structure gathers what the earlier files prove of the universal curve:

* the topological fields, from `FibreNodes.lean`: the projection is proper and surjective
  (`StableCurve.isProperMap_proj`, `StableCurve.surjective_proj`), the complement of the node
  locus is an open subspace (`StableCurve.isOpenEmbedding_subtypeVal_compl_nodeLocus`), and each
  fibre has finitely many nodes and its smooth points are dense in it;
* the smooth fields, from `Smooth/UniversalCurve/Basic.lean` and
  `Smooth/UniversalCurve/Fibre.lean`: the projection is a submersion on the smooth
  locus (`StableCurve.isSubmersion_proj_curveSmoothLocus`), with the complex structure
  `StableCurve.curveSmoothLocusVerticalStructure` of the fibres, which is locally the restriction
  of a smooth endomorphism field
  (`StableCurve.exists_contMDiffOn_restrict_curveSmoothLocusVerticalStructure`);
* the node charts, from `Smooth/NodeChart/Chart.lean`
  (`StableCurve.exists_isNodeChart_of_mem_nodeLocus`).

## Main definitions

* `SymplecticGeometry.StableCurve.nodalCurveFamily L`: the universal curve over `Moduli L` as a
  family of nodal curves, for `3 ≤ Fintype.card L`.

## Main results

* `SymplecticGeometry.StableCurve.nodalCurveFamily_proj`,
  `SymplecticGeometry.StableCurve.nodalCurveFamily_incl`,
  `SymplecticGeometry.StableCurve.nodalCurveFamily_verticalStructure_apply`: its projection is
  `proj h`, its smooth locus is included by `Subtype.val`, and the complex structure of its fibres
  is `curveSmoothLocusVerticalStructure`.
* `SymplecticGeometry.StableCurve.nodalCurveFamily_smoothLocus`,
  `SymplecticGeometry.StableCurve.nodalCurveFamily_nodes`: its smooth locus is the complement of
  `nodeLocus L`, and its nodes are the points of `nodeLocus L`.
* `SymplecticGeometry.StableCurve.nodalCurveFamily_verticalSpace`: its vertical spaces are the
  kernels of the derivative of `proj` on the smooth locus.
* `SymplecticGeometry.StableCurve.isNodeChart_nodalCurveFamily_iff`: its node charts are the
  node charts of `proj` with the smooth locus `curveSmoothLocus L`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
* [J. W. Robbin, D. A. Salamon, *A construction of the Deligne–Mumford orbifold*,
  J. Eur. Math. Soc. 8 (2006)][RobbinSalamon2006], §4.
-/

public section

namespace SymplecticGeometry.StableCurve

open scoped Manifold Moduli

variable (L : Type*) [Fintype L] [hL : Fact (3 ≤ Fintype.card L)]

/-- **The universal curve as a family of nodal curves.** For `3 ≤ Fintype.card L`, the projection
`proj : Moduli (Option L) → Moduli L` that forgets the mark `none` is a family of nodal curves
over the manifold `Moduli L` of stable genus zero curves with marks `L`. Its smooth locus is
`curveSmoothLocus L`, the complement of the node locus, with the inclusion `Subtype.val`, and the
complex structure of its fibres is `curveSmoothLocusVerticalStructure`. -/
noncomputable def nodalCurveFamily :
    NodalCurveFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) (Moduli L)
      (Moduli (Option L)) (curveSmoothLocus L) where
  proj := proj hL.out
  isProperMap_proj := isProperMap_proj hL.out
  surjective_proj := surjective_proj hL.out
  incl := Subtype.val
  isOpenEmbedding_incl := isOpenEmbedding_subtypeVal_compl_nodeLocus L
  finite_compl_range_inter_preimage := finite_compl_range_subtypeVal_inter_preimage_proj hL.out
  preimage_subset_closure := preimage_proj_subset_closure_range_subtypeVal_inter hL.out
  isSubmersion_proj_comp_incl := isSubmersion_proj_curveSmoothLocus L
  verticalStructure := curveSmoothLocusVerticalStructure
  exists_contMDiffOn_restrict := exists_contMDiffOn_restrict_curveSmoothLocusVerticalStructure
  exists_nodeChart x hx := by
    obtain ⟨U, V, t, φ, hφ, -⟩ := exists_isNodeChart_of_mem_nodeLocus (L := L)
      (x := x) (by simpa [Subtype.range_coe] using hx)
    exact ⟨U, V, t, φ, hφ⟩

/-- The projection of the universal curve, as a family of nodal curves, is `proj`. -/
@[simp]
theorem nodalCurveFamily_proj : (nodalCurveFamily L).proj = proj hL.out :=
  (rfl)

/-- The smooth locus of the universal curve, as a family of nodal curves, is included by
`Subtype.val`. -/
@[simp]
theorem nodalCurveFamily_incl :
    (nodalCurveFamily L).incl = ((↑) : curveSmoothLocus L → Moduli (Option L)) :=
  (rfl)

/-- The smooth locus of the universal curve, as a family of nodal curves, is the complement of
the node locus. -/
@[simp]
theorem nodalCurveFamily_smoothLocus : (nodalCurveFamily L).smoothLocus = (nodeLocus L)ᶜ := by
  rw [NodalCurveFamily.smoothLocus_def, nodalCurveFamily_incl, Subtype.range_coe]

/-- The nodes of the universal curve, as a family of nodal curves, are the points of the node
locus. -/
@[simp]
theorem nodalCurveFamily_nodes : (nodalCurveFamily L).nodes = nodeLocus L := by
  rw [NodalCurveFamily.nodes_def, nodalCurveFamily_smoothLocus, compl_compl]

/-- The vertical tangent space of the universal curve, as a family of nodal curves, at a smooth
point `y` is the kernel of the derivative of `proj` restricted to the smooth locus. -/
theorem nodalCurveFamily_verticalSpace (y : curveSmoothLocus L) :
    (nodalCurveFamily L).verticalSpace y =
      (mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))
        (proj hL.out ∘ ((↑) : curveSmoothLocus L → Moduli (Option L))) y).ker := by
  rw [NodalCurveFamily.verticalSpace_def, nodalCurveFamily_proj, nodalCurveFamily_incl]

/-- The complex structure of the fibres of the universal curve, as a family of nodal curves, is
`curveSmoothLocusVerticalStructure`: the two agree on each vertical tangent vector. The two
structures act on vertical spaces that agree only by unfolding `nodalCurveFamily`, so the
statement is about the images of a vector in the tangent space.

It is not `@[simp]`: the type of its left side contains
`((nodalCurveFamily L).proj ∘ (nodalCurveFamily L).incl) y`, which `simp` first rewrites by
`Function.comp_apply`, after which the lemma no longer matches. Use it with `rw` or `simp only`. -/
theorem nodalCurveFamily_verticalStructure_apply (y : curveSmoothLocus L)
    (v : (nodalCurveFamily L).verticalSpace y) :
    ((nodalCurveFamily L).verticalStructure y v :
        TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ)) y) =
      (curveSmoothLocusVerticalStructure y ⟨v, (nodalCurveFamily_verticalSpace L y).le v.property⟩ :
        TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ)) y) :=
  (rfl)

variable {L} in
/-- **The node charts of the universal curve.** A map is a node chart of the universal curve, as
a family of nodal curves, exactly when it is a node chart of `proj` with the smooth locus
`curveSmoothLocus L` and the complex structures `curveSmoothLocusVerticalStructure` of its
fibres. -/
theorem isNodeChart_nodalCurveFamily_iff {x : Moduli (Option L)} {U : Set (Moduli (Option L))}
    {V : Set (Moduli L)} {t : Moduli L → ℂ} {φ : Moduli (Option L) → Moduli L × ℂ × ℂ} :
    IsNodeChart 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) (nodalCurveFamily L).proj
        (nodalCurveFamily L).incl (nodalCurveFamily L).verticalStructure x U V t φ ↔
      IsNodeChart 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) (proj hL.out)
        ((↑) : curveSmoothLocus L → Moduli (Option L)) curveSmoothLocusVerticalStructure
        x U V t φ :=
  Iff.rfl

end SymplecticGeometry.StableCurve

end
