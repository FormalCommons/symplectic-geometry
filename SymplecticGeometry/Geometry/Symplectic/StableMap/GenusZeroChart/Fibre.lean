/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.GenusZeroChart.Model
public import SymplecticGeometry.Geometry.Symplectic.StableMap.TreeCurve
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.NormalizationLift
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Compactness
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.NodeLocus

/-!
# The fibres of the universal curve over `GenusZeroBase r` are trees of spheres

A chart of stable curves of genus `0` with `2` ordered and `r` auxiliary marks
(`SymplecticGeometry.CurveChart 0 2 r`) asks, over each point `b` of its base, for a curve
`fibre b`, a homeomorphism from its glued curve onto the fibre of the family over `b` that matches
the nodes, a lift of the normalization of `fibre b` into the smooth locus that is real
differentiable and complex linear off the flag points, and smooth sections of the marks that pass
through the marks of `fibre b`. This file gives these data for the family
`genusZeroNodalCurveFamily r` over `GenusZeroBase r` of `GenusZeroChart/Model.lean`.

Over `b`, the curve is a stable tree of spheres `genusZeroTree b` whose point of
`Moduli (Fin 2 ⊕ Fin r)` is `b` (`exists_toModuli_eq`), read as a curve with ordered marks `Fin 2`
and auxiliary marks `Fin r` (`TreeCurve.toAuxiliaryMarkedCurve`); it is a stable curve of genus
`0` by `TreeCurve.IsStable.isStableDomainCurve`. The homeomorphism is `TreeCurve.fiberHomeomorph`
followed by the equality of the fibre of `proj` with the fibre of the family; it sends exactly the
nodes into the node locus (`coe_fiberHomeomorph_mem_nodeLocus_iff`). The lift of the
normalization is `StableCurve.normalizationLift` read in `GenusZeroSmoothLocus r`, and its
differentiability, verticality and complex linearity carry over to the new model through the
change of coordinates `genusZeroModelEquiv r` on the base factor
(`mfderiv_genusZeroSmoothLocus_comp`, `mem_genusZeroNodalCurveFamily_verticalSpace_iff`,
`genusZeroNodalCurveFamily_verticalStructure_apply`). The mark sections are
`markSectionSmoothLocus` read on the new models; they pass through the marks of the tree by
`TreeCurve.fiberHomeomorph_mark`.

## Main definitions

* `SymplecticGeometry.genusZeroTree b`: a stable tree of spheres with labels `Fin 2 ⊕ Fin r`
  whose point of `Moduli (Fin 2 ⊕ Fin r)` is `b`.
* `SymplecticGeometry.genusZeroFibreHomeomorph b`: the homeomorphism from the glued curve of
  `genusZeroTree b` onto the fibre of `genusZeroNodalCurveFamily r` over `b`.
* `SymplecticGeometry.genusZeroMarkSection k`: the section of the mark `k`, from
  `GenusZeroBase r` to `GenusZeroSmoothLocus r`.

## Main results

* `SymplecticGeometry.genusZeroFibreHomeomorph_mem_nodes_iff`: the homeomorphism sends a point to
  a node of the family exactly when it is a node of the glued curve.
* `SymplecticGeometry.exists_genusZeroNormalizationLift`: the normalization of `genusZeroTree b`
  lifts, off the flag points, to a map into `GenusZeroSmoothLocus r` that is real differentiable,
  with a vertical and complex linear differential.
* `SymplecticGeometry.contMDiff_genusZeroMarkSection`,
  `SymplecticGeometry.incl_genusZeroMarkSection`: the mark sections are smooth and pass through
  the marks of `genusZeroTree b`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
* [J. W. Robbin, D. A. Salamon, *A construction of the Deligne–Mumford orbifold*,
  J. Eur. Math. Soc. 8 (2006)][RobbinSalamon2006], §4.
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace SymplecticGeometry

open TauCeti TauCeti.NodalGluing StableCurve
open scoped Moduli

variable {r : ℕ}

/-! ### The tree over a point of the base -/

/-- **The tree over a point of the base.** For `b : GenusZeroBase r`, a stable tree of spheres
with labels `Fin 2 ⊕ Fin r` whose point of `Moduli (Fin 2 ⊕ Fin r)` is `b`, chosen by
`exists_toModuli_eq`. -/
def genusZeroTree (b : GenusZeroBase r) : TreeCurve (Fin 2 ⊕ Fin r) :=
  (TreeCurve.exists_toModuli_eq
    ((remodelHomeomorph (genusZeroBaseModelDiffeomorph r) _).symm b)).choose

/-- The tree over a point of the base is stable. -/
theorem isStable_genusZeroTree (b : GenusZeroBase r) : (genusZeroTree b).IsStable :=
  (TreeCurve.exists_toModuli_eq
    ((remodelHomeomorph (genusZeroBaseModelDiffeomorph r) _).symm b)).choose_spec.choose

/-- The point of `Moduli (Fin 2 ⊕ Fin r)` of the tree over `b` is `b`. -/
@[simp]
theorem toModuli_genusZeroTree (b : GenusZeroBase r) :
    (genusZeroTree b).toModuli (isStable_genusZeroTree b) =
      (remodelHomeomorph (genusZeroBaseModelDiffeomorph r) _).symm b :=
  (TreeCurve.exists_toModuli_eq
    ((remodelHomeomorph (genusZeroBaseModelDiffeomorph r) _).symm b)).choose_spec.choose_spec

/-! ### The sections of the marks -/

variable (r) in
/-- **The section of a mark.** For a label `k` of `Fin 2 ⊕ Fin r`, the section
`markSectionSmoothLocus k` of the smooth locus, read from `GenusZeroBase r` to
`GenusZeroSmoothLocus r`. -/
def genusZeroMarkSection (k : Fin 2 ⊕ Fin r) : GenusZeroBase r → GenusZeroSmoothLocus r :=
  remodelHomeomorph (genusZeroSmoothLocusModelDiffeomorph r) _ ∘ markSectionSmoothLocus k ∘
    (remodelHomeomorph (genusZeroBaseModelDiffeomorph r) _).symm

variable (r) in
theorem genusZeroMarkSection_def (k : Fin 2 ⊕ Fin r) :
    genusZeroMarkSection r k =
      remodelHomeomorph (genusZeroSmoothLocusModelDiffeomorph r) _ ∘ markSectionSmoothLocus k ∘
        (remodelHomeomorph (genusZeroBaseModelDiffeomorph r) _).symm :=
  (rfl)

variable [hr : Fact (3 ≤ Fintype.card (Fin 2 ⊕ Fin r))]

/-! ### The glued curve of the tree is the fibre -/

/-- The fibre of `proj` over the point of the tree over `b` is the fibre of
`genusZeroNodalCurveFamily r` over `b`. -/
theorem preimage_proj_toModuli_genusZeroTree (b : GenusZeroBase r) :
    proj ((genusZeroTree b).three_le_card_of_isStable (isStable_genusZeroTree b)) ⁻¹'
        {(genusZeroTree b).toModuli (isStable_genusZeroTree b)} =
      (genusZeroNodalCurveFamily r).fibre b := by
  rw [genusZeroNodalCurveFamily_fibre, NodalCurveFamily.fibre_def, nodalCurveFamily_proj,
    toModuli_genusZeroTree]

/-- **The glued curve of the tree over `b` is the fibre over `b`.** The homeomorphism
`fiberHomeomorph` from the glued curve of `genusZeroTree b` onto the fibre of `proj` over its
point, followed by the equality of that fibre with the fibre of `genusZeroNodalCurveFamily r`
over `b`. -/
def genusZeroFibreHomeomorph (b : GenusZeroBase r) :
    GluedCurve (genusZeroTree b).toAuxiliaryMarkedCurve.data ≃ₜ
      (genusZeroNodalCurveFamily r).fibre b :=
  (TreeCurve.fiberHomeomorph (isStable_genusZeroTree b)).trans
    (Homeomorph.setCongr (preimage_proj_toModuli_genusZeroTree b))

/-- The image of a point `z` under `genusZeroFibreHomeomorph b` is its image under
`fiberHomeomorph`, as a point of `Moduli (Option (Fin 2 ⊕ Fin r))`. -/
@[simp]
theorem coe_genusZeroFibreHomeomorph (b : GenusZeroBase r)
    (z : GluedCurve (genusZeroTree b).toAuxiliaryMarkedCurve.data) :
    (genusZeroFibreHomeomorph b z : Moduli (Option (Fin 2 ⊕ Fin r))) =
      TreeCurve.fiberHomeomorph (isStable_genusZeroTree b) z :=
  (rfl)

/-- **The homeomorphism matches the nodes.** The image of a point `z` of the glued curve of
`genusZeroTree b` is a node of `genusZeroNodalCurveFamily r` exactly when `z` is a node. -/
theorem genusZeroFibreHomeomorph_mem_nodes_iff (b : GenusZeroBase r)
    (z : GluedCurve (genusZeroTree b).toAuxiliaryMarkedCurve.data) :
    (genusZeroFibreHomeomorph b z : Moduli (Option (Fin 2 ⊕ Fin r))) ∈
        (genusZeroNodalCurveFamily r).nodes ↔
      z ∈ nodeSet (genusZeroTree b).toAuxiliaryMarkedCurve.data := by
  rw [coe_genusZeroFibreHomeomorph, genusZeroNodalCurveFamily_nodes,
    TreeCurve.coe_fiberHomeomorph_mem_nodeLocus_iff]

/-! ### The normalization lifted into the smooth locus -/

/-- **The normalization of the tree lifts into the smooth locus.** For `b : GenusZeroBase r`,
there is a map `f` from the normalization of `genusZeroTree b` to `GenusZeroSmoothLocus r` such
that, at every point `z` that is not a flag point, `f z` is the image of the class of `z` under
`genusZeroFibreHomeomorph b`, `f` is real differentiable at `z`, and its differential takes
vertical values and is complex linear from multiplication by `i` to the complex structure of the
fibre. The map is `normalizationLift` read in `GenusZeroSmoothLocus r`. -/
theorem exists_genusZeroNormalizationLift (b : GenusZeroBase r) :
    ∃ f : (Σ i, (genusZeroTree b).toAuxiliaryMarkedCurve.X i) → GenusZeroSmoothLocus r,
      ∀ z ∉ flagPointSet (genusZeroTree b).toAuxiliaryMarkedCurve.data,
        (genusZeroNodalCurveFamily r).incl (f z) =
            genusZeroFibreHomeomorph b (Quotient.mk _ z) ∧
          MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel 0 2 r).prod 𝓘(ℝ, ℂ)) f z ∧
          ∃ hv : ∀ v : ℂ, mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel 0 2 r).prod 𝓘(ℝ, ℂ)) f z v ∈
              (genusZeroNodalCurveFamily r).verticalSpace (f z),
            IsComplexLinear (DistribSMul.toLinearMap ℝ ℂ Complex.I)
              ((genusZeroNodalCurveFamily r).verticalStructure (f z)).toLinearMap
              (LinearMap.codRestrict _
                (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel 0 2 r).prod 𝓘(ℝ, ℂ)) f z :
                  TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] _) hv) := by
  set hC := isStable_genusZeroTree b
  refine ⟨remodelHomeomorph (genusZeroSmoothLocusModelDiffeomorph r) _ ∘ normalizationLift hC,
    fun z hz ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [genusZeroNodalCurveFamily_incl, Function.comp_apply, Function.comp_apply,
      Homeomorph.symm_apply_apply, coe_genusZeroFibreHomeomorph, coe_normalizationLift hC hz]
  · exact mdifferentiableAt_genusZeroSmoothLocus_comp_iff.2
      ((contMDiffAt_normalizationLift hC hz).mdifferentiableAt (by simp))
  · -- The derivative of the lift, with the normalization of the tree as source.
    have hd (w : ℂ) := mfderiv_genusZeroSmoothLocus_comp (J := 𝓘(ℝ, ℂ))
      (N := Σ _ : (genusZeroTree b).V, OnePoint ℂ) (normalizationLift hC) z w
    -- The point of `curveSmoothLocus` below the value of the lift in `GenusZeroSmoothLocus r`.
    have hp : (remodelDiffeomorph (genusZeroSmoothLocusModelDiffeomorph r) _).symm
        ((remodelHomeomorph (genusZeroSmoothLocusModelDiffeomorph r) _ ∘ normalizationLift hC)
          z) = normalizationLift hC z := by
      rw [coe_remodelDiffeomorph_symm, Function.comp_apply, Homeomorph.symm_apply_apply]
    have hv (w : ℂ) : mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel 0 2 r).prod 𝓘(ℝ, ℂ))
        (remodelHomeomorph (genusZeroSmoothLocusModelDiffeomorph r) _ ∘ normalizationLift hC)
        z w ∈ (genusZeroNodalCurveFamily r).verticalSpace
          ((remodelHomeomorph (genusZeroSmoothLocusModelDiffeomorph r) _ ∘ normalizationLift hC)
            z) := by
      rw [mem_genusZeroNodalCurveFamily_verticalSpace_iff,
        hd,
        LinearIsometryEquiv.symm_apply_apply, hp]
      exact mfderiv_normalizationLift_mem_verticalSpace hC hz w
    refine ⟨hv, isComplexLinear_of_apply fun w ↦ Subtype.ext ?_⟩
    -- The complex linearity of `normalizationLift`, at any point equal to its value.
    have key (p : curveSmoothLocus (Fin 2 ⊕ Fin r)) (hp : p = normalizationLift hC z)
        (a : (nodalCurveFamily (Fin 2 ⊕ Fin r)).verticalSpace p)
        (haw : (a : TangentSpace
            (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (Fin 2 ⊕ Fin r) - 6))).prod 𝓘(ℝ, ℂ)) p) =
          mfderiv 𝓘(ℝ, ℂ)
          (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (Fin 2 ⊕ Fin r) - 6))).prod 𝓘(ℝ, ℂ))
          (normalizationLift hC) z w) :
        (((nodalCurveFamily (Fin 2 ⊕ Fin r)).verticalStructure p).toLinearMap a :
            TangentSpace
              (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (Fin 2 ⊕ Fin r) - 6))).prod 𝓘(ℝ, ℂ))
              p) =
          mfderiv 𝓘(ℝ, ℂ)
            (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (Fin 2 ⊕ Fin r) - 6))).prod 𝓘(ℝ, ℂ))
            (normalizationLift hC) z (Complex.I • w) := by
      subst hp
      obtain ⟨a, ha⟩ := a
      subst haw
      exact (congrArg Subtype.val
        ((isComplexLinear_mfderiv_normalizationLift hC hz).apply w)).symm
    -- `LinearMap.codRestrict_apply` does not apply, since the differential has the tangent space of
    -- `ℂ` as source, which is `ℂ` by definition only: the coercion of `codRestrict` unfolds to the
    -- differential, and `DistribSMul.toLinearMap` to multiplication by `i`.
    rw [genusZeroNodalCurveFamily_verticalStructure_apply, key _ hp]
    · exact hd (Complex.I • w)
    · exact (congrArg (fun u ↦ ((genusZeroModelEquiv r).symm u.1, u.2))
        (hd w)).trans
        (by rw [LinearIsometryEquiv.symm_apply_apply])

/-- **The sections of the marks are smooth.** -/
theorem contMDiff_genusZeroMarkSection (k : Fin 2 ⊕ Fin r) :
    ContMDiff 𝓘(ℝ, CurveChartModel 0 2 r) (𝓘(ℝ, CurveChartModel 0 2 r).prod 𝓘(ℝ, ℂ)) ∞
      (genusZeroMarkSection r k) := by
  rw [genusZeroMarkSection_def]
  exact contMDiff_genusZeroSmoothLocus_markSection k

/-- **The sections pass through the marks of the trees.** The value at `b` of the section of the
mark `k`, included in `Moduli (Option (Fin 2 ⊕ Fin r))`, is the image under
`genusZeroFibreHomeomorph b` of the mark `k` of `genusZeroTree b`. -/
theorem incl_genusZeroMarkSection (k : Fin 2 ⊕ Fin r) (b : GenusZeroBase r) :
    (genusZeroNodalCurveFamily r).incl (genusZeroMarkSection r k b) =
      genusZeroFibreHomeomorph b
        (Quotient.mk _ ((genusZeroTree b).toAuxiliaryMarkedCurve.marking.point k)) := by
  rw [genusZeroNodalCurveFamily_incl, genusZeroMarkSection_def, coe_genusZeroFibreHomeomorph,
    TreeCurve.fiberHomeomorph_mark, toModuli_genusZeroTree]
  simp only [Function.comp_apply, Homeomorph.symm_apply_apply, coe_markSectionSmoothLocus]

end SymplecticGeometry

end
