/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Algebra.Module.Determinant
public import SymplecticGeometry.Geometry.Manifold.Degree.Torus
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.SphereBundle.Classification
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.SphereBundle.UnitVectors
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Riemannian.AssociatedBundle
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Riemannian.Pullback
public import TauCeti.Geometry.Manifold.Quotient.AssociatedBundle
public import TauCeti.Analysis.InnerProductSpace.Euclidean.CrossProduct
public import TauCeti.Geometry.Manifold.VectorBundle.Subbundle
public import TauCeti.Topology.VectorBundle.Complex.Structure
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.ChernNumber.Basic
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Symplectic.ComplexStructure.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Pullback
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Orthogonal
import SymplecticGeometry.Topology.VectorBundle.Pullback
import SymplecticGeometry.Topology.Covering.AssociatedBundle
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import SymplecticGeometry.Topology.Algebra.Module.Equiv.Submodule
import TauCeti.Topology.VectorBundle.Coordinates
import SymplecticGeometry.Geometry.Manifold.FiberBundle.SphereBundle.Vertical

/-!
# The flat sphere bundle over the torus and its pull-backs

This file builds the flat `S²`-bundle over the torus `Circle × Circle` of McDuff–Salamon,
Exercises 6.2.8 and 6.2.9, as a bundle associated with a finite covering. The covering is the
square map of the torus, a quotient covering map for its kernel, the Klein four-group
`{±1} × {±1}`, read as a map onto the surface `ClosedConnectedOrientedSurface.torus`
(`SymplecticGeometry.ClosedConnectedOrientedSurface.isQuotientCoveringMap_npowTorus`,
`Degree/Torus.lean`, from `Circle.isQuotientCoveringMap_prod_npow`).

## The representation of the deck group

The Klein four-group `K` of the square map acts on `ℝ³` by
`(k₁, k₂) ↦ diag(Re k₁, Re k₂, Re (k₁ k₂))`, a group of commuting half-turns
(`SymplecticGeometry.kleinFourRep`, `SymplecticGeometry.coe_kleinFourRep`). Its values preserve the
inner product (`SymplecticGeometry.inner_kleinFourRep_apply`), since a diagonal matrix with
entries `±1` is orthogonal, and have determinant one (`SymplecticGeometry.det_kleinFourRep`).

## The sphere bundle and its atlas

The bundle associated with `kleinFourRep` is the flat rank-three bundle
`SymplecticGeometry.flatVectorBundleCore` over the torus. Its transitions are locally constant,
so it is smooth (Tau Ceti's `IsQuotientCoveringMap.isContMDiff_associatedCore`), and since they
are isometries, the inner product of `ℝ³` on its fibres makes it a smooth Riemannian bundle
(`IsQuotientCoveringMap.isContMDiffRiemannianBundle_associatedCore`,
`Riemannian/AssociatedBundle.lean`). Its unit vectors form the flat sphere bundle
`SymplecticGeometry.flatSphereBundle`, an abbreviation of
`SymplecticGeometry.Bundle.UnitVectors` (`SphereBundle/UnitVectors.lean`), which gives it its
topology, its projection and its smooth structure as a regular level set
(`TauCeti.sphereBundleChartedSpace`, `TauCeti.isManifold_sphereBundle`). Its atlas with fibre
`OnePoint ℂ` is `SymplecticGeometry.Bundle.unitVectorsAtlas`; since the charts
of the flat bundle preserve the norms of the fibres and its transitions have determinant one, the
atlas is smooth (`SymplecticGeometry.flatSphereBundle.isContMDiff_unitVectorsAtlas`) with
structure group `diffPlus`
(`SymplecticGeometry.flatSphereBundle.hasStructureGroup_unitVectorsAtlas`). So the
classification `SymplecticGeometry.exists_diffeomorph_prod_xor_ruledSurface` applies to it.
Over each point, the determinant of the coordinate changes is
`SymplecticGeometry.det_coordChangeL_trivializationAt_flatVectorBundleCore`. They are locally
constant (`SymplecticGeometry.eventuallyEq_coordChangeL_trivializationAt_flatVectorBundleCore`), so
those of the atlas are too, and these preserve `OnePoint.fubiniStudyForm` (in the namespace
`SymplecticGeometry.flatSphereBundle`: `eventuallyEq_coordChange_unitVectorsAtlas`,
`hasStructureGroup_fubiniStudyForm_unitVectorsAtlas`).

## Two sections and the unit section

By Tau Ceti's `IsQuotientCoveringMap.associatedSectionEquiv`, sections of the flat bundle are
`kleinFourRep`-equivariant functions on `Circle × Circle`. The functions
`s(w) = (Im w₁, Im w₂, Re (w₁ w₂))` and `t(w) = (Re w₁, Re w₂, 0)`
(`SymplecticGeometry.flatLiftS`, `SymplecticGeometry.flatLiftT`) are equivariant
(`SymplecticGeometry.flatLiftS_smul`, `SymplecticGeometry.flatLiftT_smul`), and give the
sections `SymplecticGeometry.flatSectionS` and `SymplecticGeometry.flatSectionT`. A section of
the flat bundle is `C^n` exactly when its equivariant function is
(`SymplecticGeometry.contMDiff_section_flatVectorBundleCore_iff`), by
`IsQuotientCoveringMap.contMDiff_section_associatedCore_iff` for the square map, a local
diffeomorphism (`SymplecticGeometry.ClosedConnectedOrientedSurface.isLocalDiffeomorph_npowTorus`).
So both sections are smooth
(`SymplecticGeometry.contMDiff_flatSectionS`, `SymplecticGeometry.contMDiff_flatSectionT`).
The section `s` vanishes nowhere (`SymplecticGeometry.flatSectionS_ne_zero`): where
`Im w₁ = Im w₂ = 0`, both `w₁` and `w₂` are `±1`, and so is `Re (w₁ w₂)`. Normalized for the
fixed Euclidean fibre metric, it gives the smooth unit section `ŝ = s / ‖s‖` of the flat sphere
bundle, `SymplecticGeometry.flatSphereBundle.unitSection`
(`SymplecticGeometry.flatSphereBundle.contMDiff_unitSection`), the case of `flatSectionS` of the
normalization `SymplecticGeometry.Bundle.UnitVectors.normalizedSection` of a nowhere-zero section.

## The orthogonal complement of the unit section

Its vector `SymplecticGeometry.flatUnitS`
(`SymplecticGeometry.flatSphereBundle.val_unitSection`), a smooth unit section of
the flat rank-three bundle, has orthogonal complements
`SymplecticGeometry.flatUnitSOrthogonal x = (ℝ ∙ ŝ x)ᗮ`. These form a smooth subbundle `ŝ^⊥` of
rank two (`SymplecticGeometry.hasLocalContMDiffSubbundleFrames_flatUnitSOrthogonal`, from
`Bundle.hasLocalContMDiffSubbundleFrames_orthogonal_span_singleton` in
`VectorBundle/Orthogonal.lean`), with model fibre `ℝ²`. The half-turns `kleinFourRep k` are
rotations, so they preserve the cross product of `ℝ³`
(`SymplecticGeometry.kleinFourRep_euclideanCrossProduct`, with Tau Ceti's
`TauCeti.euclideanCrossProduct`). So `w ↦ ŝ × w`, computed in the fibres
(`SymplecticGeometry.flatCrossUnitS`), reads in every chart as the cross product of `ℝ³` with `ŝ`
read in that chart, and is smooth on the total space
(`SymplecticGeometry.contMDiff_flatCrossUnitS`). Its values are orthogonal to `ŝ`
(`SymplecticGeometry.inner_flatUnitS_flatCrossUnitS`), and on `ŝ^⊥` it squares to `-1`
(`SymplecticGeometry.flatCrossUnitS_flatCrossUnitS`), by the expansion
`u × (u × w) = ⟪u, w⟫ u - ⟪u, u⟫ w` (Mathlib's `cross_cross_eq_smul_sub_smul'`). Restricted to
`ŝ^⊥`, it is a smooth map of total spaces
(`SymplecticGeometry.contMDiff_flatUnitSOrthogonalCross`) and a continuous complex structure
`SymplecticGeometry.flatUnitSOrthogonalComplexStructure`.
As a section of the endomorphism bundle of `ŝ^⊥`, it is a smooth complex structure
`SymplecticGeometry.flatUnitSOrthogonalContMDiffComplexStructure`, whose underlying continuous
structure is the one above. The two-form
`SymplecticGeometry.flatUnitSOrthogonalForm = ω_{g,J}` of a smooth bundle metric `g` on `ŝ^⊥`
(`SymplecticGeometry.Bundle.ContMDiffComplexStructure.compatibleForm`) is compatible with it, so
it tames it and is nondegenerate. For every smooth two-form `Ω` on `ŝ^⊥` that tames
`w ↦ ŝ × w`, such as this one, the first Chern number of the symplectic bundle `(ŝ^⊥, Ω)` is that
of `ŝ^⊥` with `w ↦ ŝ × w`
(`SymplecticGeometry.symplecticChernNumber_eq_chernNumber_flatUnitSOrthogonal`, by
`SymplecticGeometry.Bundle.symplecticChernNumber_eq_chernNumber`).

## The projection of `t` to `ŝ^⊥` and its zeros

Mathlib's `Submodule.orthogonalProjectionOnto` sends `t` to the section
`SymplecticGeometry.flatProjT x = t x - ⟪ŝ x, t x⟫ • ŝ x` of `ŝ^⊥`
(`SymplecticGeometry.coe_flatProjT`), which is smooth, also read in the flat bundle
(`SymplecticGeometry.contMDiff_flatProjT`, `SymplecticGeometry.contMDiff_coe_flatProjT`).
On the cover its equivariant function is `flatLiftT - c • flatLiftS`, with `c = ⟪ŝ, t⟫ ‖s‖⁻¹`
(`SymplecticGeometry.associatedSectionEquiv_coe_flatProjT_apply`).
It vanishes exactly where `t` is a multiple of `s`
(`SymplecticGeometry.flatProjT_eq_zero_iff_mem_span`). At `w²` this reads on the equivariant
functions, since at `w` they all read the fibre through one linear isomorphism
(`IsQuotientCoveringMap.exists_associatedSectionEquiv_apply_eq`,
`SymplecticGeometry.flatProjT_npowTorus_eq_zero_iff`), and solving `a • s(w) = t(w)` on
`Circle × Circle` (`SymplecticGeometry.exists_smul_flatLiftS_eq_flatLiftT_iff`) gives the three
zeros `(i, i)`, `(-1, -1)` and `(-i, -i)` of the torus (`SymplecticGeometry.flatProjT_eq_zero_iff`).
That `flatProjT` is transverse at these zeros, so that the first Chern number of `ŝ^⊥` and the
vertical Chern number along `ŝ` are odd, is shown in `SphereBundle/Flat/Transverse.lean`.

## `ŝ^⊥` as the vertical bundle along `ŝ`

At a unit vector `u`, the vertical space of the projection of the unit vectors is isomorphic to
`(ℝ ∙ u.val.snd)ᗮ` (`SymplecticGeometry.Bundle.UnitVectors.mfderivProjKerEquiv`). Along `ŝ` this
gives the isomorphisms `SymplecticGeometry.flatUnitSOrthogonalVerticalEquiv x` from the fibre of
`ŝ^⊥` over `x` onto the vertical space at `ŝ x`. Their images under the derivative of the inclusion
of the unit vectors are the vertical lifts `mfderiv (TotalSpace.mk x) (ŝ x) w`
(`SymplecticGeometry.mfderiv_val_flatUnitSOrthogonalVerticalEquiv_apply`). For any smooth
structure on the vertical bundle given by a proof that it is a smooth distribution, they form a
smooth map from the total space of `ŝ^⊥` to the pull-back of the vertical bundle along `ŝ`
(`SymplecticGeometry.contMDiff_flatUnitSOrthogonalVerticalEquiv`). This is the case of the unit
section `ŝ` of the same statement along any smooth unit section
(`SymplecticGeometry.Bundle.UnitVectors.contMDiff_mfderivProjKerEquiv_symm_orthogonalSpanEquivOfEq`,
`SphereBundle/Vertical.lean`), since `ŝ^⊥` is by definition the orthogonal complement of `ŝ`. So
`SymplecticGeometry.verticalChernNumber_eq_or_eq_neg_symplecticChernNumber` reads the vertical
Chern number along `ŝ` on `ŝ^⊥`, up to sign, with any nondegenerate form, such as
`SymplecticGeometry.flatUnitSOrthogonalForm`; so the vertical Chern number along `ŝ` is that of
`ŝ^⊥` with `w ↦ ŝ × w` or its negative
(`SymplecticGeometry.flatSphereBundle.verticalChernNumber_unitSection_eq_or_eq_neg`), and the two
are congruent modulo `2`
(`SymplecticGeometry.flatSphereBundle.verticalChernNumber_unitSection_modEq`).

## The pull-back to a surface

For a closed connected oriented surface `S` and a smooth map `f : S → torus`, the flat sphere
bundle pulls back to `S` as the unit vectors `SymplecticGeometry.flatSphereBundle.pullback f` of
the pulled-back vector bundle `f *ᵖ flatVectorBundleCore.Fiber`, whose fibre over `x` is that of
the flat bundle over `f x`, with the same inner product; it is again an abbreviation of
`UnitVectors`. It maps smoothly to the flat sphere bundle over `f`
(`SymplecticGeometry.flatSphereBundle.pullback.lift`,
`SymplecticGeometry.flatSphereBundle.pullback.proj_lift`,
`SymplecticGeometry.flatSphereBundle.pullback.continuous_lift`, `contMDiff_lift`). Since the
vector bundle, not the sphere bundle, is pulled back, `UnitVectors` applies again over `S`: the
pull-back is a smooth vector bundle (Mathlib's `ContMDiffVectorBundle.pullback`) and a smooth
Riemannian bundle (`Bundle.Pullback.instIsContMDiffRiemannianBundle`, `Riemannian/Pullback.lean`),
so its unit vectors are a smooth manifold, and its charts are the pull-backs of those of the flat
bundle. These preserve the norms, and over `x` their coordinate changes are those of the flat
bundle over `f x` (`Bundle.Trivialization.coordChangeL_pullback`), of determinant one. So the
atlas `unitVectorsAtlas` of the pull-back is smooth
(`SymplecticGeometry.flatSphereBundle.pullback.isContMDiff_unitVectorsAtlas`) with structure group
`diffPlus` (`SymplecticGeometry.flatSphereBundle.pullback.hasStructureGroup_unitVectorsAtlas`),
and its coordinate changes are locally constant and preserve `OnePoint.fubiniStudyForm`, under
the same names as for the flat sphere bundle.
Examples apply `SymplecticGeometry.verticalChernNumber` and the classification to it.

The unit section pulls back to the smooth section `f^*ŝ`
(`SymplecticGeometry.flatSphereBundle.pullback.unitSection`,
`SymplecticGeometry.flatSphereBundle.pullback.contMDiff_unitSection`), the normalization of
`x ↦ s (f x)`, whose vector at `x` is `ŝ (f x)`. The fibre of `f *ᵖ ŝ^⊥` over `x` is then the
orthogonal complement of that vector
(`SymplecticGeometry.flatSphereBundle.pullback.unitSectionOrthogonalEquiv`), so the same steps as
over the torus identify it with the vertical space at `f^*ŝ x`
(`SymplecticGeometry.flatSphereBundle.pullback.unitSectionVerticalEquiv`), smoothly in `x`
(`SymplecticGeometry.flatSphereBundle.pullback.contMDiff_unitSectionVerticalEquiv`). Here the
general statement of `SphereBundle/Vertical.lean` is read through the identity from the pull-back
structure of `f *ᵖ ŝ^⊥` to its structure as a subbundle of `f *ᵖ ℝ³`, smooth since both include
smoothly in `f *ᵖ ℝ³` (Tau Ceti's `Bundle.Pullback.contMDiff_fiberwise`). With the pulled-back
form `f^* ω` of `SymplecticGeometry.flatUnitSOrthogonalForm` and
`SymplecticGeometry.Bundle.symplecticChernNumber_pullback`, the vertical Chern number along
`f^*ŝ` is congruent modulo `2` to `deg f` times the first Chern number of `ŝ^⊥` with
`w ↦ ŝ × w` (`SymplecticGeometry.flatSphereBundle.pullback.verticalChernNumber_unitSection_modEq`).

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Exercises 6.2.8 and 6.2.9.
-/

public section

open scoped RealInnerProductSpace

namespace SymplecticGeometry

/-- The kernel `{±1} × {±1}` of the square map of the torus. -/
local notation "K" => MonoidHom.ker (powMonoidHom (α := Circle × Circle) 2)

/-- The coordinates of an element of `K` are real. -/
private theorem im_coe_fst_eq_zero (k : K) : (k.val.1 : ℂ).im = 0 :=
  (Circle.im_coe_eq_zero_iff _).2 ((Circle.sq_eq_one_iff _).1 (congrArg Prod.fst k.property))

private theorem im_coe_snd_eq_zero (k : K) : (k.val.2 : ℂ).im = 0 :=
  (Circle.im_coe_eq_zero_iff _).2 ((Circle.sq_eq_one_iff _).1 (congrArg Prod.snd k.property))

/-- The signs `(Re k₁, Re k₂, Re (k₁ k₂))` of `k = (k₁, k₂) ∈ K`, as a homomorphism. -/
private noncomputable def kleinFourSign : K →* (Fin 3 → ℝ) where
  toFun k := ![(k.val.1 : ℂ).re, (k.val.2 : ℂ).re, ((k.val.1 : ℂ) * k.val.2).re]
  map_one' := by
    funext i
    fin_cases i <;> simp
  map_mul' k l := by
    have h₁ := im_coe_fst_eq_zero k
    have h₂ := im_coe_snd_eq_zero k
    have h₃ := im_coe_fst_eq_zero l
    have h₄ := im_coe_snd_eq_zero l
    funext i
    fin_cases i <;> simp [Complex.mul_re, Complex.mul_im, h₁, h₂, h₃, h₄]; ring

/-- The signs of an element of `K` are `±1`, the unitary elements of `ℝ`. -/
private theorem kleinFourSign_mem_unitary (k : K) (i : Fin 3) :
    ![(k.val.1 : ℂ).re, (k.val.2 : ℂ).re, ((k.val.1 : ℂ) * k.val.2).re] i ∈ unitary ℝ := by
  rw [Unitary.mem_iff_self_mul_star]
  rcases (Circle.sq_eq_one_iff _).1 (congrArg Prod.fst k.property) with h₁ | h₁ <;>
  rcases (Circle.sq_eq_one_iff _).1 (congrArg Prod.snd k.property) with h₂ | h₂ <;>
  fin_cases i <;> simp [h₁, h₂]

/-- The representation of the Klein four-group `K = {±1} × {±1}`, the kernel of the square map of
the torus, on `ℝ³` by the commuting half-turns `(k₁, k₂) ↦ diag(Re k₁, Re k₂, Re (k₁ k₂))`. -/
noncomputable def kleinFourRep :
    K →* (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))ˣ :=
  (Units.map ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3)).toRingEquiv.toMonoidHom.comp
    (Matrix.diagonalRingHom (Fin 3) ℝ).toMonoidHom)).comp kleinFourSign.toHomUnits

/-- `kleinFourRep (k₁, k₂)` is the operator of the diagonal matrix
`diag(Re k₁, Re k₂, Re (k₁ k₂))`. -/
theorem coe_kleinFourRep (k : K) :
    (kleinFourRep k : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal
        ![(k.val.1 : ℂ).re, (k.val.2 : ℂ).re, ((k.val.1 : ℂ) * k.val.2).re]) :=
  (rfl)

/-- `kleinFourRep (k₁, k₂)` multiplies the coordinates by `Re k₁`, `Re k₂` and `Re (k₁ k₂)`. -/
theorem kleinFourRep_apply (k : K) (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (kleinFourRep k : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) v i =
      ![(k.val.1 : ℂ).re, (k.val.2 : ℂ).re, ((k.val.1 : ℂ) * k.val.2).re] i * v i := by
  rw [coe_kleinFourRep]
  exact (congrFun (Matrix.ofLp_toEuclideanCLM _ v) i).trans (Matrix.mulVec_diagonal _ _ i)

/-- The values of `kleinFourRep` preserve the inner product of `ℝ³`. -/
theorem inner_kleinFourRep_apply (k : K) (v w : EuclideanSpace ℝ (Fin 3)) :
    ⟪(kleinFourRep k : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) v,
      (kleinFourRep k : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) w⟫ = ⟪v, w⟫ := by
  rw [coe_kleinFourRep]
  exact Matrix.mem_unitaryGroup_iff_inner_toEuclideanCLM.1
    (Matrix.diagonal_mem_unitary.2 (Pi.mem_unitary_iff.2 (kleinFourSign_mem_unitary k))) v w

/-- The values of `kleinFourRep` preserve the norm of `ℝ³`. -/
theorem norm_kleinFourRep_apply (k : K) (v : EuclideanSpace ℝ (Fin 3)) :
    ‖(kleinFourRep k : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) v‖ = ‖v‖ := by
  rw [norm_eq_sqrt_real_inner, inner_kleinFourRep_apply, ← norm_eq_sqrt_real_inner]

/-- The values of `kleinFourRep` have determinant one. -/
theorem det_kleinFourRep (k : K) :
    (kleinFourRep k : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).det = 1 := by
  rw [coe_kleinFourRep, Matrix.det_toEuclideanCLM_diagonal, Fin.prod_univ_three]
  rcases (Circle.sq_eq_one_iff _).1 (congrArg Prod.fst k.property) with h₁ | h₁ <;>
  rcases (Circle.sq_eq_one_iff _).1 (congrArg Prod.snd k.property) with h₂ | h₂ <;>
  simp [h₁, h₂]

/-! ### The flat sphere bundle over the torus -/

open _root_.Bundle Module TauCeti ClosedConnectedOrientedSurface
open scoped Manifold ContDiff TauCeti.ComplexManifold

/-- The flat rank-three bundle over the torus: the bundle `(Circle × Circle) ×_K ℝ³` associated
with `kleinFourRep` and the square map `w ↦ w²` of `Circle × Circle` onto `torus`, a quotient
covering map for `K`
(`SymplecticGeometry.ClosedConnectedOrientedSurface.isQuotientCoveringMap_npowTorus`). -/
noncomputable abbrev flatVectorBundleCore :
    VectorBundleCore ℝ torus (EuclideanSpace ℝ (Fin 3)) (Circle × Circle) :=
  (isQuotientCoveringMap_npowTorus 2).associatedCore kleinFourRep

/-- With the inner product of `ℝ³` on its fibres, the flat rank-three bundle over the torus is a
smooth Riemannian bundle, since `kleinFourRep` acts by isometries. -/
instance {n : ℕ∞ω} :
    IsContMDiffRiemannianBundle (𝓡 2) n (EuclideanSpace ℝ (Fin 3)) flatVectorBundleCore.Fiber :=
  (isQuotientCoveringMap_npowTorus 2).isContMDiffRiemannianBundle_associatedCore _
    norm_kleinFourRep_apply

/-- The fibre metric of the flat rank-three bundle over the torus is continuous. -/
instance : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) flatVectorBundleCore.Fiber :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 2) (n := ∞)

/-- The coordinate changes of the charts `trivializationAt ℝ³ _ b` of the flat rank-three bundle
have determinant one: over each point they are values of `kleinFourRep`. -/
theorem det_coordChangeL_trivializationAt_flatVectorBundleCore {b b' x : torus}
    (hx : x ∈ (trivializationAt (EuclideanSpace ℝ (Fin 3)) flatVectorBundleCore.Fiber b).baseSet)
    (hx' :
      x ∈ (trivializationAt (EuclideanSpace ℝ (Fin 3)) flatVectorBundleCore.Fiber b').baseSet) :
    LinearMap.det ((trivializationAt (EuclideanSpace ℝ (Fin 3)) flatVectorBundleCore.Fiber
      b).coordChangeL ℝ (trivializationAt (EuclideanSpace ℝ (Fin 3)) flatVectorBundleCore.Fiber b')
        x : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = 1 := by
  -- Over `x`, the linear coordinate change is a value of `kleinFourRep`.
  have h := flatVectorBundleCore.trivializationAt_coordChangeL ⟨hx, hx'⟩
  rw [IsQuotientCoveringMap.associatedCore_coordChange] at h
  -- `ContinuousLinearMap.det` is the abbreviation `LinearMap.det` of the underlying linear map.
  have h' := congrArg ContinuousLinearMap.det h
  rwa [det_kleinFourRep] at h'

/-- The linear coordinate changes of the charts `trivializationAt ℝ³ _ b` of the flat rank-three
bundle are locally constant in the base point: they are values of `kleinFourRep` at the locally
constant deck transformations between the local sections of the square map. -/
theorem eventuallyEq_coordChangeL_trivializationAt_flatVectorBundleCore {b b' x : torus}
    (hx : x ∈ (trivializationAt (EuclideanSpace ℝ (Fin 3)) flatVectorBundleCore.Fiber b).baseSet)
    (hx' :
      x ∈ (trivializationAt (EuclideanSpace ℝ (Fin 3)) flatVectorBundleCore.Fiber b').baseSet) :
    (fun y ↦ (trivializationAt (EuclideanSpace ℝ (Fin 3)) flatVectorBundleCore.Fiber b).coordChangeL
        ℝ (trivializationAt (EuclideanSpace ℝ (Fin 3)) flatVectorBundleCore.Fiber b') y) =ᶠ[nhds x]
      fun _ ↦
        (trivializationAt (EuclideanSpace ℝ (Fin 3)) flatVectorBundleCore.Fiber b).coordChangeL
          ℝ (trivializationAt (EuclideanSpace ℝ (Fin 3)) flatVectorBundleCore.Fiber b') x := by
  filter_upwards [(isQuotientCoveringMap_npowTorus 2).eventually_associatedCore_coordChange_eq
      kleinFourRep (e := flatVectorBundleCore.indexAt b) (e' := flatVectorBundleCore.indexAt b')
      ⟨hx, hx'⟩,
    (trivializationAt (EuclideanSpace ℝ (Fin 3)) flatVectorBundleCore.Fiber b).open_baseSet.mem_nhds
      hx,
    (trivializationAt (EuclideanSpace ℝ (Fin 3)) flatVectorBundleCore.Fiber
      b').open_baseSet.mem_nhds hx'] with y hy hyb hyb'
  refine ContinuousLinearEquiv.coe_inj.1 ?_
  rw [VectorBundleCore.trivializationAt_coordChangeL _ ⟨hyb, hyb'⟩,
    VectorBundleCore.trivializationAt_coordChangeL _ ⟨hx, hx'⟩, hy]

/-- The **flat sphere bundle** over the torus: the unit vectors
`SymplecticGeometry.Bundle.UnitVectors` of the flat rank-three bundle `flatVectorBundleCore`, for
the inner product of `ℝ³` on its fibres. Its topology, its smooth structure and its projection
`SymplecticGeometry.Bundle.UnitVectors.proj` are those of `UnitVectors`. -/
abbrev flatSphereBundle : Type :=
  SymplecticGeometry.Bundle.UnitVectors (EuclideanSpace ℝ (Fin 3)) flatVectorBundleCore.Fiber

namespace flatSphereBundle

/-- The charts `trivializationAt ℝ³ _ b` of the flat rank-three bundle preserve the norms of the
fibres. -/
theorem norm_trivializationAt_snd (b : torus)
    (q : TotalSpace (EuclideanSpace ℝ (Fin 3)) flatVectorBundleCore.Fiber) :
    ‖(trivializationAt (EuclideanSpace ℝ (Fin 3)) flatVectorBundleCore.Fiber b q).2‖ =
      ‖q.snd‖ :=
  (isQuotientCoveringMap_npowTorus 2).norm_trivializationAt_associatedCore_snd _
    norm_kleinFourRep_apply b q

/-- The atlas `SymplecticGeometry.Bundle.unitVectorsAtlas` of the flat sphere bundle with fibre the
Riemann sphere `OnePoint ℂ` is smooth. -/
theorem isContMDiff_unitVectorsAtlas :
    (SymplecticGeometry.Bundle.unitVectorsAtlas flatVectorBundleCore.Fiber).IsContMDiff ∞ (𝓡 2)
      𝓘(ℝ, ℂ)
      𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ) :=
  SymplecticGeometry.Bundle.isContMDiff_unitVectorsAtlas (I := 𝓡 2) flatVectorBundleCore.Fiber
    fun b q _ ↦ norm_trivializationAt_snd b q

/-- The coordinate changes of the atlas `SymplecticGeometry.Bundle.unitVectorsAtlas` of the flat
sphere bundle are orientation-preserving diffeomorphisms of `OnePoint ℂ`: they are the half-turns
`kleinFourRep k`, which have determinant one, read on the Riemann sphere. -/
theorem hasStructureGroup_unitVectorsAtlas :
    (SymplecticGeometry.Bundle.unitVectorsAtlas flatVectorBundleCore.Fiber).HasStructureGroup
      diffPlus :=
  SymplecticGeometry.Bundle.hasStructureGroup_unitVectorsAtlas flatVectorBundleCore.Fiber
    (fun b q _ ↦ norm_trivializationAt_snd b q) fun _ _ _ ↦
      det_coordChangeL_trivializationAt_flatVectorBundleCore

open SymplecticGeometry.Bundle (unitVectorsAtlas) in
/-- The coordinate changes of the atlas `unitVectorsAtlas` of the flat sphere bundle are locally
constant in the base point: they are the half-turns `kleinFourRep k`, read on the Riemann sphere,
of the locally constant transitions of the flat bundle. -/
theorem eventuallyEq_coordChange_unitVectorsAtlas {b b' x : torus}
    (hx : x ∈ ((unitVectorsAtlas flatVectorBundleCore.Fiber).trivAt b).baseSet)
    (hx' : x ∈ ((unitVectorsAtlas flatVectorBundleCore.Fiber).trivAt b').baseSet) :
    (fun y ↦ ((unitVectorsAtlas flatVectorBundleCore.Fiber).trivAt b).coordChange
        ((unitVectorsAtlas flatVectorBundleCore.Fiber).trivAt b') y) =ᶠ[nhds x]
      fun _ ↦ ((unitVectorsAtlas flatVectorBundleCore.Fiber).trivAt b).coordChange
        ((unitVectorsAtlas flatVectorBundleCore.Fiber).trivAt b') x := by
  rw [SymplecticGeometry.Bundle.unitVectorsAtlas_trivAt_baseSet] at hx hx'
  exact SymplecticGeometry.Bundle.eventuallyEq_coordChange_unitVectorsAtlas
    (fun q _ ↦ norm_trivializationAt_snd b q) (fun q _ ↦ norm_trivializationAt_snd b' q) hx hx'
    (eventuallyEq_coordChangeL_trivializationAt_flatVectorBundleCore hx hx')

/-- The coordinate changes of the atlas `SymplecticGeometry.Bundle.unitVectorsAtlas` of the flat
sphere bundle preserve the Fubini–Study form `OnePoint.fubiniStudyForm`: they are half-turns of
the Riemann sphere. -/
theorem hasStructureGroup_fubiniStudyForm_unitVectorsAtlas :
    (SymplecticGeometry.Bundle.unitVectorsAtlas flatVectorBundleCore.Fiber).HasStructureGroup
      (SmoothForm.diffeomorphStabilizer OnePoint.fubiniStudyForm) :=
  SymplecticGeometry.Bundle.hasStructureGroup_fubiniStudyForm_unitVectorsAtlas
    flatVectorBundleCore.Fiber (fun b q _ ↦ norm_trivializationAt_snd b q) fun _ _ _ ↦
      det_coordChangeL_trivializationAt_flatVectorBundleCore

end flatSphereBundle

/-! ### The sections `s` and `t` of the flat bundle and the unit section -/

/-- The `kleinFourRep`-equivariant function `w ↦ (Im w₁, Im w₂, Re (w₁ w₂))` on `Circle × Circle`
of the section `flatSectionS` of the flat rank-three bundle. -/
noncomputable def flatLiftS (w : Circle × Circle) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(w.1 : ℂ).im, (w.2 : ℂ).im, ((w.1 : ℂ) * w.2).re]

/-- The `kleinFourRep`-equivariant function `w ↦ (Re w₁, Re w₂, 0)` on `Circle × Circle` of the
section `flatSectionT` of the flat rank-three bundle. -/
noncomputable def flatLiftT (w : Circle × Circle) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(w.1 : ℂ).re, (w.2 : ℂ).re, 0]

/-- `flatLiftS w` is `(Im w₁, Im w₂, Re (w₁ w₂))`. -/
theorem flatLiftS_def (w : Circle × Circle) :
    flatLiftS w = !₂[(w.1 : ℂ).im, (w.2 : ℂ).im, ((w.1 : ℂ) * w.2).re] :=
  (rfl)

/-- `flatLiftT w` is `(Re w₁, Re w₂, 0)`. -/
theorem flatLiftT_def (w : Circle × Circle) :
    flatLiftT w = !₂[(w.1 : ℂ).re, (w.2 : ℂ).re, 0] :=
  (rfl)

/-- `flatLiftS` is equivariant for the action of `K` on `Circle × Circle` and `kleinFourRep`. -/
theorem flatLiftS_smul (k : K) (w : Circle × Circle) :
    flatLiftS (k • w) =
      (kleinFourRep k : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (flatLiftS w) := by
  have h₁ := im_coe_fst_eq_zero k
  have h₂ := im_coe_snd_eq_zero k
  ext i
  rw [kleinFourRep_apply, Submonoid.smul_def, smul_eq_mul]
  fin_cases i <;> simp [flatLiftS_def, Complex.mul_re, Complex.mul_im, h₁, h₂]; ring

/-- `flatLiftT` is equivariant for the action of `K` on `Circle × Circle` and `kleinFourRep`. -/
theorem flatLiftT_smul (k : K) (w : Circle × Circle) :
    flatLiftT (k • w) =
      (kleinFourRep k : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (flatLiftT w) := by
  have h₁ := im_coe_fst_eq_zero k
  have h₂ := im_coe_snd_eq_zero k
  ext i
  rw [kleinFourRep_apply, Submonoid.smul_def, smul_eq_mul]
  fin_cases i <;> simp [flatLiftT_def, Complex.mul_re, h₁, h₂]

/-- `flatLiftS` vanishes nowhere: where `Im w₁ = Im w₂ = 0`, the coordinates `w₁, w₂` are `±1`,
and so is `Re (w₁ w₂)`. -/
theorem flatLiftS_ne_zero (w : Circle × Circle) : flatLiftS w ≠ 0 := by
  intro h
  have h₁ : (w.1 : ℂ).im = 0 := by simpa [flatLiftS_def] using congrArg (· 0) h
  have h₂ : (w.2 : ℂ).im = 0 := by simpa [flatLiftS_def] using congrArg (· 1) h
  have h₃ : ((w.1 : ℂ) * w.2).re = 0 := by simpa [flatLiftS_def] using congrArg (· 2) h
  rcases (Circle.im_coe_eq_zero_iff _).1 h₁ with e₁ | e₁ <;>
    rcases (Circle.im_coe_eq_zero_iff _).1 h₂ with e₂ | e₂ <;> simp [e₁, e₂] at h₃

/-- `flatLiftS` is smooth on the torus. -/
theorem contMDiff_flatLiftS :
    ContMDiff (M := torus) (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ flatLiftS := by
  refine ContDiff.contMDiff (f := fun z : ℂ × ℂ ↦ !₂[z.1.im, z.2.im, (z.1 * z.2).re]) ?_
    |>.comp contMDiff_coe_prod_torus
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Complex.imCLM.contDiff.comp contDiff_fst
  · exact Complex.imCLM.contDiff.comp contDiff_snd
  · exact Complex.reCLM.contDiff.comp (contDiff_fst.mul contDiff_snd)

/-- `flatLiftT` is smooth on the torus. -/
theorem contMDiff_flatLiftT :
    ContMDiff (M := torus) (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ flatLiftT := by
  refine ContDiff.contMDiff (f := fun z : ℂ × ℂ ↦ !₂[z.1.re, z.2.re, (0 : ℝ)]) ?_
    |>.comp contMDiff_coe_prod_torus
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Complex.reCLM.contDiff.comp contDiff_fst
  · exact Complex.reCLM.contDiff.comp contDiff_snd
  · exact contDiff_const

/-- The section `s` of the flat rank-three bundle whose equivariant function on `Circle × Circle`
is `flatLiftS`, `w ↦ (Im w₁, Im w₂, Re (w₁ w₂))`. -/
noncomputable def flatSectionS : ∀ x, flatVectorBundleCore.Fiber x :=
  ((isQuotientCoveringMap_npowTorus 2).associatedSectionEquiv kleinFourRep).symm
    ⟨flatLiftS, flatLiftS_smul⟩

/-- The section `t` of the flat rank-three bundle whose equivariant function on `Circle × Circle`
is `flatLiftT`, `w ↦ (Re w₁, Re w₂, 0)`. -/
noncomputable def flatSectionT : ∀ x, flatVectorBundleCore.Fiber x :=
  ((isQuotientCoveringMap_npowTorus 2).associatedSectionEquiv kleinFourRep).symm
    ⟨flatLiftT, flatLiftT_smul⟩

/-- The equivariant function of `flatSectionS` is `flatLiftS`. -/
@[simp]
theorem associatedSectionEquiv_flatSectionS :
    ((isQuotientCoveringMap_npowTorus 2).associatedSectionEquiv kleinFourRep flatSectionS :
      Circle × Circle → EuclideanSpace ℝ (Fin 3)) = flatLiftS := by
  rw [flatSectionS, Equiv.apply_symm_apply]

/-- The equivariant function of `flatSectionT` is `flatLiftT`. -/
@[simp]
theorem associatedSectionEquiv_flatSectionT :
    ((isQuotientCoveringMap_npowTorus 2).associatedSectionEquiv kleinFourRep flatSectionT :
      Circle × Circle → EuclideanSpace ℝ (Fin 3)) = flatLiftT := by
  rw [flatSectionT, Equiv.apply_symm_apply]

/-- A section of the flat rank-three bundle is `C^n` exactly when its `kleinFourRep`-equivariant
function on `Circle × Circle`, given by `IsQuotientCoveringMap.associatedSectionEquiv`, is `C^n`
for the charts of the torus. -/
theorem contMDiff_section_flatVectorBundleCore_iff {n : ℕ∞ω}
    {σ : ∀ x, flatVectorBundleCore.Fiber x} :
    ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) n
        (fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) x (σ x)) ↔
      ContMDiff (M := torus) (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) n
        ((isQuotientCoveringMap_npowTorus 2).associatedSectionEquiv kleinFourRep σ :
          Circle × Circle → EuclideanSpace ℝ (Fin 3)) := by
  -- The cover `Circle × Circle` carries the charts of the torus.
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Circle × Circle) :=
    (inferInstance : ChartedSpace (EuclideanSpace ℝ (Fin 2)) torus)
  exact (isQuotientCoveringMap_npowTorus 2).contMDiff_section_associatedCore_iff kleinFourRep
    (isLocalDiffeomorph_npowTorus two_ne_zero) le_rfl

/-- The section `flatSectionS` is smooth. -/
theorem contMDiff_flatSectionS :
    ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) x (flatSectionS x) := by
  rw [contMDiff_section_flatVectorBundleCore_iff, associatedSectionEquiv_flatSectionS]
  exact contMDiff_flatLiftS

/-- The section `flatSectionT` is smooth. -/
theorem contMDiff_flatSectionT :
    ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) x (flatSectionT x) := by
  rw [contMDiff_section_flatVectorBundleCore_iff, associatedSectionEquiv_flatSectionT]
  exact contMDiff_flatLiftT

/-- The section `flatSectionS` vanishes nowhere. -/
theorem flatSectionS_ne_zero (x : torus) : flatSectionS x ≠ 0 := by
  obtain ⟨w, rfl⟩ := (isQuotientCoveringMap_npowTorus 2).surjective x
  have h := (isQuotientCoveringMap_npowTorus 2).associatedSectionEquiv_apply_eq_zero_iff
    kleinFourRep flatSectionS w
  rw [associatedSectionEquiv_flatSectionS] at h
  exact fun h₀ ↦ flatLiftS_ne_zero w (h.2 h₀)

/-- The unit vector field `ŝ = s / ‖s‖` of the flat rank-three bundle: the vector of the unit
section `flatSphereBundle.unitSection` of the flat sphere bundle
(`flatSphereBundle.val_unitSection`). -/
noncomputable def flatUnitS (x : torus) : flatVectorBundleCore.Fiber x :=
  ‖flatSectionS x‖⁻¹ • flatSectionS x

/-- `flatUnitS x` is `‖s x‖⁻¹ • s x`. -/
theorem flatUnitS_def (x : torus) : flatUnitS x = ‖flatSectionS x‖⁻¹ • flatSectionS x :=
  (rfl)

namespace flatSphereBundle

open SymplecticGeometry.Bundle (UnitVectors)

/-- The unit section `ŝ = s / ‖s‖` of the flat sphere bundle, for the Euclidean fibre metric of
the flat rank-three bundle: the normalization `UnitVectors.normalizedSection` of `flatSectionS`. -/
noncomputable def unitSection : torus → flatSphereBundle :=
  UnitVectors.normalizedSection _ flatSectionS flatSectionS_ne_zero

/-- The unit section is the normalization of `flatSectionS`. -/
theorem unitSection_def :
    unitSection = UnitVectors.normalizedSection _ flatSectionS flatSectionS_ne_zero :=
  (rfl)

/-- The vector of the unit section at `x` is `flatUnitS x = ‖s x‖⁻¹ • s x`, in the fibre
over `x`. -/
@[simp]
theorem val_unitSection (x : torus) : (unitSection x).val = ⟨x, flatUnitS x⟩ := by
  rw [unitSection_def, UnitVectors.val_normalizedSection, flatUnitS_def]

/-- The unit section is a section of the flat sphere bundle. -/
@[simp]
theorem proj_unitSection (x : torus) : UnitVectors.proj (unitSection x) = x := by
  rw [unitSection_def, UnitVectors.proj_normalizedSection]

/-- The unit section of the flat sphere bundle is smooth. -/
theorem contMDiff_unitSection :
    ContMDiff (𝓡 2)
      𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ) ∞
      unitSection := by
  rw [unitSection_def]
  exact UnitVectors.contMDiff_normalizedSection le_rfl contMDiff_flatSectionS flatSectionS_ne_zero

end flatSphereBundle

/-! ### The orthogonal complement of the unit section and its complex structure -/

/-- `flatUnitS` has norm one. -/
@[simp]
theorem norm_flatUnitS (x : torus) : ‖flatUnitS x‖ = 1 := by
  have h := Bundle.UnitVectors.norm_val (flatSphereBundle.unitSection x)
  rwa [flatSphereBundle.val_unitSection] at h

/-- `flatUnitS` vanishes nowhere. -/
theorem flatUnitS_ne_zero (x : torus) : flatUnitS x ≠ 0 :=
  norm_ne_zero_iff.mp (by simp)

/-- `flatUnitS` is a smooth section of the flat rank-three bundle. -/
theorem contMDiff_flatUnitS :
    ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) x (flatUnitS x) :=
  (Bundle.UnitVectors.contMDiff_val.comp flatSphereBundle.contMDiff_unitSection).congr
    fun x ↦ (flatSphereBundle.val_unitSection x).symm

/-- The orthogonal complement `ŝ^⊥ = (ℝ ∙ ŝ x)ᗮ` of the unit section in the fibres of the flat
rank-three bundle. -/
noncomputable def flatUnitSOrthogonal (x : torus) : Submodule ℝ (flatVectorBundleCore.Fiber x) :=
  (ℝ ∙ flatUnitS x)ᗮ

/-- `flatUnitSOrthogonal x` is `(ℝ ∙ ŝ x)ᗮ`. -/
theorem flatUnitSOrthogonal_def (x : torus) : flatUnitSOrthogonal x = (ℝ ∙ flatUnitS x)ᗮ :=
  (rfl)

/-- A vector of the fibre lies in `ŝ^⊥` exactly when it is orthogonal to `ŝ`. -/
theorem mem_flatUnitSOrthogonal_iff {x : torus} {w : flatVectorBundleCore.Fiber x} :
    w ∈ flatUnitSOrthogonal x ↔ ⟪flatUnitS x, w⟫ = 0 := by
  rw [flatUnitSOrthogonal_def, Submodule.mem_orthogonal_singleton_iff_inner_right]

/-- `ŝ^⊥` has smooth local frames with two members: it is a smooth subbundle of rank two of the
flat rank-three bundle. -/
theorem hasLocalContMDiffSubbundleFrames_flatUnitSOrthogonal :
    HasLocalContMDiffSubbundleFrames (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 3)) (Fin 2)
      flatUnitSOrthogonal := by
  rw [show flatUnitSOrthogonal = fun x ↦ (ℝ ∙ flatUnitS x)ᗮ from funext flatUnitSOrthogonal_def]
  exact Bundle.hasLocalContMDiffSubbundleFrames_orthogonal_span_singleton contMDiff_flatUnitS
    flatUnitS_ne_zero (by simp)

/-- The total space of `ŝ^⊥` carries the topology of a subspace of that of the flat bundle. -/
noncomputable instance :
    TopologicalSpace (TotalSpace (Fin 2 → ℝ) fun x ↦ flatUnitSOrthogonal x) :=
  subbundleTopology (EuclideanSpace ℝ (Fin 3)) (F' := Fin 2 → ℝ) flatUnitSOrthogonal

/-- `ŝ^⊥` is a fibre bundle with fibre `ℝ²`, with the charts of its smooth local frames. -/
noncomputable instance : FiberBundle (Fin 2 → ℝ) fun x ↦ flatUnitSOrthogonal x :=
  hasLocalContMDiffSubbundleFrames_flatUnitSOrthogonal.fiberBundle

/-- `ŝ^⊥` is a vector bundle. -/
instance : VectorBundle ℝ (Fin 2 → ℝ) fun x ↦ flatUnitSOrthogonal x :=
  hasLocalContMDiffSubbundleFrames_flatUnitSOrthogonal.vectorBundle

/-- `ŝ^⊥` is a smooth vector bundle. -/
instance : ContMDiffVectorBundle ∞ (Fin 2 → ℝ) (fun x ↦ flatUnitSOrthogonal x) (𝓡 2) :=
  hasLocalContMDiffSubbundleFrames_flatUnitSOrthogonal.contMDiffVectorBundle


/-- The values of `kleinFourRep`, half-turns, preserve the cross product. -/
theorem kleinFourRep_euclideanCrossProduct (k : K) (u v : EuclideanSpace ℝ (Fin 3)) :
    (kleinFourRep k : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
        (euclideanCrossProduct u v) =
      euclideanCrossProduct
        ((kleinFourRep k : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) u)
        ((kleinFourRep k : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) v) := by
  rcases (Circle.sq_eq_one_iff _).1 (congrArg Prod.fst k.property) with h₁ | h₁ <;>
  rcases (Circle.sq_eq_one_iff _).1 (congrArg Prod.snd k.property) with h₂ | h₂ <;>
  ext i <;> fin_cases i <;> simp [kleinFourRep_apply, cross_apply, h₁, h₂] <;> ring

/-- The cross product `w ↦ ŝ × w` with the unit section, on the fibres of the flat rank-three
bundle. A fibre is `ℝ³`, read through `VectorBundleCore.fiberEquiv`; since the transitions are
rotations (`SymplecticGeometry.kleinFourRep_euclideanCrossProduct`), the charts of the bundle
carry it to the cross product of `ℝ³`. -/
noncomputable def flatCrossUnitS (x : torus) :
    flatVectorBundleCore.Fiber x →L[ℝ] flatVectorBundleCore.Fiber x :=
  ((flatVectorBundleCore.fiberEquiv x).symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] _).comp
    ((euclideanCrossProduct.toContinuousBilinearMap
        (flatVectorBundleCore.fiberEquiv x (flatUnitS x))).comp
      (flatVectorBundleCore.fiberEquiv x : _ →L[ℝ] EuclideanSpace ℝ (Fin 3)))

/-- Read in `ℝ³`, `flatCrossUnitS x w` is the cross product of `ŝ x` and `w`. -/
theorem fiberEquiv_flatCrossUnitS (x : torus) (w : flatVectorBundleCore.Fiber x) :
    flatVectorBundleCore.fiberEquiv x (flatCrossUnitS x w) =
      euclideanCrossProduct (flatVectorBundleCore.fiberEquiv x (flatUnitS x))
        (flatVectorBundleCore.fiberEquiv x w) := by
  simp [flatCrossUnitS]

/-- `ŝ × w` is orthogonal to `ŝ`. -/
theorem inner_flatUnitS_flatCrossUnitS (x : torus) (w : flatVectorBundleCore.Fiber x) :
    ⟪flatUnitS x, flatCrossUnitS x w⟫ = 0 := by
  rw [← IsQuotientCoveringMap.inner_associatedCore_fiberEquiv, fiberEquiv_flatCrossUnitS,
    euclideanCrossProduct_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    WithLp.ofLp_toLp, dotProduct_comm, dot_self_cross]

/-- `ŝ × w` lies in `ŝ^⊥`. -/
theorem flatCrossUnitS_mem_flatUnitSOrthogonal (x : torus) (w : flatVectorBundleCore.Fiber x) :
    flatCrossUnitS x w ∈ flatUnitSOrthogonal x :=
  mem_flatUnitSOrthogonal_iff.mpr (inner_flatUnitS_flatCrossUnitS x w)

/-- On `ŝ^⊥`, the cross product with `ŝ` squares to `-1`: `ŝ × (ŝ × w) = -w`. -/
theorem flatCrossUnitS_flatCrossUnitS {x : torus} {w : flatVectorBundleCore.Fiber x}
    (hw : w ∈ flatUnitSOrthogonal x) : flatCrossUnitS x (flatCrossUnitS x w) = -w := by
  have h₁ := (IsQuotientCoveringMap.inner_associatedCore_fiberEquiv _ _ (flatUnitS x) w).trans
    (mem_flatUnitSOrthogonal_iff.mp hw)
  have h₂ := (IsQuotientCoveringMap.inner_associatedCore_fiberEquiv _ _ (flatUnitS x)
    (flatUnitS x)).trans (real_inner_self_eq_norm_sq _)
  rw [norm_flatUnitS, one_pow] at h₂
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h₁ h₂
  apply (flatVectorBundleCore.fiberEquiv x).injective
  rw [fiberEquiv_flatCrossUnitS, fiberEquiv_flatCrossUnitS, map_neg]
  ext i
  simp only [euclideanCrossProduct_apply, WithLp.ofLp_toLp, cross_cross_eq_smul_sub_smul',
    dotProduct_comm _ (WithLp.ofLp (flatVectorBundleCore.fiberEquiv x w)), h₁,
    dotProduct_comm _ (WithLp.ofLp (flatVectorBundleCore.fiberEquiv x (flatUnitS x))), h₂]
  simp

/-- The cross product with `ŝ` is a smooth map from the total space of the flat rank-three bundle
to itself: in a chart, it is the cross product of `ℝ³` with `ŝ` read in that chart. -/
theorem contMDiff_flatCrossUnitS :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      fun p : TotalSpace (EuclideanSpace ℝ (Fin 3)) flatVectorBundleCore.Fiber ↦
        (⟨p.proj, flatCrossUnitS p.proj p.snd⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 3)) flatVectorBundleCore.Fiber) := by
  intro p₀
  rw [contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_proj (IB := 𝓡 2) flatVectorBundleCore.Fiber, ?_⟩
  have hs := (contMDiffAt_totalSpace_iff.mp ((contMDiff_flatUnitS p₀.proj).comp p₀
    (contMDiffAt_proj (IB := 𝓡 2) flatVectorBundleCore.Fiber))).2
  have hv := (contMDiffAt_totalSpace_iff.mp
    (contMDiffAt_id (I := (𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (n := ∞) (x := p₀))).2
  refine ((euclideanCrossProduct.toContinuousBilinearMap.contMDiff.contMDiffAt.comp p₀
    hs).clm_apply hv).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p ↦ ?_)
  -- In the chart at `p₀.proj`, the three vectors are read through one value of `kleinFourRep`.
  simp only [Function.comp_apply, VectorBundleCore.trivializationAt,
    VectorBundleCore.localTrivAt, VectorBundleCore.localTriv_apply,
    IsQuotientCoveringMap.associatedCore_coordChange, LinearMap.toContinuousBilinearMap_apply, id]
  -- `VectorBundleCore.fiberEquiv` is the identity of `ℝ³`, so `ContinuousLinearEquiv.refl` applied
  -- to a vector of a fibre is that vector, up to the definition of the fibre as `ℝ³`.
  have h : flatCrossUnitS p.proj p.snd = euclideanCrossProduct (flatUnitS p.proj) p.snd := by
    have h := fiberEquiv_flatCrossUnitS p.proj p.snd
    rw [VectorBundleCore.fiberEquiv_def] at h
    exact h
  rw [h]
  exact kleinFourRep_euclideanCrossProduct _ _ _

/-- The cross product with `ŝ` on the fibres of `ŝ^⊥`. -/
noncomputable def flatUnitSOrthogonalCross (x : torus) :
    flatUnitSOrthogonal x →L[ℝ] flatUnitSOrthogonal x :=
  ((flatCrossUnitS x).comp (flatUnitSOrthogonal x).subtypeL).codRestrict _ fun w ↦
    flatCrossUnitS_mem_flatUnitSOrthogonal x w

/-- On `ŝ^⊥`, `flatUnitSOrthogonalCross x w` is `ŝ × w`. -/
@[simp]
theorem coe_flatUnitSOrthogonalCross_apply (x : torus) (w : flatUnitSOrthogonal x) :
    (flatUnitSOrthogonalCross x w : flatVectorBundleCore.Fiber x) = flatCrossUnitS x w :=
  (rfl)

/-- The cross product with `ŝ` is a smooth map from the total space of `ŝ^⊥` to itself. -/
theorem contMDiff_flatUnitSOrthogonalCross :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ, Fin 2 → ℝ)) ((𝓡 2).prod 𝓘(ℝ, Fin 2 → ℝ)) ∞
      fun p : TotalSpace (Fin 2 → ℝ) (fun x ↦ flatUnitSOrthogonal x) ↦
        (⟨p.proj, flatUnitSOrthogonalCross p.proj p.snd⟩ :
          TotalSpace (Fin 2 → ℝ) fun x ↦ flatUnitSOrthogonal x) :=
  hasLocalContMDiffSubbundleFrames_flatUnitSOrthogonal.contMDiff_totalSpace_mk le_rfl
    (contMDiff_flatCrossUnitS.comp
      hasLocalContMDiffSubbundleFrames_flatUnitSOrthogonal.contMDiff_totalSpace_inclusion)
    fun p ↦ flatCrossUnitS_mem_flatUnitSOrthogonal p.proj p.snd

/-- The complex structure `w ↦ ŝ × w` on `ŝ^⊥`, a continuous complex structure on this real
bundle of rank two (`flatCrossUnitS_flatCrossUnitS`). -/
noncomputable def flatUnitSOrthogonalComplexStructure :
    TauCeti.Bundle.ContinuousComplexStructure (Fin 2 → ℝ) fun x ↦ flatUnitSOrthogonal x :=
  .ofContinuous flatUnitSOrthogonalCross contMDiff_flatUnitSOrthogonalCross.continuous
    fun x w ↦ Subtype.ext <| by
      rw [coe_flatUnitSOrthogonalCross_apply, coe_flatUnitSOrthogonalCross_apply,
        Submodule.coe_neg]
      exact flatCrossUnitS_flatCrossUnitS w.property

/-- The complex structure on `ŝ^⊥` is the cross product with `ŝ`. -/
@[simp]
theorem flatUnitSOrthogonalComplexStructure_apply (x : torus) (w : flatUnitSOrthogonal x) :
    flatUnitSOrthogonalComplexStructure x w = flatUnitSOrthogonalCross x w := by
  rw [flatUnitSOrthogonalComplexStructure,
    TauCeti.Bundle.ContinuousComplexStructure.ofContinuous_apply]

/-- The complex structure `w ↦ ŝ × w` on `ŝ^⊥`, as a smooth complex structure: the cross product
with `ŝ` is a smooth section of the endomorphism bundle of `ŝ^⊥`
(`SymplecticGeometry.contMDiff_flatUnitSOrthogonalCross`). -/
noncomputable def flatUnitSOrthogonalContMDiffComplexStructure :
    Bundle.ContMDiffComplexStructure (𝓡 2) ⊤ (Fin 2 → ℝ) fun x ↦ flatUnitSOrthogonal x where
  toEndomorphism :=
    ⟨flatUnitSOrthogonalCross,
      (TauCeti.contMDiff_hom_bundle_iff _).2 contMDiff_flatUnitSOrthogonalCross⟩
  square_neg x := by
    ext w
    simpa [Subtype.ext_iff] using congr($(flatUnitSOrthogonalComplexStructure.comp_self x) w)

/-- The smooth complex structure on `ŝ^⊥` is the cross product with `ŝ`. -/
@[simp]
theorem flatUnitSOrthogonalContMDiffComplexStructure_apply (x : torus)
    (w : flatUnitSOrthogonal x) :
    flatUnitSOrthogonalContMDiffComplexStructure x w = flatUnitSOrthogonalCross x w :=
  (rfl)

/-- The continuous complex structure underlying the smooth one on `ŝ^⊥` is
`SymplecticGeometry.flatUnitSOrthogonalComplexStructure`. -/
@[simp]
theorem toContinuousComplexStructure_flatUnitSOrthogonalContMDiffComplexStructure :
    flatUnitSOrthogonalContMDiffComplexStructure.toContinuousComplexStructure =
      flatUnitSOrthogonalComplexStructure :=
  TauCeti.Bundle.ContinuousComplexStructure.ext fun x w ↦ by
    rw [Bundle.ContMDiffComplexStructure.toContinuousComplexStructure_apply,
      flatUnitSOrthogonalContMDiffComplexStructure_apply, flatUnitSOrthogonalComplexStructure_apply]

/-- A smooth two-form on `ŝ^⊥` compatible with the complex structure `w ↦ ŝ × w`: the form
`ω(u, v) = (g(ŝ × u, v) - g(u, ŝ × v)) / 2`
(`SymplecticGeometry.Bundle.ContMDiffComplexStructure.compatibleForm`) of a smooth bundle metric
`g` on `ŝ^⊥`, chosen by `TauCeti.nonempty_contMDiffRiemannianMetric`. -/
noncomputable def flatUnitSOrthogonalForm :
    Bundle.ContMDiffTwoForm (𝓡 2) ⊤ (Fin 2 → ℝ) fun x ↦ flatUnitSOrthogonal x :=
  flatUnitSOrthogonalContMDiffComplexStructure.compatibleForm
    (TauCeti.nonempty_contMDiffRiemannianMetric (IB := 𝓡 2) (n := ⊤) (F := Fin 2 → ℝ)
      (E := fun x ↦ flatUnitSOrthogonal x)).some

/-- `SymplecticGeometry.flatUnitSOrthogonalForm` is compatible with the complex structure
`w ↦ ŝ × w`. -/
theorem compatible_flatUnitSOrthogonalForm :
    flatUnitSOrthogonalForm.Compatible flatUnitSOrthogonalContMDiffComplexStructure :=
  Bundle.ContMDiffComplexStructure.compatible_compatibleForm _ _

/-- `SymplecticGeometry.flatUnitSOrthogonalForm` tames the complex structure `w ↦ ŝ × w`. -/
theorem tames_flatUnitSOrthogonalForm :
    flatUnitSOrthogonalForm.Tames flatUnitSOrthogonalContMDiffComplexStructure :=
  compatible_flatUnitSOrthogonalForm.tames

/-- `SymplecticGeometry.flatUnitSOrthogonalForm` is nondegenerate. -/
theorem isNondegenerate_flatUnitSOrthogonalForm : flatUnitSOrthogonalForm.IsNondegenerate :=
  tames_flatUnitSOrthogonalForm.isNondegenerate

/-! ### The projection of `t` to `ŝ^⊥` and its zeros -/

/-- `ŝ^⊥` has an orthogonal projection, as the orthogonal complement of a line. -/
instance (x : torus) : (flatUnitSOrthogonal x).HasOrthogonalProjection := by
  rw [flatUnitSOrthogonal_def]
  infer_instance

/-- The section `t - ⟪ŝ, t⟫ ŝ` of `ŝ^⊥`: the orthogonal projection of the section
`t = flatSectionT` of the flat rank-three bundle to `ŝ^⊥` (`SymplecticGeometry.coe_flatProjT`). -/
noncomputable def flatProjT (x : torus) : flatUnitSOrthogonal x :=
  (flatUnitSOrthogonal x).orthogonalProjectionOnto (flatSectionT x)

/-- `flatProjT x` is the orthogonal projection of `t x` to `ŝ^⊥`. -/
theorem flatProjT_def (x : torus) :
    flatProjT x = (flatUnitSOrthogonal x).orthogonalProjectionOnto (flatSectionT x) :=
  (rfl)

/-- In the fibre of the flat rank-three bundle, `flatProjT x` is `t x - ⟪ŝ x, t x⟫ • ŝ x`. -/
@[simp]
theorem coe_flatProjT (x : torus) :
    (flatProjT x : flatVectorBundleCore.Fiber x) =
      flatSectionT x - ⟪flatUnitS x, flatSectionT x⟫ • flatUnitS x := by
  rw [flatProjT_def]
  -- `flatUnitSOrthogonal x` is `(ℝ ∙ ŝ x)ᗮ` (`flatUnitSOrthogonal_def`), which `rw` and `simp`
  -- cannot rewrite under the instance of its orthogonal projection, so `exact` unfolds it.
  exact Submodule.coe_orthogonalProjectionOnto_orthogonal_singleton (norm_flatUnitS x) _

/-- The section `flatProjT`, read as a section of the flat rank-three bundle, is smooth. -/
theorem contMDiff_coe_flatProjT :
    ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ fun x ↦
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) x (flatProjT x : flatVectorBundleCore.Fiber x) := by
  simp_rw [coe_flatProjT]
  exact contMDiff_flatSectionT.sub_section
    ((contMDiff_flatUnitS.inner_bundle contMDiff_flatSectionT).smul_section contMDiff_flatUnitS)

/-- The section `flatProjT` of `ŝ^⊥` is smooth. -/
theorem contMDiff_flatProjT :
    ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, Fin 2 → ℝ)) ∞
      fun x ↦ TotalSpace.mk' (Fin 2 → ℝ) x (flatProjT x) :=
  hasLocalContMDiffSubbundleFrames_flatUnitSOrthogonal.contMDiff_totalSpace_mk (b := id)
    le_rfl contMDiff_coe_flatProjT fun x ↦ (flatProjT x).property

/-- `flatProjT` vanishes exactly where `t` is a multiple of `s`. -/
theorem flatProjT_eq_zero_iff_mem_span (x : torus) :
    flatProjT x = 0 ↔ flatSectionT x ∈ ℝ ∙ flatSectionS x := by
  rw [flatProjT_def, Submodule.orthogonalProjectionOnto_eq_zero_iff, flatUnitSOrthogonal_def,
    Submodule.orthogonal_orthogonal, flatUnitS_def, Submodule.span_singleton_smul_eq
      (inv_ne_zero (norm_ne_zero_iff.2 (flatSectionS_ne_zero x))).isUnit]

/-- On the cover, the equivariant function of `flatProjT`, read in the flat rank-three bundle, is
`flatLiftT - c • flatLiftS` at `w`, where `c = ⟪ŝ, t⟫ ‖s‖⁻¹` at `w²`. -/
theorem associatedSectionEquiv_coe_flatProjT_apply (w : Circle × Circle) :
    ((isQuotientCoveringMap_npowTorus 2).associatedSectionEquiv kleinFourRep
        (fun x ↦ (flatProjT x : flatVectorBundleCore.Fiber x)) :
        Circle × Circle → EuclideanSpace ℝ (Fin 3)) w =
      flatLiftT w - (⟪flatUnitS (npowTorus 2 w), flatSectionT (npowTorus 2 w)⟫ *
        ‖flatSectionS (npowTorus 2 w)‖⁻¹) • flatLiftS w := by
  obtain ⟨L, hL⟩ :=
    (isQuotientCoveringMap_npowTorus 2).exists_associatedSectionEquiv_apply_eq kleinFourRep w
  have hS := hL flatSectionS
  have hT := hL flatSectionT
  rw [associatedSectionEquiv_flatSectionS] at hS
  rw [associatedSectionEquiv_flatSectionT] at hT
  rw [hL, coe_flatProjT, map_sub, map_smul, flatUnitS_def, map_smul, ← hS, ← hT, smul_smul]

/-- On the cover, `flatProjT` vanishes at `w²` exactly when `flatLiftT w` is a multiple of
`flatLiftS w`. -/
theorem flatProjT_npowTorus_eq_zero_iff (w : Circle × Circle) :
    flatProjT (npowTorus 2 w) = 0 ↔ ∃ a : ℝ, a • flatLiftS w = flatLiftT w := by
  obtain ⟨L, hL⟩ :=
    (isQuotientCoveringMap_npowTorus 2).exists_associatedSectionEquiv_apply_eq kleinFourRep w
  have hS := hL flatSectionS
  have hT := hL flatSectionT
  rw [associatedSectionEquiv_flatSectionS] at hS
  rw [associatedSectionEquiv_flatSectionT] at hT
  rw [flatProjT_eq_zero_iff_mem_span, Submodule.mem_span_singleton, hS, hT]
  exact exists_congr fun a ↦ by rw [← map_smul, L.injective.eq_iff]

/-- `flatLiftT w` is a multiple of `flatLiftS w` exactly when `(w₁², w₂²)` is one of `(i, i)`,
`(-1, -1)` and `(-i, -i)`. -/
theorem exists_smul_flatLiftS_eq_flatLiftT_iff (w : Circle × Circle) :
    (∃ a : ℝ, a • flatLiftS w = flatLiftT w) ↔
      ((w.1 : ℂ) ^ 2, (w.2 : ℂ) ^ 2) = (Complex.I, Complex.I) ∨
        ((w.1 : ℂ) ^ 2, (w.2 : ℂ) ^ 2) = (-1, -1) ∨
        ((w.1 : ℂ) ^ 2, (w.2 : ℂ) ^ 2) = (-Complex.I, -Complex.I) := by
  have n₁ := Circle.re_sq_add_im_sq w.1
  have n₂ := Circle.re_sq_add_im_sq w.2
  -- In coordinates, `a • s = t` reads `a Im w₁ = Re w₁`, `a Im w₂ = Re w₂`, `a Re (w₁ w₂) = 0`.
  have key (a : ℝ) : a • flatLiftS w = flatLiftT w ↔ a * (w.1 : ℂ).im = (w.1 : ℂ).re ∧
      a * (w.2 : ℂ).im = (w.2 : ℂ).re ∧
      a * ((w.1 : ℂ).re * (w.2 : ℂ).re - (w.1 : ℂ).im * (w.2 : ℂ).im) = 0 := by
    rw [flatLiftS_def, flatLiftT_def]
    refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ?_⟩
    · simpa using congrArg (· 0) h
    · simpa using congrArg (· 1) h
    · simpa [Complex.mul_re] using congrArg (· 2) h
    · ext i
      fin_cases i <;> simp [Complex.mul_re, h₁, h₂, h₃]
  simp only [key, Prod.mk.injEq, Complex.ext_iff, sq, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im]
  generalize (w.1 : ℂ).re = a₁ at *
  generalize (w.1 : ℂ).im = b₁ at *
  generalize (w.2 : ℂ).re = a₂ at *
  generalize (w.2 : ℂ).im = b₂ at *
  constructor
  · rintro ⟨c, rfl, rfl, h₃⟩
    have hb : b₁ * b₂ ≠ 0 := by
      refine mul_ne_zero (fun h ↦ ?_) fun h ↦ ?_ <;> subst h
      · norm_num at n₁
      · norm_num at n₂
    have hc : b₁ * b₂ * (c * ((c - 1) * (c + 1))) = 0 := by linear_combination h₃
    rcases mul_eq_zero.1 hc with h | h
    · exact absurd h hb
    rcases mul_eq_zero.1 h with rfl | h
    · right; left
      exact ⟨⟨by linear_combination -n₁, by ring⟩, by linear_combination -n₂, by ring⟩
    rcases mul_eq_zero.1 h with h | h
    · obtain rfl : c = 1 := by linear_combination h
      left
      exact ⟨⟨by ring, by linear_combination n₁⟩, by ring, by linear_combination n₂⟩
    · obtain rfl : c = -1 := by linear_combination h
      right; right
      exact ⟨⟨by ring, by linear_combination -n₁⟩, by ring, by linear_combination -n₂⟩
  · rintro (⟨⟨-, i₁⟩, -, i₂⟩ | ⟨⟨r₁, -⟩, r₂, -⟩ | ⟨⟨-, i₁⟩, -, i₂⟩)
    · have e₁ : a₁ - b₁ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination n₁ - i₁)
      have e₂ : a₂ - b₂ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination n₂ - i₂)
      exact ⟨1, by linear_combination -e₁, by linear_combination -e₂,
        by linear_combination a₂ * e₁ + b₁ * e₂⟩
    · have e₁ : a₁ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination (n₁ + r₁) / 2)
      have e₂ : a₂ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination (n₂ + r₂) / 2)
      exact ⟨0, by linear_combination -e₁, by linear_combination -e₂, by ring⟩
    · have e₁ : a₁ + b₁ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination n₁ + i₁)
      have e₂ : a₂ + b₂ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination n₂ + i₂)
      exact ⟨-1, by linear_combination -e₁, by linear_combination -e₂,
        by linear_combination -(a₂ * e₁ - b₁ * e₂)⟩

/-- **The zeros of the projection of `t` to `ŝ^⊥`.** The section `flatProjT` of `ŝ^⊥` vanishes
exactly at the three points `(i, i)`, `(-1, -1)` and `(-i, -i)` of the torus `Circle × Circle`. -/
theorem flatProjT_eq_zero_iff (x : torus) :
    flatProjT x = 0 ↔ ((x.1 : ℂ), (x.2 : ℂ)) = (Complex.I, Complex.I) ∨
      ((x.1 : ℂ), (x.2 : ℂ)) = (-1, -1) ∨ ((x.1 : ℂ), (x.2 : ℂ)) = (-Complex.I, -Complex.I) := by
  obtain ⟨w, rfl⟩ := (isQuotientCoveringMap_npowTorus 2).surjective x
  rw [flatProjT_npowTorus_eq_zero_iff, exists_smul_flatLiftS_eq_flatLiftT_iff]
  -- The coordinates of `npowTorus 2 w` are the squares of those of `w`.
  rw [npowTorus_fst, npowTorus_snd, Circle.coe_pow, Circle.coe_pow]

/-! ### `ŝ^⊥` and the vertical bundle along the unit section -/

section Vertical

open SymplecticGeometry.Bundle (UnitVectors)

/-- The fibre of `ŝ^⊥` over `x` is isomorphic to the vertical space of the flat sphere bundle at
`ŝ x`, the kernel of the derivative of its projection there: by the inverse of
`SymplecticGeometry.Bundle.UnitVectors.mfderivProjKerEquiv`, since `ŝ^⊥` is the orthogonal
complement of the vector of `ŝ x`. -/
noncomputable def flatUnitSOrthogonalVerticalEquiv (x : torus) :
    flatUnitSOrthogonal x ≃L[ℝ]
      (mfderiv 𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ)
        (𝓡 2) UnitVectors.proj (flatSphereBundle.unitSection x)).ker :=
  ((ContinuousLinearEquiv.ofEq _ _ (flatUnitSOrthogonal_def x)).trans
    (Bundle.orthogonalSpanEquivOfEq (flatSphereBundle.val_unitSection x))).trans
    (UnitVectors.mfderivProjKerEquiv (flatSphereBundle.unitSection x)).symm

/-- `flatUnitSOrthogonalVerticalEquiv x` is the inverse of `mfderivProjKerEquiv` at `ŝ x`, after
the identification of `ŝ^⊥` with the orthogonal complement of the vector of `ŝ x`. -/
theorem flatUnitSOrthogonalVerticalEquiv_def (x : torus) :
    flatUnitSOrthogonalVerticalEquiv x =
      ((ContinuousLinearEquiv.ofEq _ _ (flatUnitSOrthogonal_def x)).trans
        (Bundle.orthogonalSpanEquivOfEq (flatSphereBundle.val_unitSection x))).trans
        (UnitVectors.mfderivProjKerEquiv (flatSphereBundle.unitSection x)).symm :=
  (rfl)

/-- The derivative of the inclusion `UnitVectors.val` at `ŝ x` sends
`flatUnitSOrthogonalVerticalEquiv x w` to the image of `w` under the derivative at `ŝ x` of the
inclusion of the fibre over `x` in the total space of the flat rank-three bundle. -/
@[simp]
theorem mfderiv_val_flatUnitSOrthogonalVerticalEquiv_apply (x : torus)
    (w : flatUnitSOrthogonal x) :
    mfderiv 𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ)
        ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (fun p : flatSphereBundle ↦ p.val) (flatSphereBundle.unitSection x)
        (flatUnitSOrthogonalVerticalEquiv x w).val =
      mfderiv 𝓘(ℝ, flatVectorBundleCore.Fiber x) ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (TotalSpace.mk x :
          flatVectorBundleCore.Fiber x → TotalSpace (EuclideanSpace ℝ (Fin 3))
            flatVectorBundleCore.Fiber) (flatUnitS x)
        (w : flatVectorBundleCore.Fiber x) := by
  rw [flatUnitSOrthogonalVerticalEquiv_def, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.trans_apply,
    UnitVectors.mfderiv_val_mfderivProjKerEquiv_symm_orthogonalSpanEquivOfEq_apply,
    ContinuousLinearEquiv.coe_ofEq_apply]

/-- **`ŝ^⊥` is the vertical bundle along the unit section.** For any proof `hD` that the vertical
spaces of the flat sphere bundle form a smooth distribution, the isomorphisms
`flatUnitSOrthogonalVerticalEquiv x` form a smooth map from the total space of `ŝ^⊥` to that of
the pull-back along `ŝ` of the vertical bundle, with the bundle structure that `hD` gives. -/
theorem contMDiff_flatUnitSOrthogonalVerticalEquiv
    (hD : IsContMDiffDistribution
      𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ) ∞
      (finrank ℝ (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ) -
        finrank ℝ (EuclideanSpace ℝ (Fin 2)))
      fun p : flatSphereBundle ↦
        (mfderiv 𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ)
          (𝓡 2) UnitVectors.proj p).ker) :
    letI := hD.fiberBundle
    ContMDiff ((𝓡 2).prod 𝓘(ℝ, Fin 2 → ℝ))
      ((𝓡 2).prod 𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) ×
        EuclideanSpace ℝ (Fin 3)) - 1) → ℝ) - finrank ℝ (EuclideanSpace ℝ (Fin 2))) → ℝ)) ∞
      (fun v : TotalSpace (Fin 2 → ℝ) (fun x ↦ flatUnitSOrthogonal x) ↦
        TotalSpace.mk' (Fin (finrank ℝ (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) ×
            EuclideanSpace ℝ (Fin 3)) - 1) → ℝ) - finrank ℝ (EuclideanSpace ℝ (Fin 2))) → ℝ)
          (E := ((⟨flatSphereBundle.unitSection,
              flatSphereBundle.contMDiff_unitSection.continuous⟩ : C(torus, flatSphereBundle)) :
              torus → flatSphereBundle) *ᵖ fun p ↦
            (mfderiv
              𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ)
              (𝓡 2) UnitVectors.proj p).ker)
          v.proj (flatUnitSOrthogonalVerticalEquiv v.proj v.snd)) := by
  -- `ŝ^⊥` is the orthogonal complement of the vector of `ŝ`, so the general result applies.
  have h (v : TotalSpace (Fin 2 → ℝ) fun x ↦ flatUnitSOrthogonal x) :
      flatUnitSOrthogonalVerticalEquiv v.proj v.snd =
        (UnitVectors.mfderivProjKerEquiv (flatSphereBundle.unitSection v.proj)).symm
          (Bundle.orthogonalSpanEquivOfEq (flatSphereBundle.val_unitSection v.proj) v.snd) := by
    rw [flatUnitSOrthogonalVerticalEquiv_def, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.trans_apply]
    exact congrArg _ (congrArg _ (Subtype.ext (ContinuousLinearEquiv.coe_ofEq_apply _ _)))
  simp only [h]
  -- The bundle structure of `ŝ^⊥` is that of `x ↦ (ℝ ∙ ŝ x)ᗮ`, which `flatUnitSOrthogonal`
  -- unfolds to; `flatUnitSOrthogonal_def` cannot rewrite under the total space.
  exact UnitVectors.contMDiff_mfderivProjKerEquiv_symm_orthogonalSpanEquivOfEq
    flatSphereBundle.contMDiff_unitSection flatSphereBundle.val_unitSection
    hasLocalContMDiffSubbundleFrames_flatUnitSOrthogonal hD

end Vertical

/-- The model `ℝ²` of `ŝ^⊥` has twice the complex dimension of `ℂ`. -/
local instance : Fact (finrank ℝ (Fin 2 → ℝ) = 2 * finrank ℂ ℂ) := ⟨by simp⟩

section ChernNumber

/-- For every smooth two-form `Ω` on `ŝ^⊥` that tames the complex structure `w ↦ ŝ × w`, the first
Chern number of the symplectic bundle `(ŝ^⊥, Ω)` is that of `ŝ^⊥` with `w ↦ ŝ × w`, for the
orientation of the torus. For instance, `Ω` may be `SymplecticGeometry.flatUnitSOrthogonalForm`
(`SymplecticGeometry.tames_flatUnitSOrthogonalForm`). -/
theorem symplecticChernNumber_eq_chernNumber_flatUnitSOrthogonal
    {Ω : Bundle.ContMDiffTwoForm (𝓡 2) ⊤ (Fin 2 → ℝ) fun x ↦ flatUnitSOrthogonal x}
    (hΩ : Ω.Tames flatUnitSOrthogonalContMDiffComplexStructure) :
    Bundle.symplecticChernNumber
        (torus.o.toHomologicalOrientation (finrank_euclideanSpace_fin (n := 2)))
        (finrank_euclideanSpace_fin (n := 2)) ℂ Ω =
      Bundle.chernNumber
        (torus.o.toHomologicalOrientation (finrank_euclideanSpace_fin (n := 2)))
        (finrank_euclideanSpace_fin (n := 2)) ℂ flatUnitSOrthogonalComplexStructure.Fiber := by
  rw [Bundle.symplecticChernNumber_eq_chernNumber _ _ _ hΩ,
    toContinuousComplexStructure_flatUnitSOrthogonalContMDiffComplexStructure]

/-- **The vertical Chern number along `ŝ` is `±` that of `ŝ^⊥` with `w ↦ ŝ × w`.** The vertical
Chern number of the flat sphere bundle along the unit section `ŝ` is the first Chern number of
`ŝ^⊥` with the complex structure `w ↦ ŝ × w`, for the orientation of the torus, or its negative.
The vertical bundle along `ŝ` is `ŝ^⊥` (`SymplecticGeometry.flatUnitSOrthogonalVerticalEquiv`),
and on a bundle of rank two two nondegenerate forms give equal or opposite numbers. -/
theorem flatSphereBundle.verticalChernNumber_unitSection_eq_or_eq_neg :
    verticalChernNumber flatSphereBundle.isContMDiff_unitVectorsAtlas
        flatSphereBundle.hasStructureGroup_unitVectorsAtlas flatSphereBundle.unitSection
        flatSphereBundle.contMDiff_unitSection =
      Bundle.chernNumber
        (torus.o.toHomologicalOrientation (finrank_euclideanSpace_fin (n := 2)))
        (finrank_euclideanSpace_fin (n := 2)) ℂ flatUnitSOrthogonalComplexStructure.Fiber ∨
    verticalChernNumber flatSphereBundle.isContMDiff_unitVectorsAtlas
        flatSphereBundle.hasStructureGroup_unitVectorsAtlas flatSphereBundle.unitSection
        flatSphereBundle.contMDiff_unitSection =
      -Bundle.chernNumber
        (torus.o.toHomologicalOrientation (finrank_euclideanSpace_fin (n := 2)))
        (finrank_euclideanSpace_fin (n := 2)) ℂ flatUnitSOrthogonalComplexStructure.Fiber := by
  have hD := flatSphereBundle.isContMDiff_unitVectorsAtlas.isContMDiffDistribution_ker_mfderiv
    (m := ∞) le_rfl
  let := hD.fiberBundle; let := hD.vectorBundle
  rw [← symplecticChernNumber_eq_chernNumber_flatUnitSOrthogonal tames_flatUnitSOrthogonalForm]
  exact verticalChernNumber_eq_or_eq_neg_symplecticChernNumber _ _ _ _ hD (by simp) ℂ _
    (contMDiff_flatUnitSOrthogonalVerticalEquiv hD) isNondegenerate_flatUnitSOrthogonalForm

/-- The vertical Chern number of the flat sphere bundle along `ŝ` is congruent modulo `2` to the
first Chern number of `ŝ^⊥` with the complex structure `w ↦ ŝ × w`. -/
theorem flatSphereBundle.verticalChernNumber_unitSection_modEq :
    verticalChernNumber flatSphereBundle.isContMDiff_unitVectorsAtlas
        flatSphereBundle.hasStructureGroup_unitVectorsAtlas flatSphereBundle.unitSection
        flatSphereBundle.contMDiff_unitSection ≡
      Bundle.chernNumber
        (torus.o.toHomologicalOrientation (finrank_euclideanSpace_fin (n := 2)))
        (finrank_euclideanSpace_fin (n := 2)) ℂ flatUnitSOrthogonalComplexStructure.Fiber
        [ZMOD 2] := by
  have hD := flatSphereBundle.isContMDiff_unitVectorsAtlas.isContMDiffDistribution_ker_mfderiv
    (m := ∞) le_rfl
  let := hD.fiberBundle; let := hD.vectorBundle
  rw [← symplecticChernNumber_eq_chernNumber_flatUnitSOrthogonal tames_flatUnitSOrthogonalForm]
  exact verticalChernNumber_modEq_symplecticChernNumber _ _ _ _ hD (by simp) ℂ _
    (contMDiff_flatUnitSOrthogonalVerticalEquiv hD) isNondegenerate_flatUnitSOrthogonalForm

end ChernNumber

/-! ### The pull-back of the flat sphere bundle to a surface -/

variable {S : ClosedConnectedOrientedSurface} (f : C^∞⟮𝓡 2, S; 𝓡 2, torus⟯)

/-- The pull-back of the flat sphere bundle along a smooth map `f : S → torus`: the unit vectors
`SymplecticGeometry.Bundle.UnitVectors` of the pull-back `f *ᵖ flatVectorBundleCore.Fiber` of the
flat rank-three bundle, whose fibre over `x` is the fibre of `flatVectorBundleCore` over `f x` with
the inner product of `ℝ³`. Its topology, its smooth structure and its projection are those of
`UnitVectors`, since the pull-back is a smooth Riemannian bundle over `S`
(`Bundle.Pullback.instIsContMDiffRiemannianBundle`). -/
abbrev flatSphereBundle.pullback : Type :=
  SymplecticGeometry.Bundle.UnitVectors (EuclideanSpace ℝ (Fin 3))
    ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)

namespace flatSphereBundle.pullback

open SymplecticGeometry.Bundle (UnitVectors unitVectorsAtlas)

/-- The map of the pull-back of the flat sphere bundle to the flat sphere bundle over `f`: a unit
vector of the fibre over `x` is a unit vector of the fibre of the flat bundle over `f x`. -/
noncomputable def lift (p : pullback f) : flatSphereBundle :=
  UnitVectors.mk (Pullback.lift f p.val) p.norm_val

/-- The map to the flat sphere bundle is `Bundle.Pullback.lift f` on the underlying vectors. -/
theorem lift_def (p : pullback f) : lift f p = UnitVectors.mk (Pullback.lift f p.val) p.norm_val :=
  (rfl)

/-- The map to the flat sphere bundle lies over `f`. -/
@[simp]
theorem proj_lift (p : pullback f) : UnitVectors.proj (lift f p) = f (UnitVectors.proj p) := by
  rw [lift_def, UnitVectors.proj_def p]
  exact (UnitVectors.proj_mk _ _).trans (Pullback.lift_proj _ _)

/-- The map to the flat sphere bundle is continuous. -/
theorem continuous_lift : Continuous (lift f) :=
  UnitVectors.continuous_mk ((Pullback.continuous_lift _ _ f).comp UnitVectors.continuous_val) _

/-- The map to the flat sphere bundle is smooth: on the total spaces it is the smooth map
`Bundle.Pullback.lift f`. -/
theorem contMDiff_lift :
    ContMDiff 𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ)
      𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ) ∞
      (lift f) :=
  UnitVectors.isSmoothEmbedding_val.contMDiff_iff_comp.2
    (((Pullback.contMDiff_lift f f.contMDiff).comp UnitVectors.contMDiff_val).congr fun p ↦ by
      rw [Function.comp_apply, lift_def]; exact UnitVectors.val_mk _ _)

/-- The charts `trivializationAt ℝ³ _ x` of the pull-back of the flat rank-three bundle preserve
the norms of the fibres, as the charts of the flat bundle at `f x` do. -/
theorem norm_trivializationAt_snd (x : S)
    (q : TotalSpace (EuclideanSpace ℝ (Fin 3)) ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)) :
    ‖(trivializationAt (EuclideanSpace ℝ (Fin 3))
      ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber) x q).2‖ = ‖q.snd‖ := by
  rw [Pullback.trivializationAt_snd]
  exact (isQuotientCoveringMap_npowTorus 2).norm_trivializationAt_associatedCore_snd _
    norm_kleinFourRep_apply (f x) (Pullback.lift f q)

/-- The atlas `SymplecticGeometry.Bundle.unitVectorsAtlas` of the pull-back of the flat sphere
bundle, whose chart at `x` is the pull-back of the chart `trivializationAt ℝ³ _ (f x)` of the
flat rank-three bundle on unit vectors, is smooth. -/
theorem isContMDiff_unitVectorsAtlas :
    (unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)).IsContMDiff ∞ (𝓡 2)
      𝓘(ℝ, ℂ)
      𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ) :=
  SymplecticGeometry.Bundle.isContMDiff_unitVectorsAtlas (I := 𝓡 2)
    ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber) fun x q _ ↦ norm_trivializationAt_snd f x q

/-- The coordinate changes of the atlas `SymplecticGeometry.Bundle.unitVectorsAtlas` of the
pull-back of the flat sphere bundle are orientation-preserving diffeomorphisms of `OnePoint ℂ`:
over `x` they are those of the flat sphere bundle over `f x`, the half-turns `kleinFourRep k` read
on the Riemann sphere. -/
theorem hasStructureGroup_unitVectorsAtlas :
    (unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)).HasStructureGroup
      diffPlus := by
  refine SymplecticGeometry.Bundle.hasStructureGroup_unitVectorsAtlas _
    (fun x q _ ↦ norm_trivializationAt_snd f x q) fun b b' x hx hx' ↦ ?_
  -- The charts of the pull-back are the pull-backs of the charts of the flat bundle
  -- (`FiberBundle.pullback`), whose base sets are preimages under `f`.
  simp only [trivializationAt, FiberBundle.pullback_trivializationAt',
    Trivialization.pullback_baseSet, Set.mem_preimage] at hx hx' ⊢
  rw [Trivialization.coordChangeL_pullback]
  exact det_coordChangeL_trivializationAt_flatVectorBundleCore hx hx'

/-- The coordinate changes of the atlas `unitVectorsAtlas` of the pull-back of the flat sphere
bundle preserve the Fubini–Study form `OnePoint.fubiniStudyForm`: over `x` they are those of the
flat sphere bundle over `f x`, half-turns of the Riemann sphere. -/
theorem hasStructureGroup_fubiniStudyForm_unitVectorsAtlas :
    (unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)).HasStructureGroup
      (SmoothForm.diffeomorphStabilizer OnePoint.fubiniStudyForm) :=
  SymplecticGeometry.Bundle.hasStructureGroup_fubiniStudyForm_unitVectorsAtlas _
    (fun x q _ ↦ norm_trivializationAt_snd f x q) fun b b' x hx hx' ↦ by
      simp only [VectorBundle.baseSet_trivializationAt_pullback, Set.mem_preimage,
        VectorBundle.coordChangeL_trivializationAt_pullback] at hx hx' ⊢
      exact det_coordChangeL_trivializationAt_flatVectorBundleCore hx hx'

/-- The coordinate changes of the atlas `unitVectorsAtlas` of the pull-back of the flat sphere
bundle are locally constant in the base point: over `y` they are those of the flat sphere bundle
over `f y`. -/
theorem eventuallyEq_coordChange_unitVectorsAtlas {b b' x : S}
    (hx : x ∈ ((unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)).trivAt b).baseSet)
    (hx' :
      x ∈ ((unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)).trivAt b').baseSet) :
    (fun y ↦ ((unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)).trivAt
        b).coordChange
          ((unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)).trivAt b') y)
      =ᶠ[nhds x] fun _ ↦ ((unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)).trivAt
        b).coordChange
          ((unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)).trivAt b') x := by
  rw [SymplecticGeometry.Bundle.unitVectorsAtlas_trivAt_baseSet] at hx hx'
  refine SymplecticGeometry.Bundle.eventuallyEq_coordChange_unitVectorsAtlas
    (fun q _ ↦ norm_trivializationAt_snd f b q) (fun q _ ↦ norm_trivializationAt_snd f b' q) hx hx'
    ?_
  simp only [VectorBundle.baseSet_trivializationAt_pullback, Set.mem_preimage,
    VectorBundle.coordChangeL_trivializationAt_pullback] at hx hx' ⊢
  exact (f.contMDiff.continuous.tendsto x).eventually
    (eventuallyEq_coordChangeL_trivializationAt_flatVectorBundleCore hx hx')

/-- The vertical Chern number of `SymplecticGeometry.verticalChernNumber` is defined for the
sections of the pull-back of the flat sphere bundle. -/
noncomputable example (s : S → pullback f)
    (hs : ContMDiff (𝓡 2)
      𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ) ∞ s) :
    ℤ :=
  verticalChernNumber (isContMDiff_unitVectorsAtlas f) (hasStructureGroup_unitVectorsAtlas f) s
    hs

/-- The classification `SymplecticGeometry.exists_diffeomorph_prod_xor_ruledSurface` applies to
the pull-back of the flat sphere bundle: it is diffeomorphic over `S` to exactly one of
`S × OnePoint ℂ` and `ruledSurface S`. -/
example :
    Xor (∃ Φ : pullback f ≃ₘ⟮𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) ×
        EuclideanSpace ℝ (Fin 3)) - 1) → ℝ), (𝓡 2).prod 𝓘(ℝ, ℂ)⟯ (S × OnePoint ℂ),
          ∀ y, (Φ y).1 = UnitVectors.proj y)
      (∃ Φ : pullback f ≃ₘ⟮𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) ×
        EuclideanSpace ℝ (Fin 3)) - 1) → ℝ), (𝓡 2).prod 𝓘(ℝ, ℂ)⟯ ruledSurface S,
          ∀ y, ruledSurface.proj S (Φ y) = UnitVectors.proj y) :=
  exists_diffeomorph_prod_xor_ruledSurface (isContMDiff_unitVectorsAtlas f)
    (hasStructureGroup_unitVectorsAtlas f)

/-! ### The pulled-back unit section and its vertical bundle -/

/-- The pull-back `f^*ŝ` of the unit section: over `x`, the unit vector `ŝ (f x)` of the fibre of
the flat bundle over `f x`, as the normalization of the pulled-back section `x ↦ s (f x)`. -/
noncomputable def unitSection : S → pullback f :=
  UnitVectors.normalizedSection (EuclideanSpace ℝ (Fin 3))
    (V := (f : S → torus) *ᵖ flatVectorBundleCore.Fiber)
    (fun x ↦ (flatSectionS (f x) : ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber) x))
    fun x ↦ flatSectionS_ne_zero (f x)

/-- `f^*ŝ` is the normalization of the pulled-back section `x ↦ s (f x)`. -/
theorem unitSection_def :
    unitSection f = UnitVectors.normalizedSection (EuclideanSpace ℝ (Fin 3))
      (V := (f : S → torus) *ᵖ flatVectorBundleCore.Fiber)
      (fun x ↦ (flatSectionS (f x) : ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber) x))
      fun x ↦ flatSectionS_ne_zero (f x) :=
  (rfl)

/-- The vector of `f^*ŝ` at `x` is `ŝ (f x)`. -/
@[simp]
theorem val_unitSection (x : S) :
    (unitSection f x).val =
      ⟨x, (flatUnitS (f x) : ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber) x)⟩ := by
  rw [unitSection_def]
  -- The two sides differ only in the norm and scalar multiplication instances, those of the
  -- pull-back fibre against those of the fibre over `f x`, which agree by definition.
  exact (UnitVectors.val_normalizedSection _ _ x).trans (by rw [flatUnitS_def]; rfl)

/-- `f^*ŝ` is a section of the pull-back of the flat sphere bundle. -/
@[simp]
theorem proj_unitSection (x : S) : UnitVectors.proj (unitSection f x) = x := by
  rw [UnitVectors.proj_def, val_unitSection]

/-- The map to the flat sphere bundle sends `f^*ŝ x` to `ŝ (f x)`. -/
theorem lift_unitSection (x : S) :
    lift f (unitSection f x) = flatSphereBundle.unitSection (f x) := by
  ext1
  rw [lift_def, flatSphereBundle.val_unitSection]
  refine (UnitVectors.val_mk _ _).trans ?_
  rw [val_unitSection]
  rfl

/-- The pulled-back section `x ↦ s (f x)` of `f *ᵖ flatVectorBundleCore.Fiber` is smooth. -/
private theorem contMDiff_flatSectionS_comp :
    ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 3))
        (E := (f : S → torus) *ᵖ flatVectorBundleCore.Fiber) x (flatSectionS (f x)) :=
  (Bundle.Pullback.contMDiff_iff f f.contMDiff).2
    ⟨contMDiff_id, contMDiff_flatSectionS.comp f.contMDiff⟩

/-- `f^*ŝ` is a smooth section of the pull-back of the flat sphere bundle. -/
theorem contMDiff_unitSection :
    ContMDiff (𝓡 2)
      𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ) ∞
      (unitSection f) :=
  UnitVectors.contMDiff_normalizedSection le_rfl (contMDiff_flatSectionS_comp f) _

/-- The fibre of `f *ᵖ ŝ^⊥` over `x`, the plane `ŝ^⊥` over `f x`, is the orthogonal complement of
`ŝ (f x)` in the fibre of `f *ᵖ flatVectorBundleCore.Fiber` over `x`: the identity on vectors. -/
noncomputable def unitSectionOrthogonalEquiv (x : S) :
    ((f : S → torus) *ᵖ fun y ↦ flatUnitSOrthogonal y) x ≃L[ℝ]
      ((ℝ ∙ (flatUnitS (f x) : ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber) x))ᗮ :
        Submodule ℝ (((f : S → torus) *ᵖ flatVectorBundleCore.Fiber) x)) :=
  ContinuousLinearEquiv.refl ℝ _

/-- `unitSectionOrthogonalEquiv f x` does not change the underlying vector. -/
@[simp]
theorem coe_unitSectionOrthogonalEquiv_apply (x : S)
    (w : ((f : S → torus) *ᵖ fun y ↦ flatUnitSOrthogonal y) x) :
    (unitSectionOrthogonalEquiv f x w : ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber) x) =
      (w : flatUnitSOrthogonal (f x)).val :=
  (rfl)

/-- The fibre of `f *ᵖ ŝ^⊥` over `x` is isomorphic to the vertical space of the pull-back of the
flat sphere bundle at `f^*ŝ x`, the kernel of the derivative of its projection there: by
`unitSectionOrthogonalEquiv` and the inverse of
`SymplecticGeometry.Bundle.UnitVectors.mfderivProjKerEquiv`. -/
noncomputable def unitSectionVerticalEquiv (x : S) :
    ((f : S → torus) *ᵖ fun y ↦ flatUnitSOrthogonal y) x ≃L[ℝ]
      (mfderiv 𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ)
        (𝓡 2) UnitVectors.proj (unitSection f x)).ker :=
  ((unitSectionOrthogonalEquiv f x).trans
    (Bundle.orthogonalSpanEquivOfEq (val_unitSection f x))).trans
    (UnitVectors.mfderivProjKerEquiv (unitSection f x)).symm

/-- `unitSectionVerticalEquiv f x` is the inverse of `mfderivProjKerEquiv` at `f^*ŝ x`, after
`unitSectionOrthogonalEquiv f x`. -/
theorem unitSectionVerticalEquiv_def (x : S) :
    unitSectionVerticalEquiv f x =
      ((unitSectionOrthogonalEquiv f x).trans
        (Bundle.orthogonalSpanEquivOfEq (val_unitSection f x))).trans
        (UnitVectors.mfderivProjKerEquiv (unitSection f x)).symm :=
  (rfl)

/-- The vertical vector `unitSectionVerticalEquiv f x w` at `f^*ŝ x` is the derivative, at
`ŝ (f x)`, of the inclusion of the fibre over `x`, applied to `w`. -/
@[simp]
theorem mfderiv_val_unitSectionVerticalEquiv_apply (x : S)
    (w : ((f : S → torus) *ᵖ fun y ↦ flatUnitSOrthogonal y) x) :
    mfderiv 𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ)
        ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (fun p : pullback f ↦ p.val) (unitSection f x)
        (unitSectionVerticalEquiv f x w).val =
      mfderiv 𝓘(ℝ, ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber) x)
        ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (TotalSpace.mk x : ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber) x →
          TotalSpace (EuclideanSpace ℝ (Fin 3)) ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber))
        (flatUnitS (f x))
        (w : flatUnitSOrthogonal (f x)).val := by
  rw [unitSectionVerticalEquiv_def, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.trans_apply]
  exact UnitVectors.mfderiv_val_mfderivProjKerEquiv_symm_orthogonalSpanEquivOfEq_apply
    (val_unitSection f x) _

/-- **`f *ᵖ ŝ^⊥` is the vertical bundle along `f^*ŝ`.** For any proof `hD` that the vertical
spaces of the pull-back of the flat sphere bundle form a smooth distribution, the isomorphisms
`unitSectionVerticalEquiv f x` form a smooth map from the total space of `f *ᵖ ŝ^⊥` to that of
the pull-back along `f^*ŝ` of the vertical bundle, with the bundle structure that `hD` gives. -/
theorem contMDiff_unitSectionVerticalEquiv
    (hD : IsContMDiffDistribution
      𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ) ∞
      (finrank ℝ (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ) -
        finrank ℝ (EuclideanSpace ℝ (Fin 2)))
      fun p : pullback f ↦
        (mfderiv 𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ)
          (𝓡 2) UnitVectors.proj p).ker) :
    letI := hD.fiberBundle
    ContMDiff ((𝓡 2).prod 𝓘(ℝ, Fin 2 → ℝ))
      ((𝓡 2).prod 𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) ×
        EuclideanSpace ℝ (Fin 3)) - 1) → ℝ) - finrank ℝ (EuclideanSpace ℝ (Fin 2))) → ℝ)) ∞
      (fun v : TotalSpace (Fin 2 → ℝ) ((f : S → torus) *ᵖ fun y ↦ flatUnitSOrthogonal y) ↦
        TotalSpace.mk' (Fin (finrank ℝ (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) ×
            EuclideanSpace ℝ (Fin 3)) - 1) → ℝ) - finrank ℝ (EuclideanSpace ℝ (Fin 2))) → ℝ)
          (E := ((⟨unitSection f, (contMDiff_unitSection f).continuous⟩ : C(S, pullback f)) :
              S → pullback f) *ᵖ fun p ↦
            (mfderiv
              𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ)
              (𝓡 2) UnitVectors.proj p).ker)
          v.proj (unitSectionVerticalEquiv f v.proj v.snd)) := by
  let := hD.fiberBundle
  have hσ : ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 3))
        (E := (f : S → torus) *ᵖ flatVectorBundleCore.Fiber) x (flatUnitS (f x)) :=
    (UnitVectors.contMDiff_val.comp (contMDiff_unitSection f)).congr
      fun x ↦ (val_unitSection f x).symm
  have hW := Bundle.hasLocalContMDiffSubbundleFrames_orthogonal_span_singleton hσ
    (fun x ↦ flatUnitS_ne_zero (f x)) (E := (f : S → torus) *ᵖ flatVectorBundleCore.Fiber)
    (k := 2) (by simp)
  let := subbundleTopology (EuclideanSpace ℝ (Fin 3)) (F' := Fin 2 → ℝ)
    (E := (f : S → torus) *ᵖ flatVectorBundleCore.Fiber)
    fun x ↦ (ℝ ∙ (flatUnitS (f x) : ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber) x))ᗮ
  let := hW.fiberBundle
  -- The identity on vectors is smooth from `f *ᵖ ŝ^⊥` to the subbundle `x ↦ (ℝ ∙ ŝ (f x))ᗮ` of
  -- `f *ᵖ ℝ³`: both include smoothly in `f *ᵖ ℝ³`.
  have hΦ := hW.contMDiff_totalSpace_mk le_rfl
    (Bundle.Pullback.contMDiff_fiberwise (fun y (w : flatUnitSOrthogonal y) ↦
        (w : flatVectorBundleCore.Fiber y))
      hasLocalContMDiffSubbundleFrames_flatUnitSOrthogonal.contMDiff_totalSpace_inclusion f
      f.contMDiff)
    fun v ↦ (unitSectionOrthogonalEquiv f v.proj v.snd).property
  refine (UnitVectors.contMDiff_mfderivProjKerEquiv_symm_orthogonalSpanEquivOfEq
    (contMDiff_unitSection f) (val_unitSection f) hW hD |>.comp hΦ).congr fun v ↦ ?_
  rw [unitSectionVerticalEquiv_def, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.trans_apply]
  -- What is left is that `unitSectionOrthogonalEquiv`, the identity, sends `v.snd` to the
  -- vector `v.snd` of the subbundle, which holds by definition.
  rfl

section ChernNumber

/-- **The vertical Chern number along `f^*ŝ` and the degree.** The vertical Chern number of the
pull-back of the flat sphere bundle along `f^*ŝ` is congruent modulo `2` to the mapping degree of
`f` times the first Chern number of `ŝ^⊥` with the complex structure `w ↦ ŝ × w`, for the
orientations of `S` and of the torus. -/
theorem verticalChernNumber_unitSection_modEq :
    verticalChernNumber (isContMDiff_unitVectorsAtlas f) (hasStructureGroup_unitVectorsAtlas f)
        (unitSection f) (contMDiff_unitSection f) ≡
      degree S.o torus.o f * Bundle.chernNumber
        (torus.o.toHomologicalOrientation (finrank_euclideanSpace_fin (n := 2)))
        (finrank_euclideanSpace_fin (n := 2)) ℂ flatUnitSOrthogonalComplexStructure.Fiber
        [ZMOD 2] := by
  have hD := (isContMDiff_unitVectorsAtlas f).isContMDiffDistribution_ker_mfderiv
    (m := ∞) le_rfl
  let := hD.fiberBundle; let := hD.vectorBundle
  have h := verticalChernNumber_modEq_symplecticChernNumber (isContMDiff_unitVectorsAtlas f)
    (hasStructureGroup_unitVectorsAtlas f) (unitSection f) (contMDiff_unitSection f) hD (by simp)
    ℂ _ (contMDiff_unitSectionVerticalEquiv f hD)
    (isNondegenerate_flatUnitSOrthogonalForm.pullback f f.contMDiff)
  rwa [Bundle.symplecticChernNumber_pullback _ finrank_euclideanSpace_fin ℂ _
      finrank_euclideanSpace_fin isNondegenerate_flatUnitSOrthogonalForm,
    symplecticChernNumber_eq_chernNumber_flatUnitSOrthogonal tames_flatUnitSOrthogonalForm,
    Manifold.Orientation.degree_toHomologicalOrientation_eq_degree
      (E := EuclideanSpace ℝ (Fin 2)) finrank_euclideanSpace_fin _ _ (f.contMDiff.of_le (by simp))
      (map_continuous f).isProperMap] at h


end ChernNumber

end flatSphereBundle.pullback

end SymplecticGeometry

end
