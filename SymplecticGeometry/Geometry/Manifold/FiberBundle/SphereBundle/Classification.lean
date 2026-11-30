/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Diffeomorphism.Sphere.ComplexStructure
public import SymplecticGeometry.Geometry.Diffeomorphism.Sphere.Rotation
public import SymplecticGeometry.Geometry.Manifold.Complex.Orientation
public import SymplecticGeometry.Geometry.Manifold.Distribution.VectorBundle
public import SymplecticGeometry.Geometry.Manifold.Distribution.TwoForm
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.MapFiber
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.StructureGroup
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.ChernNumber.Gluing
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Hermitian.CircleBundle
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Hermitian.FrameMap
public import SymplecticGeometry.Geometry.Manifold.Orientation.PositiveForm
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.ChernNumber.Axioms
public import SymplecticGeometry.Geometry.Symplectic.Fibration.Basic
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.Associated.Circle
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.Associated.FixedPoint
import SymplecticGeometry.Geometry.Manifold.FiberBundle.SphereBundle.ClutchingLineBundle
import SymplecticGeometry.Geometry.Manifold.FiberBundle.SphereBundle.Clutching
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.CoordinateDisc.Existence
import SymplecticGeometry.Geometry.Manifold.FiberBundle.Vertical
import SymplecticGeometry.Geometry.Manifold.VectorBundle.ChernNumber.Basic
public import SymplecticGeometry.Geometry.Symplectic.Fibration.AreaForm
public import SymplecticGeometry.Geometry.Symplectic.Fibration.ChernClass
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Power.Basic
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Power.ChernNumber
import TauCeti.Geometry.Manifold.Instances.OnePoint.FubiniStudy
import TauCeti.Geometry.Manifold.FiberBundle.Associated.Principal

/-!
# Oriented sphere bundles over a surface: vertical Chern number, ruled surface, classification

Let `proj : M → S` be an oriented `S²`-bundle over a closed connected oriented surface `S`: a
smooth atlas `A` of `proj` with model fibre `OnePoint ℂ` whose coordinate changes lie in
`diffPlus`. The vertical spaces of `proj` form a smooth plane bundle over `M`, and its pull-back
along a smooth map `s : S → M`, typically a section, is a plane bundle over `S`. A two-form `τ`
on `M` that is nondegenerate on the vertical spaces makes it a symplectic bundle of rank two
(`SymplecticGeometry.verticalSymplecticSurfaceBundle`). The vertical Chern number
`SymplecticGeometry.verticalChernNumber` is its first Chern number for a form `τ` whose
pull-back to every fibre is positive for the complex orientation of `OnePoint ℂ`. Such a form
exists because the coordinate changes preserve that orientation
(`TauCeti.MapFiber.Atlas.exists_restricts_isPositive_area`), and the number does not depend on
which one is taken.

The second half builds the oriented `S²`-bundles that come from circle bundles. For a smooth
principal `Circle`-bundle `P`, the circle acts on `OnePoint ℂ` by the rotations
`u • z = u⁻¹ * z` (`OnePoint.circleAction`), and the associated bundle
`P ×_{S¹} OnePoint ℂ` (Tau Ceti's `TauCeti.AssociatedBundle Circle P (OnePoint ℂ)`) is a smooth
fibre bundle (`TauCeti.AssociatedBundle.instContMDiffFiberBundleCircle` of
`FiberBundle/Associated/Circle.lean`), whose atlas
`TauCeti.ManifoldTotalSpace.mapFiberAtlas` is smooth
(`TauCeti.ManifoldTotalSpace.isContMDiff_mapFiberAtlas`) with coordinate changes in `diffPlus`,
since rotations are Möbius transformations. The fixed points `0` and `∞` of the rotations give
its two pole sections `x ↦ [p, 0]` and `x ↦ [p, ∞]`, the sections
`TauCeti.AssociatedBundle.fixedPointSection` of `FiberBundle/Associated/FixedPoint.lean`. Along
them the vertical bundle is a power of `P` (`Power/Basic.lean`): the rotation by `u` has
derivative `u⁻¹` at `0` and, in the coordinate `z⁻¹`, `u` at `∞`, so the isomorphisms
`TauCeti.AssociatedBundle.fixedPointVerticalEquiv` of the model `ℂ` identify
`SymplecticGeometry.PowerBundle P (-1)` with the vertical bundle along the section through `0`, and
`PowerBundle P 1` with the one along the section through `∞`. For the unitary frames `P` of a
complex line bundle `V` with a smooth Hermitian metric, these isomorphisms carry a form positive on
the fibres to a form taming multiplication by `i`, and `PowerBundle P k` has first Chern number
`k` times that of `V` (`SymplecticGeometry.PowerBundle.chernNumber_power` of
`Power/ChernNumber.lean`); so the vertical Chern numbers along the two pole sections are `-c₁(V)`
and `c₁(V)`. The
ruled surface `SymplecticGeometry.ruledSurface S` is the case where `P` is the unitary frame bundle
of the clutching line bundle `Bundle.clutchingLineBundle` of `ChernNumber/Gluing.lean`, with
its metric `Bundle.clutchingMetric`, for one coordinate disc `φ` of `S` chosen once and `k = 1`;
it is the model of McDuff–Salamon, Exercise 6.2.4.

The last section proves the classification, McDuff–Salamon, Lemma 6.2.3. By
`SymplecticGeometry.exists_rotationClutching` and
`SymplecticGeometry.rotationClutching_iso_associated` of `SphereBundle/Clutching.lean`, every
oriented `S²`-bundle over `S` is the associated sphere bundle of a clutching line bundle, and by
`SymplecticGeometry.associatedSphereBundle_iso_of_chernNumber_modEq` only the parity of its Chern
number matters. With exponent `0` that bundle is the product, glued from identity
trivializations; with exponent `1` it is the ruled surface. The vertical Chern number along the
section through `∞` tells the two apart: it is the Chern number of the line bundle, and it is even
on the product.

## Main definitions

* `SymplecticGeometry.verticalSymplecticSurfaceBundle hA τ hτ s hs`: the pull-back along `s` of
  the vertical bundle of `proj`, with the restriction of a vertically nondegenerate form `τ`.
* `SymplecticGeometry.verticalChernNumber hA hH s hs`: its first Chern number, for a form chosen
  positive on the fibres.
* `SymplecticGeometry.ruledSurface S`: the ruled surface over `S`, with its projection
  `SymplecticGeometry.ruledSurface.proj S`, its atlas `SymplecticGeometry.ruledSurfaceAtlas S`
  and the coordinate disc `SymplecticGeometry.ruledSurfaceDisc S` it is clutched along.
* `SymplecticGeometry.poleSection S z hz`: the section of the ruled surface through a point `z`
  fixed by the rotations, `0` or `∞`.
* `SymplecticGeometry.PowerBundle.verticalEquivZero IB P b`,
  `SymplecticGeometry.PowerBundle.verticalEquivInfty IB P b`: the isomorphisms from the fibres of
  `PowerBundle P (-1)` and of `PowerBundle P 1` onto the vertical spaces of
  `P ×_{S¹} OnePoint ℂ` along the sections through `0` and through `∞`.

## Main results

* `SymplecticGeometry.symplecticChernNumber_verticalSymplecticSurfaceBundle`: the number of the
  bundle, read on the pull-back of the vertical distribution with any complex model.
* `SymplecticGeometry.symplecticChernNumber_verticalSymplecticSurfaceBundle_eq`: forms that are
  positive multiples of each other on the vertical spaces give the same number.
* `SymplecticGeometry.verticalChernNumber_eq_symplecticChernNumber`: every form whose pull-backs
  to the fibres are positive for the complex orientation gives the number `verticalChernNumber`.
  Two such forms are positive multiples of each other on each vertical space
  (`TauCeti.MapFiber.Atlas.exists_pos_bilinFormAt_apply_eq_mul_of_isPositive`).
* `SymplecticGeometry.symplecticChernNumber_modEq_verticalChernNumber`: every smooth
  nondegenerate form on the pull-back of the vertical bundle has a first Chern number congruent
  to `verticalChernNumber` modulo `2`, by `symplecticChernNumber_modEq_two`.
* `SymplecticGeometry.verticalChernNumber_eq_symplecticChernNumber_pushforward_symm`: a smooth
  family of fibrewise isomorphisms `Ψ` from a bundle `E` onto the pull-back of the vertical bundle
  computes `verticalChernNumber` on `E`, with the pull-back along `Ψ` of a form positive on the
  fibres (`symplecticChernNumber_congr`). The proofs of `even_verticalChernNumber_prod`,
  `verticalChernNumber_modEq_of_diffeomorph` and `verticalChernNumber_fixedPointSection` go
  through it.
* `SymplecticGeometry.verticalChernNumber_eq_or_eq_neg_symplecticChernNumber` and
  `SymplecticGeometry.verticalChernNumber_modEq_symplecticChernNumber`: when `E` has rank two,
  every smooth nondegenerate form on `E` gives the vertical Chern number or its negative, and so
  a number of the same parity, by `symplecticChernNumber_eq_or_eq_neg` and
  `symplecticChernNumber_modEq_two`.
* `SymplecticGeometry.even_verticalChernNumber_prod`: on the product `S × OnePoint ℂ`, the
  section `x ↦ (x, g x)` of every smooth `g` has even vertical Chern number, since the
  derivatives of `v ↦ (x, v)` identify the pull-back of the vertical bundle with the pull-back
  of the tangent bundle of `OnePoint ℂ` along `g` (`mfderivProdMkKerEquiv`), whose forms have
  even numbers by `Bundle.even_symplecticChernNumber_pullback_tangent` with the Fubini–Study
  form `OnePoint.fubiniStudyForm` as area form.
* `SymplecticGeometry.verticalChernNumber_modEq_of_diffeomorph`: a diffeomorphism over `S`
  between two oriented `S²`-bundles keeps the parity of the vertical Chern number, along `s` and
  along its image. Its derivatives on the vertical spaces
  (`Diffeomorph.contMDiff_mfderivKerEquiv`) carry a chosen form on the first bundle to a
  nondegenerate form on the second with the same number (`symplecticChernNumber_congr`).
* `SymplecticGeometry.even_verticalChernNumber_of_diffeomorph_prod`: an oriented `S²`-bundle
  diffeomorphic over `S` to the product has even vertical Chern number along every section, by
  the two previous results.
* `SymplecticGeometry.hasStructureGroup_mapFiberAtlas_circle`: the atlas of
  `P ×_{S¹} OnePoint ℂ` has structure group `diffPlus`, for every principal circle bundle `P`.
* `SymplecticGeometry.PowerModel.toTangentSpace_smul_zero`,
  `SymplecticGeometry.PowerModel.toTangentSpace_smul_infty`: the circle acts on the tangent space
  of the sphere at `0` with weight `-1`, and at `∞` with weight `1`.
* `SymplecticGeometry.PowerBundle.contMDiff_verticalEquivZero`,
  `SymplecticGeometry.PowerBundle.contMDiff_verticalEquivInfty`: these isomorphisms form smooth
  maps into the pull-backs of the vertical bundle along the pole sections, in the form that
  `SymplecticGeometry.Bundle.symplecticChernNumber_congr` takes.
* `SymplecticGeometry.PowerBundle.bilinFormAt_verticalEquivZero_I_smul_pos`,
  `SymplecticGeometry.PowerBundle.bilinFormAt_verticalEquivInfty_I_smul_pos`: for a two-form `τ`
  whose pull-backs to the fibres are positive for the complex orientation of `OnePoint ℂ`,
  `τ(Φ e, Φ (i e)) > 0` for these isomorphisms `Φ` and every nonzero `e`: this is what taming
  asks of the pull-back of `τ` to the power bundle, for multiplication by `i`. The pull-back of
  `τ` along `w ↦ [p, w]` is positive (`TauCeti.AssociatedBundle.isPositive_mpullback_mk`), since
  the rotations preserve the complex orientation (`OnePoint.isOrientationPreservingAt_circle_smul`),
  and a form positive for it is positive on `(v, i v)`
  (`SymplecticGeometry.apply_pos_of_isPositiveAt_complexCurveOrientation`).
* `SymplecticGeometry.verticalChernNumber_fixedPointSection`: the vertical Chern number along the
  section through a fixed point where the circle acts with weight `k` is `k * c₁(V)`.
* `SymplecticGeometry.verticalChernNumber_poleSection`: along the sections through `0` and `∞`,
  the vertical Chern numbers are `-c₁(V)` and `c₁(V)`.
* `SymplecticGeometry.isContMDiff_ruledSurfaceAtlas`,
  `SymplecticGeometry.hasStructureGroup_ruledSurfaceAtlas`: the ruled surface is an oriented
  `S²`-bundle over `S`.
* `SymplecticGeometry.contMDiff_poleSection`, `SymplecticGeometry.ruledSurface.proj_poleSection`:
  its pole sections are smooth sections.
* `SymplecticGeometry.verticalChernNumber_poleSection_ruledSurface`: the clutching line bundle of
  the ruled surface has first Chern number `1`
  (`SymplecticGeometry.Bundle.chernNumber_clutchingLineBundle_unique`), so the
  vertical Chern numbers of its pole sections are `-1` and `1`.
* `SymplecticGeometry.diffeomorphicOver_associatedBundle_of_chernNumber_eq`: for two Hermitian
  line bundles over `S` with equal first Chern numbers, the associated bundles
  `P ×_{S¹} OnePoint ℂ` are diffeomorphic over `S`. The isomorphism property of the first Chern
  number (`SymplecticSurfaceBundle.symplecticChernNumber_nonempty_iso_iff`) gives a symplectic
  isomorphism of the line bundles for the forms of their metrics
  (`SymplecticSurfaceBundle.hermitian`); its map of unitary frames
  (`SymplecticGeometry.Bundle.symplecticFrameMap` of `Hermitian/FrameMap.lean`) is smooth and
  `Circle`-equivariant, so Tau Ceti's `TauCeti.AssociatedBundle.diffeomorphOfEquivariant`
  applies.
* `SymplecticGeometry.associatedSphereBundle_iso_of_chernNumber_modEq`: the same conclusion when
  the first Chern numbers are only congruent modulo `2`. Each bundle is first replaced by the
  clutching line bundle of `ruledSurfaceDisc S` with its number, and clutching line bundles whose
  numbers are congruent modulo `2` have diffeomorphic sphere bundles
  (`SymplecticGeometry.Bundle.diffeomorphicOver_clutchingSphere_of_modEq` of
  `SphereBundle/ClutchingLineBundle.lean`).
* `SymplecticGeometry.exists_diffeomorph_prod_associatedBundle_clutchingLineBundle_zero`: the
  product `S × OnePoint ℂ` is diffeomorphic over `S` to the associated sphere bundle of the
  clutching line bundle of `ruledSurfaceDisc S` with exponent `0`.
* `SymplecticGeometry.even_chernNumber_of_diffeomorph_prod` and
  `SymplecticGeometry.exists_diffeomorph_prod_iff_even_chernNumber`: the associated sphere bundle
  of the unitary frames of a Hermitian line bundle is diffeomorphic over `S` to the product
  exactly when the first Chern number of the line bundle is even.
* `SymplecticGeometry.exists_diffeomorph_prod_or_ruledSurface` and
  `SymplecticGeometry.not_exists_diffeomorph_ruledSurface_prod`: every oriented `S²`-bundle over
  `S` is diffeomorphic over `S` to the product or to the ruled surface, and those two are not
  diffeomorphic over `S`.
* `SymplecticGeometry.exists_diffeomorph_prod_xor_ruledSurface`: every oriented `S²`-bundle over
  `S` is diffeomorphic over `S` to exactly one of the product and the ruled surface.

## Implementation notes

The vertical bundle is the one that a proof `hD` that the vertical spaces form a smooth
distribution gives (`TauCeti.MapFiber.Atlas.IsContMDiff.isContMDiffDistribution_ker_mfderiv`),
as in `Geometry/Symplectic/Fibration/ChernClass.lean`; it depends only on that proof, so every
`hD` gives the same bundle. Its model fibre is `Fin (dim M - 2) → ℝ`, of dimension two since
the fibre `OnePoint ℂ` has dimension two
(`TauCeti.MapFiber.Atlas.IsContMDiff.finrank_sub_finrank_eq`).

The ruled surface is a definition with its own instances of topology, charts and smooth
structure, those of the charted total space, so that its users need neither the scoped instances
of `SymplecticGeometry.Bundle.ContMDiffHermitianMetric` nor those of
`TauCeti.ComplexManifold`. The metric `clutchingMetric` is an instance of
`SymplecticGeometry.Bundle.ContMDiffHermitianMetric` for the clutching line bundles of
`ruledSurfaceDisc S`, which are smooth since its coordinate is.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §6.2 (Lemma 6.2.3 for the classification, and Exercise 6.2.4 for the ruled surface).
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff TauCeti.ComplexManifold

/-! ### The vertical bundle along a map and its first Chern number -/

namespace SymplecticGeometry

open TauCeti SymplecticGeometry.Bundle

variable {S : ClosedConnectedOrientedSurface}
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {proj : M → S} {A : MapFiber.Atlas (OnePoint ℂ) proj}

/-- The **vertical bundle along a map**, as a symplectic bundle over `S`: for a smooth atlas `A`
of `proj : M → S` with fibre `OnePoint ℂ`, a two-form `τ` on `M` nondegenerate on the vertical
spaces of `proj`, and a smooth map `s : S → M`, the pull-back along `s` of the vertical bundle of
`proj`, with the pull-back of the restriction of `τ`. It has rank two. -/
@[expose]
def verticalSymplecticSurfaceBundle (hA : A.IsContMDiff ∞ (𝓡 2) 𝓘(ℝ, ℂ) IM)
    (τ : SmoothTwoForm IM M) (hτ : SmoothTwoForm.IsVerticallyNondegenerate (𝓡 2) proj τ)
    (s : S → M) (hs : ContMDiff (𝓡 2) IM ∞ s) : SymplecticSurfaceBundle S :=
  have hD := hA.isContMDiffDistribution_ker_mfderiv (m := ∞) le_rfl
  letI := hD.fiberBundle; letI := hD.vectorBundle
  have : Nonempty M := ⟨s (Classical.arbitrary S)⟩
  { n := 1
    F := Fin (finrank ℝ EM - finrank ℝ (EuclideanSpace ℝ (Fin 2))) → ℝ
    finrank_eq := by
      rw [Module.finrank_fin_fun, hA.finrank_sub_finrank_eq (by simp), Complex.finrank_real_complex]
    V := ((⟨s, hs.continuous⟩ : C(S, M)) : S → M) *ᵖ
      fun x ↦ (mfderiv IM (𝓡 2) proj x).ker
    contMDiffVectorBundle :=
      hD.contMDiffVectorBundle_pullback (f := (⟨s, hs.continuous⟩ : C(S, M))) hs
    form := (hD.restrictTwoForm τ).pullback (⟨s, hs.continuous⟩ : C(S, M)) hs
    isNondegenerate :=
      ((SmoothTwoForm.isNondegenerate_restrictTwoForm_ker_iff hD).2 hτ).pullback _ hs }

omit [IM.Boundaryless] [IsManifold IM ∞ M] in
/-- The model fibre `Fin (dim M - 2) → ℝ` of the vertical bundle of `proj` has real dimension
twice the complex dimension of `Fin 1 → ℂ`, since the fibre `OnePoint ℂ` has dimension two. -/
theorem fact_finrank_vertical_eq (hA : A.IsContMDiff ∞ (𝓡 2) 𝓘(ℝ, ℂ) IM) [Nonempty M] :
    Fact (finrank ℝ (Fin (finrank ℝ EM - finrank ℝ (EuclideanSpace ℝ (Fin 2))) → ℝ) =
      2 * finrank ℂ (Fin 1 → ℂ)) :=
  ⟨by rw [Module.finrank_fin_fun, hA.finrank_sub_finrank_eq (by simp), Complex.finrank_real_complex]
      simp⟩

/-- **The first Chern number of the vertical bundle along a map**, computed with the bundle
structure of any proof `hD` that the vertical spaces form a smooth distribution and with any
complex model `G`: the number of the pull-back along `s` of the restriction of `τ`. -/
theorem symplecticChernNumber_verticalSymplecticSurfaceBundle
    (hA : A.IsContMDiff ∞ (𝓡 2) 𝓘(ℝ, ℂ) IM) (τ : SmoothTwoForm IM M)
    (hτ : SmoothTwoForm.IsVerticallyNondegenerate (𝓡 2) proj τ) (s : S → M)
    (hs : ContMDiff (𝓡 2) IM ∞ s)
    (hD : IsContMDiffDistribution IM ∞ (finrank ℝ EM - finrank ℝ (EuclideanSpace ℝ (Fin 2)))
      fun x ↦ (mfderiv IM (𝓡 2) proj x).ker)
    (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    [Fact (finrank ℝ (Fin (finrank ℝ EM - finrank ℝ (EuclideanSpace ℝ (Fin 2))) → ℝ) =
      2 * finrank ℂ G)] :
    letI := hD.fiberBundle; letI := hD.vectorBundle
    (verticalSymplecticSurfaceBundle hA τ hτ s hs).symplecticChernNumber =
      Bundle.symplecticChernNumber
        (S.o.toHomologicalOrientation (finrank_euclideanSpace_fin (n := 2)))
        (finrank_euclideanSpace_fin (n := 2)) G
        ((hD.restrictTwoForm τ).pullback (⟨s, hs.continuous⟩ : C(S, M)) hs) := by
  rw [SymplecticSurfaceBundle.symplecticChernNumber_def]
  -- The instance for `G` is stated for the model fibre itself, not for the field `F`.
  have : Fact (finrank ℝ (verticalSymplecticSurfaceBundle hA τ hτ s hs).F =
      2 * finrank ℂ G) :=
    ‹Fact _›
  exact symplecticChernNumber_congr_model _ _ G _ _

/-- **Positive multiples on the vertical spaces give the same number.** If at every point of `M`
the form `τ'` is, on the vertical space, a positive multiple of `τ`, then the vertical bundles
along `s` with the restrictions of `τ` and of `τ'` have the same first Chern number. -/
theorem symplecticChernNumber_verticalSymplecticSurfaceBundle_eq
    (hA : A.IsContMDiff ∞ (𝓡 2) 𝓘(ℝ, ℂ) IM) {τ τ' : SmoothTwoForm IM M}
    (hτ : SmoothTwoForm.IsVerticallyNondegenerate (𝓡 2) proj τ)
    (hτ' : SmoothTwoForm.IsVerticallyNondegenerate (𝓡 2) proj τ')
    (h : ∀ x, ∃ c : ℝ, 0 < c ∧ ∀ u ∈ (mfderiv IM (𝓡 2) proj x).ker,
      ∀ v ∈ (mfderiv IM (𝓡 2) proj x).ker, τ'.bilinFormAt x u v = c * τ.bilinFormAt x u v)
    (s : S → M) (hs : ContMDiff (𝓡 2) IM ∞ s) :
    (verticalSymplecticSurfaceBundle hA τ' hτ' s hs).symplecticChernNumber =
      (verticalSymplecticSurfaceBundle hA τ hτ s hs).symplecticChernNumber := by
  have hD := hA.isContMDiffDistribution_ker_mfderiv (m := ∞) le_rfl
  let := hD.fiberBundle; let := hD.vectorBundle
  have : Nonempty M := ⟨s (Classical.arbitrary S)⟩
  have := fact_finrank_vertical_eq hA
  rw [symplecticChernNumber_verticalSymplecticSurfaceBundle hA τ hτ s hs hD (Fin 1 → ℂ),
    symplecticChernNumber_verticalSymplecticSurfaceBundle hA τ' hτ' s hs hD (Fin 1 → ℂ)]
  refine symplecticChernNumber_eq_of_forall_bilinFormAt_eq_pos_smul _ _ _ fun p ↦ ?_
  set x := (⟨s, hs.continuous⟩ : C(S, M)) p
  obtain ⟨c, hc, hcx⟩ := h x
  refine ⟨c, hc, ?_⟩
  rw [ContMDiffTwoForm.bilinFormAt_pullback, ContMDiffTwoForm.bilinFormAt_pullback,
    IsContMDiffDistribution.bilinFormAt_restrictTwoForm,
    IsContMDiffDistribution.bilinFormAt_restrictTwoForm]
  have key : (τ'.bilinFormAt x).restrict (mfderiv IM (𝓡 2) proj x).ker =
      c • (τ.bilinFormAt x).restrict (mfderiv IM (𝓡 2) proj x).ker := by
    refine LinearMap.ext₂ fun u v ↦ ?_
    simpa using hcx u u.property v v.property
  -- The two sides differ from `key` only in the fibre type, `(s *ᵖ V) p` against `V (s p)`.
  exact key

variable (hA : A.IsContMDiff ∞ (𝓡 2) 𝓘(ℝ, ℂ) IM) (hH : A.HasStructureGroup diffPlus)

omit [FiniteDimensional ℝ EM] [IM.Boundaryless] in
include hH in
/-- Some two-form on `M` pulls back along the fibre inclusion of every chart `A.trivAt b` over
`b` to a form positive for the complex orientation of `OnePoint ℂ`. -/
theorem exists_isPositive_complexCurveOrientation_mpullback :
    ∃ τ : SmoothTwoForm IM M, ∀ b, (complexCurveOrientation ℂ (OnePoint ℂ)).IsPositive
      (SmoothForm.mpullback _ ((A.trivAt b).contMDiff_fiberInclusionMap
        (hA.contMDiffOn_trivAt_symm b) (A.mem_baseSet_trivAt b)) τ).val := by
  have hH' : A.HasStructureGroup (Diffeomorph.orientationPreservingSubgroup (n := ∞) (by simp)
      (complexCurveOrientation ℂ (OnePoint ℂ))) := by
    rwa [← diffPlus_eq_orientationPreservingSubgroup_complexCurveOrientation]
  obtain ⟨τ, hτ⟩ := MapFiber.Atlas.exists_restricts_isPositive_area hA hH'
  exact ⟨τ, fun b ↦ (hτ b b (A.mem_baseSet_trivAt b)).1⟩

/-- The **vertical Chern number** of an oriented `S²`-bundle `proj : M → S` along a smooth map
`s : S → M`: the first Chern number of the pull-back along `s` of the vertical bundle of `proj`,
with the restriction of a two-form whose pull-back to every fibre is positive for the complex
orientation of `OnePoint ℂ`. Every such form gives this number
(`SymplecticGeometry.verticalChernNumber_eq_symplecticChernNumber`), and every nondegenerate form
on that bundle gives a number of the same parity
(`SymplecticGeometry.symplecticChernNumber_modEq_verticalChernNumber`). -/
def verticalChernNumber (s : S → M) (hs : ContMDiff (𝓡 2) IM ∞ s) : ℤ :=
  (verticalSymplecticSurfaceBundle hA _ (MapFiber.Atlas.isVerticallyNondegenerate_of_isPositive hA
    (exists_isPositive_complexCurveOrientation_mpullback hA hH).choose_spec) s hs
    ).symplecticChernNumber

theorem verticalChernNumber_def (s : S → M) (hs : ContMDiff (𝓡 2) IM ∞ s) :
    verticalChernNumber hA hH s hs =
      (verticalSymplecticSurfaceBundle hA _ (MapFiber.Atlas.isVerticallyNondegenerate_of_isPositive
        hA (exists_isPositive_complexCurveOrientation_mpullback hA hH).choose_spec) s hs
        ).symplecticChernNumber :=
  (rfl)

/-- **The vertical Chern number does not depend on the form.** For every two-form `τ` on `M`
whose pull-back along the fibre inclusion of each chart `A.trivAt b` over `b` is positive for the
complex orientation of `OnePoint ℂ`, the vertical bundle along `s` with the restriction of `τ`
has first Chern number `verticalChernNumber hA hH s hs`. -/
theorem verticalChernNumber_eq_symplecticChernNumber {τ : SmoothTwoForm IM M}
    (hτ : ∀ b, (complexCurveOrientation ℂ (OnePoint ℂ)).IsPositive
      (SmoothForm.mpullback _ ((A.trivAt b).contMDiff_fiberInclusionMap
        (hA.contMDiffOn_trivAt_symm b) (A.mem_baseSet_trivAt b)) τ).val)
    (s : S → M) (hs : ContMDiff (𝓡 2) IM ∞ s) :
    verticalChernNumber hA hH s hs =
      (verticalSymplecticSurfaceBundle hA τ
        (MapFiber.Atlas.isVerticallyNondegenerate_of_isPositive hA hτ) s hs
        ).symplecticChernNumber :=
  symplecticChernNumber_verticalSymplecticSurfaceBundle_eq hA _ _
    (MapFiber.Atlas.exists_pos_bilinFormAt_apply_eq_mul_of_isPositive hA hτ
      (exists_isPositive_complexCurveOrientation_mpullback hA hH).choose_spec) s hs

/-- **Every form on the vertical bundle gives the vertical Chern number modulo two.** For a
smooth map `s : S → M` and every smooth nondegenerate two-form `β` on the pull-back along `s` of
the vertical bundle of `proj`, with the bundle structure of any proof `hD` that the vertical spaces
form a smooth distribution, the first Chern number of `β`, with any complex model `G`, is
congruent to `verticalChernNumber hA hH s hs` modulo `2`. -/
theorem symplecticChernNumber_modEq_verticalChernNumber (s : S → M)
    (hs : ContMDiff (𝓡 2) IM ∞ s)
    (hD : IsContMDiffDistribution IM ∞ (finrank ℝ EM - finrank ℝ (EuclideanSpace ℝ (Fin 2)))
      fun x ↦ (mfderiv IM (𝓡 2) proj x).ker)
    (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    [Fact (finrank ℝ (Fin (finrank ℝ EM - finrank ℝ (EuclideanSpace ℝ (Fin 2))) → ℝ) =
      2 * finrank ℂ G)] :
    letI := hD.fiberBundle; letI := hD.vectorBundle
    ∀ β : ContMDiffTwoForm (𝓡 2) ⊤
      (Fin (finrank ℝ EM - finrank ℝ (EuclideanSpace ℝ (Fin 2))) → ℝ)
      (((⟨s, hs.continuous⟩ : C(S, M)) : S → M) *ᵖ
        fun x ↦ (mfderiv IM (𝓡 2) proj x).ker),
    β.IsNondegenerate →
      Bundle.symplecticChernNumber
          (S.o.toHomologicalOrientation (finrank_euclideanSpace_fin (n := 2)))
          (finrank_euclideanSpace_fin (n := 2)) G β ≡
        verticalChernNumber hA hH s hs [ZMOD 2] := by
  let := hD.fiberBundle; let := hD.vectorBundle
  have := hD.contMDiffVectorBundle_pullback (f := (⟨s, hs.continuous⟩ : C(S, M))) hs
  intro β hβ
  obtain ⟨τ, hτ⟩ := exists_isPositive_complexCurveOrientation_mpullback hA hH
  have hτv := MapFiber.Atlas.isVerticallyNondegenerate_of_isPositive hA hτ
  have hF :
      finrank ℝ (Fin (finrank ℝ EM - finrank ℝ (EuclideanSpace ℝ (Fin 2))) → ℝ) = 2 :=
    (verticalSymplecticSurfaceBundle hA τ hτv s hs).finrank_eq
  rw [verticalChernNumber_eq_symplecticChernNumber hA hH hτ,
    symplecticChernNumber_verticalSymplecticSurfaceBundle hA τ hτv s hs hD G]
  exact symplecticChernNumber_modEq_two _ _ G hF
    (((SmoothTwoForm.isNondegenerate_restrictTwoForm_ker_iff hD).2 hτv).pullback _ hs) hβ

/-- **The vertical Chern number read on an isomorphic bundle.** Let `Ψ` be a smooth family of
fibrewise isomorphisms from a vector bundle `E` over `S` onto the pull-back along `s` of the
vertical bundle of `proj`, with the bundle structure of any proof `hD` that the vertical spaces form
a smooth distribution. For every two-form `τ` on `M` whose pull-back along the fibre inclusion of
each chart `A.trivAt b` over `b` is positive for the complex orientation of `OnePoint ℂ`, the
vertical Chern number along `s` is the first Chern number of `E`, with any complex model `G`, for
the pull-back along `Ψ` of the restriction of `τ`. -/
theorem verticalChernNumber_eq_symplecticChernNumber_pushforward_symm {τ : SmoothTwoForm IM M}
    (hτ : ∀ b, (complexCurveOrientation ℂ (OnePoint ℂ)).IsPositive
      (SmoothForm.mpullback _ ((A.trivAt b).contMDiff_fiberInclusionMap
        (hA.contMDiffOn_trivAt_symm b) (A.mem_baseSet_trivAt b)) τ).val)
    (s : S → M) (hs : ContMDiff (𝓡 2) IM ∞ s)
    (hD : IsContMDiffDistribution IM ∞ (finrank ℝ EM - finrank ℝ (EuclideanSpace ℝ (Fin 2)))
      fun x ↦ (mfderiv IM (𝓡 2) proj x).ker)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {E : S → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [∀ x, IsTopologicalAddGroup (E x)]
    [∀ x, ContinuousSMul ℝ (E x)] [TopologicalSpace (TotalSpace F E)]
    [FiberBundle F E] [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E (𝓡 2)]
    (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    [Fact (finrank ℝ F = 2 * finrank ℂ G)] :
    letI := hD.fiberBundle; letI := hD.vectorBundle
    ∀ (Ψ : ∀ x, E x ≃L[ℝ] (((⟨s, hs.continuous⟩ : C(S, M)) : S → M) *ᵖ
        fun x ↦ (mfderiv IM (𝓡 2) proj x).ker) x)
      (hΨ : ContMDiff ((𝓡 2).prod 𝓘(ℝ, F))
        ((𝓡 2).prod 𝓘(ℝ, Fin (finrank ℝ EM - finrank ℝ (EuclideanSpace ℝ (Fin 2))) → ℝ)) ∞
        (fun v : TotalSpace F E ↦ TotalSpace.mk' _ v.proj (Ψ v.proj v.snd))),
      verticalChernNumber hA hH s hs =
        Bundle.symplecticChernNumber
          (S.o.toHomologicalOrientation (finrank_euclideanSpace_fin (n := 2)))
          (finrank_euclideanSpace_fin (n := 2)) G
          ((ContMDiffTwoForm.pushforward Ψ hΨ).symm
            ((hD.restrictTwoForm τ).pullback (⟨s, hs.continuous⟩ : C(S, M)) hs)) := by
  let := hD.fiberBundle; let := hD.vectorBundle
  intro Ψ hΨ
  have := hD.contMDiffVectorBundle_pullback (f := (⟨s, hs.continuous⟩ : C(S, M))) hs
  have : Nonempty M := ⟨s (Classical.arbitrary S)⟩
  have := fact_finrank_vertical_eq hA
  have hτv := MapFiber.Atlas.isVerticallyNondegenerate_of_isPositive hA hτ
  have hβ := ((SmoothTwoForm.isNondegenerate_restrictTwoForm_ker_iff hD).2 hτv).pullback
    (⟨s, hs.continuous⟩ : C(S, M)) hs
  rw [verticalChernNumber_eq_symplecticChernNumber hA hH hτ,
    symplecticChernNumber_verticalSymplecticSurfaceBundle hA τ hτv s hs hD (Fin 1 → ℂ)]
  exact symplecticChernNumber_congr _ _ G (Fin 1 → ℂ) (hβ.pushforward_symm Ψ hΨ) Ψ hΨ
    fun x u v ↦ (ContMDiffTwoForm.bilinFormAt_pushforward_symm_apply Ψ hΨ _ x u v).symm

/-- **The vertical Chern number is `±` the number of any nondegenerate form on an isomorphic
bundle.** Let `Ψ` be a smooth family of fibrewise isomorphisms from a vector bundle `E` of rank two
over `S` onto the pull-back along `s` of the vertical bundle of `proj`, with the bundle structure
of any proof `hD` that the vertical spaces form a smooth distribution. For every smooth
nondegenerate two-form `Ω` on `E`, the vertical Chern number along `s` is the first Chern number of
`(E, Ω)`, with any complex model `G`, or its negative. -/
theorem verticalChernNumber_eq_or_eq_neg_symplecticChernNumber (s : S → M)
    (hs : ContMDiff (𝓡 2) IM ∞ s)
    (hD : IsContMDiffDistribution IM ∞ (finrank ℝ EM - finrank ℝ (EuclideanSpace ℝ (Fin 2)))
      fun x ↦ (mfderiv IM (𝓡 2) proj x).ker)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {E : S → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [∀ x, IsTopologicalAddGroup (E x)]
    [∀ x, ContinuousSMul ℝ (E x)] [TopologicalSpace (TotalSpace F E)]
    [FiberBundle F E] [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E (𝓡 2)]
    (hF : finrank ℝ F = 2)
    (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    [Fact (finrank ℝ F = 2 * finrank ℂ G)] :
    letI := hD.fiberBundle; letI := hD.vectorBundle
    ∀ (Ψ : ∀ x, E x ≃L[ℝ] (((⟨s, hs.continuous⟩ : C(S, M)) : S → M) *ᵖ
        fun x ↦ (mfderiv IM (𝓡 2) proj x).ker) x)
      (_ : ContMDiff ((𝓡 2).prod 𝓘(ℝ, F))
        ((𝓡 2).prod 𝓘(ℝ, Fin (finrank ℝ EM - finrank ℝ (EuclideanSpace ℝ (Fin 2))) → ℝ)) ∞
        (fun v : TotalSpace F E ↦ TotalSpace.mk'
          (Fin (finrank ℝ EM - finrank ℝ (EuclideanSpace ℝ (Fin 2))) → ℝ) v.proj (Ψ v.proj v.snd)))
      {Ω : ContMDiffTwoForm (𝓡 2) ⊤ F E}, Ω.IsNondegenerate →
      verticalChernNumber hA hH s hs =
          Bundle.symplecticChernNumber
            (S.o.toHomologicalOrientation (finrank_euclideanSpace_fin (n := 2)))
            (finrank_euclideanSpace_fin (n := 2)) G Ω ∨
        verticalChernNumber hA hH s hs =
          -Bundle.symplecticChernNumber
            (S.o.toHomologicalOrientation (finrank_euclideanSpace_fin (n := 2)))
            (finrank_euclideanSpace_fin (n := 2)) G Ω := by
  let := hD.fiberBundle; let := hD.vectorBundle
  intro Ψ hΨ Ω hΩ
  have := hD.contMDiffVectorBundle_pullback (f := (⟨s, hs.continuous⟩ : C(S, M))) hs
  obtain ⟨τ, hτ⟩ := exists_isPositive_complexCurveOrientation_mpullback hA hH
  have hβ := ((SmoothTwoForm.isNondegenerate_restrictTwoForm_ker_iff hD).2
    (MapFiber.Atlas.isVerticallyNondegenerate_of_isPositive hA hτ)).pullback
    (⟨s, hs.continuous⟩ : C(S, M)) hs
  rw [verticalChernNumber_eq_symplecticChernNumber_pushforward_symm hA hH hτ s hs hD G Ψ hΨ]
  exact symplecticChernNumber_eq_or_eq_neg _ _ G hF hΩ (hβ.pushforward_symm Ψ hΨ)

/-- **The vertical Chern number modulo two, read on an isomorphic bundle.** With `Ψ` as in
`SymplecticGeometry.verticalChernNumber_eq_or_eq_neg_symplecticChernNumber`, for every smooth
nondegenerate two-form `Ω` on the bundle `E` of rank two, the vertical Chern number along `s` is
congruent modulo `2` to the first Chern number of `(E, Ω)`, with any complex model `G`. -/
theorem verticalChernNumber_modEq_symplecticChernNumber (s : S → M)
    (hs : ContMDiff (𝓡 2) IM ∞ s)
    (hD : IsContMDiffDistribution IM ∞ (finrank ℝ EM - finrank ℝ (EuclideanSpace ℝ (Fin 2)))
      fun x ↦ (mfderiv IM (𝓡 2) proj x).ker)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {E : S → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [∀ x, IsTopologicalAddGroup (E x)]
    [∀ x, ContinuousSMul ℝ (E x)] [TopologicalSpace (TotalSpace F E)]
    [FiberBundle F E] [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E (𝓡 2)]
    (hF : finrank ℝ F = 2)
    (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    [Fact (finrank ℝ F = 2 * finrank ℂ G)] :
    letI := hD.fiberBundle; letI := hD.vectorBundle
    ∀ (Ψ : ∀ x, E x ≃L[ℝ] (((⟨s, hs.continuous⟩ : C(S, M)) : S → M) *ᵖ
        fun x ↦ (mfderiv IM (𝓡 2) proj x).ker) x)
      (_ : ContMDiff ((𝓡 2).prod 𝓘(ℝ, F))
        ((𝓡 2).prod 𝓘(ℝ, Fin (finrank ℝ EM - finrank ℝ (EuclideanSpace ℝ (Fin 2))) → ℝ)) ∞
        (fun v : TotalSpace F E ↦ TotalSpace.mk'
          (Fin (finrank ℝ EM - finrank ℝ (EuclideanSpace ℝ (Fin 2))) → ℝ) v.proj (Ψ v.proj v.snd)))
      {Ω : ContMDiffTwoForm (𝓡 2) ⊤ F E}, Ω.IsNondegenerate →
      verticalChernNumber hA hH s hs ≡
        Bundle.symplecticChernNumber
          (S.o.toHomologicalOrientation (finrank_euclideanSpace_fin (n := 2)))
          (finrank_euclideanSpace_fin (n := 2)) G Ω [ZMOD 2] := by
  let := hD.fiberBundle; let := hD.vectorBundle
  intro Ψ hΨ Ω hΩ
  have := hD.contMDiffVectorBundle_pullback (f := (⟨s, hs.continuous⟩ : C(S, M))) hs
  obtain ⟨τ, hτ⟩ := exists_isPositive_complexCurveOrientation_mpullback hA hH
  have hβ := ((SmoothTwoForm.isNondegenerate_restrictTwoForm_ker_iff hD).2
    (MapFiber.Atlas.isVerticallyNondegenerate_of_isPositive hA hτ)).pullback
    (⟨s, hs.continuous⟩ : C(S, M)) hs
  rw [verticalChernNumber_eq_symplecticChernNumber_pushforward_symm hA hH hτ s hs hD G Ψ hΨ]
  exact symplecticChernNumber_modEq_two _ _ G hF hΩ (hβ.pushforward_symm Ψ hΨ)

/-! ### Sections of the product -/

/-- **Sections of the product bundle have even vertical Chern number.** For the product
`Prod.fst : S × OnePoint ℂ → S` with its product atlas, and every smooth map
`g : S → OnePoint ℂ`, the vertical Chern number of the section `x ↦ (x, g x)` is even. -/
theorem even_verticalChernNumber_prod (g : S → OnePoint ℂ) (hg : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ g) :
    Even (verticalChernNumber (MapFiber.Atlas.isContMDiff_productAtlas (B := S) (F := OnePoint ℂ))
      (MapFiber.Atlas.hasStructureGroup_productAtlas diffPlus) (fun x ↦ (x, g x))
      (contMDiff_id.prodMk hg)) := by
  have hA := MapFiber.Atlas.isContMDiff_productAtlas (n := ∞) (IB := 𝓡 2) (IF := 𝓘(ℝ, ℂ))
    (B := S) (F := OnePoint ℂ)
  have hD := hA.isContMDiffDistribution_ker_mfderiv (m := ∞) le_rfl
  let := hD.fiberBundle; let := hD.vectorBundle
  let g' : C(S, OnePoint ℂ) := ⟨g, hg.continuous⟩
  let σ : C(S, S × OnePoint ℂ) := ⟨fun x ↦ (x, g x), continuous_id.prodMk hg.continuous⟩
  let := Bundle.Pullback.contMDiffVectorBundle (F := ℂ) (E := TangentSpace 𝓘(ℝ, ℂ)) (f := g') hg
  -- The derivatives of `v ↦ (x, v)` carry the pull-back of the tangent bundle of `OnePoint ℂ`
  -- along `g` onto the pull-back of the vertical bundle along `x ↦ (x, g x)`.
  let Ψ : ∀ x, ((g' : S → OnePoint ℂ) *ᵖ (TangentSpace 𝓘(ℝ, ℂ))) x ≃L[ℝ]
      ((σ : S → S × OnePoint ℂ) *ᵖ fun z ↦ (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℂ)) (𝓡 2) Prod.fst z).ker) x :=
    fun x ↦ mfderivProdMkKerEquiv (𝓡 2) 𝓘(ℝ, ℂ) x (g' x)
  have hΨ : ContMDiff _ _ ∞ _ := contMDiff_mfderivProdMkKerEquiv hD g' hg
  have : Fact (finrank ℝ ℂ = 2 * finrank ℂ ℂ) := ⟨by simp⟩
  -- Read the number on the tangent bundle of `OnePoint ℂ` along `g`, through `Ψ`.
  obtain ⟨τ, hτ⟩ := exists_isPositive_complexCurveOrientation_mpullback hA
    (MapFiber.Atlas.hasStructureGroup_productAtlas diffPlus)
  have hτv := MapFiber.Atlas.isVerticallyNondegenerate_of_isPositive hA hτ
  have hη : ((ContMDiffTwoForm.pushforward Ψ hΨ).symm
      ((hD.restrictTwoForm τ).pullback σ (contMDiff_id.prodMk hg))).IsNondegenerate :=
    (((SmoothTwoForm.isNondegenerate_restrictTwoForm_ker_iff hD).2 hτv).pullback _ _
      ).pushforward_symm Ψ hΨ
  rw [verticalChernNumber_eq_symplecticChernNumber_pushforward_symm hA _ hτ _ _ hD ℂ Ψ hΨ]
  exact even_symplecticChernNumber_pullback_tangent Complex.finrank_real_complex ℂ
    OnePoint.isSymplectic_fubiniStudyForm.isNondegenerate
    (S.o.toHomologicalOrientation (finrank_euclideanSpace_fin (n := 2)))
    (finrank_euclideanSpace_fin (n := 2)) g' hg hη

section Diffeomorph

variable {EM' : Type} [NormedAddCommGroup EM'] [NormedSpace ℝ EM'] [FiniteDimensional ℝ EM']
  {HM' : Type*} [TopologicalSpace HM'] {IM' : ModelWithCorners ℝ EM' HM'} [IM'.Boundaryless]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace HM' M'] [IsManifold IM' ∞ M']
  {proj' : M' → S} {A' : MapFiber.Atlas (OnePoint ℂ) proj'}

/-- **The vertical Chern number modulo two is invariant under isomorphism over the base.** Let
`Φ : M → M'` be a diffeomorphism between oriented `S²`-bundles over `S` with `proj' ∘ Φ = proj`.
For every smooth map `s : S → M`, the vertical Chern number of `proj'` along `Φ ∘ s` is congruent
modulo `2` to that of `proj` along `s`. -/
theorem verticalChernNumber_modEq_of_diffeomorph (hA' : A'.IsContMDiff ∞ (𝓡 2) 𝓘(ℝ, ℂ) IM')
    (hH' : A'.HasStructureGroup diffPlus) (Φ : M ≃ₘ⟮IM, IM'⟯ M') (h : proj' ∘ Φ = proj)
    (s : S → M) (hs : ContMDiff (𝓡 2) IM ∞ s) :
    verticalChernNumber hA' hH' (Φ ∘ s) (Φ.contMDiff.comp hs) ≡
      verticalChernNumber hA hH s hs [ZMOD 2] := by
  have hD := hA.isContMDiffDistribution_ker_mfderiv (m := ∞) le_rfl
  have hD' := hA'.isContMDiffDistribution_ker_mfderiv (m := ∞) le_rfl
  let := hD.fiberBundle; let := hD.vectorBundle
  let := hD'.fiberBundle; let := hD'.vectorBundle
  let σ : C(S, M) := ⟨s, hs.continuous⟩
  have := hD.contMDiffVectorBundle_pullback (f := σ) hs
  obtain ⟨τ, hτ⟩ := exists_isPositive_complexCurveOrientation_mpullback hA hH
  have hτv := MapFiber.Atlas.isVerticallyNondegenerate_of_isPositive hA hτ
  have hω : ((hD.restrictTwoForm τ).pullback σ hs).IsNondegenerate :=
    ((SmoothTwoForm.isNondegenerate_restrictTwoForm_ker_iff hD).2 hτv).pullback _ hs
  -- The derivatives of `Φ` on the vertical spaces along `s`, between the two pulled-back bundles.
  let Ψ (p : S) : ((σ : S → M) *ᵖ fun x ↦ (mfderiv IM (𝓡 2) proj x).ker) p ≃L[ℝ]
      (((⟨Φ ∘ σ, Φ.continuous.comp σ.continuous⟩ : C(S, M')) : S → M') *ᵖ
        fun z ↦ (mfderiv IM' (𝓡 2) proj' z).ker) p :=
    Φ.mfderivKerEquiv (𝓡 2) (by simp) h (s p)
  have hΨ := Φ.contMDiff_mfderivKerEquiv (m := ∞) (by simp) h (by simp) hD hD' σ hs
  have := hD'.contMDiffVectorBundle_pullback
    (f := (⟨Φ ∘ σ, Φ.continuous.comp σ.continuous⟩ : C(S, M'))) (Φ.contMDiff.comp hs)
  have hΨ' := TauCeti.contMDiff_bundle_symm Ψ hΨ
  have : Nonempty M' := ⟨Φ (s (Classical.arbitrary S))⟩
  have := fact_finrank_vertical_eq hA'
  rw [verticalChernNumber_eq_symplecticChernNumber_pushforward_symm hA hH hτ s hs hD (Fin 1 → ℂ)
    (fun p ↦ (Ψ p).symm) hΨ']
  refine (symplecticChernNumber_modEq_verticalChernNumber hA' hH' (Φ ∘ s) (Φ.contMDiff.comp hs)
    hD' (Fin 1 → ℂ) _ (hω.pushforward_symm (fun p ↦ (Ψ p).symm) hΨ')).symm

/-- **A bundle isomorphic to the product has even vertical Chern numbers.** If `M` is
diffeomorphic over `S` to the product `S × OnePoint ℂ`, then the vertical Chern number of
`proj : M → S` along every smooth section `s` is even. -/
theorem even_verticalChernNumber_of_diffeomorph_prod
    (Φ : M ≃ₘ⟮IM, (𝓡 2).prod 𝓘(ℝ, ℂ)⟯ (S × OnePoint ℂ)) (hΦ : ∀ y, (Φ y).1 = proj y)
    (s : S → M) (hs : ContMDiff (𝓡 2) IM ∞ s) (hps : ∀ x, proj (s x) = x) :
    Even (verticalChernNumber hA hH s hs) := by
  have hmod := verticalChernNumber_modEq_of_diffeomorph hA hH
    MapFiber.Atlas.isContMDiff_productAtlas
    (MapFiber.Atlas.hasStructureGroup_productAtlas diffPlus) Φ (funext hΦ) s hs
  -- The image of `s` is the section `x ↦ (x, g x)` of the product.
  set g : S → OnePoint ℂ := fun x ↦ (Φ (s x)).2
  have hg : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ g := contMDiff_snd.comp (Φ.contMDiff.comp hs)
  have heq : Φ ∘ s = fun x ↦ (x, g x) := funext fun x ↦ Prod.ext ((hΦ _).trans (hps x)) rfl
  simp only [heq] at hmod
  exact Int.even_iff.2 ((Int.ModEq.eq hmod).symm.trans
    (Int.even_iff.1 (even_verticalChernNumber_prod g hg)))

end Diffeomorph

end SymplecticGeometry

/-! ### The associated sphere bundle of a principal circle bundle -/

namespace SymplecticGeometry

open TauCeti SymplecticGeometry.Bundle

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {P : B → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle Circle P] [∀ b, MulAction Circleᵐᵒᵖ (P b)] [PrincipalBundle Circle P]

/-- **The associated sphere bundle of a principal circle bundle is oriented.** For a principal
`Circle`-bundle `P`, with the circle acting on `OnePoint ℂ` by the rotations `u • z = u⁻¹ * z`
(`OnePoint.circleAction`), the coordinate changes of the atlas of `P ×_{S¹} OnePoint ℂ` lie in
`diffPlus`: they are rotations, which are Möbius transformations. -/
theorem hasStructureGroup_mapFiberAtlas_circle :
    (ManifoldTotalSpace.mapFiberAtlas (OnePoint ℂ)
      (AssociatedBundle Circle P (OnePoint ℂ))).HasStructureGroup diffPlus :=
  AssociatedBundle.hasStructureGroup_mapFiberAtlas (𝓡 1) fun u ↦
    mobiusSubgroup_le_diffPlus (diffeomorphSmul_circle_mem_mobiusSubgroup u)

/-! ### The vertical bundles along the pole sections -/

/-- The model fibre of weight `k` as the real tangent space of the sphere at a point `z`: both are
`ℂ`, and the isomorphism is `PowerModel.toComplex`. -/
noncomputable def PowerModel.toTangentSpace (k : ℤ) (z : OnePoint ℂ) :
    PowerModel k ≃L[ℝ] TangentSpace 𝓘(ℝ, ℂ) z :=
  PowerModel.toComplexReal

@[simp]
theorem PowerModel.toTangentSpace_apply {k : ℤ} (z : OnePoint ℂ) (e : PowerModel k) :
    PowerModel.toTangentSpace k z e = PowerModel.toComplex e :=
  PowerModel.toComplexReal_apply e

/-- **The weight at `0` is `-1`.** The identification of the model fibre of weight `-1` with the
tangent space of the sphere at `0` intertwines the action of the circle with the derivatives at
`0` of the rotations `z ↦ u • z`, which are multiplication by `u⁻¹`. -/
theorem PowerModel.toTangentSpace_smul_zero (u : Circle) (e : PowerModel (-1)) :
    PowerModel.toTangentSpace (-1) ((0 : ℂ) : OnePoint ℂ) (u • e) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (u • · : OnePoint ℂ → OnePoint ℂ) ((0 : ℂ) : OnePoint ℂ)
        (PowerModel.toTangentSpace (-1) _ e) := by
  rw [PowerModel.toTangentSpace_apply, PowerModel.toTangentSpace_apply,
    OnePoint.mfderiv_circle_smul_zero_apply, PowerModel.toComplex_smul, zpow_neg_one]

/-- **The weight at `∞` is `1`.** The identification of the model fibre of weight `1` with the
tangent space of the sphere at `∞` intertwines the action of the circle with the derivatives at
`∞` of the rotations `z ↦ u • z`, which are multiplication by `u` in the inverted chart. -/
theorem PowerModel.toTangentSpace_smul_infty (u : Circle) (e : PowerModel 1) :
    PowerModel.toTangentSpace 1 OnePoint.infty (u • e) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (u • · : OnePoint ℂ → OnePoint ℂ) OnePoint.infty
        (PowerModel.toTangentSpace 1 _ e) := by
  rw [PowerModel.toTangentSpace_apply, PowerModel.toTangentSpace_apply,
    OnePoint.mfderiv_circle_smul_infty_apply, PowerModel.toComplex_smul, zpow_one]

namespace PowerBundle

variable [ContMDiffFiberBundle ∞ Circle P IB (𝓡 1)]

variable (IB P) in
/-- **The vertical bundle along the section through `0` is `PowerBundle P (-1)`.** For a smooth
principal `Circle`-bundle `P`, the isomorphism from the fibre over `b` of `PowerBundle P (-1)` onto
the vertical space of `P ×_{S¹} OnePoint ℂ` at the value over `b` of the section through `0`,
that sends `[p, e]` to the derivative at `0` of `w ↦ [p, w]` applied to `e`
(`SymplecticGeometry.PowerBundle.verticalEquivZero_mk`). -/
noncomputable def verticalEquivZero (b : B) :
    PowerBundle P (-1) b ≃L[ℝ] (mfderiv (IB.prod 𝓘(ℝ, ℂ)) IB
      (fun x : ManifoldTotalSpace (OnePoint ℂ) (AssociatedBundle Circle P (OnePoint ℂ)) ↦
        ((ManifoldTotalSpace.homeomorph (OnePoint ℂ)
          (AssociatedBundle Circle P (OnePoint ℂ))).symm x).proj)
      (ManifoldTotalSpace.homeomorph (OnePoint ℂ) (AssociatedBundle Circle P (OnePoint ℂ))
        ⟨b, AssociatedBundle.fixedPointSection Circle P OnePoint.circle_smul_zero b⟩)).ker :=
  AssociatedBundle.fixedPointVerticalEquiv IB (𝓡 1) (n := ∞) (by simp) OnePoint.circle_smul_zero
    (PowerModel.toTangentSpace (-1) _) b

theorem verticalEquivZero_def (b : B) :
    verticalEquivZero IB P b =
      AssociatedBundle.fixedPointVerticalEquiv IB (𝓡 1) (n := ∞) (by simp)
        OnePoint.circle_smul_zero (PowerModel.toTangentSpace (-1) _) b :=
  (rfl)

/-- `SymplecticGeometry.PowerBundle.verticalEquivZero` sends `[p, e]` to the derivative at `0` of
`w ↦ [p, w]` applied to `e`, for every frame `p`. -/
@[simp]
theorem verticalEquivZero_mk {b : B} (p : P b) (e : PowerModel (-1)) :
    verticalEquivZero IB P b (AssociatedBundle.mk Circle p e) =
      AssociatedBundle.mfderivMkEquiv IB (𝓡 1) (n := ∞) (by simp) OnePoint.circle_smul_zero p
        (PowerModel.toTangentSpace (-1) _ e) := by
  rw [verticalEquivZero_def]
  exact AssociatedBundle.fixedPointVerticalEquiv_mk _ _ _ PowerModel.toTangentSpace_smul_zero p e

variable (IB P) in
/-- **The vertical bundle along the section through `∞` is `PowerBundle P 1`.** For a smooth
principal `Circle`-bundle `P`, the isomorphism from the fibre over `b` of `PowerBundle P 1` onto
the vertical space of `P ×_{S¹} OnePoint ℂ` at the value over `b` of the section through `∞`,
that sends `[p, e]` to the derivative at `∞` of `w ↦ [p, w]` applied to `e`, read in the inverted
chart (`SymplecticGeometry.PowerBundle.verticalEquivInfty_mk`). -/
noncomputable def verticalEquivInfty (b : B) :
    PowerBundle P 1 b ≃L[ℝ] (mfderiv (IB.prod 𝓘(ℝ, ℂ)) IB
      (fun x : ManifoldTotalSpace (OnePoint ℂ) (AssociatedBundle Circle P (OnePoint ℂ)) ↦
        ((ManifoldTotalSpace.homeomorph (OnePoint ℂ)
          (AssociatedBundle Circle P (OnePoint ℂ))).symm x).proj)
      (ManifoldTotalSpace.homeomorph (OnePoint ℂ) (AssociatedBundle Circle P (OnePoint ℂ))
        ⟨b, AssociatedBundle.fixedPointSection Circle P OnePoint.circle_smul_infty b⟩)).ker :=
  AssociatedBundle.fixedPointVerticalEquiv IB (𝓡 1) (n := ∞) (by simp) OnePoint.circle_smul_infty
    (PowerModel.toTangentSpace 1 _) b

theorem verticalEquivInfty_def (b : B) :
    verticalEquivInfty IB P b =
      AssociatedBundle.fixedPointVerticalEquiv IB (𝓡 1) (n := ∞) (by simp)
        OnePoint.circle_smul_infty (PowerModel.toTangentSpace 1 _) b :=
  (rfl)

/-- `SymplecticGeometry.PowerBundle.verticalEquivInfty` sends `[p, e]` to the derivative at `∞`
of `w ↦ [p, w]` applied to `e`, for every frame `p`. -/
@[simp]
theorem verticalEquivInfty_mk {b : B} (p : P b) (e : PowerModel 1) :
    verticalEquivInfty IB P b (AssociatedBundle.mk Circle p e) =
      AssociatedBundle.mfderivMkEquiv IB (𝓡 1) (n := ∞) (by simp) OnePoint.circle_smul_infty p
        (PowerModel.toTangentSpace 1 _ e) := by
  rw [verticalEquivInfty_def]
  exact AssociatedBundle.fixedPointVerticalEquiv_mk _ _ _ PowerModel.toTangentSpace_smul_infty p e

variable [IsManifold IB ∞ B] {k : ℕ}
  (hD : IsContMDiffDistribution (IB.prod 𝓘(ℝ, ℂ)) ∞ k
    fun x : ManifoldTotalSpace (OnePoint ℂ) (AssociatedBundle Circle P (OnePoint ℂ)) ↦
      (mfderiv (IB.prod 𝓘(ℝ, ℂ)) IB (fun y ↦ ((ManifoldTotalSpace.homeomorph (OnePoint ℂ)
        (AssociatedBundle Circle P (OnePoint ℂ))).symm y).proj) x).ker)

include hD in
/-- **The isomorphisms onto the vertical bundle along the section through `0` are smooth.** For a
proof `hD` that the vertical spaces of `P ×_{S¹} OnePoint ℂ` form a smooth distribution, the
isomorphisms `SymplecticGeometry.PowerBundle.verticalEquivZero` form a smooth map from
`PowerBundle P (-1)` to the pull-back of the vertical bundle along the section through `0`, in the
form that `SymplecticGeometry.Bundle.symplecticChernNumber_congr` takes. -/
theorem contMDiff_verticalEquivZero :
    letI := hD.fiberBundle
    ContMDiff (IB.prod 𝓘(ℝ, PowerModel (-1))) (IB.prod 𝓘(ℝ, Fin k → ℝ)) ∞
      (fun x : TotalSpace (PowerModel (-1)) (PowerBundle P (-1)) ↦
        TotalSpace.mk' (Fin k → ℝ)
          (E := ((⟨fun b ↦ ManifoldTotalSpace.homeomorph (OnePoint ℂ)
                (AssociatedBundle Circle P (OnePoint ℂ))
                ⟨b, AssociatedBundle.fixedPointSection Circle P OnePoint.circle_smul_zero b⟩,
              (AssociatedBundle.contMDiff_fixedPointSection 0 IB 𝓘(ℝ, ℂ)
                OnePoint.circle_smul_zero).continuous⟩ :
              C(B, ManifoldTotalSpace (OnePoint ℂ) (AssociatedBundle Circle P (OnePoint ℂ)))) :
                B → _) *ᵖ
            fun y ↦ (mfderiv (IB.prod 𝓘(ℝ, ℂ)) IB (fun y ↦ ((ManifoldTotalSpace.homeomorph
              (OnePoint ℂ) (AssociatedBundle Circle P (OnePoint ℂ))).symm y).proj) y).ker)
          x.proj (verticalEquivZero IB P x.proj x.snd)) :=
  AssociatedBundle.contMDiff_fixedPointVerticalEquiv _ le_rfl _ _
    PowerModel.toTangentSpace_smul_zero hD

include hD in
/-- **The isomorphisms onto the vertical bundle along the section through `∞` are smooth.** For a
proof `hD` that the vertical spaces of `P ×_{S¹} OnePoint ℂ` form a smooth distribution, the
isomorphisms `SymplecticGeometry.PowerBundle.verticalEquivInfty` form a smooth map from
`PowerBundle P 1` to the pull-back of the vertical bundle along the section through `∞`, in the
form that `SymplecticGeometry.Bundle.symplecticChernNumber_congr` takes. -/
theorem contMDiff_verticalEquivInfty :
    letI := hD.fiberBundle
    ContMDiff (IB.prod 𝓘(ℝ, PowerModel 1)) (IB.prod 𝓘(ℝ, Fin k → ℝ)) ∞
      (fun x : TotalSpace (PowerModel 1) (PowerBundle P 1) ↦
        TotalSpace.mk' (Fin k → ℝ)
          (E := ((⟨fun b ↦ ManifoldTotalSpace.homeomorph (OnePoint ℂ)
                (AssociatedBundle Circle P (OnePoint ℂ))
                ⟨b, AssociatedBundle.fixedPointSection Circle P OnePoint.circle_smul_infty b⟩,
              (AssociatedBundle.contMDiff_fixedPointSection 0 IB 𝓘(ℝ, ℂ)
                OnePoint.circle_smul_infty).continuous⟩ :
              C(B, ManifoldTotalSpace (OnePoint ℂ) (AssociatedBundle Circle P (OnePoint ℂ)))) :
                B → _) *ᵖ
            fun y ↦ (mfderiv (IB.prod 𝓘(ℝ, ℂ)) IB (fun y ↦ ((ManifoldTotalSpace.homeomorph
              (OnePoint ℂ) (AssociatedBundle Circle P (OnePoint ℂ))).symm y).proj) y).ker)
          x.proj (verticalEquivInfty IB P x.proj x.snd)) :=
  AssociatedBundle.contMDiff_fixedPointVerticalEquiv _ le_rfl _ _
    PowerModel.toTangentSpace_smul_infty hD

/-! ### The complex orientation along the pole sections -/

/-- **The vertical isomorphisms along a pole section carry `i` to the complex orientation.** Let
`z` be fixed by the rotations, with `PowerModel.toTangentSpace k z` intertwining the weight `k`
action with the derivatives of the rotations at `z`. Let `τ` be a two-form on
`P ×_{S¹} OnePoint ℂ` that pulls back along the fibre inclusion over `b` of the chart at `b` to a
form positive for the complex orientation of `OnePoint ℂ`. Then `τ(Φ e, Φ (i e)) > 0` for every
nonzero `e` in the fibre over `b` of `PowerBundle P k`, where `Φ` is the isomorphism
`TauCeti.AssociatedBundle.fixedPointVerticalEquiv` onto the vertical space along the section
through `z`. -/
theorem bilinFormAt_fixedPointVerticalEquiv_I_smul_pos {k : ℤ} {z : OnePoint ℂ}
    (hz : ∀ u : Circle, u • z = z)
    (hL : ∀ (u : Circle) (e : PowerModel k), PowerModel.toTangentSpace k z (u • e) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (u • · : OnePoint ℂ → OnePoint ℂ) z
        (PowerModel.toTangentSpace k z e))
    {τ : SmoothTwoForm (IB.prod 𝓘(ℝ, ℂ))
      (ManifoldTotalSpace (OnePoint ℂ) (AssociatedBundle Circle P (OnePoint ℂ)))} {b : B}
    (hτ : (complexCurveOrientation ℂ (OnePoint ℂ)).IsPositive (SmoothForm.mpullback _
      (((ManifoldTotalSpace.mapFiberAtlas (OnePoint ℂ)
        (AssociatedBundle Circle P (OnePoint ℂ))).trivAt b).contMDiff_fiberInclusionMap
        (ManifoldTotalSpace.isContMDiff_mapFiberAtlas.contMDiffOn_trivAt_symm b)
        ((ManifoldTotalSpace.mapFiberAtlas (OnePoint ℂ)
          (AssociatedBundle Circle P (OnePoint ℂ))).mem_baseSet_trivAt b)) τ).val)
    {e : PowerBundle P k b} (he : e ≠ 0) :
    0 < τ.bilinFormAt (ManifoldTotalSpace.homeomorph (OnePoint ℂ)
        (AssociatedBundle Circle P (OnePoint ℂ))
        ⟨b, AssociatedBundle.fixedPointSection Circle P hz b⟩)
      (AssociatedBundle.fixedPointVerticalEquiv IB (𝓡 1) (n := ∞) (by simp) hz
        (PowerModel.toTangentSpace k z) b e)
      (AssociatedBundle.fixedPointVerticalEquiv IB (𝓡 1) (n := ∞) (by simp) hz
        (PowerModel.toTangentSpace k z) b (Complex.I • e)) := by
  obtain ⟨p, c, rfl⟩ := AssociatedBundle.exists_mk e
  have hc : PowerModel.toComplex c ≠ 0 := fun h ↦
    he (by rw [(LinearIsometryEquiv.map_eq_zero_iff _).1 h, AssociatedBundle.mk_zero])
  rw [← AssociatedBundle.mk_smul_scalar, AssociatedBundle.fixedPointVerticalEquiv_mk _ _ _ hL,
    AssociatedBundle.fixedPointVerticalEquiv_mk _ _ _ hL, SmoothForm.bilinFormAt_apply,
    SmoothBundleForm.eval₂_apply]
  -- `τ` on these vectors is its pull-back along `w ↦ [p, w]`, which is positive at `z`.
  have key := AssociatedBundle.apply_mfderivMkEquiv (IB := IB) (IG := 𝓡 1) (n := ∞) (by simp) hz
    p τ.val ![PowerModel.toTangentSpace k z c, PowerModel.toTangentSpace k z (Complex.I • c)]
  have hpos := apply_pos_of_isPositiveAt_complexCurveOrientation (E := ℂ) (M := OnePoint ℂ)
    (by simp) ((AssociatedBundle.isPositive_mpullback_mk (IG := 𝓡 1) (n := ∞) (by simp)
      OnePoint.isOrientationPreservingAt_circle_smul
      (by simpa only [SmoothForm.coe_mpullback] using hτ) p).isPositiveAt z) hc
  have e1 : (![PowerModel.toComplex c, Complex.I • PowerModel.toComplex c] :
      Fin 2 → TangentSpace 𝓘(ℝ, ℂ) z) =
      ![PowerModel.toTangentSpace k z c, PowerModel.toTangentSpace k z (Complex.I • c)] := by
    simp
  rw [e1, ← key] at hpos
  convert hpos using 2
  funext i
  fin_cases i <;> simp

/-- **Along the section through `0`, `i` goes to the complex orientation.** For a two-form `τ` on
`P ×_{S¹} OnePoint ℂ` that pulls back along the fibre inclusion over `b` of the chart at `b` to a
form positive for the complex orientation of `OnePoint ℂ`, and every nonzero `e` in the fibre over
`b` of `PowerBundle P (-1)`, `τ(Φ e, Φ (i e)) > 0` for `Φ = verticalEquivZero IB P b`. -/
theorem bilinFormAt_verticalEquivZero_I_smul_pos
    {τ : SmoothTwoForm (IB.prod 𝓘(ℝ, ℂ))
      (ManifoldTotalSpace (OnePoint ℂ) (AssociatedBundle Circle P (OnePoint ℂ)))} {b : B}
    (hτ : (complexCurveOrientation ℂ (OnePoint ℂ)).IsPositive (SmoothForm.mpullback _
      (((ManifoldTotalSpace.mapFiberAtlas (OnePoint ℂ)
        (AssociatedBundle Circle P (OnePoint ℂ))).trivAt b).contMDiff_fiberInclusionMap
        (ManifoldTotalSpace.isContMDiff_mapFiberAtlas.contMDiffOn_trivAt_symm b)
        ((ManifoldTotalSpace.mapFiberAtlas (OnePoint ℂ)
          (AssociatedBundle Circle P (OnePoint ℂ))).mem_baseSet_trivAt b)) τ).val)
    {e : PowerBundle P (-1) b} (he : e ≠ 0) :
    0 < τ.bilinFormAt (ManifoldTotalSpace.homeomorph (OnePoint ℂ)
        (AssociatedBundle Circle P (OnePoint ℂ))
        ⟨b, AssociatedBundle.fixedPointSection Circle P OnePoint.circle_smul_zero b⟩)
      (verticalEquivZero IB P b e) (verticalEquivZero IB P b (Complex.I • e)) := by
  rw [verticalEquivZero_def]
  exact bilinFormAt_fixedPointVerticalEquiv_I_smul_pos OnePoint.circle_smul_zero
    PowerModel.toTangentSpace_smul_zero hτ he

/-- **Along the section through `∞`, `i` goes to the complex orientation.** For a two-form `τ` on
`P ×_{S¹} OnePoint ℂ` that pulls back along the fibre inclusion over `b` of the chart at `b` to a
form positive for the complex orientation of `OnePoint ℂ`, and every nonzero `e` in the fibre over
`b` of `PowerBundle P 1`, `τ(Φ e, Φ (i e)) > 0` for `Φ = verticalEquivInfty IB P b`. -/
theorem bilinFormAt_verticalEquivInfty_I_smul_pos
    {τ : SmoothTwoForm (IB.prod 𝓘(ℝ, ℂ))
      (ManifoldTotalSpace (OnePoint ℂ) (AssociatedBundle Circle P (OnePoint ℂ)))} {b : B}
    (hτ : (complexCurveOrientation ℂ (OnePoint ℂ)).IsPositive (SmoothForm.mpullback _
      (((ManifoldTotalSpace.mapFiberAtlas (OnePoint ℂ)
        (AssociatedBundle Circle P (OnePoint ℂ))).trivAt b).contMDiff_fiberInclusionMap
        (ManifoldTotalSpace.isContMDiff_mapFiberAtlas.contMDiffOn_trivAt_symm b)
        ((ManifoldTotalSpace.mapFiberAtlas (OnePoint ℂ)
          (AssociatedBundle Circle P (OnePoint ℂ))).mem_baseSet_trivAt b)) τ).val)
    {e : PowerBundle P 1 b} (he : e ≠ 0) :
    0 < τ.bilinFormAt (ManifoldTotalSpace.homeomorph (OnePoint ℂ)
        (AssociatedBundle Circle P (OnePoint ℂ))
        ⟨b, AssociatedBundle.fixedPointSection Circle P OnePoint.circle_smul_infty b⟩)
      (verticalEquivInfty IB P b e) (verticalEquivInfty IB P b (Complex.I • e)) := by
  rw [verticalEquivInfty_def]
  exact bilinFormAt_fixedPointVerticalEquiv_I_smul_pos OnePoint.circle_smul_infty
    PowerModel.toTangentSpace_smul_infty hτ he

end PowerBundle

/-! ### The vertical Chern numbers of the pole sections -/

section PoleSection

open OrthonormalFrameBundle
open scoped ContMDiffHermitianMetric VectorBundle.ComplexToReal

attribute [local instance] finrank_real_complex_fact'

variable {S : ClosedConnectedOrientedSurface}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] [Fact (finrank ℂ F = 1)]
  {V : S → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 2)] [ContMDiffHermitianMetric (𝓡 2) ∞ F V]

/-- **The vertical Chern number along a section through a fixed point.** Let `V` be a complex
line bundle with a smooth Hermitian metric over `S`, and `P` its principal `Circle`-bundle of
unitary frames. Let `z` be a point of `OnePoint ℂ` fixed by the rotations, at which
`PowerModel.toTangentSpace k z` intertwines the action of weight `k` with the derivatives of the
rotations. Then the vertical Chern number of `P ×_{S¹} OnePoint ℂ` along the section through `z`
is `k` times the first Chern number of `V`. -/
theorem verticalChernNumber_fixedPointSection {k : ℤ} {z : OnePoint ℂ}
    (hz : ∀ u : Circle, u • z = z)
    (hL : ∀ (u : Circle) (e : PowerModel k), PowerModel.toTangentSpace k z (u • e) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (u • · : OnePoint ℂ → OnePoint ℂ) z
        (PowerModel.toTangentSpace k z e)) :
    verticalChernNumber ManifoldTotalSpace.isContMDiff_mapFiberAtlas
        (hasStructureGroup_mapFiberAtlas_circle (P := Fiber ℂ F V ℂ))
        (fun x ↦ ManifoldTotalSpace.homeomorph (OnePoint ℂ)
          (AssociatedBundle Circle (Fiber ℂ F V ℂ) (OnePoint ℂ))
          ⟨x, AssociatedBundle.fixedPointSection Circle _ hz x⟩)
        (AssociatedBundle.contMDiff_fixedPointSection ∞ (𝓡 2) 𝓘(ℝ, ℂ) hz) =
      k * chernNumber (S.o.toHomologicalOrientation (finrank_euclideanSpace_fin (n := 2)))
        (finrank_euclideanSpace_fin (n := 2)) F V := by
  set P := Fiber ℂ F V ℂ
  have hA := ManifoldTotalSpace.isContMDiff_mapFiberAtlas (n := ∞) (IB := 𝓡 2)
    (IF := 𝓘(ℝ, ℂ)) (F := OnePoint ℂ) (E := AssociatedBundle Circle P (OnePoint ℂ))
  have hH := hasStructureGroup_mapFiberAtlas_circle (B := S) (P := P)
  have hs := AssociatedBundle.contMDiff_fixedPointSection ∞ (𝓡 2) 𝓘(ℝ, ℂ) (P := P) hz
  have hD := hA.isContMDiffDistribution_ker_mfderiv (m := ∞) le_rfl
  let := hD.fiberBundle; let := hD.vectorBundle
  let σ : C(S, ManifoldTotalSpace (OnePoint ℂ) (AssociatedBundle Circle P (OnePoint ℂ))) :=
    ⟨_, hs.continuous⟩
  have := Complex.fact_finrank_real_eq_two_mul_finrank (PowerModel k)
  obtain ⟨τ, hτ⟩ := exists_isPositive_complexCurveOrientation_mpullback hA hH
  -- The vertical isomorphisms `Ψ` from `PowerBundle P k` along the section.
  let Ψ (b : S) : PowerBundle P k b ≃L[ℝ] ((σ : S → _) *ᵖ fun y ↦ (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℂ))
      (𝓡 2) (fun y ↦ ((ManifoldTotalSpace.homeomorph (OnePoint ℂ)
        (AssociatedBundle Circle P (OnePoint ℂ))).symm y).proj) y).ker) b :=
    AssociatedBundle.fixedPointVerticalEquiv (𝓡 2) (𝓡 1) (n := ∞) (by simp) hz
      (PowerModel.toTangentSpace k z) b
  have hΨ : ContMDiff _ _ ∞ _ := AssociatedBundle.contMDiff_fixedPointVerticalEquiv (n := ∞)
    (m := ∞) (IG := 𝓡 1) (by simp) le_rfl hz _ hL hD
  -- The pull-back of `τ` along `Ψ` tames multiplication by `i`.
  have hJ : ((ContMDiffTwoForm.pushforward Ψ hΨ).symm
      ((hD.restrictTwoForm τ).pullback σ hs)).Tames
      (ContMDiffComplexStructure.ofComplexModule (𝓡 2) ⊤ (PowerModel k) (PowerBundle P k)) := by
    rw [ContMDiffTwoForm.tames_def]
    intro b e he
    rw [ContMDiffComplexStructure.ofComplexModule_apply,
      ContMDiffTwoForm.bilinFormAt_pushforward_symm_apply,
      ContMDiffTwoForm.bilinFormAt_pullback, IsContMDiffDistribution.bilinFormAt_restrictTwoForm]
    exact PowerBundle.bilinFormAt_fixedPointVerticalEquiv_I_smul_pos hz hL (hτ b) he
  rw [verticalChernNumber_eq_symplecticChernNumber_pushforward_symm hA hH hτ _ hs hD
      (PowerModel k) Ψ hΨ,
    symplecticChernNumber_eq_chernNumber _ _ _ hJ, chernNumber_ofComplexModule,
    PowerBundle.chernNumber_power]

/-- **The vertical Chern numbers of the pole sections.** Let `V` be a complex line bundle with a
smooth Hermitian metric over `S`, and `P` its principal `Circle`-bundle of unitary frames, the
circle acting on `OnePoint ℂ` by `u • z = u⁻¹ * z`. The vertical Chern number of
`P ×_{S¹} OnePoint ℂ` along the section through `0` is minus the first Chern number of `V`, and
along the section through `∞` it is the first Chern number of `V`: the vertical bundles along
them are `PowerBundle P (-1)` and `PowerBundle P 1`. -/
theorem verticalChernNumber_poleSection :
    verticalChernNumber ManifoldTotalSpace.isContMDiff_mapFiberAtlas
        (hasStructureGroup_mapFiberAtlas_circle (P := Fiber ℂ F V ℂ))
        (fun x ↦ ManifoldTotalSpace.homeomorph (OnePoint ℂ)
          (AssociatedBundle Circle (Fiber ℂ F V ℂ) (OnePoint ℂ))
          ⟨x, AssociatedBundle.fixedPointSection Circle _ OnePoint.circle_smul_zero x⟩)
        (AssociatedBundle.contMDiff_fixedPointSection ∞ (𝓡 2) 𝓘(ℝ, ℂ)
          OnePoint.circle_smul_zero) =
      -chernNumber (S.o.toHomologicalOrientation (finrank_euclideanSpace_fin (n := 2)))
        (finrank_euclideanSpace_fin (n := 2)) F V ∧
    verticalChernNumber ManifoldTotalSpace.isContMDiff_mapFiberAtlas
        (hasStructureGroup_mapFiberAtlas_circle (P := Fiber ℂ F V ℂ))
        (fun x ↦ ManifoldTotalSpace.homeomorph (OnePoint ℂ)
          (AssociatedBundle Circle (Fiber ℂ F V ℂ) (OnePoint ℂ))
          ⟨x, AssociatedBundle.fixedPointSection Circle _ OnePoint.circle_smul_infty x⟩)
        (AssociatedBundle.contMDiff_fixedPointSection ∞ (𝓡 2) 𝓘(ℝ, ℂ)
          OnePoint.circle_smul_infty) =
      chernNumber (S.o.toHomologicalOrientation (finrank_euclideanSpace_fin (n := 2)))
        (finrank_euclideanSpace_fin (n := 2)) F V := by
  rw [verticalChernNumber_fixedPointSection _ PowerModel.toTangentSpace_smul_zero,
    verticalChernNumber_fixedPointSection _ PowerModel.toTangentSpace_smul_infty]
  exact ⟨neg_one_mul _, one_mul _⟩

end PoleSection

/-! ### Line bundles with equal Chern numbers -/

section EqualChernNumber

open OrthonormalFrameBundle
open scoped ContMDiffHermitianMetric VectorBundle.ComplexToReal

variable {S : ClosedConnectedOrientedSurface}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] [Fact (finrank ℂ F = 1)]
  {V : S → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 2)] [ContMDiffHermitianMetric (𝓡 2) ∞ F V]
  {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace ℂ F']
  [IsScalarTower ℝ ℂ F'] [Fact (finrank ℂ F' = 1)]
  {V' : S → Type} [∀ x, AddCommGroup (V' x)] [∀ x, Module ℝ (V' x)] [∀ x, Module ℂ (V' x)]
  [∀ x, IsScalarTower ℝ ℂ (V' x)] [∀ x, TopologicalSpace (V' x)]
  [∀ x, IsTopologicalAddGroup (V' x)] [∀ x, ContinuousSMul ℝ (V' x)]
  [TopologicalSpace (TotalSpace F' V')] [FiberBundle F' V'] [VectorBundle ℂ F' V']
  [ContMDiffVectorBundle ∞ F' V' (𝓡 2)] [ContMDiffHermitianMetric (𝓡 2) ∞ F' V']

/-- **Hermitian line bundles with equal Chern numbers have diffeomorphic associated sphere
bundles.** Let `V` and `V'` be complex line bundles with smooth Hermitian metrics over `S`, with
the same first Chern number, and `P`, `P'` their principal `Circle`-bundles of unitary frames.
Then there is a diffeomorphism over `S` from `P ×_{S¹} OnePoint ℂ` to `P' ×_{S¹} OnePoint ℂ`. -/
theorem diffeomorphicOver_associatedBundle_of_chernNumber_eq
    (h : chernNumber (S.o.toHomologicalOrientation (finrank_euclideanSpace_fin (n := 2)))
        (finrank_euclideanSpace_fin (n := 2)) F V =
      chernNumber (S.o.toHomologicalOrientation (finrank_euclideanSpace_fin (n := 2)))
        (finrank_euclideanSpace_fin (n := 2)) F' V') :
    ManifoldTotalSpace.DiffeomorphicOver ((𝓡 2).prod 𝓘(ℝ, ℂ)) ((𝓡 2).prod 𝓘(ℝ, ℂ)) ∞
      (OnePoint ℂ) (AssociatedBundle Circle (Fiber ℂ F V ℂ) (OnePoint ℂ))
      (OnePoint ℂ) (AssociatedBundle Circle (Fiber ℂ F' V' ℂ) (OnePoint ℂ)) := by
  have : FiniteDimensional ℂ F := Module.finite_of_finrank_eq_succ (Fact.out (p := _ = 1))
  have : FiniteDimensional ℝ F := Module.Finite.trans ℂ F
  have : FiniteDimensional ℂ F' := Module.finite_of_finrank_eq_succ (Fact.out (p := _ = 1))
  have : FiniteDimensional ℝ F' := Module.Finite.trans ℂ F'
  -- A symplectic isomorphism `Φ : V ≅ V'` for the forms of the metrics.
  obtain ⟨Φ⟩ := (SymplecticSurfaceBundle.symplecticChernNumber_nonempty_iso_iff
    (E := SymplecticSurfaceBundle.hermitian S F V)
    (E' := SymplecticSurfaceBundle.hermitian S F' V')).2
    ⟨by rw [SymplecticSurfaceBundle.hermitian_n, SymplecticSurfaceBundle.hermitian_n,
        Fact.out (p := finrank ℂ F = 1), Fact.out (p := finrank ℂ F' = 1)],
      (SymplecticSurfaceBundle.symplecticChernNumber_hermitian F V).trans
        (h.trans (SymplecticSurfaceBundle.symplecticChernNumber_hermitian F' V').symm)⟩
  have hΨ : ∀ x (v w : V x), inner ℝ (Complex.I • (Φ.toFun x : V x →ₗ[ℝ] V' x) v)
      ((Φ.toFun x : V x →ₗ[ℝ] V' x) w) = inner ℝ (Complex.I • v) w := fun x v w ↦ by
    rw [← SymplecticSurfaceBundle.hermitian_form_apply,
      ← SymplecticSurfaceBundle.hermitian_form_apply]
    exact Φ.form_apply_toFun x v w
  refine ManifoldTotalSpace.diffeomorphicOver_iff.2
    ⟨AssociatedBundle.diffeomorphOfEquivariant (IF := 𝓘(ℝ, ℂ)) (MonoidHom.id Circle)
    (symplecticFrameMap F' fun x ↦ (Φ.toFun x : V x →ₗ[ℝ] V' x))
    (fun b p g ↦ symplecticFrameMap_op_circle_smul hΨ b g p)
    (by
      rw [← ManifoldTotalSpace.fiberwiseMap_eq]
      exact contMDiff_symplecticFrameMap hΨ Φ.contMDiff)
    fun _ _ ↦ rfl, ManifoldTotalSpace.isOverBase_iff.2 fun y ↦ ?_⟩
  obtain ⟨z, rfl⟩ := (ManifoldTotalSpace.homeomorph _ _).surjective y
  rw [AssociatedBundle.diffeomorphOfEquivariant_apply, Homeomorph.symm_apply_apply,
    Homeomorph.symm_apply_apply]

end EqualChernNumber

/-! ### The ruled surface -/

variable (S : ClosedConnectedOrientedSurface)

/-- The coordinate disc of `S` along which `ruledSurface S` is clutched: a coordinate disc for
the orientation of `S` whose coordinate is smooth on its range, chosen once
(`CoordinateDisc.exists_contMDiffOn_coord`). -/
def ruledSurfaceDisc :
    CoordinateDisc (S.o.toHomologicalOrientation (finrank_euclideanSpace_fin (n := 2))) :=
  (CoordinateDisc.exists_contMDiffOn_coord S.o (Classical.arbitrary S)).choose

/-- The coordinate of `ruledSurfaceDisc S` is smooth on its range. -/
theorem contMDiffOn_coord_ruledSurfaceDisc :
    ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ (ruledSurfaceDisc S).coord (Set.range (ruledSurfaceDisc S)) :=
  (CoordinateDisc.exists_contMDiffOn_coord S.o (Classical.arbitrary S)).choose_spec.2

/-- The clutching line bundles of the one disc `ruledSurfaceDisc S` are smooth. -/
instance (k : ℤ) : (clutchingLineBundle (fun _ : Unit ↦ ruledSurfaceDisc S) (fun _ ↦ k)
    Subsingleton.pairwise).IsContMDiff (𝓡 2) ∞ :=
  isContMDiff_clutchingLineBundle _ _ fun _ ↦ contMDiffOn_coord_ruledSurfaceDisc S

/-- The Hermitian metric `clutchingMetric` of the clutching line bundles of the one disc
`ruledSurfaceDisc S`, as the class `ContMDiffHermitianMetric`. -/
instance (k : ℤ) :
    ContMDiffHermitianMetric (𝓡 2) ∞ ℂ (clutchingLineBundle (fun _ : Unit ↦ ruledSurfaceDisc S)
      (fun _ ↦ k) Subsingleton.pairwise).Fiber :=
  ⟨clutchingMetric _ _ _ ∞, clutchingMetric_inner_I_smul _ _ _ ∞⟩

open scoped ContMDiffHermitianMetric

/-- **The ruled surface** over `S`: the sphere bundle `P₁ ×_{S¹} OnePoint ℂ` associated with the
unitary frame bundle `P₁` of the clutching line bundle `clutchingLineBundle`, with its metric
`clutchingMetric`, for the one coordinate disc `φ = ruledSurfaceDisc S` and `k = 1`, the circle
acting by the rotations `u • z = u⁻¹ * z`. It is the charted total space of that bundle, a smooth
four-manifold over `S`. -/
@[expose] def ruledSurface : Type :=
  ManifoldTotalSpace (OnePoint ℂ) (AssociatedBundle Circle
    (OrthonormalFrameBundle.Fiber ℂ ℂ (clutchingLineBundle (fun _ : Unit ↦ ruledSurfaceDisc S)
      (fun _ ↦ 1) Subsingleton.pairwise).Fiber ℂ)
    (OnePoint ℂ))

instance : TopologicalSpace (ruledSurface S) :=
  inferInstanceAs (TopologicalSpace (ManifoldTotalSpace (OnePoint ℂ) (AssociatedBundle Circle
    (OrthonormalFrameBundle.Fiber ℂ ℂ (clutchingLineBundle (fun _ : Unit ↦ ruledSurfaceDisc S)
      (fun _ ↦ 1) Subsingleton.pairwise).Fiber ℂ)
    (OnePoint ℂ))))

instance : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) ℂ) (ruledSurface S) :=
  inferInstanceAs (ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) ℂ)
    (ManifoldTotalSpace (OnePoint ℂ) (AssociatedBundle Circle
    (OrthonormalFrameBundle.Fiber ℂ ℂ (clutchingLineBundle (fun _ : Unit ↦ ruledSurfaceDisc S)
      (fun _ ↦ 1) Subsingleton.pairwise).Fiber ℂ)
    (OnePoint ℂ))))

instance : IsManifold ((𝓡 2).prod 𝓘(ℝ, ℂ)) ∞ (ruledSurface S) :=
  inferInstanceAs (IsManifold ((𝓡 2).prod 𝓘(ℝ, ℂ)) ∞
    (ManifoldTotalSpace (OnePoint ℂ) (AssociatedBundle Circle
    (OrthonormalFrameBundle.Fiber ℂ ℂ (clutchingLineBundle (fun _ : Unit ↦ ruledSurfaceDisc S)
      (fun _ ↦ 1) Subsingleton.pairwise).Fiber ℂ)
    (OnePoint ℂ))))

/-- The projection of the ruled surface onto `S`. -/
@[expose] def ruledSurface.proj : ruledSurface S → S :=
  fun x ↦ ((ManifoldTotalSpace.homeomorph (OnePoint ℂ) (AssociatedBundle Circle
    (OrthonormalFrameBundle.Fiber ℂ ℂ (clutchingLineBundle (fun _ : Unit ↦ ruledSurfaceDisc S)
      (fun _ ↦ 1) Subsingleton.pairwise).Fiber ℂ)
    (OnePoint ℂ))).symm x).proj

theorem ruledSurface.proj_def (x : ruledSurface S) :
    ruledSurface.proj S x = ((ManifoldTotalSpace.homeomorph (OnePoint ℂ) (AssociatedBundle Circle
    (OrthonormalFrameBundle.Fiber ℂ ℂ (clutchingLineBundle (fun _ : Unit ↦ ruledSurfaceDisc S)
      (fun _ ↦ 1) Subsingleton.pairwise).Fiber ℂ)
    (OnePoint ℂ))).symm x).proj :=
  (rfl)

/-- The atlas of the ruled surface over `S`, with fibre `OnePoint ℂ`: the trivializations of the
associated bundle (`TauCeti.ManifoldTotalSpace.mapFiberAtlas`). -/
def ruledSurfaceAtlas : MapFiber.Atlas (OnePoint ℂ) (ruledSurface.proj S) :=
  ManifoldTotalSpace.mapFiberAtlas (OnePoint ℂ) (AssociatedBundle Circle
    (OrthonormalFrameBundle.Fiber ℂ ℂ (clutchingLineBundle (fun _ : Unit ↦ ruledSurfaceDisc S)
      (fun _ ↦ 1) Subsingleton.pairwise).Fiber ℂ)
    (OnePoint ℂ))

theorem ruledSurfaceAtlas_def :
    ruledSurfaceAtlas S = ManifoldTotalSpace.mapFiberAtlas (OnePoint ℂ) (AssociatedBundle Circle
    (OrthonormalFrameBundle.Fiber ℂ ℂ (clutchingLineBundle (fun _ : Unit ↦ ruledSurfaceDisc S)
      (fun _ ↦ 1) Subsingleton.pairwise).Fiber ℂ)
    (OnePoint ℂ)) :=
  (rfl)

/-- The ruled surface is Hausdorff, being the total space of an atlas over the Hausdorff surface
`S` with the Hausdorff fibre `OnePoint ℂ`. -/
instance : T2Space (ruledSurface S) :=
  (ruledSurfaceAtlas S).t2Space

/-- The ruled surface is compact: its projection onto the compact surface `S` is proper, since its
fibre `OnePoint ℂ` is compact. -/
instance : CompactSpace (ruledSurface S) :=
  (ruledSurfaceAtlas S).isProperMap_proj.compactSpace

/-- The atlas of the ruled surface is smooth. -/
theorem isContMDiff_ruledSurfaceAtlas :
    (ruledSurfaceAtlas S).IsContMDiff ∞ (𝓡 2) 𝓘(ℝ, ℂ) ((𝓡 2).prod 𝓘(ℝ, ℂ)) := by
  rw [ruledSurfaceAtlas_def]
  exact ManifoldTotalSpace.isContMDiff_mapFiberAtlas

/-- **The ruled surface is an oriented sphere bundle**: the coordinate changes of its atlas lie in
`diffPlus`. -/
theorem hasStructureGroup_ruledSurfaceAtlas :
    (ruledSurfaceAtlas S).HasStructureGroup diffPlus := by
  rw [ruledSurfaceAtlas_def]
  exact hasStructureGroup_mapFiberAtlas_circle

/-- **The pole sections of the ruled surface.** For a point `z` of `OnePoint ℂ` fixed by the
rotations, that is `z = 0` (`OnePoint.circle_smul_zero`) or `z = ∞`
(`OnePoint.circle_smul_infty`), the section `x ↦ [p, z]` of the ruled surface, for any unitary
frame `p` over `x` (`TauCeti.AssociatedBundle.fixedPointSection`). -/
def poleSection (z : OnePoint ℂ) (hz : ∀ u : Circle, u • z = z) : S → ruledSurface S :=
  fun x ↦ ManifoldTotalSpace.homeomorph (OnePoint ℂ) (AssociatedBundle Circle
    (OrthonormalFrameBundle.Fiber ℂ ℂ (clutchingLineBundle (fun _ : Unit ↦ ruledSurfaceDisc S)
      (fun _ ↦ 1) Subsingleton.pairwise).Fiber ℂ)
    (OnePoint ℂ)) ⟨x, AssociatedBundle.fixedPointSection Circle _ hz x⟩

theorem poleSection_def (z : OnePoint ℂ) (hz : ∀ u : Circle, u • z = z) (x : S) :
    poleSection S z hz x = ManifoldTotalSpace.homeomorph (OnePoint ℂ) (AssociatedBundle Circle
    (OrthonormalFrameBundle.Fiber ℂ ℂ (clutchingLineBundle (fun _ : Unit ↦ ruledSurfaceDisc S)
      (fun _ ↦ 1) Subsingleton.pairwise).Fiber ℂ)
    (OnePoint ℂ))
      ⟨x, AssociatedBundle.fixedPointSection Circle _ hz x⟩ :=
  (rfl)

/-- A pole section is a section of the projection of the ruled surface. -/
@[simp]
theorem ruledSurface.proj_poleSection {z : OnePoint ℂ} (hz : ∀ u : Circle, u • z = z) (x : S) :
    ruledSurface.proj S (poleSection S z hz x) = x := by
  rw [poleSection_def]
  -- `ruledSurface.proj` is the projection read through `ManifoldTotalSpace.homeomorph`; its
  -- lemma `ruledSurface.proj_def` does not rewrite here, since `ruledSurface S` and the charted
  -- total space are the same type only up to unfolding `ruledSurface`.
  exact congrArg TotalSpace.proj ((ManifoldTotalSpace.homeomorph _ _).symm_apply_apply _)

/-- The pole sections of the ruled surface are smooth. -/
theorem contMDiff_poleSection {z : OnePoint ℂ} (hz : ∀ u : Circle, u • z = z) :
    ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℂ)) ∞ (poleSection S z hz) := by
  simp_rw [funext (poleSection_def S z hz)]
  exact AssociatedBundle.contMDiff_fixedPointSection ∞ (𝓡 2) 𝓘(ℝ, ℂ) hz

/-- **The vertical Chern numbers of the pole sections of the ruled surface**: `-1` along the
section through `0`, and `1` along the section through `∞`. -/
theorem verticalChernNumber_poleSection_ruledSurface :
    verticalChernNumber (isContMDiff_ruledSurfaceAtlas S) (hasStructureGroup_ruledSurfaceAtlas S)
        (poleSection S ((0 : ℂ) : OnePoint ℂ) OnePoint.circle_smul_zero)
        (contMDiff_poleSection S OnePoint.circle_smul_zero) = -1 ∧
      verticalChernNumber (isContMDiff_ruledSurfaceAtlas S)
        (hasStructureGroup_ruledSurfaceAtlas S) (poleSection S OnePoint.infty
          OnePoint.circle_smul_infty) (contMDiff_poleSection S OnePoint.circle_smul_infty) = 1 := by
  have h := verticalChernNumber_poleSection (S := S) (F := ℂ)
    (V := (clutchingLineBundle (fun _ : Unit ↦ ruledSurfaceDisc S) (fun _ ↦ 1)
      Subsingleton.pairwise).Fiber)
  rw [chernNumber_clutchingLineBundle_unique] at h
  -- The ruled surface, its atlas and its pole sections are those of the associated bundle by
  -- definition; `ruledSurfaceAtlas_def` and `poleSection_def` cannot rewrite them here, inside the
  -- arguments of `verticalChernNumber` on which its smoothness proofs depend.
  exact h

/-! ### Line bundles with Chern numbers of equal parity -/

section ModEqChernNumber

open OrthonormalFrameBundle
open scoped VectorBundle.ComplexToReal

variable {S}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] [Fact (finrank ℂ F = 1)]
  {V : S → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 2)] [ContMDiffHermitianMetric (𝓡 2) ∞ F V]
  {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace ℂ F']
  [IsScalarTower ℝ ℂ F'] [Fact (finrank ℂ F' = 1)]
  {V' : S → Type} [∀ x, AddCommGroup (V' x)] [∀ x, Module ℝ (V' x)] [∀ x, Module ℂ (V' x)]
  [∀ x, IsScalarTower ℝ ℂ (V' x)] [∀ x, TopologicalSpace (V' x)]
  [∀ x, IsTopologicalAddGroup (V' x)] [∀ x, ContinuousSMul ℝ (V' x)]
  [TopologicalSpace (TotalSpace F' V')] [FiberBundle F' V'] [VectorBundle ℂ F' V']
  [ContMDiffVectorBundle ∞ F' V' (𝓡 2)] [ContMDiffHermitianMetric (𝓡 2) ∞ F' V']

/-- **Hermitian line bundles with Chern numbers of equal parity have diffeomorphic associated
sphere bundles.** Let `V` and `V'` be complex line bundles with smooth Hermitian metrics over `S`
whose first Chern numbers are congruent modulo `2`, and `P`, `P'` their principal
`Circle`-bundles of unitary frames. Then there is a diffeomorphism over `S` from
`P ×_{S¹} OnePoint ℂ` to `P' ×_{S¹} OnePoint ℂ`. -/
theorem associatedSphereBundle_iso_of_chernNumber_modEq
    (h : chernNumber (S.o.toHomologicalOrientation (finrank_euclideanSpace_fin (n := 2)))
        (finrank_euclideanSpace_fin (n := 2)) F V ≡
      chernNumber (S.o.toHomologicalOrientation (finrank_euclideanSpace_fin (n := 2)))
        (finrank_euclideanSpace_fin (n := 2)) F' V' [ZMOD 2]) :
    ManifoldTotalSpace.DiffeomorphicOver ((𝓡 2).prod 𝓘(ℝ, ℂ)) ((𝓡 2).prod 𝓘(ℝ, ℂ)) ∞
      (OnePoint ℂ) (AssociatedBundle Circle (Fiber ℂ F V ℂ) (OnePoint ℂ))
      (OnePoint ℂ) (AssociatedBundle Circle (Fiber ℂ F' V' ℂ) (OnePoint ℂ)) := by
  -- Pass to the clutching line bundles of `ruledSurfaceDisc S` with the same numbers.
  have h₁ := diffeomorphicOver_associatedBundle_of_chernNumber_eq (F := F) (V := V)
    (F' := ℂ) (V' := (clutchingLineBundle (fun _ : Unit ↦ ruledSurfaceDisc S) (fun _ ↦ chernNumber
      (S.o.toHomologicalOrientation (finrank_euclideanSpace_fin (n := 2)))
      (finrank_euclideanSpace_fin (n := 2)) F V) Subsingleton.pairwise).Fiber)
    (chernNumber_clutchingLineBundle_unique (κ := Unit) (ruledSurfaceDisc S) _ _).symm
  have h₃ := diffeomorphicOver_associatedBundle_of_chernNumber_eq (F' := F') (V' := V')
    (F := ℂ) (V := (clutchingLineBundle (fun _ : Unit ↦ ruledSurfaceDisc S) (fun _ ↦ chernNumber
      (S.o.toHomologicalOrientation (finrank_euclideanSpace_fin (n := 2)))
      (finrank_euclideanSpace_fin (n := 2)) F' V') Subsingleton.pairwise).Fiber)
    (chernNumber_clutchingLineBundle_unique (κ := Unit) (ruledSurfaceDisc S) _ _)
  have h₂ := Bundle.diffeomorphicOver_clutchingSphere_of_modEq (ruledSurfaceDisc S)
    (contMDiffOn_coord_ruledSurfaceDisc S) h
  exact (h₁.trans h₂).trans h₃

end ModEqChernNumber

/-! ### The classification -/

section Classification

open OrthonormalFrameBundle
open scoped ContMDiffHermitianMetric VectorBundle.ComplexToReal

/-- **The product is the sphere bundle of the trivial clutching line bundle.** The product
`Prod.fst : S × OnePoint ℂ → S` is diffeomorphic over `S` to `P₀ ×_{S¹} OnePoint ℂ`, for `P₀` the
unitary frame bundle of the clutching line bundle of `ruledSurfaceDisc S` with exponent `0`. -/
theorem exists_diffeomorph_prod_associatedBundle_clutchingLineBundle_zero :
    ∃ Φ : (S × OnePoint ℂ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℂ), (𝓡 2).prod 𝓘(ℝ, ℂ)⟯
        ManifoldTotalSpace (OnePoint ℂ) (AssociatedBundle Circle (Fiber ℂ ℂ
          (clutchingLineBundle (fun _ : Unit ↦ ruledSurfaceDisc S) (fun _ ↦ 0)
            Subsingleton.pairwise).Fiber ℂ) (OnePoint ℂ)),
      ∀ y, ((ManifoldTotalSpace.homeomorph _ _).symm (Φ y)).proj = y.1 := by
  have hA := MapFiber.Atlas.isContMDiff_productAtlas (n := ∞) (IB := 𝓡 2) (IF := 𝓘(ℝ, ℂ))
    (B := S) (F := OnePoint ℂ)
  exact rotationClutching_iso_associated (I := (𝓡 2).prod 𝓘(ℝ, ℂ)) (p := Prod.fst)
    (fun _ : Unit ↦ ruledSurfaceDisc S) (fun _ ↦ 0) (fun _ ↦ contMDiffOn_coord_ruledSurfaceDisc S)
    Subsingleton.pairwise (a := 0) one_pos
    (e₀ := (MapFiber.Atlas.productAtlas S (OnePoint ℂ)).trivAt (Classical.arbitrary S))
    (e := fun _ ↦ (MapFiber.Atlas.productAtlas S (OnePoint ℂ)).trivAt (Classical.arbitrary S))
    (by simp) (fun _ ↦ by simp) (hA.isContMDiff_trivAt _) (fun _ ↦ hA.isContMDiff_trivAt _)
    fun _ x _ v ↦ by simp [rotationLoop_zero]

variable {S}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] [Fact (finrank ℂ F = 1)]
  {V : S → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 2)] [ContMDiffHermitianMetric (𝓡 2) ∞ F V]

/-- **A trivial associated sphere bundle has even Chern number.** Let `V` be a complex line
bundle with a smooth Hermitian metric over `S` and `P` its principal `Circle`-bundle of unitary
frames. If `P ×_{S¹} OnePoint ℂ` is diffeomorphic over `S` to the product `S × OnePoint ℂ`, then
the first Chern number of `V` is even. -/
theorem even_chernNumber_of_diffeomorph_prod
    (Φ : ManifoldTotalSpace (OnePoint ℂ) (AssociatedBundle Circle (Fiber ℂ F V ℂ) (OnePoint ℂ))
      ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℂ), (𝓡 2).prod 𝓘(ℝ, ℂ)⟯ (S × OnePoint ℂ))
    (hΦ : ∀ y, (Φ y).1 = ((ManifoldTotalSpace.homeomorph _ _).symm y).proj) :
    Even (chernNumber (S.o.toHomologicalOrientation (finrank_euclideanSpace_fin (n := 2)))
      (finrank_euclideanSpace_fin (n := 2)) F V) := by
  set s : S → ManifoldTotalSpace (OnePoint ℂ) (AssociatedBundle Circle (Fiber ℂ F V ℂ)
      (OnePoint ℂ)) := fun x ↦ ManifoldTotalSpace.homeomorph (OnePoint ℂ)
    (AssociatedBundle Circle (Fiber ℂ F V ℂ) (OnePoint ℂ))
    ⟨x, AssociatedBundle.fixedPointSection Circle _ OnePoint.circle_smul_infty x⟩ with hs_def
  have hs : ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℂ)) ∞ s :=
    AssociatedBundle.contMDiff_fixedPointSection ∞ (𝓡 2) 𝓘(ℝ, ℂ) OnePoint.circle_smul_infty
  have h := verticalChernNumber_modEq_of_diffeomorph ManifoldTotalSpace.isContMDiff_mapFiberAtlas
    (hasStructureGroup_mapFiberAtlas_circle (P := Fiber ℂ F V ℂ))
    MapFiber.Atlas.isContMDiff_productAtlas (MapFiber.Atlas.hasStructureGroup_productAtlas diffPlus)
    Φ (funext hΦ) s hs
  rw [(verticalChernNumber_poleSection (F := F) (V := V)).2] at h
  -- The image of the section is the section `x ↦ (x, g x)` of the product.
  set g : S → OnePoint ℂ := fun x ↦ (Φ (s x)).2
  have hg : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ g := contMDiff_snd.comp (Φ.contMDiff.comp hs)
  have heq : verticalChernNumber MapFiber.Atlas.isContMDiff_productAtlas
      (MapFiber.Atlas.hasStructureGroup_productAtlas diffPlus) (Φ ∘ s) (Φ.contMDiff.comp hs) =
    verticalChernNumber MapFiber.Atlas.isContMDiff_productAtlas
      (MapFiber.Atlas.hasStructureGroup_productAtlas diffPlus) (fun x ↦ (x, g x))
      (contMDiff_id.prodMk hg) := by
    congr 1
    exact funext fun x ↦ Prod.ext
      (by rw [Function.comp_apply, hΦ, hs_def, Homeomorph.symm_apply_apply]) rfl
  rw [heq] at h
  have := Int.even_iff.1 (even_verticalChernNumber_prod g hg)
  unfold Int.ModEq at h
  exact Int.even_iff.2 (by omega)

/-- **The associated sphere bundle is trivial exactly when the Chern number is even.** Let `V` be
a complex line bundle with a smooth Hermitian metric over `S` and `P` its principal
`Circle`-bundle of unitary frames. Then `P ×_{S¹} OnePoint ℂ` is diffeomorphic over `S` to the
product `S × OnePoint ℂ` if and only if the first Chern number of `V` is even. -/
theorem exists_diffeomorph_prod_iff_even_chernNumber :
    (∃ Φ : ManifoldTotalSpace (OnePoint ℂ) (AssociatedBundle Circle (Fiber ℂ F V ℂ) (OnePoint ℂ))
        ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℂ), (𝓡 2).prod 𝓘(ℝ, ℂ)⟯ (S × OnePoint ℂ),
      ∀ y, (Φ y).1 = ((ManifoldTotalSpace.homeomorph _ _).symm y).proj) ↔
    Even (chernNumber (S.o.toHomologicalOrientation (finrank_euclideanSpace_fin (n := 2)))
      (finrank_euclideanSpace_fin (n := 2)) F V) := by
  refine ⟨fun ⟨Φ, hΦ⟩ ↦ even_chernNumber_of_diffeomorph_prod Φ hΦ, fun h ↦ ?_⟩
  have h0 : chernNumber (S.o.toHomologicalOrientation (finrank_euclideanSpace_fin (n := 2)))
      (finrank_euclideanSpace_fin (n := 2)) F V ≡
    chernNumber (S.o.toHomologicalOrientation (finrank_euclideanSpace_fin (n := 2)))
      (finrank_euclideanSpace_fin (n := 2)) ℂ (clutchingLineBundle
        (fun _ : Unit ↦ ruledSurfaceDisc S) (fun _ ↦ 0) Subsingleton.pairwise).Fiber [ZMOD 2] := by
    rw [chernNumber_clutchingLineBundle_unique]
    have := Int.even_iff.1 h
    unfold Int.ModEq
    omega
  obtain ⟨Ψ, hΨ⟩ := ManifoldTotalSpace.diffeomorphicOver_iff.1
    (associatedSphereBundle_iso_of_chernNumber_modEq h0)
  obtain ⟨Φ₀, hΦ₀⟩ := exists_diffeomorph_prod_associatedBundle_clutchingLineBundle_zero S
  refine ⟨Ψ.trans Φ₀.symm, fun y ↦ ?_⟩
  rw [Diffeomorph.coe_trans, Function.comp_apply, ← hΦ₀, Diffeomorph.apply_symm_apply]
  exact ManifoldTotalSpace.isOverBase_iff.1 hΨ y

variable {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {proj : M → S} {A : MapFiber.Atlas (OnePoint ℂ) proj}

/-- **Oriented sphere bundles over a surface are trivial or the ruled surface.** Every oriented
`S²`-bundle `proj : M → S` (a smooth atlas with fibre `OnePoint ℂ` and coordinate changes in
`diffPlus`) is diffeomorphic over `S` to the product `S × OnePoint ℂ` or to `ruledSurface S`. -/
theorem exists_diffeomorph_prod_or_ruledSurface (hA : A.IsContMDiff ∞ (𝓡 2) 𝓘(ℝ, ℂ) IM)
    (hH : A.HasStructureGroup diffPlus) :
    (∃ Φ : M ≃ₘ⟮IM, (𝓡 2).prod 𝓘(ℝ, ℂ)⟯ (S × OnePoint ℂ), ∀ y, (Φ y).1 = proj y) ∨
      ∃ Φ : M ≃ₘ⟮IM, (𝓡 2).prod 𝓘(ℝ, ℂ)⟯ ruledSurface S,
        ∀ y, ruledSurface.proj S (Φ y) = proj y := by
  have : T2Space M := A.t2Space
  obtain ⟨ι, _, φ, ε, a, -, ha1, hcoord, -, hdisj, -, e₀, e, he₀b, heb, he₀, he, hrot⟩ :=
    exists_rotationClutching (finrank_euclideanSpace_fin (n := 2))
      (S.o.toHomologicalOrientation (finrank_euclideanSpace_fin (n := 2))) hA hH
  have := isContMDiff_clutchingLineBundle (n := ∞) ε hdisj hcoord
  let : ContMDiffHermitianMetric (𝓡 2) ∞ ℂ (clutchingLineBundle φ ε hdisj).Fiber :=
    ⟨clutchingMetric _ _ _ ∞, clutchingMetric_inner_I_smul _ _ _ ∞⟩
  obtain ⟨Φ, hΦ⟩ := rotationClutching_iso_associated φ ε hcoord hdisj ha1 he₀b
    (fun i ↦ (heb i).ge) he₀.isContMDiff (fun i ↦ (he i).isContMDiff) hrot
  have := Fintype.ofFinite ι
  have hc := chernNumber_clutchingLineBundle ε hdisj (finrank_euclideanSpace_fin (n := 2))
  rcases Int.even_or_odd (∑ i, ε i) with hev | hodd
  · obtain ⟨Ψ, hΨ⟩ := (exists_diffeomorph_prod_iff_even_chernNumber (F := ℂ)
      (V := (clutchingLineBundle φ ε hdisj).Fiber)).2 (hc ▸ hev)
    exact Or.inl ⟨Φ.trans Ψ, fun y ↦ (hΨ (Φ y)).trans (hΦ y)⟩
  · have h1 : chernNumber (S.o.toHomologicalOrientation (finrank_euclideanSpace_fin (n := 2)))
        (finrank_euclideanSpace_fin (n := 2)) ℂ (clutchingLineBundle φ ε hdisj).Fiber ≡
      chernNumber (S.o.toHomologicalOrientation (finrank_euclideanSpace_fin (n := 2)))
        (finrank_euclideanSpace_fin (n := 2)) ℂ (clutchingLineBundle
          (fun _ : Unit ↦ ruledSurfaceDisc S) (fun _ ↦ 1) Subsingleton.pairwise).Fiber
        [ZMOD 2] := by
      rw [hc, chernNumber_clutchingLineBundle_unique]
      have := Int.odd_iff.1 hodd
      unfold Int.ModEq
      omega
    obtain ⟨Ψ, hΨ⟩ := ManifoldTotalSpace.diffeomorphicOver_iff.1
      (associatedSphereBundle_iso_of_chernNumber_modEq h1)
    -- `ruledSurface S` is by definition the charted total space of the associated bundle of the
    -- clutching line bundle with exponent `1`, and `ruledSurface.proj S` its projection.
    exact Or.inr ⟨Φ.trans Ψ, fun y ↦
      (ManifoldTotalSpace.isOverBase_iff.1 hΨ (Φ y)).trans (hΦ y)⟩

/-- **The ruled surface is not the product.** No diffeomorphism over `S` carries `ruledSurface S`
onto the product `S × OnePoint ℂ`. -/
theorem not_exists_diffeomorph_ruledSurface_prod :
    ¬∃ Φ : ruledSurface S ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℂ), (𝓡 2).prod 𝓘(ℝ, ℂ)⟯ (S × OnePoint ℂ),
      ∀ y, (Φ y).1 = ruledSurface.proj S y := by
  rintro ⟨Φ, hΦ⟩
  -- `ruledSurface S` is by definition the charted total space of the associated bundle of the
  -- clutching line bundle with exponent `1`, and `ruledSurface.proj S` its projection.
  have h := even_chernNumber_of_diffeomorph_prod (F := ℂ)
    (V := (clutchingLineBundle (fun _ : Unit ↦ ruledSurfaceDisc S) (fun _ ↦ 1)
      Subsingleton.pairwise).Fiber) Φ hΦ
  rw [chernNumber_clutchingLineBundle_unique] at h
  exact Int.not_even_one h

/-- **Classification of oriented sphere bundles over a surface.** Every oriented `S²`-bundle
`proj : M → S` over a closed connected oriented surface, given by a smooth atlas with fibre
`OnePoint ℂ` and coordinate changes in `diffPlus`, is diffeomorphic over `S` to exactly one of
the product `Prod.fst : S × OnePoint ℂ → S` and the ruled surface `ruledSurface S`. By
`exists_diffeomorph_prod_iff_even_chernNumber`, the sphere bundle associated with the unitary
frames of a Hermitian line bundle is diffeomorphic over `S` to the product exactly when the first
Chern number of the line bundle is even.

Milestone: *Classification of oriented 2-sphere bundles over surfaces*. -/
theorem exists_diffeomorph_prod_xor_ruledSurface (hA : A.IsContMDiff ∞ (𝓡 2) 𝓘(ℝ, ℂ) IM)
    (hH : A.HasStructureGroup diffPlus) :
    Xor (∃ Φ : M ≃ₘ⟮IM, (𝓡 2).prod 𝓘(ℝ, ℂ)⟯ (S × OnePoint ℂ), ∀ y, (Φ y).1 = proj y)
      (∃ Φ : M ≃ₘ⟮IM, (𝓡 2).prod 𝓘(ℝ, ℂ)⟯ ruledSurface S,
        ∀ y, ruledSurface.proj S (Φ y) = proj y) := by
  have hboth : ¬((∃ Φ : M ≃ₘ⟮IM, (𝓡 2).prod 𝓘(ℝ, ℂ)⟯ (S × OnePoint ℂ), ∀ y, (Φ y).1 = proj y) ∧
      ∃ Φ : M ≃ₘ⟮IM, (𝓡 2).prod 𝓘(ℝ, ℂ)⟯ ruledSurface S,
        ∀ y, ruledSurface.proj S (Φ y) = proj y) := by
    rintro ⟨⟨Φ₁, hΦ₁⟩, ⟨Φ₂, hΦ₂⟩⟩
    refine not_exists_diffeomorph_ruledSurface_prod ⟨Φ₂.symm.trans Φ₁, fun y ↦ ?_⟩
    rw [Diffeomorph.coe_trans, Function.comp_apply, hΦ₁, ← hΦ₂, Diffeomorph.apply_symm_apply]
  rcases exists_diffeomorph_prod_or_ruledSurface hA hH with h | h
  · exact Or.inl ⟨h, fun h' ↦ hboth ⟨h, h'⟩⟩
  · exact Or.inr ⟨h, fun h' ↦ hboth ⟨h', h⟩⟩

end Classification

end SymplecticGeometry

end
