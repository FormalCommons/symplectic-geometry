/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Diffeomorphism.Sphere.Smale
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.StructureGroup
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Riemannian.Norm
public import SymplecticGeometry.Topology.VectorBundle.SphereBundle.UnitVectors
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.Instances.OnePoint.FubiniStudy
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Sphere
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
import SymplecticGeometry.Geometry.Manifold.FiberBundle.ChangeModelFiber
import SymplecticGeometry.Geometry.Manifold.Instances.Sphere
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Arith
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Riemannian.Sphere
import TauCeti.Geometry.Diffeomorphism.Topology
import TauCeti.Geometry.Manifold.RegularValue
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Topology.VectorBundle.OrthonormalTrivialization

/-!
# The unit vectors of a rank-three bundle as an `S²`-bundle

Let `V` be a real vector bundle over `B` with a continuous fibre norm, and
`e.unitVectors hnorm` the trivialization of its unit vectors
`SymplecticGeometry.Bundle.UnitVectors F V` given by a linear trivialization `e` of `V`
(`Topology/VectorBundle/SphereBundle/UnitVectors.lean`).

For a smooth Riemannian bundle over a boundaryless finite-dimensional manifold, with model fibre
`F` of dimension `d + 1`, the unit vectors carry Tau Ceti's smooth structure as a regular level
set (`TauCeti.sphereBundleChartedSpace`), and `e.unitVectors hnorm` is then smooth with smooth
inverse for every smooth `e` that is an isometry on the fibres
(`Bundle.Trivialization.isContMDiff_unitVectors`). When the base is modelled on a
finite-dimensional normed space `EB` itself, as a surface is on `EuclideanSpace ℝ (Fin 2)`, this
smooth structure is an instance on `UnitVectors F V`, with its `IsManifold` instance, so that
every bundle of this kind, such as the flat sphere bundle and its pull-backs, takes it from there.
Over a base with any boundaryless finite-dimensional model `I`, the same charts, for a `C^n`
bundle with `1 ≤ n`, are the definition
`SymplecticGeometry.Bundle.UnitVectors.levelSetChartedSpace`, to be installed locally, with its
lemmas
`SymplecticGeometry.Bundle.UnitVectors.isManifold_levelSetChartedSpace` and
`SymplecticGeometry.Bundle.UnitVectors.isSmoothEmbedding_val_levelSetChartedSpace`.

For the instance above, the section
`SymplecticGeometry.Bundle.UnitVectors.normalizedSection F σ hσ` of the unit vectors given by a
nowhere-zero section `σ` of `V` (`Topology/VectorBundle/SphereBundle/UnitVectors.lean`) is `C^n`
when `σ` is, for `n ≤ ∞` (`SymplecticGeometry.Bundle.UnitVectors.contMDiff_normalizedSection`),
since the inclusion of the
unit vectors in the total space is a smooth embedding and `x ↦ normalize (σ x)` is `C^n`
(`ContMDiff.normalize_bundle`).

For the charts `levelSetChartedSpace I hn`, the derivative of the inclusion `UnitVectors.val` at
a unit vector `u` has for image the kernel of the derivative of the squared fibre norm
`z ↦ ‖z.snd‖ ^ 2` at `u.val`
(`SymplecticGeometry.Bundle.UnitVectors.range_mfderiv_val_levelSetChartedSpace`): this is
`TauCeti.range_mfderiv_coe_sphereBundle` (`VectorBundle/Riemannian/Sphere.lean`) for the radius
`1`, where the derivative of `TauCeti.sphereBundleEquation 1` is that of the squared norm. On the
vertical vectors of the total space at `u.val`, the images of the fibre `V b` over
`b = u.val.proj` (`TauCeti.Manifold.ker_mfderiv_proj_eq_range_mfderiv_totalSpaceMk`), that kernel
is the image of `(ℝ ∙ u.val.snd)ᗮ`
(`Bundle.comap_mfderiv_totalSpaceMk_ker_mfderiv_norm_sq`), and
the vertical space of `UnitVectors.proj` at `u` is the preimage of the vertical vectors under the
derivative of `UnitVectors.val`
(`SymplecticGeometry.Bundle.UnitVectors.ker_mfderiv_proj_levelSetChartedSpace`). So the vertical
space of `UnitVectors.proj` at `u` is isomorphic to `(ℝ ∙ u.val.snd)ᗮ`, by
`SymplecticGeometry.Bundle.UnitVectors.mfderivProjKerEquivLevelSetChartedSpace I hn u`, which the
two derivatives of inclusions intertwine
(`mfderiv_totalSpaceMk_mfderivProjKerEquivLevelSetChartedSpace_apply`, and
`mfderiv_val_mfderivProjKerEquivLevelSetChartedSpace_symm_apply` for the inverse). For the
instance, these are
`SymplecticGeometry.Bundle.UnitVectors.range_mfderiv_val`,
`SymplecticGeometry.Bundle.UnitVectors.ker_mfderiv_proj`,
`SymplecticGeometry.Bundle.UnitVectors.mfderivProjKerEquiv u`,
`SymplecticGeometry.Bundle.UnitVectors.mfderiv_totalSpaceMk_mfderivProjKerEquiv_apply` and
`SymplecticGeometry.Bundle.UnitVectors.mfderiv_val_mfderivProjKerEquiv_symm_apply`.
Where `u.val` equals a point `⟨b, a⟩` only propositionally, as for the value of a unit
section, `Bundle.orthogonalSpanEquivOfEq` (`VectorBundle/Riemannian/Norm.lean`) identifies
`(ℝ ∙ a)ᗮ` with `(ℝ ∙ u.val.snd)ᗮ`, and
`UnitVectors.mfderiv_val_mfderivProjKerEquiv_symm_orthogonalSpanEquivOfEq_apply`
gives the image of the composite under the derivative of `UnitVectors.val`.

In rank three, following the charts `trivializationAt ℝ³ V b` by the inverse of
`SymplecticGeometry.roundSphereDiffeomorph` gives an atlas
`SymplecticGeometry.Bundle.unitVectorsAtlas` of the unit vectors with fibre the Riemann sphere
`OnePoint ℂ`; it needs only a continuous fibre norm (`TauCeti.ContinuousFiberNorm`). A
coordinate change of the atlas, read on the round sphere, is the linear coordinate change of `V`
followed by normalization
(`SymplecticGeometry.Bundle.coe_roundSphereDiffeomorph_coordChange_unitVectorsAtlas_eq_normalize`).
When those charts are isometries on the fibres, it is the linear coordinate change itself
(`SymplecticGeometry.Bundle.coe_roundSphereDiffeomorph_coordChange_unitVectorsAtlas`). The atlas
is then smooth (`SymplecticGeometry.Bundle.isContMDiff_unitVectorsAtlas`); when moreover the
linear coordinate changes have determinant one, they are rotations: each coordinate change of
the atlas is the conjugate by `roundSphereDiffeomorph` of a rotation of `ℝ³`
(`SymplecticGeometry.Bundle.exists_specialOrthogonal_eq_coordChange_unitVectorsAtlas`). By
`SymplecticGeometry.map_rotationSubgroup_diffCongr`, the atlas then has structure group the
rotations `SymplecticGeometry.rotationSubgroup` of the Riemann sphere
(`SymplecticGeometry.Bundle.hasStructureGroup_rotationSubgroup_unitVectorsAtlas`). These are
Möbius transformations, which preserve the orientation, so the atlas has structure group
`SymplecticGeometry.diffPlus` (`SymplecticGeometry.Bundle.hasStructureGroup_unitVectorsAtlas`);
they also preserve the Fubini–Study form
(`SymplecticGeometry.rotationSubgroup_le_diffeomorphStabilizer_fubiniStudyForm`), so the atlas
has structure group the stabilizer of `OnePoint.fubiniStudyForm`
(`SymplecticGeometry.Bundle.hasStructureGroup_fubiniStudyForm_unitVectorsAtlas`). The hypotheses
are on the charts `trivializationAt`, so that the atlas applies to any bundle whose charts are
isometric rotations, such as a bundle built from a cocycle of rotations and its pull-backs.
Where the linear coordinate changes of `V` are locally constant, so are those of the atlas, for
any charts, isometric or not
(`SymplecticGeometry.Bundle.coordChangeLocallyConstant_unitVectorsAtlas`).

## Main definitions

* The instances `ChartedSpace` and `IsManifold` on `SymplecticGeometry.Bundle.UnitVectors F V`.
* `SymplecticGeometry.Bundle.UnitVectors.levelSetChartedSpace`: the same charts over a base with
  any model, as a definition.
* `SymplecticGeometry.Bundle.unitVectorsAtlas`: the atlas with fibre `OnePoint ℂ` of the unit
  vectors of a rank-three bundle.
* `SymplecticGeometry.Bundle.UnitVectors.mfderivProjKerEquiv`: the vertical space of the
  projection at a unit vector `u` as `(ℝ ∙ u.val.snd)ᗮ`, for the instance, and
  `SymplecticGeometry.Bundle.UnitVectors.mfderivProjKerEquivLevelSetChartedSpace` for the charts
  `levelSetChartedSpace I hn`.

## Main results

* `SymplecticGeometry.Bundle.UnitVectors.isSmoothEmbedding_val`: for this smooth structure, the
  unit vectors are a smooth embedded submanifold of the total space, and their projection is
  smooth (`SymplecticGeometry.Bundle.UnitVectors.contMDiff_proj`).
* `SymplecticGeometry.Bundle.UnitVectors.contMDiff_normalizedSection`: the normalization of a
  nowhere-zero `C^n` section is `C^n`.
* `SymplecticGeometry.Bundle.UnitVectors.range_mfderiv_val_levelSetChartedSpace`: for the
  charts `levelSetChartedSpace I hn`, the tangent space of the unit vectors at `u` is the kernel
  of the derivative of the squared fibre norm at `u.val`; `range_mfderiv_val` for the instance.
* `SymplecticGeometry.Bundle.UnitVectors.map_mfderiv_val_ker_mfderiv_proj_levelSetChartedSpace`:
  for those charts, the derivative of `UnitVectors.val` maps the vertical space at `u` onto the
  image of `(ℝ ∙ u.val.snd)ᗮ`; `map_mfderiv_val_ker_mfderiv_proj` for the instance.
* `Bundle.Trivialization.isContMDiff_unitVectors`: smoothness of `e.unitVectors hnorm` for an
  isometric smooth `e`.
* `SymplecticGeometry.Bundle.isContMDiff_unitVectorsAtlas`: the atlas is smooth.
* `SymplecticGeometry.Bundle.hasStructureGroup_rotationSubgroup_unitVectorsAtlas`: under the
  determinant condition, it has structure group `rotationSubgroup`, and so `diffPlus`
  (`SymplecticGeometry.Bundle.hasStructureGroup_unitVectorsAtlas`).
* `SymplecticGeometry.Bundle.hasStructureGroup_fubiniStudyForm_unitVectorsAtlas`:
  under the same condition, its coordinate changes preserve the Fubini–Study form.
* `SymplecticGeometry.Bundle.coordChangeLocallyConstant_unitVectorsAtlas`: its coordinate changes
  are locally constant where the linear ones are.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Exercises 6.2.8 and 6.2.9 (the flat sphere bundle, which this atlas serves).
* N. Steenrod, *The Topology of Fibre Bundles*, Princeton University Press, 1951, §12 (sphere
  bundles of Euclidean vector bundles and their structure group).
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013),
  Proposition 5.38 (the tangent space of a level set is the kernel of the differential).
-/

public section

open Bundle Metric Module Set TauCeti
open SymplecticGeometry.Bundle (UnitVectors)
open scoped Manifold ContDiff InnerProductSpace

universe u

/-! ### The regular-level charts over a general model -/

namespace SymplecticGeometry.Bundle.UnitVectors

variable {B F : Type*} {V : B → Type*} [∀ b, NormedAddCommGroup (V b)]
  [∀ b, InnerProductSpace ℝ (V b)] [TopologicalSpace B]
  {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {I : ModelWithCorners ℝ EB HB} [ChartedSpace HB B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [I.Boundaryless] [FiniteDimensional ℝ EB] [FiniteDimensional ℝ F]
  {n : ℕ∞ω} [IsManifold I n B] [ContMDiffVectorBundle n F V I]
  [IsContMDiffRiemannianBundle I n F V]

variable (I) in
/-- The charts of the unit vectors of a `C^n` Riemannian bundle, `1 ≤ n`, over a boundaryless
manifold with a finite-dimensional model `I`, as a regular level set of the squared fibre norm
(`TauCeti.sphereBundleChartedSpace` of radius `1`). It is not an instance, since it depends on
`I` and `n`; for a base modelled on `EB` itself and `n = ∞`, it is the instance on
`UnitVectors F V` below. -/
@[instance_reducible]
noncomputable def levelSetChartedSpace (hn : 1 ≤ n) :
    ChartedSpace (Fin (finrank ℝ (EB × F) - 1) → ℝ) (UnitVectors F V) :=
  sphereBundleChartedSpace (F := F) (V := V) (contMDiff_const (I := I) (c := (1 : ℝ))) hn
    fun _ ↦ one_pos

variable (I) in
/-- With the charts `levelSetChartedSpace I hn`, the unit vectors are a `C^n` manifold
(`TauCeti.isManifold_sphereBundle`). -/
theorem isManifold_levelSetChartedSpace (hn : 1 ≤ n) :
    letI := levelSetChartedSpace (F := F) (V := V) I hn
    IsManifold 𝓘(ℝ, Fin (finrank ℝ (EB × F) - 1) → ℝ) n (UnitVectors F V) :=
  isManifold_sphereBundle (F := F) (V := V) (contMDiff_const (I := I) (c := (1 : ℝ))) hn
    fun _ ↦ one_pos

variable (I) in
/-- With the charts `levelSetChartedSpace I hn`, the inclusion of the unit vectors in the total
space is a `C^n` smooth embedding (`TauCeti.isSmoothEmbedding_coe_sphereBundle`). -/
theorem isSmoothEmbedding_val_levelSetChartedSpace (hn : 1 ≤ n) :
    letI := levelSetChartedSpace (F := F) (V := V) I hn
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (finrank ℝ (EB × F) - 1) → ℝ) (I.prod 𝓘(ℝ, F)) n
      (fun p : UnitVectors F V ↦ p.val) :=
  -- Tau Ceti's embedding is stated for `Subtype.val`; `val_def` reads it on `UnitVectors.val`.
  val_def (F := F) (V := V) ▸ isSmoothEmbedding_coe_sphereBundle (F := F) (V := V)
    (contMDiff_const (I := I) (c := (1 : ℝ))) hn fun _ ↦ one_pos

/-! ### The vertical tangent spaces over a general model -/

variable (I) in
/-- With the charts `levelSetChartedSpace I hn`, the tangent space of the unit vectors at `u`,
read in the total space through the derivative of the inclusion `UnitVectors.val`, is the kernel
of the derivative of the squared fibre norm at `u.val`: this is
`TauCeti.range_mfderiv_coe_sphereBundle` for the radius `1`, where the derivative of
`TauCeti.sphereBundleEquation 1` is that of the squared fibre norm. -/
theorem range_mfderiv_val_levelSetChartedSpace (hn : 1 ≤ n) (u : UnitVectors F V) :
    letI := levelSetChartedSpace (F := F) (V := V) I hn
    (mfderiv 𝓘(ℝ, Fin (finrank ℝ (EB × F) - 1) → ℝ) (I.prod 𝓘(ℝ, F))
        (fun p : UnitVectors F V ↦ p.val) u).range =
      (mfderiv (I.prod 𝓘(ℝ, F)) 𝓘(ℝ) (fun z : TotalSpace F V ↦ ‖z.snd‖ ^ 2) u.val).ker := by
  have h := range_mfderiv_coe_sphereBundle (F := F) (V := V)
    (contMDiff_const (I := I) (c := (1 : ℝ))) hn (fun _ ↦ one_pos) u
  rwa [← val_def, show sphereBundleEquation (F := F) (V := V) (fun _ ↦ (1 : ℝ)) =
    fun z ↦ ‖z.snd‖ ^ 2 - 1 ^ 2 from funext (sphereBundleEquation_apply _),
    mfderiv_sub_const] at h

variable (I) in
/-- With the charts `levelSetChartedSpace I hn`, the derivative of the projection of the unit
vectors at `u` is that of the projection of the total space at `u.val`, after the derivative of
the inclusion `UnitVectors.val`. -/
theorem mfderiv_proj_apply_levelSetChartedSpace (hn : 1 ≤ n) (u : UnitVectors F V)
    (v : letI := levelSetChartedSpace (F := F) (V := V) I hn
      TangentSpace 𝓘(ℝ, Fin (finrank ℝ (EB × F) - 1) → ℝ) u) :
    letI := levelSetChartedSpace (F := F) (V := V) I hn
    mfderiv 𝓘(ℝ, Fin (finrank ℝ (EB × F) - 1) → ℝ) I proj u v =
      mfderiv (I.prod 𝓘(ℝ, F)) I (π F V) u.val
        (mfderiv 𝓘(ℝ, Fin (finrank ℝ (EB × F) - 1) → ℝ) (I.prod 𝓘(ℝ, F))
          (fun p : UnitVectors F V ↦ p.val) u v) := by
  let := levelSetChartedSpace (F := F) (V := V) I hn
  rw [show (proj : UnitVectors F V → B) = π F V ∘ fun p ↦ p.val from funext proj_def,
    mfderiv_comp_apply u ((Bundle.contMDiff_proj (n := 1) V _).mdifferentiableAt one_ne_zero)
      ((isSmoothEmbedding_val_levelSetChartedSpace I hn).contMDiff.mdifferentiableAt
        (zero_lt_one.trans_le hn).ne')]

variable (I) in
/-- With the charts `levelSetChartedSpace I hn`, the vertical space of `proj` at a unit vector
`u` consists of the tangent vectors whose image under the derivative of the inclusion
`UnitVectors.val` is vertical for the projection of the total space at `u.val`. -/
theorem ker_mfderiv_proj_levelSetChartedSpace (hn : 1 ≤ n) (u : UnitVectors F V) :
    letI := levelSetChartedSpace (F := F) (V := V) I hn
    (mfderiv 𝓘(ℝ, Fin (finrank ℝ (EB × F) - 1) → ℝ) I proj u).ker =
      (mfderiv (I.prod 𝓘(ℝ, F)) I (π F V) u.val).ker.comap
        (mfderiv 𝓘(ℝ, Fin (finrank ℝ (EB × F) - 1) → ℝ) (I.prod 𝓘(ℝ, F))
          (fun p : UnitVectors F V ↦ p.val) u).toLinearMap := by
  let := levelSetChartedSpace (F := F) (V := V) I hn
  ext v
  simp only [Submodule.mem_comap, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  rw [mfderiv_proj_apply_levelSetChartedSpace I hn u v]
  -- The tangent spaces at `proj u` and at `u.val.proj`, where the two sides vanish, are both `EB`.
  exact Iff.rfl

variable (I) in
/-- With the charts `levelSetChartedSpace I hn`, the derivative of the inclusion
`UnitVectors.val` at a unit vector `u` maps the vertical space of `proj` at `u` onto the image of
`(ℝ ∙ u.val.snd)ᗮ` under the derivative of the inclusion of the fibre `V u.val.proj` in the total
space. -/
theorem map_mfderiv_val_ker_mfderiv_proj_levelSetChartedSpace (hn : 1 ≤ n)
    (u : UnitVectors F V) :
    letI := levelSetChartedSpace (F := F) (V := V) I hn
    (mfderiv 𝓘(ℝ, Fin (finrank ℝ (EB × F) - 1) → ℝ) I proj u).ker.map
        (mfderiv 𝓘(ℝ, Fin (finrank ℝ (EB × F) - 1) → ℝ) (I.prod 𝓘(ℝ, F))
          (fun p : UnitVectors F V ↦ p.val) u).toLinearMap =
      ((ℝ ∙ u.val.snd)ᗮ : Submodule ℝ (V u.val.proj)).map
        (mfderiv 𝓘(ℝ, V u.val.proj) (I.prod 𝓘(ℝ, F))
          (TotalSpace.mk u.val.proj : V u.val.proj → TotalSpace F V) u.val.snd).toLinearMap := by
  have : IsContMDiffRiemannianBundle I 1 F V := .of_le hn
  rw [ker_mfderiv_proj_levelSetChartedSpace I hn,
    ← comap_mfderiv_totalSpaceMk_ker_mfderiv_norm_sq (IB := I) (F := F) (E := V),
    Submodule.map_comap_eq, Submodule.map_comap_eq,
    range_mfderiv_val_levelSetChartedSpace I hn,
    ← TauCeti.Manifold.ker_mfderiv_proj_eq_range_mfderiv_totalSpaceMk, inf_comm]

variable (I) in
/-- With the charts `levelSetChartedSpace I hn`, the vertical space of `proj` at a unit vector
`u`, the kernel of its derivative at `u`, is isomorphic to the orthogonal complement
`(ℝ ∙ u.val.snd)ᗮ` in the fibre `V u.val.proj`: a vertical vector `v` goes to the fibre vector
whose image under the derivative of the inclusion of the fibre is that of `v` under the
derivative of `UnitVectors.val`
(`mfderiv_totalSpaceMk_mfderivProjKerEquivLevelSetChartedSpace_apply`). -/
noncomputable def mfderivProjKerEquivLevelSetChartedSpace (hn : 1 ≤ n) (u : UnitVectors F V) :
    letI := levelSetChartedSpace (F := F) (V := V) I hn
    (mfderiv 𝓘(ℝ, Fin (finrank ℝ (EB × F) - 1) → ℝ) I proj u).ker ≃L[ℝ]
      ((ℝ ∙ u.val.snd)ᗮ : Submodule ℝ (V u.val.proj)) :=
  letI := levelSetChartedSpace (F := F) (V := V) I hn
  LinearEquiv.toContinuousLinearEquiv
    ((Submodule.equivMapOfInjective _
        ((isSmoothEmbedding_val_levelSetChartedSpace I hn).isImmersion.mfderiv_injective
          (zero_lt_one.trans_le hn).ne' u) _).trans
      ((LinearEquiv.ofEq _ _ (map_mfderiv_val_ker_mfderiv_proj_levelSetChartedSpace I hn u)).trans
        (Submodule.equivMapOfInjective _
          (TauCeti.Manifold.injective_mfderiv_totalSpaceMk _ _) _).symm))

variable (I) in
theorem mfderivProjKerEquivLevelSetChartedSpace_def (hn : 1 ≤ n) (u : UnitVectors F V) :
    letI := levelSetChartedSpace (F := F) (V := V) I hn
    mfderivProjKerEquivLevelSetChartedSpace I hn u = LinearEquiv.toContinuousLinearEquiv
      ((Submodule.equivMapOfInjective _
          ((isSmoothEmbedding_val_levelSetChartedSpace I hn).isImmersion.mfderiv_injective
            (zero_lt_one.trans_le hn).ne' u) _).trans
        ((LinearEquiv.ofEq _ _
            (map_mfderiv_val_ker_mfderiv_proj_levelSetChartedSpace I hn u)).trans
          (Submodule.equivMapOfInjective _
            (TauCeti.Manifold.injective_mfderiv_totalSpaceMk _ _) _).symm)) :=
  (rfl)

variable (I) in
/-- With the charts `levelSetChartedSpace I hn`, the image of
`mfderivProjKerEquivLevelSetChartedSpace I hn u v` under the derivative of the inclusion of the
fibre `V u.val.proj` in the total space is the image of `v` under the derivative of
`UnitVectors.val` at `u`. -/
@[simp]
theorem mfderiv_totalSpaceMk_mfderivProjKerEquivLevelSetChartedSpace_apply (hn : 1 ≤ n)
    (u : UnitVectors F V)
    (v : letI := levelSetChartedSpace (F := F) (V := V) I hn
      (mfderiv 𝓘(ℝ, Fin (finrank ℝ (EB × F) - 1) → ℝ) I proj u).ker) :
    letI := levelSetChartedSpace (F := F) (V := V) I hn
    mfderiv 𝓘(ℝ, V u.val.proj) (I.prod 𝓘(ℝ, F))
        (TotalSpace.mk u.val.proj : V u.val.proj → TotalSpace F V) u.val.snd
        (mfderivProjKerEquivLevelSetChartedSpace I hn u v : V u.val.proj) =
      mfderiv 𝓘(ℝ, Fin (finrank ℝ (EB × F) - 1) → ℝ) (I.prod 𝓘(ℝ, F))
        (fun p : UnitVectors F V ↦ p.val) u v := by
  let := levelSetChartedSpace (F := F) (V := V) I hn
  rw [mfderivProjKerEquivLevelSetChartedSpace_def]
  exact (Submodule.map_equivMapOfInjective_symm_apply _
    (TauCeti.Manifold.injective_mfderiv_totalSpaceMk (IB := I) (F := F) _ _) _ _).trans
    (Submodule.coe_equivMapOfInjective_apply _
      ((isSmoothEmbedding_val_levelSetChartedSpace I hn).isImmersion.mfderiv_injective
        (zero_lt_one.trans_le hn).ne' u) _ v)

variable (I) in
/-- With the charts `levelSetChartedSpace I hn`, the image of
`(mfderivProjKerEquivLevelSetChartedSpace I hn u).symm w` under the derivative of
`UnitVectors.val` at `u` is the image of `w` under the derivative of the inclusion of the fibre
`V u.val.proj` in the total space. -/
@[simp]
theorem mfderiv_val_mfderivProjKerEquivLevelSetChartedSpace_symm_apply (hn : 1 ≤ n)
    (u : UnitVectors F V) (w : ((ℝ ∙ u.val.snd)ᗮ : Submodule ℝ (V u.val.proj))) :
    letI := levelSetChartedSpace (F := F) (V := V) I hn
    mfderiv 𝓘(ℝ, Fin (finrank ℝ (EB × F) - 1) → ℝ) (I.prod 𝓘(ℝ, F))
        (fun p : UnitVectors F V ↦ p.val) u
        ((mfderivProjKerEquivLevelSetChartedSpace I hn u).symm w).val =
      mfderiv 𝓘(ℝ, V u.val.proj) (I.prod 𝓘(ℝ, F))
        (TotalSpace.mk u.val.proj : V u.val.proj → TotalSpace F V) u.val.snd
        (w : V u.val.proj) := by
  let := levelSetChartedSpace (F := F) (V := V) I hn
  rw [← mfderiv_totalSpaceMk_mfderivProjKerEquivLevelSetChartedSpace_apply I hn,
    ContinuousLinearEquiv.apply_symm_apply]

end SymplecticGeometry.Bundle.UnitVectors

/-! ### Smoothness for trivializations that are isometries on the fibres -/

namespace Bundle.Trivialization

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [TopologicalSpace HB] {I : ModelWithCorners ℝ EB HB} [I.Boundaryless]
  {B : Type u} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold I ∞ B]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {d : ℕ} [Fact (finrank ℝ F = d + 1)]
  {V : B → Type u} [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V]
  (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
  (hnorm : Continuous fun v : TotalSpace F V ↦ ‖v.snd‖)

variable (I) in
/-- A smooth trivialization `e` of `V` that is an isometry on the fibres over its base set gives a
smooth trivialization `e.unitVectors hnorm` of the unit vectors, with smooth inverse, for their
smooth structure as a regular level set (`UnitVectors.levelSetChartedSpace`). -/
theorem isContMDiff_unitVectors
    (he : ∀ p : TotalSpace F V, p.proj ∈ e.baseSet → ‖(e p).2‖ = ‖p.snd‖) :
    letI := UnitVectors.levelSetChartedSpace (F := F) (V := V) I (n := ∞) (by simp)
    (e.unitVectors hnorm).IsContMDiff ∞ I (𝓡 d)
      𝓘(ℝ, Fin (finrank ℝ (EB × F) - 1) → ℝ) := by
  let := UnitVectors.levelSetChartedSpace (F := F) (V := V) I (n := ∞) (by simp)
  have hemb := UnitVectors.isSmoothEmbedding_val_levelSetChartedSpace (F := F) (V := V) I
    (n := ∞) (by simp)
  have hval := hemb.contMDiff
  refine ⟨?_, ?_⟩
  · -- On its source the trivialization reads `p ↦ (p.proj, (e p).2)`.
    have h1 : ContMDiffOn 𝓘(ℝ, Fin (finrank ℝ (EB × F) - 1) → ℝ) I ∞
        (fun p : UnitVectors F V ↦ p.val.proj)
        (e.unitVectors hnorm).source :=
      ((Bundle.contMDiff_proj (IB := I) (F := F) V).comp hval).contMDiffOn
    have h2 : ContMDiffOn 𝓘(ℝ, Fin (finrank ℝ (EB × F) - 1) → ℝ) 𝓘(ℝ, F) ∞
        (fun p : UnitVectors F V ↦ (e p.val).2)
        (e.unitVectors hnorm).source :=
      contMDiff_snd.comp_contMDiffOn (e.contMDiffOn.comp hval.contMDiffOn fun p hp ↦
        e.mem_source.2 (by simpa using hp))
    refine (h1.prodMk (ContMDiffOn.of_coe_sphere (f := fun p ↦ (e.unitVectors hnorm p).2)
      (h2.congr fun p hp ↦ ?_))).congr fun p hp ↦ ?_
    · have hp' : p.val.proj ∈ e.baseSet := by simpa using hp
      exact e.coe_unitVectors_apply_snd hnorm hp' (by rw [he _ hp', UnitVectors.norm_val])
    · exact Prod.ext (((e.unitVectors hnorm).coe_fst hp).trans (UnitVectors.proj_def p)) rfl
  · -- On its target the inverse reads `(b, w) ↦ e.symm (b, w)`.
    rw [hemb.contMDiffOn_iff_comp]
    have hs : ContMDiffOn (I.prod (𝓡 d)) (I.prod 𝓘(ℝ, F)) ∞
        (fun q : B × sphere (0 : F) 1 ↦ e.toOpenPartialHomeomorph.symm (q.1, (q.2 : F)))
        (e.unitVectors hnorm).target :=
      e.contMDiffOn_symm.comp
        (contMDiff_fst.prodMk (contMDiff_coe_sphere.comp contMDiff_snd)).contMDiffOn
        fun q hq ↦ e.mk_mem_target.2 (by simpa using hq)
    refine hs.congr fun q hq ↦ ?_
    have hb : q.1 ∈ e.baseSet := by simpa using hq
    have h1 : ‖e.symm q.1 q.2‖ = 1 := by
      rw [e.norm_symm_apply (fun b hb v ↦ he ⟨b, v⟩ hb) hb, norm_eq_of_mem_sphere q.2]
    rw [Function.comp_apply, e.coe_unitVectors_symm_apply hnorm hb q.2 h1, e.mk_symm hb]

end Bundle.Trivialization

/-! ### The unit vectors as a manifold -/

namespace SymplecticGeometry.Bundle

namespace UnitVectors

variable {B : Type u} {F : Type*} {V : B → Type u} [∀ b, NormedAddCommGroup (V b)]
  [TopologicalSpace (TotalSpace F V)]
variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [TopologicalSpace B] [ChartedSpace EB B] [IsManifold 𝓘(ℝ, EB) ∞ B]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [∀ b, InnerProductSpace ℝ (V b)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, EB)] [IsContMDiffRiemannianBundle 𝓘(ℝ, EB) ∞ F V]

/-- The charts of the unit vectors of a smooth Riemannian bundle as a regular level set of the
squared fibre norm in the total space (`TauCeti.sphereBundleChartedSpace`). -/
noncomputable instance : ChartedSpace (Fin (finrank ℝ (EB × F) - 1) → ℝ) (UnitVectors F V) :=
  levelSetChartedSpace 𝓘(ℝ, EB) (n := ∞) (by simp)

/-- The unit vectors of a smooth Riemannian bundle are a smooth manifold
(`TauCeti.isManifold_sphereBundle`). -/
instance : IsManifold 𝓘(ℝ, Fin (finrank ℝ (EB × F) - 1) → ℝ) ∞ (UnitVectors F V) :=
  isManifold_levelSetChartedSpace 𝓘(ℝ, EB) (n := ∞) (by simp)

/-- The inclusion of the unit vectors of a smooth Riemannian bundle in its total space is a smooth
embedding (`TauCeti.isSmoothEmbedding_coe_sphereBundle`). -/
theorem isSmoothEmbedding_val :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (finrank ℝ (EB × F) - 1) → ℝ) (𝓘(ℝ, EB).prod 𝓘(ℝ, F)) ∞
      (fun p : UnitVectors F V ↦ p.val) :=
  isSmoothEmbedding_val_levelSetChartedSpace 𝓘(ℝ, EB) (n := ∞) (by simp)

/-- The inclusion of the unit vectors of a smooth Riemannian bundle in its total space is
smooth. -/
theorem contMDiff_val :
    ContMDiff 𝓘(ℝ, Fin (finrank ℝ (EB × F) - 1) → ℝ) (𝓘(ℝ, EB).prod 𝓘(ℝ, F)) ∞
      (fun p : UnitVectors F V ↦ p.val) :=
  isSmoothEmbedding_val.contMDiff

/-- The projection of the unit vectors of a smooth Riemannian bundle onto the base is smooth. -/
theorem contMDiff_proj :
    ContMDiff 𝓘(ℝ, Fin (finrank ℝ (EB × F) - 1) → ℝ) 𝓘(ℝ, EB) ∞
      (proj : UnitVectors F V → B) :=
  ((Bundle.contMDiff_proj (IB := 𝓘(ℝ, EB)) (F := F) V).comp contMDiff_val).congr proj_def

/-- For a nowhere-zero `C^n` section `σ` of a smooth Riemannian bundle, with `n ≤ ∞`, the section
`normalizedSection F σ hσ₀` of the unit vectors is `C^n`. -/
theorem contMDiff_normalizedSection {n : ℕ∞ω} (hn : n ≤ ∞) {σ : ∀ x, V x}
    (hσ : ContMDiff 𝓘(ℝ, EB) (𝓘(ℝ, EB).prod 𝓘(ℝ, F)) n fun x ↦ TotalSpace.mk' F x (σ x))
    (hσ₀ : ∀ x, σ x ≠ 0) :
    ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, Fin (finrank ℝ (EB × F) - 1) → ℝ) n
      (normalizedSection F σ hσ₀) := by
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, EB) n F V := .of_le hn
  refine ((isSmoothEmbedding_val (F := F) (V := V)).of_le hn).contMDiff_iff_comp.2 ?_
  refine (hσ.normalize_bundle hσ₀).congr fun x ↦ ?_
  rw [Function.comp_apply, val_normalizedSection, NormedSpace.normalize.eq_1]

/-! ### The vertical tangent spaces of the unit vectors -/

/-- The tangent space of the unit vectors at `u`, read in the total space through the derivative
of the inclusion `UnitVectors.val`, is the kernel of the derivative of the squared fibre norm at
`u.val`: the unit vectors are a regular level set of the squared norm. -/
theorem range_mfderiv_val (u : UnitVectors F V) :
    (mfderiv 𝓘(ℝ, Fin (finrank ℝ (EB × F) - 1) → ℝ) (𝓘(ℝ, EB).prod 𝓘(ℝ, F))
        (fun p : UnitVectors F V ↦ p.val) u).range =
      (mfderiv (𝓘(ℝ, EB).prod 𝓘(ℝ, F)) 𝓘(ℝ) (fun z : TotalSpace F V ↦ ‖z.snd‖ ^ 2)
        u.val).ker :=
  range_mfderiv_val_levelSetChartedSpace 𝓘(ℝ, EB) (n := ∞) (by simp) u

/-- The derivative of the projection of the unit vectors at `u` is that of the projection of the
total space at `u.val`, after the derivative of the inclusion `UnitVectors.val`. -/
theorem mfderiv_proj_apply (u : UnitVectors F V)
    (v : TangentSpace 𝓘(ℝ, Fin (finrank ℝ (EB × F) - 1) → ℝ) u) :
    mfderiv 𝓘(ℝ, Fin (finrank ℝ (EB × F) - 1) → ℝ) 𝓘(ℝ, EB) proj u v =
      mfderiv (𝓘(ℝ, EB).prod 𝓘(ℝ, F)) 𝓘(ℝ, EB) (π F V) u.val
        (mfderiv 𝓘(ℝ, Fin (finrank ℝ (EB × F) - 1) → ℝ) (𝓘(ℝ, EB).prod 𝓘(ℝ, F))
          (fun p : UnitVectors F V ↦ p.val) u v) :=
  mfderiv_proj_apply_levelSetChartedSpace 𝓘(ℝ, EB) (n := ∞) (by simp) u v

/-- The vertical space of `proj` at a unit vector `u` consists of the tangent vectors whose
image under the derivative of the inclusion `UnitVectors.val` is vertical for the projection of
the total space at `u.val`. -/
theorem ker_mfderiv_proj (u : UnitVectors F V) :
    (mfderiv 𝓘(ℝ, Fin (finrank ℝ (EB × F) - 1) → ℝ) 𝓘(ℝ, EB) proj u).ker =
      (mfderiv (𝓘(ℝ, EB).prod 𝓘(ℝ, F)) 𝓘(ℝ, EB) (π F V) u.val).ker.comap
        (mfderiv 𝓘(ℝ, Fin (finrank ℝ (EB × F) - 1) → ℝ) (𝓘(ℝ, EB).prod 𝓘(ℝ, F))
          (fun p : UnitVectors F V ↦ p.val) u).toLinearMap :=
  ker_mfderiv_proj_levelSetChartedSpace 𝓘(ℝ, EB) (n := ∞) (by simp) u

/-- The derivative of the inclusion `UnitVectors.val` at a unit vector `u` maps the vertical
space of `proj` at `u` onto the image of `(ℝ ∙ u.val.snd)ᗮ` under the derivative of the
inclusion of the fibre `V u.val.proj` in the total space. -/
theorem map_mfderiv_val_ker_mfderiv_proj (u : UnitVectors F V) :
    (mfderiv 𝓘(ℝ, Fin (finrank ℝ (EB × F) - 1) → ℝ) 𝓘(ℝ, EB) proj u).ker.map
        (mfderiv 𝓘(ℝ, Fin (finrank ℝ (EB × F) - 1) → ℝ) (𝓘(ℝ, EB).prod 𝓘(ℝ, F))
          (fun p : UnitVectors F V ↦ p.val) u).toLinearMap =
      ((ℝ ∙ u.val.snd)ᗮ : Submodule ℝ (V u.val.proj)).map
        (mfderiv 𝓘(ℝ, V u.val.proj) (𝓘(ℝ, EB).prod 𝓘(ℝ, F))
          (TotalSpace.mk u.val.proj : V u.val.proj → TotalSpace F V) u.val.snd).toLinearMap :=
  map_mfderiv_val_ker_mfderiv_proj_levelSetChartedSpace 𝓘(ℝ, EB) (n := ∞) (by simp) u

/-- At a unit vector `u`, the vertical space of `proj`, the kernel of its derivative at `u`, is
isomorphic to the orthogonal complement `(ℝ ∙ u.val.snd)ᗮ` in the fibre `V u.val.proj`: a
vertical vector `v` goes to the fibre vector whose image under the derivative of the inclusion
of the fibre is that of `v` under the derivative of `UnitVectors.val`
(`mfderiv_totalSpaceMk_mfderivProjKerEquiv_apply`). It is
`mfderivProjKerEquivLevelSetChartedSpace` for the instance's charts. -/
noncomputable def mfderivProjKerEquiv (u : UnitVectors F V) :
    (mfderiv 𝓘(ℝ, Fin (finrank ℝ (EB × F) - 1) → ℝ) 𝓘(ℝ, EB) proj u).ker ≃L[ℝ]
      ((ℝ ∙ u.val.snd)ᗮ : Submodule ℝ (V u.val.proj)) :=
  mfderivProjKerEquivLevelSetChartedSpace 𝓘(ℝ, EB) (n := ∞) (by simp) u

theorem mfderivProjKerEquiv_def (u : UnitVectors F V) :
    mfderivProjKerEquiv u =
      mfderivProjKerEquivLevelSetChartedSpace 𝓘(ℝ, EB) (n := ∞) (by simp) u :=
  (rfl)

/-- The image of `mfderivProjKerEquiv u v` under the derivative of the inclusion of the fibre
`V u.val.proj` in the total space is the image of `v` under the derivative of
`UnitVectors.val` at `u`. -/
@[simp]
theorem mfderiv_totalSpaceMk_mfderivProjKerEquiv_apply (u : UnitVectors F V)
    (v : (mfderiv 𝓘(ℝ, Fin (finrank ℝ (EB × F) - 1) → ℝ) 𝓘(ℝ, EB) proj u).ker) :
    mfderiv 𝓘(ℝ, V u.val.proj) (𝓘(ℝ, EB).prod 𝓘(ℝ, F))
        (TotalSpace.mk u.val.proj : V u.val.proj → TotalSpace F V) u.val.snd
        (mfderivProjKerEquiv u v : V u.val.proj) =
      mfderiv 𝓘(ℝ, Fin (finrank ℝ (EB × F) - 1) → ℝ) (𝓘(ℝ, EB).prod 𝓘(ℝ, F))
        (fun p : UnitVectors F V ↦ p.val) u v := by
  rw [mfderivProjKerEquiv_def]
  exact mfderiv_totalSpaceMk_mfderivProjKerEquivLevelSetChartedSpace_apply 𝓘(ℝ, EB) _ u v

/-- The image of `(mfderivProjKerEquiv u).symm w` under the derivative of `UnitVectors.val` at
`u` is the image of `w` under the derivative of the inclusion of the fibre `V u.val.proj` in the
total space. -/
@[simp]
theorem mfderiv_val_mfderivProjKerEquiv_symm_apply (u : UnitVectors F V)
    (w : ((ℝ ∙ u.val.snd)ᗮ : Submodule ℝ (V u.val.proj))) :
    mfderiv 𝓘(ℝ, Fin (finrank ℝ (EB × F) - 1) → ℝ) (𝓘(ℝ, EB).prod 𝓘(ℝ, F))
        (fun p : UnitVectors F V ↦ p.val) u ((mfderivProjKerEquiv u).symm w).val =
      mfderiv 𝓘(ℝ, V u.val.proj) (𝓘(ℝ, EB).prod 𝓘(ℝ, F))
        (TotalSpace.mk u.val.proj : V u.val.proj → TotalSpace F V) u.val.snd
        (w : V u.val.proj) := by
  rw [mfderivProjKerEquiv_def]
  exact mfderiv_val_mfderivProjKerEquivLevelSetChartedSpace_symm_apply 𝓘(ℝ, EB) _ u w

/-- For a unit vector `u` with `u.val = ⟨b, a⟩`, the derivative of `UnitVectors.val` at `u` sends
`(mfderivProjKerEquiv u).symm (orthogonalSpanEquivOfEq h w)` to the image of `w` under the
derivative at `a` of the inclusion of the fibre `V b` in the total space. -/
theorem mfderiv_val_mfderivProjKerEquiv_symm_orthogonalSpanEquivOfEq_apply
    {u : UnitVectors F V} {b : B} {a : V b} (h : u.val = ⟨b, a⟩)
    (w : ((ℝ ∙ a)ᗮ : Submodule ℝ (V b))) :
    mfderiv 𝓘(ℝ, Fin (finrank ℝ (EB × F) - 1) → ℝ) (𝓘(ℝ, EB).prod 𝓘(ℝ, F))
        (fun p : UnitVectors F V ↦ p.val) u
        ((mfderivProjKerEquiv u).symm (orthogonalSpanEquivOfEq h w)).val =
      mfderiv 𝓘(ℝ, V b) (𝓘(ℝ, EB).prod 𝓘(ℝ, F)) (TotalSpace.mk b : V b → TotalSpace F V) a
        (w : V b) := by
  rw [mfderiv_val_mfderivProjKerEquiv_symm_apply,
    mfderiv_totalSpaceMk_orthogonalSpanEquivOfEq_apply]

end UnitVectors

/-! ### The atlas with fibre the Riemann sphere -/

open Bundle.Trivialization Matrix
open scoped Topology TauCeti.ComplexManifold TauCeti.DiffeomorphWeakWhitney

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

section Atlas

variable {B : Type u} [TopologicalSpace B]
  (V : B → Type u) [∀ b, NormedAddCommGroup (V b)] [∀ b, NormedSpace ℝ (V b)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) V)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) V] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) V]
  [ContinuousFiberNorm (EuclideanSpace ℝ (Fin 3)) V]

/-- The atlas with fibre the Riemann sphere `OnePoint ℂ` of the projection of the unit vectors
`{p : TotalSpace ℝ³ V // ‖p.snd‖ = 1}` of a rank-three bundle `V` with a continuous fibre norm:
its chart at `b` is the trivialization `trivializationAt ℝ³ V b` restricted to unit vectors
(`Bundle.Trivialization.unitVectors`), followed on the fibre by the inverse of
`roundSphereDiffeomorph`. -/
noncomputable def unitVectorsAtlas :
    MapFiber.Atlas (OnePoint ℂ) (UnitVectors.proj (F := EuclideanSpace ℝ (Fin 3)) (V := V)) :=
  .ofTrivAt (fun b ↦ ((trivializationAt (EuclideanSpace ℝ (Fin 3)) V b).unitVectors
    ContinuousFiberNorm.continuous_norm).transFiberHomeomorph
      roundSphereDiffeomorph.symm.toHomeomorph)
    fun b ↦ by simpa using mem_baseSet_trivializationAt _ V b

/-- The chart of `unitVectorsAtlas V` at `b`. -/
theorem unitVectorsAtlas_trivAt (b : B) :
    (unitVectorsAtlas V).trivAt b =
      ((trivializationAt (EuclideanSpace ℝ (Fin 3)) V b).unitVectors
        ContinuousFiberNorm.continuous_norm).transFiberHomeomorph
          roundSphereDiffeomorph.symm.toHomeomorph := by
  rw [unitVectorsAtlas, MapFiber.Atlas.trivAt_ofTrivAt]

/-- The base set of the chart of `unitVectorsAtlas V` at `b` is that of
`trivializationAt ℝ³ V b`. -/
@[simp]
theorem unitVectorsAtlas_trivAt_baseSet (b : B) :
    ((unitVectorsAtlas V).trivAt b).baseSet =
      (trivializationAt (EuclideanSpace ℝ (Fin 3)) V b).baseSet := by
  rw [unitVectorsAtlas_trivAt, transFiberHomeomorph_baseSet, unitVectors_baseSet]

variable {V} in
/-- The coordinate change of the charts at `b` and `b'` in `unitVectorsAtlas V` over a point `x`
of both base sets, read on the round sphere through `roundSphereDiffeomorph`, is the
normalization of the linear coordinate change of `trivializationAt ℝ³ V b` and
`trivializationAt ℝ³ V b'` over `x`. -/
theorem coe_roundSphereDiffeomorph_coordChange_unitVectorsAtlas_eq_normalize {b b' x : B}
    (hx : x ∈ (trivializationAt (EuclideanSpace ℝ (Fin 3)) V b).baseSet)
    (hx' : x ∈ (trivializationAt (EuclideanSpace ℝ (Fin 3)) V b').baseSet) (z : OnePoint ℂ) :
    (roundSphereDiffeomorph
        (((unitVectorsAtlas V).trivAt b).coordChange ((unitVectorsAtlas V).trivAt b') x z) :
      EuclideanSpace ℝ (Fin 3)) =
      NormedSpace.normalize ((trivializationAt (EuclideanSpace ℝ (Fin 3)) V b).coordChangeL ℝ
        (trivializationAt (EuclideanSpace ℝ (Fin 3)) V b') x (roundSphereDiffeomorph z)) := by
  rw [coordChange, unitVectorsAtlas_trivAt, unitVectorsAtlas_trivAt,
    transFiberHomeomorph_symm_apply, transFiberHomeomorph_apply]
  rw [Diffeomorph.coe_toHomeomorph, Diffeomorph.coe_toHomeomorph_symm,
    Diffeomorph.apply_symm_apply]
  exact coe_coordChange_unitVectors_eq_normalize _ hx hx' (roundSphereDiffeomorph z)

variable {V} in
/-- If the trivializations `trivializationAt ℝ³ V b` and `trivializationAt ℝ³ V b'` are
isometries on the fibres, the coordinate change of their charts in `unitVectorsAtlas V` over a
point `x` of both base sets, read on the round sphere through `roundSphereDiffeomorph`, is their
linear coordinate change over `x`. -/
theorem coe_roundSphereDiffeomorph_coordChange_unitVectorsAtlas {b b' x : B}
    (he : ∀ p : TotalSpace (EuclideanSpace ℝ (Fin 3)) V,
      p.proj ∈ (trivializationAt (EuclideanSpace ℝ (Fin 3)) V b).baseSet →
        ‖(trivializationAt (EuclideanSpace ℝ (Fin 3)) V b p).2‖ = ‖p.snd‖)
    (he' : ∀ p : TotalSpace (EuclideanSpace ℝ (Fin 3)) V,
      p.proj ∈ (trivializationAt (EuclideanSpace ℝ (Fin 3)) V b').baseSet →
        ‖(trivializationAt (EuclideanSpace ℝ (Fin 3)) V b' p).2‖ = ‖p.snd‖)
    (hx : x ∈ (trivializationAt (EuclideanSpace ℝ (Fin 3)) V b).baseSet)
    (hx' : x ∈ (trivializationAt (EuclideanSpace ℝ (Fin 3)) V b').baseSet) (z : OnePoint ℂ) :
    (roundSphereDiffeomorph
        (((unitVectorsAtlas V).trivAt b).coordChange ((unitVectorsAtlas V).trivAt b') x z) :
      EuclideanSpace ℝ (Fin 3)) =
      (trivializationAt (EuclideanSpace ℝ (Fin 3)) V b).coordChangeL ℝ
        (trivializationAt (EuclideanSpace ℝ (Fin 3)) V b') x (roundSphereDiffeomorph z) := by
  rw [coe_roundSphereDiffeomorph_coordChange_unitVectorsAtlas_eq_normalize hx hx',
    NormedSpace.normalize_eq_self_of_norm_eq_one (by
      rw [norm_coordChangeL_apply_of_forall_norm_eq he he' hx hx', norm_eq_of_mem_sphere])]

variable {V} in
/-- If the trivializations `trivializationAt ℝ³ V b` and `trivializationAt ℝ³ V b'` are
isometries on the fibres and their linear coordinate change over a point `x` of both base sets
has determinant one, the coordinate change of their charts in `unitVectorsAtlas V` over `x` is
the restriction of a rotation `k` to the unit sphere, read on the Riemann sphere through
`roundSphereDiffeomorph`. -/
theorem exists_specialOrthogonal_eq_coordChange_unitVectorsAtlas {b b' x : B}
    (he : ∀ p : TotalSpace (EuclideanSpace ℝ (Fin 3)) V,
      p.proj ∈ (trivializationAt (EuclideanSpace ℝ (Fin 3)) V b).baseSet →
        ‖(trivializationAt (EuclideanSpace ℝ (Fin 3)) V b p).2‖ = ‖p.snd‖)
    (he' : ∀ p : TotalSpace (EuclideanSpace ℝ (Fin 3)) V,
      p.proj ∈ (trivializationAt (EuclideanSpace ℝ (Fin 3)) V b').baseSet →
        ‖(trivializationAt (EuclideanSpace ℝ (Fin 3)) V b' p).2‖ = ‖p.snd‖)
    (hx : x ∈ (trivializationAt (EuclideanSpace ℝ (Fin 3)) V b).baseSet)
    (hx' : x ∈ (trivializationAt (EuclideanSpace ℝ (Fin 3)) V b').baseSet)
    (hdet : LinearMap.det ((trivializationAt (EuclideanSpace ℝ (Fin 3)) V b).coordChangeL ℝ
          (trivializationAt (EuclideanSpace ℝ (Fin 3)) V b') x :
            EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = 1) :
    ∃ k : specialOrthogonalGroup (Fin 3) ℝ,
      ⇑((Diffeomorph.diffCongr roundSphereDiffeomorph).symm
          (specialOrthogonalToDiffSphere 2 ∞ k)) =
        ((unitVectorsAtlas V).trivAt b).coordChange ((unitVectorsAtlas V).trivAt b') x := by
  set e := trivializationAt (EuclideanSpace ℝ (Fin 3)) V b
  set e' := trivializationAt (EuclideanSpace ℝ (Fin 3)) V b'
  -- The linear coordinate change `L` of `e` and `e'` over `x` is a rotation `k`.
  set L := e.coordChangeL ℝ e' x
  have hL (v : EuclideanSpace ℝ (Fin 3)) : ‖L v‖ = ‖v‖ :=
    norm_coordChangeL_apply_of_forall_norm_eq he he' hx hx' v
  let Li : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { L.toLinearEquiv with norm_map' := hL }
  have hA : (UnitaryGroup.ofLinearIsometryEquiv Li : Matrix (Fin 3) (Fin 3) ℝ) ∈
      specialOrthogonalGroup (Fin 3) ℝ :=
    mem_specialOrthogonalGroup_iff.2 ⟨(UnitaryGroup.ofLinearIsometryEquiv Li).property, by
      rw [← UnitaryGroup.det_toLinearIsometryEquiv,
        UnitaryGroup.toLinearIsometryEquiv_ofLinearIsometryEquiv]
      exact hdet⟩
  refine ⟨⟨_, hA⟩, funext fun z ↦ ?_⟩
  -- Compare the two sides on the round sphere, where the right one is `L`.
  rw [← roundSphereDiffeomorph.symm_apply_apply
    (((unitVectorsAtlas V).trivAt b).coordChange ((unitVectorsAtlas V).trivAt b') x z)]
  have hk : (Diffeomorph.diffCongr roundSphereDiffeomorph).symm
      (specialOrthogonalToDiffSphere 2 ∞ ⟨_, hA⟩) z = roundSphereDiffeomorph.symm
        (specialOrthogonalToDiffSphere 2 ∞ ⟨_, hA⟩ (roundSphereDiffeomorph z)) := by
    simp [Diffeomorph.diffCongr_symm, Diffeomorph.diffCongr_apply_apply]
  rw [hk]
  refine congrArg roundSphereDiffeomorph.symm (Subtype.ext ?_)
  rw [coe_roundSphereDiffeomorph_coordChange_unitVectorsAtlas he he' hx hx']
  have hO : specialOrthogonalGroup.toOrthogonalGroup ⟨_, hA⟩ =
      UnitaryGroup.ofLinearIsometryEquiv Li :=
    Subtype.ext (specialOrthogonalGroup.coe_toOrthogonalGroup _)
  rw [specialOrthogonalToDiffSphere_apply, coe_orthogonalToDiffSphere_apply, hO,
    UnitaryGroup.toLinearIsometryEquiv_ofLinearIsometryEquiv]
  simp only [Li, L, e, e', LinearIsometryEquiv.coe_mk, ContinuousLinearEquiv.coe_toLinearEquiv]

/-- If the trivializations `trivializationAt ℝ³ V b` are isometries on the fibres and their
coordinate changes have determinant one, so that these are rotations, the atlas
`unitVectorsAtlas V` has structure group the rotations `rotationSubgroup` of the Riemann
sphere. -/
theorem hasStructureGroup_rotationSubgroup_unitVectorsAtlas
    (hV : ∀ b, ∀ p : TotalSpace (EuclideanSpace ℝ (Fin 3)) V,
      p.proj ∈ (trivializationAt (EuclideanSpace ℝ (Fin 3)) V b).baseSet →
        ‖(trivializationAt (EuclideanSpace ℝ (Fin 3)) V b p).2‖ = ‖p.snd‖)
    (hdet : ∀ b b' x, x ∈ (trivializationAt (EuclideanSpace ℝ (Fin 3)) V b).baseSet →
      x ∈ (trivializationAt (EuclideanSpace ℝ (Fin 3)) V b').baseSet →
        LinearMap.det ((trivializationAt (EuclideanSpace ℝ (Fin 3)) V b).coordChangeL ℝ
          (trivializationAt (EuclideanSpace ℝ (Fin 3)) V b') x :
            EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = 1) :
    (unitVectorsAtlas V).HasStructureGroup rotationSubgroup := by
  rw [MapFiber.Atlas.hasStructureGroup_iff]
  intro b b' x hx hx'
  rw [unitVectorsAtlas_trivAt_baseSet] at hx hx'
  obtain ⟨k, hk⟩ := exists_specialOrthogonal_eq_coordChange_unitVectorsAtlas (hV b)
      (hV b') hx hx' (hdet b b' x hx hx')
  have hmem : specialOrthogonalToDiffSphere 2 ∞ k ∈
      rotationSubgroup.map (Diffeomorph.diffCongr roundSphereDiffeomorph).toMonoidHom := by
    rw [map_rotationSubgroup_diffCongr]
    exact ⟨k, rfl⟩
  obtain ⟨φ, hφ, hφk⟩ := hmem
  refine ⟨φ, hφ, ?_⟩
  rw [← hk, ← hφk, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]

/-- If the trivializations `trivializationAt ℝ³ V b` are isometries on the fibres and their
coordinate changes have determinant one, so that these are rotations, the atlas
`unitVectorsAtlas V` has structure group `diffPlus`: its structure group `rotationSubgroup` lies
in `mobiusSubgroup`, whose elements preserve the orientation. -/
theorem hasStructureGroup_unitVectorsAtlas
    (hV : ∀ b, ∀ p : TotalSpace (EuclideanSpace ℝ (Fin 3)) V,
      p.proj ∈ (trivializationAt (EuclideanSpace ℝ (Fin 3)) V b).baseSet →
        ‖(trivializationAt (EuclideanSpace ℝ (Fin 3)) V b p).2‖ = ‖p.snd‖)
    (hdet : ∀ b b' x, x ∈ (trivializationAt (EuclideanSpace ℝ (Fin 3)) V b).baseSet →
      x ∈ (trivializationAt (EuclideanSpace ℝ (Fin 3)) V b').baseSet →
        LinearMap.det ((trivializationAt (EuclideanSpace ℝ (Fin 3)) V b).coordChangeL ℝ
          (trivializationAt (EuclideanSpace ℝ (Fin 3)) V b') x :
            EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = 1) :
    (unitVectorsAtlas V).HasStructureGroup diffPlus :=
  (hasStructureGroup_rotationSubgroup_unitVectorsAtlas V hV hdet).mono
    (rotationSubgroup_le_mobiusSubgroup.trans mobiusSubgroup_le_diffPlus)

/-- If the trivializations `trivializationAt ℝ³ V b` are isometries on the fibres and their
coordinate changes have determinant one, the atlas `unitVectorsAtlas V` has for structure group
the diffeomorphisms of the Riemann sphere that preserve the Fubini–Study form
`OnePoint.fubiniStudyForm`: its coordinate changes are rotations of the Riemann sphere, which
preserve that form. -/
theorem hasStructureGroup_fubiniStudyForm_unitVectorsAtlas
    (hV : ∀ b, ∀ p : TotalSpace (EuclideanSpace ℝ (Fin 3)) V,
      p.proj ∈ (trivializationAt (EuclideanSpace ℝ (Fin 3)) V b).baseSet →
        ‖(trivializationAt (EuclideanSpace ℝ (Fin 3)) V b p).2‖ = ‖p.snd‖)
    (hdet : ∀ b b' x, x ∈ (trivializationAt (EuclideanSpace ℝ (Fin 3)) V b).baseSet →
      x ∈ (trivializationAt (EuclideanSpace ℝ (Fin 3)) V b').baseSet →
        LinearMap.det ((trivializationAt (EuclideanSpace ℝ (Fin 3)) V b).coordChangeL ℝ
          (trivializationAt (EuclideanSpace ℝ (Fin 3)) V b') x :
            EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = 1) :
    (unitVectorsAtlas V).HasStructureGroup
      (SmoothForm.diffeomorphStabilizer OnePoint.fubiniStudyForm) :=
  (hasStructureGroup_rotationSubgroup_unitVectorsAtlas V hV hdet).mono
    rotationSubgroup_le_diffeomorphStabilizer_fubiniStudyForm

/-- If the linear coordinate changes of the trivializations `trivializationAt ℝ³ V b` are locally
constant in the base point, then so are the coordinate changes of `unitVectorsAtlas V`, as maps of
the Riemann sphere. The trivializations need not be isometries on the fibres. -/
theorem coordChangeLocallyConstant_unitVectorsAtlas
    (hL : ∀ b b' x, x ∈ (trivializationAt (EuclideanSpace ℝ (Fin 3)) V b).baseSet →
      x ∈ (trivializationAt (EuclideanSpace ℝ (Fin 3)) V b').baseSet →
        (fun y ↦ (trivializationAt (EuclideanSpace ℝ (Fin 3)) V b).coordChangeL ℝ
          (trivializationAt (EuclideanSpace ℝ (Fin 3)) V b') y) =ᶠ[𝓝 x]
        fun _ ↦ (trivializationAt (EuclideanSpace ℝ (Fin 3)) V b).coordChangeL ℝ
          (trivializationAt (EuclideanSpace ℝ (Fin 3)) V b') x) :
    (unitVectorsAtlas V).CoordChangeLocallyConstant := by
  rw [MapFiber.Atlas.coordChangeLocallyConstant_iff]
  intro b b' x hx hx'
  rw [unitVectorsAtlas_trivAt_baseSet] at hx hx'
  filter_upwards [hL b b' x hx hx',
    (trivializationAt (EuclideanSpace ℝ (Fin 3)) V b).open_baseSet.mem_nhds hx,
    (trivializationAt (EuclideanSpace ℝ (Fin 3)) V b').open_baseSet.mem_nhds hx']
    with y hy hyb hyb'
  refine funext fun z ↦ roundSphereDiffeomorph.injective (Subtype.ext ?_)
  rw [Diffeomorph.coe_toEquiv,
    coe_roundSphereDiffeomorph_coordChange_unitVectorsAtlas_eq_normalize hyb hyb',
    coe_roundSphereDiffeomorph_coordChange_unitVectorsAtlas_eq_normalize hx hx', hy]

end Atlas

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [TopologicalSpace HB] {I : ModelWithCorners ℝ EB HB} [I.Boundaryless]
  {B : Type u} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold I ∞ B]
  (V : B → Type u) [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) V)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) V] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) V]
  [ContMDiffVectorBundle ∞ (EuclideanSpace ℝ (Fin 3)) V I]
  [IsContMDiffRiemannianBundle I ∞ (EuclideanSpace ℝ (Fin 3)) V]
  [ContinuousFiberNorm (EuclideanSpace ℝ (Fin 3)) V]

/-- If the trivializations `trivializationAt ℝ³ V b` of a smooth Riemannian bundle `V` are
isometries on the fibres, the atlas `unitVectorsAtlas V` is smooth for the smooth structure of
the unit vectors as a regular level set (`UnitVectors.levelSetChartedSpace`). -/
theorem isContMDiff_unitVectorsAtlas
    (hV : ∀ b, ∀ p : TotalSpace (EuclideanSpace ℝ (Fin 3)) V,
      p.proj ∈ (trivializationAt (EuclideanSpace ℝ (Fin 3)) V b).baseSet →
        ‖(trivializationAt (EuclideanSpace ℝ (Fin 3)) V b p).2‖ = ‖p.snd‖) :
    letI := UnitVectors.levelSetChartedSpace (F := EuclideanSpace ℝ (Fin 3)) (V := V) I (n := ∞)
      (by simp)
    (unitVectorsAtlas V).IsContMDiff ∞ I 𝓘(ℝ, ℂ)
      𝓘(ℝ, Fin (finrank ℝ (EB × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ) := by
  let := UnitVectors.levelSetChartedSpace (F := EuclideanSpace ℝ (Fin 3)) (V := V) I (n := ∞)
    (by simp)
  exact MapFiber.Atlas.isContMDiff_ofTrivAt_iff.2 fun b ↦
    ((trivializationAt _ V b).isContMDiff_unitVectors I _ (hV b)).transFiberHomeomorph_toHomeomorph
      roundSphereDiffeomorph.symm

end SymplecticGeometry.Bundle

end
