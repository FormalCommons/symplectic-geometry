/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField.Isotropy
public import SymplecticGeometry.Geometry.Lie.Subgroup.IdentityComponent

/-!
# Smoothness of the tangent representation of a stabilizer

Let a Lie group `G` act smoothly on a manifold `M`, let `x : M`, and give the stabilizer
`G_x`, or a subgroup of it, the structure of an embedded Lie subgroup. Tau Ceti's
`TauCeti.tangentRepresentation` lets `h ∈ G_x` act on `T_x M` by the derivative of `h • ·` at
`x`. This file shows that this representation, also restricted to such a subgroup, is smooth,
and computes its derivative at `1`: an element `ζ` of the tangent space
at `1` acts by the linearized isotropy action `TauCeti.isotropyLinearization` of its image `ξ` in
the isotropy algebra `𝔤_x` under the differential of the inclusion into `G`.

## Main definitions

* `TauCeti.tangentRepresentationInCoordinates`: the derivative of `h • ·` at `x`, read in the
  tangent coordinates of a base point `h₀ ∈ G`; it is defined for all `h ∈ G`, and when `h₀` and
  `h` lie in `G_x` it is `d(h • ·)_x`.

## Main results

* `TauCeti.contMDiffAt_tangentRepresentationInCoordinates`: it is smooth at `h₀`.
* `TauCeti.mfderiv_tangentRepresentationInCoordinates_one`: for `h₀ = 1`, its derivative at `1`
  in the direction `ξ ∈ 𝔤_x` is the linearized isotropy action `A_ξ`.
* `TauCeti.contMDiff_tangentRepresentation`: `h ↦ d(h • ·)_x` is smooth on `G_x`.
* `TauCeti.contMDiff_tangentRepresentation_restrict_inclusion`: it is smooth on any subgroup of
  `G_x` that carries an embedded Lie subgroup structure, such as the identity component of `G_x`.
* `TauCeti.contMDiff_tangentRepresentation_apply`: `(h, v) ↦ d(h • ·)_x v` is smooth on
  `G_x × T_x M`.
* `TauCeti.mfderiv_tangentRepresentation_apply_one`: the derivative at `1` of `h ↦ d(h • ·)_x v`
  in the direction `ζ` is `A_ξ v`, where `ξ ∈ 𝔤_x` is the image of `ζ` and `A_ξ` its linearized
  isotropy action.
* `TauCeti.mfderiv_tangentRepresentation_restrict_inclusion_apply_one`: the same on any subgroup
  `K` of `G_x` that carries an embedded Lie subgroup structure, with `ξ` the image of `ζ` under
  the differential of the inclusion `K → G`.

The definition of `TauCeti.tangentRepresentationInCoordinates` and the proof of its smoothness
adapt the proof of Tau Ceti's `TauCeti.continuous_tangentRepresentation`, with Mathlib's
`ContMDiffAt.mfderiv` for the smooth dependence of a derivative on a parameter. Its derivative
at `1` is computed along the exponential line of `ξ`, which stays in `G_x`, where Tau Ceti's
`TauCeti.hasDerivAt_mfderiv_mulInvariantExp_smul_smul_isotropyLinearization` applies. On a
subgroup of `G_x` the tangent representation is the composite of this map with the inclusion,
which gives the smoothness of the former and, by the chain rule, its derivative at `1`.

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], 2nd ed., Springer GTM 218 (2013),
  Chapters 20 and 21.
-/

public section

noncomputable section

open MulAction
open scoped ContDiff Manifold

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M] {x : M}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [TopologicalSpace G] [IsManifold I' ∞ M] in
variable (I') [IsManifold I' 1 M] in
/-- The derivative of `h • ·` at `x`, read in the tangent coordinates of the base point `h₀`:
from the coordinates at `x` to those at `h₀ • x`. As a map of `h` it is smooth at `h₀`
(`TauCeti.contMDiffAt_tangentRepresentationInCoordinates`), and when `h` and `h₀` both fix `x`
it is the operator `d(h • ·)_x` of the tangent representation
(`TauCeti.tangentRepresentationInCoordinates_of_mem_stabilizer`). -/
def tangentRepresentationInCoordinates (x : M) (h₀ h : G) : E' →L[ℝ] E' :=
  inTangentCoordinates I' I' (fun _ : G ↦ x) (fun k : G ↦ k • x)
    (fun k : G ↦ mfderiv I' I' (fun y : M ↦ k • y) x) h₀ h

omit [TopologicalSpace G] [IsManifold I' ∞ M] in
theorem tangentRepresentationInCoordinates_def [IsManifold I' 1 M] (x : M) (h₀ h : G) :
    tangentRepresentationInCoordinates I' x h₀ h =
      inTangentCoordinates I' I' (fun _ : G ↦ x) (fun k : G ↦ k • x)
        (fun k : G ↦ mfderiv I' I' (fun y : M ↦ k • y) x) h₀ h :=
  (rfl)

omit [TopologicalSpace G] [IsManifold I' ∞ M] in
/-- When `h₀` and `h` fix `x`, the tangent representation read in coordinates at `h₀` takes `h`
to the derivative `d(h • ·)_x`: both base points are `x`, so the coordinate changes are the
identity. -/
theorem tangentRepresentationInCoordinates_of_mem_stabilizer [IsManifold I' 1 M] {h₀ h : G}
    (hh₀ : h₀ ∈ stabilizer G x) (hh : h ∈ stabilizer G x) :
    tangentRepresentationInCoordinates I' x h₀ h = mfderiv I' I' (fun y : M ↦ h • y) x :=
  Manifold.inTangentCoordinates_eq_self_of_eq _ _ _ rfl
    ((mem_stabilizer_iff.1 hh).trans (mem_stabilizer_iff.1 hh₀).symm)

/-- The tangent representation read in coordinates at `h₀` is smooth at `h₀`. -/
theorem contMDiffAt_tangentRepresentationInCoordinates [IsManifold I 1 G] (h₀ : G) :
    ContMDiffAt I 𝓘(ℝ, E' →L[ℝ] E') ∞ (tangentRepresentationInCoordinates I' x h₀) h₀ :=
  ContMDiffAt.mfderiv (fun (g : G) (y : M) ↦ g • y) (fun _ ↦ x)
    (ContMDiffSMul.contMDiff_smul (I := I) (I' := I') (n := ∞) (G := G) (M := M)).contMDiffAt
    (contMDiffAt_const (n := ∞)) (by simp)

/-- The derivative at `1` of the tangent representation read in coordinates at `1`, in the
direction of an element `ξ` of the isotropy algebra `𝔤_x`, is the linearized isotropy action
`A_ξ` (`TauCeti.isotropyLinearization`). -/
theorem mfderiv_tangentRepresentationInCoordinates_one [CompleteSpace E]
    [LieGroup I (minSmoothness ℝ 3) G] [T2Space G] [BoundarylessManifold I G] [CompleteSpace E']
    [I'.Boundaryless] [T2Space M] (ξ : (InfinitesimalAction.fundamental I G I' M).isotropy x) :
    mfderiv I 𝓘(ℝ, E' →L[ℝ] E') (tangentRepresentationInCoordinates I' x 1) 1
      (ξ : GroupLieAlgebra I G) = isotropyLinearization I' x ξ := by
  refine ((contMDiffAt_tangentRepresentationInCoordinates (I := I) (I' := I') (x := x) (1 : G))
    |>.mdifferentiableAt (by simp) |>.hasMFDerivAt
    |>.hasDerivAt_comp_mulInvariantExp_smul_zero (ξ : GroupLieAlgebra I G)).unique ?_
  -- Along the exponential line of `ξ`, which stays in the stabilizer, it is `d(h • ·)_x`.
  refine (hasDerivAt_mfderiv_mulInvariantExp_smul_smul_isotropyLinearization ξ)
    |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  exact tangentRepresentationInCoordinates_of_mem_stabilizer (one_mem _)
    (mulInvariantExp_smul_mem_stabilizer ξ t)

/-- **Smoothness of the tangent representation on a subgroup of the stabilizer.** For a smooth
action of `G` on `M` and an embedded Lie subgroup structure on a subgroup `K` of the stabilizer
`G_x`, the map `h ↦ d(h • ·)_x` from `K` to the operators on `T_x M`, the tangent representation
restricted along the inclusion `K → G_x`, is smooth. -/
theorem contMDiff_tangentRepresentation_restrict_inclusion [IsManifold I ∞ G] {K : Subgroup G}
    (hK : K ≤ stabilizer G x) (d : Lie.EmbeddedLieSubgroupData I K F)
    (hd : ∀ g ∈ stabilizer G x, MDifferentiableAt I' I' (fun y : M ↦ g • y) x) :
    let _ := d.chartedSpace
    -- `T_x M` is `E'` by definition, which `show` exposes to the model `𝓘(ℝ, E' →L[ℝ] E')`.
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E' →L[ℝ] E') ∞
      fun h : K ↦ show E' →L[ℝ] E' from
        (tangentRepresentation hd).restrict (Subgroup.inclusion hK) h := by
  let _ := d.chartedSpace
  dsimp only
  intro h₀
  -- On `K`, the tangent representation read in coordinates at `h₀` is its restriction.
  have hcomp : tangentRepresentationInCoordinates I' x (h₀ : G) ∘ Subtype.val =
      fun h : K ↦ show E' →L[ℝ] E' from
        (tangentRepresentation hd).restrict (Subgroup.inclusion hK) h :=
    funext fun g ↦ (tangentRepresentationInCoordinates_of_mem_stabilizer (hK h₀.property)
      (hK g.property)).trans
        ((ContRepresentation.restrict_apply _ (Subgroup.inclusion hK) g).trans
          (tangentRepresentation_apply hd _)).symm
  rw [← hcomp]
  exact (contMDiffAt_tangentRepresentationInCoordinates (I := I) _).comp h₀
    (d.contMDiff_subtypeVal h₀)

/-- **Smoothness of the tangent representation.** For a smooth action of `G` on `M` and an
embedded Lie subgroup structure on the stabilizer `G_x`, the map `h ↦ d(h • ·)_x` from `G_x` to
the operators on `T_x M` is smooth. -/
theorem contMDiff_tangentRepresentation [IsManifold I ∞ G]
    (d : Lie.EmbeddedLieSubgroupData I (stabilizer G x) F)
    (hd : ∀ g ∈ stabilizer G x, MDifferentiableAt I' I' (fun y : M ↦ g • y) x) :
    let _ := d.chartedSpace
    -- `T_x M` is `E'` by definition, which `show` exposes to the model `𝓘(ℝ, E' →L[ℝ] E')`.
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E' →L[ℝ] E') ∞
      fun h : stabilizer G x ↦ show E' →L[ℝ] E' from tangentRepresentation hd h :=
  -- Restricting along the inclusion of `G_x` into itself changes nothing.
  contMDiff_tangentRepresentation_restrict_inclusion le_rfl d hd

/-- **Joint smoothness of the tangent representation.** For a smooth action of `G` on `M` and an
embedded Lie subgroup structure on the stabilizer `G_x`, the map `(h, v) ↦ d(h • ·)_x v` on
`G_x × T_x M` is smooth. -/
theorem contMDiff_tangentRepresentation_apply [IsManifold I ∞ G]
    (d : Lie.EmbeddedLieSubgroupData I (stabilizer G x) F)
    (hd : ∀ g ∈ stabilizer G x, MDifferentiableAt I' I' (fun y : M ↦ g • y) x) :
    let _ := d.chartedSpace
    -- `T_x M` is `E'` by definition, which `show` exposes to the model `𝓘(ℝ, E')`.
    ContMDiff (𝓘(ℝ, F).prod 𝓘(ℝ, E')) 𝓘(ℝ, E') ∞
      fun p : stabilizer G x × E' ↦ show E' from tangentRepresentation hd p.1 p.2 := by
  let _ := d.chartedSpace
  exact ((contMDiff_tangentRepresentation d hd).comp contMDiff_fst).clm_apply contMDiff_snd

variable [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G] [FiniteDimensional ℝ E']
  [I'.Boundaryless] [T2Space M]

/-- **The derivative at `1` of the tangent representation on a subgroup of the stabilizer.** For a
smooth action of `G` on `M` and an embedded Lie subgroup structure on a subgroup `K` of the
stabilizer `G_x`, the derivative at `1` of `h ↦ d(h • ·)_x v` on `K` in the direction `ζ` is
`A_ξ v`, where `ξ ∈ 𝔤_x` is the image of `ζ` under the differential at `1` of the inclusion
`K → G` and `A_ξ` is the linearized isotropy action `TauCeti.isotropyLinearization`. -/
theorem mfderiv_tangentRepresentation_restrict_inclusion_apply_one {K : Subgroup G}
    (hK : K ≤ stabilizer G x) (d : Lie.EmbeddedLieSubgroupData I K F)
    (hd : ∀ g ∈ stabilizer G x, MDifferentiableAt I' I' (fun y : M ↦ g • y) x) :
    let _ := d.chartedSpace
    ∀ (ζ : GroupLieAlgebra 𝓘(ℝ, F) K) (v : E'),
      mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E')
          (fun h : K ↦ show E' from
            (tangentRepresentation hd).restrict (Subgroup.inclusion hK) h v) 1 ζ =
        isotropyLinearization I' x
          ⟨K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I ζ,
            by
              rw [InfinitesimalAction.mem_isotropy_iff, InfinitesimalAction.fundamental_apply]
              exact K.subtype.fundamentalVectorField_groupLieAlgebraMap_eq_zero_of_forall_smul_eq
                (fun k ↦ hK k.property) ζ⟩ v := by
  let _ := d.chartedSpace
  dsimp only
  intro ζ v
  -- On `K`, the map is the tangent representation read in coordinates at `1`, composed with
  -- the inclusion `K → G` and evaluated at `v`; the chain rule applies.
  have hfun : (fun h : K ↦ show E' from
        (tangentRepresentation hd).restrict (Subgroup.inclusion hK) h v) =
      ContinuousLinearMap.apply ℝ E' v ∘ tangentRepresentationInCoordinates I' x (1 : G) ∘
        fun h : K ↦ (h : G) :=
    funext fun h ↦ congrArg (fun L : E' →L[ℝ] E' ↦ L v)
      (((ContRepresentation.restrict_apply _ (Subgroup.inclusion hK) h).trans
        (tangentRepresentation_apply hd _)).trans
        (tangentRepresentationInCoordinates_of_mem_stabilizer (one_mem _) (hK h.property)).symm)
  have hΦ := (contMDiffAt_tangentRepresentationInCoordinates (I := I) (I' := I') (x := x) (1 : G))
    |>.mdifferentiableAt (by simp) |>.hasMFDerivAt
  have hval := (d.contMDiff_subtypeVal.mdifferentiable (by simp) 1).hasMFDerivAt
  have hζ : mfderiv 𝓘(ℝ, F) I (fun h : K ↦ (h : G)) 1 ζ =
      K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I ζ :=
    (K.subtype.groupLieAlgebraMap_apply (I := I) 𝓘(ℝ, F) ζ).symm
  rw [hfun, ((ContinuousLinearMap.apply ℝ E' v).hasMFDerivAt.comp 1 (hΦ.comp 1 hval)).mfderiv]
  -- The left side is the composite `(Φ' (ι' ζ)) v` of the three derivatives; it is read in
  -- tangent spaces that are the model spaces only up to unfolding, which `comp_apply` does not
  -- see through.
  exact (congrArg (fun w ↦ ContinuousLinearMap.apply ℝ E' v (mfderiv I 𝓘(ℝ, E' →L[ℝ] E')
      (tangentRepresentationInCoordinates I' x (1 : G)) 1 w)) hζ).trans
    (congrArg (ContinuousLinearMap.apply ℝ E' v) (mfderiv_tangentRepresentationInCoordinates_one
      ⟨_, by
        rw [InfinitesimalAction.mem_isotropy_iff, InfinitesimalAction.fundamental_apply]
        exact K.subtype.fundamentalVectorField_groupLieAlgebraMap_eq_zero_of_forall_smul_eq
          (fun k ↦ hK k.property) ζ⟩))

/-- **The derivative at `1` of the tangent representation.** For a smooth action of `G` on `M`
and an embedded Lie subgroup structure on the stabilizer `G_x`, the derivative at `1` of
`h ↦ d(h • ·)_x v` in the direction `ζ` is `A_ξ v`, where `ξ ∈ 𝔤_x` is the image of `ζ` under the
differential at `1` of the inclusion `G_x → G` and `A_ξ` is the linearized isotropy action
`TauCeti.isotropyLinearization`. -/
theorem mfderiv_tangentRepresentation_apply_one
    (d : Lie.EmbeddedLieSubgroupData I (stabilizer G x) F)
    (hd : ∀ g ∈ stabilizer G x, MDifferentiableAt I' I' (fun y : M ↦ g • y) x) :
    let _ := d.chartedSpace
    ∀ (ζ : GroupLieAlgebra 𝓘(ℝ, F) (stabilizer G x)) (v : E'),
      mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E')
          (fun h : stabilizer G x ↦ show E' from tangentRepresentation hd h v) 1 ζ =
        isotropyLinearization I' x
          ⟨(stabilizer G x).subtype.groupLieAlgebraMap 𝓘(ℝ, F) I ζ,
            (Lie.range_groupLieAlgebraMap_subtype_stabilizer (I' := I') d).le
              (LinearMap.mem_range_self _ ζ)⟩ v :=
  -- Restricting along the inclusion of `G_x` into itself changes nothing.
  mfderiv_tangentRepresentation_restrict_inclusion_apply_one le_rfl d hd

end TauCeti
