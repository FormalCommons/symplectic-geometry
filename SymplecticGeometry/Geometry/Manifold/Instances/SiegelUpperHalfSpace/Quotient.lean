/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Quotient
public import SymplecticGeometry.Geometry.Manifold.Instances.SiegelUpperHalfSpace.Action
import TauCeti.Geometry.Manifold.GroupAction.HomogeneousOrbit
import TauCeti.Geometry.Manifold.Immersion.Diffeomorph
import TauCeti.Topology.Algebra.GroupAction.Transitive
import TauCeti.Analysis.Complex.SiegelUpperHalfSpace.Homogeneous
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Algebra.Group.Units
import SymplecticGeometry.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# The Siegel upper half space is diffeomorphic to `Sp(2n, ℝ)/U(n)`

The real symplectic group `TauCeti.GLSymplectic (Fin g) ℝ` acts transitively on the Siegel upper
half space, and the stabilizer of the base point `i𝟙` is the realified unitary group. The orbit
map induces a homeomorphism from the quotient by that stabilizer onto the Siegel upper half space
(`MulAction.ofQuotientStabilizer`, see the milestone theorem
`SymplecticGeometry.SiegelUpperHalfSpace.mulAction_GLSymplectic_and_compatibleEquiv`). This file
shows that this map is a diffeomorphism.

The smooth structures are the following. On the group, Tau Ceti's closed-subgroup charts
`(TauCeti.Lie.symplecticEmbeddedData (Fin g) ℝ).chartedSpace`, with their Lie group structure,
made local instances as in Tau Ceti and in
`Geometry/Manifold/Instances/SiegelUpperHalfSpace/Action.lean`. The stabilizer of `i𝟙` is closed,
so Tau Ceti's `Subgroup.quotientChartedSpaceOfIsClosed` makes the quotient a smooth manifold. On
the Siegel upper half space, the real manifold structure modelled on the complex symmetric
matrices (`Geometry/Manifold/Instances/SiegelUpperHalfSpace.lean`). As in those files, the
matrices carry Tau Ceti's local instance `Matrix.linftyOpTopologicalSpace`.

The proof is general theory. The action is smooth
(`TauCeti.SiegelUpperHalfSpace.instContMDiffSMulGLSymplectic`), so Tau Ceti's
`TauCeti.isImmersion_ofQuotientStabilizer` makes the map out of the quotient an immersion. The
identity of the Siegel upper half space is one too, so the homeomorphism
`TauCeti.quotientStabilizerHomeomorphOfSigmaCompact` is a diffeomorphism by
`Homeomorph.diffeomorphOfImmersions`. The construction is that of
`SymplecticGeometry.LagrangianGrassmannian.quotientDiffeomorph` for the Lagrangian Grassmannian.

## Main definitions and results

* `TauCeti.SiegelUpperHalfSpace.isClosed_stabilizer_basePoint`: the stabilizer of `i𝟙` is closed.
* `TauCeti.SiegelUpperHalfSpace.quotientDiffeomorph`: the diffeomorphism from the quotient of
  `GLSymplectic (Fin g) ℝ` by the stabilizer of `i𝟙` onto the Siegel upper half space, whose
  underlying map is `MulAction.ofQuotientStabilizer` (`coe_quotientDiffeomorph`,
  `quotientDiffeomorph_mk`).

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §2.5
-/

public section

noncomputable section

open Matrix
open scoped Manifold ContDiff Matrix.Norms.Operator TauCeti.SiegelUpperHalfSpace
  Module.ComplexToReal

attribute [local instance] Matrix.linftyOpTopologicalSpace

namespace TauCeti

variable {g : ℕ}

namespace SiegelUpperHalfSpace

/-- The model space of the Siegel upper half space: the complex symmetric matrices. -/
local notation "𝒮" g => selfAdjointMatricesSubmodule (1 : Matrix (Fin g) (Fin g) ℂ)

/-- Tau Ceti's closed-subgroup charts on the real symplectic group, made an instance in this file
only, as Tau Ceti does. -/
local instance : ChartedSpace (Lie.SymplecticGroupModel (Fin g) ℝ) (GLSymplectic (Fin g) ℝ) :=
  (Lie.symplecticEmbeddedData (Fin g) ℝ).chartedSpace

/-- The Lie group structure of the closed-subgroup charts, made an instance in this file only. -/
local instance : LieGroup 𝓘(ℝ, Lie.SymplecticGroupModel (Fin g) ℝ) ∞ (GLSymplectic (Fin g) ℝ) :=
  (Lie.symplecticEmbeddedData (Fin g) ℝ).lieGroup

/-- The real symplectic group is σ-compact for the topology of the `L∞` operator norm: it is a
closed subgroup of the group of invertible matrices. -/
local instance : SigmaCompactSpace (GLSymplectic (Fin g) ℝ) :=
  -- The type ascription makes `isClosed_GLSymplectic` speak of the operator norm topology.
  IsClosed.sigmaCompactSpace (X := GL (Fin g ⊕ Fin g) ℝ) (isClosed_GLSymplectic (Fin g) ℝ)

/-- The action is continuous for the topology of the `L∞` operator norm on the group, since it is
smooth. -/
local instance : ContinuousSMul (GLSymplectic (Fin g) ℝ) (SiegelUpperHalfSpace g) :=
  ⟨(ContMDiffSMul.contMDiff_smul (I := 𝓘(ℝ, Lie.SymplecticGroupModel (Fin g) ℝ))
    (I' := 𝓘(ℝ, 𝒮 g)) (n := ∞)).continuous⟩

/-- The stabilizer of the base point `i𝟙` in the real symplectic group is closed. -/
theorem isClosed_stabilizer_basePoint :
    IsClosed (MulAction.stabilizer (GLSymplectic (Fin g) ℝ) (basePoint : SiegelUpperHalfSpace g) :
      Set (GLSymplectic (Fin g) ℝ)) :=
  TauCeti.isClosed_stabilizer
    (ContMDiffSMul.contMDiff_smul_const (I := 𝓘(ℝ, Lie.SymplecticGroupModel (Fin g) ℝ))
      (I' := 𝓘(ℝ, 𝒮 g)) (n := ∞) basePoint).continuous

variable (g) in
/-- **The Siegel upper half space is diffeomorphic to `Sp(2g, ℝ)/U(g)`.** The orbit map
`Ψ ↦ Ψ • i𝟙` induces a smooth diffeomorphism from the quotient of `GLSymplectic (Fin g) ℝ` by
the stabilizer of `i𝟙`, with Tau Ceti's smooth structure on the quotient of a Lie group by a
closed subgroup, onto the Siegel upper half space, with its real manifold structure modelled on
the complex symmetric matrices. Its underlying map is `MulAction.ofQuotientStabilizer`. -/
def quotientDiffeomorph :
    letI := Subgroup.quotientChartedSpaceOfIsClosed 𝓘(ℝ, Lie.SymplecticGroupModel (Fin g) ℝ)
      (isClosed_stabilizer_basePoint (g := g))
    Diffeomorph
      𝓘(ℝ, Subgroup.QuotientModelSpace 𝓘(ℝ, Lie.SymplecticGroupModel (Fin g) ℝ)
        (MulAction.stabilizer (GLSymplectic (Fin g) ℝ) (basePoint : SiegelUpperHalfSpace g)))
      𝓘(ℝ, 𝒮 g)
      (GLSymplectic (Fin g) ℝ ⧸
        MulAction.stabilizer (GLSymplectic (Fin g) ℝ) (basePoint : SiegelUpperHalfSpace g))
      (SiegelUpperHalfSpace g) ∞ :=
  letI := Subgroup.quotientChartedSpaceOfIsClosed 𝓘(ℝ, Lie.SymplecticGroupModel (Fin g) ℝ)
    (isClosed_stabilizer_basePoint (g := g))
  (quotientStabilizerHomeomorphOfSigmaCompact (GLSymplectic (Fin g) ℝ)
      (basePoint : SiegelUpperHalfSpace g)).diffeomorphOfImmersions
    (isImmersion_ofQuotientStabilizer isClosed_stabilizer_basePoint) Manifold.IsImmersion.id
    (by
      rw [Function.id_comp]
      ext q
      induction q using QuotientGroup.induction_on with
      | H Ψ =>
        rw [quotientStabilizerHomeomorphOfSigmaCompact_mk, MulAction.ofQuotientStabilizer_mk])

/-- The diffeomorphism from `Sp(2g, ℝ)/U(g)` onto the Siegel upper half space is the map
`MulAction.ofQuotientStabilizer` induced by the orbit map of `i𝟙`. -/
theorem coe_quotientDiffeomorph :
    letI := Subgroup.quotientChartedSpaceOfIsClosed 𝓘(ℝ, Lie.SymplecticGroupModel (Fin g) ℝ)
      (isClosed_stabilizer_basePoint (g := g))
    ⇑(quotientDiffeomorph g) =
      MulAction.ofQuotientStabilizer (GLSymplectic (Fin g) ℝ)
        (basePoint : SiegelUpperHalfSpace g) :=
  letI := Subgroup.quotientChartedSpaceOfIsClosed 𝓘(ℝ, Lie.SymplecticGroupModel (Fin g) ℝ)
    (isClosed_stabilizer_basePoint (g := g))
  funext fun q ↦ by
    induction q using QuotientGroup.induction_on with
    | H Ψ =>
      exact (Homeomorph.diffeomorphOfImmersions_apply
        (e := quotientStabilizerHomeomorphOfSigmaCompact _ _) _ _ _ _).trans
        (quotientStabilizerHomeomorphOfSigmaCompact_mk _ _ _)

/-- The diffeomorphism from `Sp(2g, ℝ)/U(g)` onto the Siegel upper half space sends the coset of
`Ψ` to `Ψ • i𝟙`. -/
theorem quotientDiffeomorph_mk (Ψ : GLSymplectic (Fin g) ℝ) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed 𝓘(ℝ, Lie.SymplecticGroupModel (Fin g) ℝ)
      (isClosed_stabilizer_basePoint (g := g))
    quotientDiffeomorph g (QuotientGroup.mk Ψ) = Ψ • basePoint := by
  rw [coe_quotientDiffeomorph, MulAction.ofQuotientStabilizer_mk]

end SiegelUpperHalfSpace

end TauCeti

end
