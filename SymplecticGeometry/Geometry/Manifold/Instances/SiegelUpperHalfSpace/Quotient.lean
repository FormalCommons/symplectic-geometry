/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Quotient
public import SymplecticGeometry.Geometry.Manifold.Instances.SiegelUpperHalfSpace.Action
import TauCeti.Analysis.Complex.SiegelUpperHalfSpace.Homogeneous
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Algebra.Group.Units
import SymplecticGeometry.LinearAlgebra.Complex.FiniteDimensional
import SymplecticGeometry.Geometry.Manifold.GroupAction.Transitive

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
(`TauCeti.SiegelUpperHalfSpace.instContMDiffSMulGLSymplectic`) and transitive, and the group is
σ-compact for the operator norm topology, so the library's
`TauCeti.quotientStabilizerDiffeomorphOfSigmaCompact`, the diffeomorphism `G ⧸ G_x ≃ M` of a
transitive smooth action, applies to the base point `i𝟙`.

Tau Ceti's model space `Subgroup.QuotientModelSpace` of the quotient is `EuclideanSpace ℝ (Fin d)`
for a dimension `d` that, once elaborated, repeats the construction of the Lie algebras of the
group and of the stabilizer many times. Stated with it, the type of the diffeomorphism would be a
tree of billions of nodes, and `simp` or `apply` near it would spend seconds or more. So this
file names the dimension, `quotientDim g`, with exactly the body that Tau Ceti's model space
unfolds to, and registers Tau Ceti's charts and manifold structure on the quotient as instances
for the model space `EuclideanSpace ℝ (Fin (quotientDim g))`. These are Tau Ceti's structures up
to unfolding `quotientDim`, so Tau Ceti's results about the quotient apply to them as they are.
This follows `SymplecticGeometry.LagrangianGrassmannian.quotientDim`.

## Main definitions and results

* `TauCeti.SiegelUpperHalfSpace.isClosed_stabilizer`: the stabilizer of each point is closed.
* `TauCeti.SiegelUpperHalfSpace.quotientDim`: the dimension of `Sp(2g, ℝ)/U(g)`, with
  `quotientDim_add_finrank_lieSubalgebraOfSubgroup`.
* `TauCeti.SiegelUpperHalfSpace.instChartedSpaceQuotient`,
  `TauCeti.SiegelUpperHalfSpace.isManifold_quotient`: Tau Ceti's smooth structure on the
  quotient, modelled on `EuclideanSpace ℝ (Fin (quotientDim g))`.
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

/-- The stabilizer of a point `Z` of the Siegel upper half space in the real symplectic group is
closed. -/
theorem isClosed_stabilizer (Z : SiegelUpperHalfSpace g) :
    IsClosed (MulAction.stabilizer (GLSymplectic (Fin g) ℝ) Z : Set (GLSymplectic (Fin g) ℝ)) :=
  TauCeti.isClosed_stabilizer
    (ContMDiffSMul.contMDiff_smul_const (I := 𝓘(ℝ, Lie.SymplecticGroupModel (Fin g) ℝ))
      (I' := 𝓘(ℝ, 𝒮 g)) (n := ∞) Z).continuous

variable (g) in
/-- The dimension `dim Sp(2g, ℝ) - dim U(g)` of the quotient of the real symplectic group by the
stabilizer of `i𝟙`: the dimension of the model space `Lie.SymplecticGroupModel (Fin g) ℝ` of the
group, minus that of the Lie algebra of the stabilizer, for the closed-subgroup charts on
`GLSymplectic (Fin g) ℝ`. Tau Ceti's model space `Subgroup.QuotientModelSpace` of this quotient
unfolds to `EuclideanSpace ℝ (Fin (quotientDim g))`. -/
-- Exposed, so that other files can identify Tau Ceti's model space with this one by unfolding.
@[expose] def quotientDim : ℕ :=
  letI : T2Space (GLSymplectic (Fin g) ℝ) :=
    𝓘(ℝ, Lie.SymplecticGroupModel (Fin g) ℝ).t2Space_of_lieGroup ∞
  Module.finrank ℝ (Lie.SymplecticGroupModel (Fin g) ℝ) -
    Module.finrank ℝ (Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Lie.SymplecticGroupModel (Fin g) ℝ))
      (MulAction.stabilizer (GLSymplectic (Fin g) ℝ)
        (basePoint : SiegelUpperHalfSpace g))).toSubmodule

variable (g) in
theorem quotientDim_def :
    letI : T2Space (GLSymplectic (Fin g) ℝ) :=
      𝓘(ℝ, Lie.SymplecticGroupModel (Fin g) ℝ).t2Space_of_lieGroup ∞
    quotientDim g =
      Module.finrank ℝ (Lie.SymplecticGroupModel (Fin g) ℝ) -
        Module.finrank ℝ
          (Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Lie.SymplecticGroupModel (Fin g) ℝ))
            (MulAction.stabilizer (GLSymplectic (Fin g) ℝ)
              (basePoint : SiegelUpperHalfSpace g))).toSubmodule :=
  (rfl)

variable (g) in
/-- The dimensions of `Sp(2g, ℝ)/U(g)` and of the Lie algebra of the stabilizer of `i𝟙` add up to
the dimension of the model space of the real symplectic group. -/
theorem quotientDim_add_finrank_lieSubalgebraOfSubgroup :
    letI : T2Space (GLSymplectic (Fin g) ℝ) :=
      𝓘(ℝ, Lie.SymplecticGroupModel (Fin g) ℝ).t2Space_of_lieGroup ∞
    quotientDim g +
        Module.finrank ℝ
          (Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Lie.SymplecticGroupModel (Fin g) ℝ))
            (MulAction.stabilizer (GLSymplectic (Fin g) ℝ)
              (basePoint : SiegelUpperHalfSpace g))).toSubmodule =
      Module.finrank ℝ (Lie.SymplecticGroupModel (Fin g) ℝ) := by
  have h := Subgroup.finrank_quotientModelSpace_add_finrank_lieSubalgebraOfSubgroup
    𝓘(ℝ, Lie.SymplecticGroupModel (Fin g) ℝ)
    (MulAction.stabilizer (GLSymplectic (Fin g) ℝ) (basePoint : SiegelUpperHalfSpace g))
    (isClosed_stabilizer basePoint)
  rwa [finrank_euclideanSpace_fin] at h

/-- Tau Ceti's charts on the quotient of the real symplectic group by the stabilizer of `i𝟙`
(`Subgroup.quotientChartedSpaceOfIsClosed`), with their model space written as
`EuclideanSpace ℝ (Fin (quotientDim g))`. -/
instance instChartedSpaceQuotient :
    ChartedSpace (EuclideanSpace ℝ (Fin (quotientDim g)))
      (GLSymplectic (Fin g) ℝ ⧸
        MulAction.stabilizer (GLSymplectic (Fin g) ℝ) (basePoint : SiegelUpperHalfSpace g)) :=
  Subgroup.quotientChartedSpaceOfIsClosed 𝓘(ℝ, Lie.SymplecticGroupModel (Fin g) ℝ)
    (isClosed_stabilizer basePoint)

/-- The quotient of the real symplectic group by the stabilizer of `i𝟙` is a smooth manifold for
Tau Ceti's charts (`Subgroup.isManifold_quotientOfIsClosed`). -/
instance isManifold_quotient :
    IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (quotientDim g))) ∞
      (GLSymplectic (Fin g) ℝ ⧸
        MulAction.stabilizer (GLSymplectic (Fin g) ℝ) (basePoint : SiegelUpperHalfSpace g)) :=
  Subgroup.isManifold_quotientOfIsClosed (I := 𝓘(ℝ, Lie.SymplecticGroupModel (Fin g) ℝ))
    (isClosed_stabilizer basePoint)

variable (g) in
/-- **The Siegel upper half space is diffeomorphic to `Sp(2g, ℝ)/U(g)`.** The orbit map
`Ψ ↦ Ψ • i𝟙` induces a smooth diffeomorphism from the quotient of `GLSymplectic (Fin g) ℝ` by
the stabilizer of `i𝟙`, with Tau Ceti's smooth structure on the quotient of a Lie group by a
closed subgroup, onto the Siegel upper half space, with its real manifold structure modelled on
the complex symmetric matrices. Its underlying map is `MulAction.ofQuotientStabilizer`. -/
def quotientDiffeomorph :
    Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (quotientDim g))) 𝓘(ℝ, 𝒮 g)
      (GLSymplectic (Fin g) ℝ ⧸
        MulAction.stabilizer (GLSymplectic (Fin g) ℝ) (basePoint : SiegelUpperHalfSpace g))
      (SiegelUpperHalfSpace g) ∞ :=
  quotientStabilizerDiffeomorphOfSigmaCompact 𝓘(ℝ, Lie.SymplecticGroupModel (Fin g) ℝ) 𝓘(ℝ, 𝒮 g)
    (isClosed_stabilizer basePoint)

/-- The diffeomorphism from `Sp(2g, ℝ)/U(g)` onto the Siegel upper half space sends the coset of
`Ψ` to `Ψ • i𝟙`. -/
@[simp]
theorem quotientDiffeomorph_mk (Ψ : GLSymplectic (Fin g) ℝ) :
    quotientDiffeomorph g (QuotientGroup.mk Ψ) = Ψ • basePoint :=
  quotientStabilizerDiffeomorphOfSigmaCompact_mk _ Ψ

/-- The diffeomorphism from `Sp(2g, ℝ)/U(g)` onto the Siegel upper half space is the map
`MulAction.ofQuotientStabilizer` induced by the orbit map of `i𝟙`. -/
theorem coe_quotientDiffeomorph :
    ⇑(quotientDiffeomorph g) =
      MulAction.ofQuotientStabilizer (GLSymplectic (Fin g) ℝ)
        (basePoint : SiegelUpperHalfSpace g) :=
  funext fun q ↦ QuotientGroup.induction_on q fun Ψ ↦
    (quotientDiffeomorph_mk Ψ).trans (MulAction.ofQuotientStabilizer_mk _ _ Ψ).symm

end SiegelUpperHalfSpace

end TauCeti

end
