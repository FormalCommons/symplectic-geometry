/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Instances.LagrangianGrassmannian
public import SymplecticGeometry.Topology.Grassmannian.Lagrangian.Quotient
public import TauCeti.Geometry.Lie.Subgroup.Quotient
public import SymplecticGeometry.LinearAlgebra.Matrix.UnitaryGroup.Real
import SymplecticGeometry.Geometry.Manifold.Instances.LagrangianGrassmannian.Action
import TauCeti.LinearAlgebra.FiniteDimensional.SelfAdjoint
import SymplecticGeometry.Geometry.Manifold.GroupAction.Transitive

/-!
# The Lagrangian Grassmannian is diffeomorphic to `U(n)/O(n)`

Write `ℒ ι` for the space of Lagrangian subspaces of `(StdSpace ι, ω₀)`, with its smooth
structure modelled on the real symmetric matrices. The real orthogonal subgroup
`O(n) = realSubgroup ι` of the unitary group `U(n)` is closed, so Tau Ceti makes the coset space
`U(n) ⧸ O(n)` a smooth manifold (`Subgroup.quotientChartedSpaceOfIsClosed`,
`Subgroup.isManifold_quotientOfIsClosed`), for its Lie group structure on
`unitary (Matrix ι ι ℂ)` (`TauCeti/Geometry/Manifold/Instances/Unitary.lean`). This file shows
that the homeomorphism `quotientHomeomorph ι : U(n) ⧸ O(n) ≃ₜ ℒ ι`, induced by the unitary frame
map `U ↦ U • {y = 0}`, is a diffeomorphism for these two smooth structures, although they are
modelled on different vector spaces.

The diffeomorphism comes from general theory. The unitary group acts smoothly on `ℒ ι`
(`Geometry/Manifold/Instances/LagrangianGrassmannian/Action.lean`), and `O(n)` is the stabilizer
of `{y = 0}` (`stabilizer_horizontal`). A homeomorphism out of the quotient of a Lie group by
the stabilizer of a point that sends each coset `[g]` to `g • x` is a diffeomorphism
(`Homeomorph.diffeomorphOfStabilizerEq`, in `Geometry/Manifold/GroupAction/Transitive.lean`, which
rests on Tau Ceti's `TauCeti.isImmersion_ofQuotientStabilizer`), and `quotientHomeomorph ι` is one.

As elsewhere, the matrices carry the `ℓ²` operator norm, made a normed `ℝ`-algebra by
`Matrix.l2OpNormedAlgebraReal`, a local instance here.

Tau Ceti's model space `Subgroup.QuotientModelSpace` of `U(n) ⧸ O(n)` is
`EuclideanSpace ℝ (Fin d)` for a dimension `d` that, once elaborated, contains the whole
construction of the Lie algebras of `U(n)` and `O(n)`, many times over. Stated with it, the types
of the declarations below would be enormous trees, and `simp` and `apply` would spend seconds on
each use. So this file names the dimension, `quotientDim ι`, with exactly the body that Tau Ceti's
model space unfolds to, and registers Tau Ceti's charts and manifold structure on `U(n) ⧸ O(n)` as
instances for the model space `EuclideanSpace ℝ (Fin (quotientDim ι))`. Since this is Tau Ceti's
model space up to unfolding `quotientDim`, Tau Ceti's results about `U(n) ⧸ O(n)` apply to these
instances as they are.

## Main definitions and results

* `SymplecticGeometry.LagrangianGrassmannian.quotientDim`: the dimension of `U(n) ⧸ O(n)`, with
  `quotientDim_add_finrank_lieSubalgebraOfSubgroup`.
* `SymplecticGeometry.LagrangianGrassmannian.instChartedSpaceQuotient`,
  `SymplecticGeometry.LagrangianGrassmannian.isManifold_quotient`: Tau Ceti's smooth structure
  on `U(n) ⧸ O(n)`, modelled on `EuclideanSpace ℝ (Fin (quotientDim ι))`.
* `SymplecticGeometry.LagrangianGrassmannian.quotientDiffeomorph`: the diffeomorphism
  `U(n) ⧸ O(n) ≃ ℒ ι`, whose underlying homeomorphism is `quotientHomeomorph ι`
  (`toHomeomorph_quotientDiffeomorph`, `quotientDiffeomorph_mk`).

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §2.3.
-/

public section

namespace SymplecticGeometry

open Matrix TauCeti Matrix.UnitaryGroup Module
open scoped Manifold ContDiff Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "ℒ" ι => LagrangianGrassmannian (stdForm ι)

namespace LagrangianGrassmannian

attribute [local instance] Matrix.l2OpNormedAlgebraReal

variable (ι) in
/-- The dimension `dim U(n) - dim O(n)` of the homogeneous space `U(n) ⧸ O(n)`: the dimension of
the Lie algebra of `U(n)`, for Tau Ceti's Lie group structure on `unitary (Matrix ι ι ℂ)`, minus
that of the Lie algebra of its subgroup `O(n) = realSubgroup ι`. Tau Ceti's model space
`Subgroup.QuotientModelSpace` of `U(n) ⧸ O(n)` unfolds to `EuclideanSpace ℝ (Fin (quotientDim ι))`.
-/
-- Exposed, so that other files can identify Tau Ceti's model space with this one by unfolding.
@[expose] noncomputable def quotientDim : ℕ :=
  letI : T2Space (unitaryGroup ι ℂ) := (Unitary.model (Matrix ι ι ℂ)).t2Space_of_lieGroup ∞
  finrank ℝ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix ι ι ℂ))
      (unitarySubgroup (Matrix ι ι ℂ)ˣ)).toSubmodule -
    finrank ℝ (Lie.lieSubalgebraOfSubgroup (I := Unitary.model (Matrix ι ι ℂ))
      (realSubgroup ι)).toSubmodule

variable (ι) in
theorem quotientDim_def :
    letI : T2Space (unitaryGroup ι ℂ) := (Unitary.model (Matrix ι ι ℂ)).t2Space_of_lieGroup ∞
    quotientDim ι =
      finrank ℝ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix ι ι ℂ))
          (unitarySubgroup (Matrix ι ι ℂ)ˣ)).toSubmodule -
        finrank ℝ (Lie.lieSubalgebraOfSubgroup (I := Unitary.model (Matrix ι ι ℂ))
          (realSubgroup ι)).toSubmodule :=
  (rfl)

variable (ι) in
/-- The dimensions of `U(n) ⧸ O(n)` and of the Lie algebra of `O(n)` add up to the dimension of
the Lie algebra of `U(n)`. -/
theorem quotientDim_add_finrank_lieSubalgebraOfSubgroup :
    letI : T2Space (unitaryGroup ι ℂ) := (Unitary.model (Matrix ι ι ℂ)).t2Space_of_lieGroup ∞
    quotientDim ι + finrank ℝ (Lie.lieSubalgebraOfSubgroup (I := Unitary.model (Matrix ι ι ℂ))
        (realSubgroup ι)).toSubmodule =
      finrank ℝ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix ι ι ℂ))
          (unitarySubgroup (Matrix ι ι ℂ)ˣ)).toSubmodule := by
  have h := Subgroup.finrank_quotientModelSpace_add_finrank_lieSubalgebraOfSubgroup
    (Unitary.model (Matrix ι ι ℂ)) (realSubgroup ι) (isClosed_realSubgroup ι)
  rwa [finrank_euclideanSpace_fin] at h

/-- Tau Ceti's charts on the homogeneous space `U(n) ⧸ O(n)`
(`Subgroup.quotientChartedSpaceOfIsClosed`), with their model space written as
`EuclideanSpace ℝ (Fin (quotientDim ι))`. -/
noncomputable instance instChartedSpaceQuotient :
    ChartedSpace (EuclideanSpace ℝ (Fin (quotientDim ι))) (unitaryGroup ι ℂ ⧸ realSubgroup ι) :=
  Subgroup.quotientChartedSpaceOfIsClosed (Unitary.model (Matrix ι ι ℂ))
    (isClosed_realSubgroup ι)

/-- The homogeneous space `U(n) ⧸ O(n)` is a smooth manifold for Tau Ceti's charts
(`Subgroup.isManifold_quotientOfIsClosed`). -/
instance isManifold_quotient :
    IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (quotientDim ι))) ∞
      (unitaryGroup ι ℂ ⧸ realSubgroup ι) :=
  Subgroup.isManifold_quotientOfIsClosed (isClosed_realSubgroup ι)

variable (ι) in
/-- **The Lagrangian Grassmannian is diffeomorphic to `U(n)/O(n)`.** The unitary frame map
`U ↦ U • {y = 0}` induces a smooth diffeomorphism from the homogeneous space `U(n) ⧸ O(n)`, with
Tau Ceti's smooth structure on the quotient of a Lie group by a closed subgroup, onto `ℒ ι`, with
its graph charts. Its underlying homeomorphism is `quotientHomeomorph ι`. -/
noncomputable def quotientDiffeomorph :
    Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (quotientDim ι))) 𝓘(ℝ, selfAdjoint (Matrix ι ι ℝ))
      (unitaryGroup ι ℂ ⧸ realSubgroup ι) (ℒ ι) ∞ :=
  (quotientHomeomorph ι).diffeomorphOfStabilizerEq _ _ (isClosed_realSubgroup ι)
    stabilizer_horizontal fun U ↦ (quotientHomeomorph_mk U).trans (unitaryFrame_def U)

/-- The diffeomorphism `U(n) ⧸ O(n) ≃ ℒ ι` has `quotientHomeomorph ι` as its homeomorphism. -/
theorem toHomeomorph_quotientDiffeomorph :
    (quotientDiffeomorph ι).toHomeomorph = quotientHomeomorph ι :=
  Homeomorph.diffeomorphOfStabilizerEq_toHomeomorph _ _ _ _

/-- The diffeomorphism `U(n) ⧸ O(n) ≃ ℒ ι` sends the coset of `U` to `unitaryFrame U`. -/
@[simp]
theorem quotientDiffeomorph_mk (U : unitaryGroup ι ℂ) :
    quotientDiffeomorph ι (QuotientGroup.mk U) = unitaryFrame U :=
  (Homeomorph.diffeomorphOfStabilizerEq_apply _ _ _ _ _).trans (quotientHomeomorph_mk U)

end LagrangianGrassmannian

end SymplecticGeometry

end
