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
import TauCeti.Geometry.Manifold.GroupAction.HomogeneousOrbit
import TauCeti.Geometry.Manifold.Immersion.Diffeomorph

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
of `{y = 0}` (`stabilizer_horizontal`), so Tau Ceti's theorem on orbit maps of smooth actions
(`TauCeti.isImmersion_ofQuotientStabilizer`) makes `quotientHomeomorph ι` an immersion. Comparing it
with the identity of `ℒ ι`, also an immersion, makes this homeomorphism a diffeomorphism
(`Homeomorph.diffeomorphOfImmersions`).

As elsewhere, the matrices carry the `ℓ²` operator norm, made a normed `ℝ`-algebra by
`Matrix.l2OpNormedAlgebraReal`, which callers make a local instance.

## Main definitions and results

* `SymplecticGeometry.LagrangianGrassmannian.quotientDiffeomorph`: the diffeomorphism
  `U(n) ⧸ O(n) ≃ ℒ ι`, whose underlying homeomorphism is `quotientHomeomorph ι`
  (`toHomeomorph_quotientDiffeomorph`, `quotientDiffeomorph_mk`).

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §2.3.
-/

public section

namespace SymplecticGeometry

open Matrix TauCeti Matrix.UnitaryGroup
open scoped Manifold ContDiff Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "ℒ" ι => LagrangianGrassmannian (stdForm ι)

namespace LagrangianGrassmannian

attribute [local instance] Matrix.l2OpNormedAlgebraReal

variable (ι) in
/-- **The Lagrangian Grassmannian is diffeomorphic to `U(n)/O(n)`.** The unitary frame map
`U ↦ U • {y = 0}` induces a smooth diffeomorphism from the homogeneous space `U(n) ⧸ O(n)`, with
Tau Ceti's smooth structure on the quotient of a Lie group by a closed subgroup, onto `ℒ ι`, with
its graph charts. Its underlying homeomorphism is `quotientHomeomorph ι`. -/
noncomputable def quotientDiffeomorph :
    letI := Subgroup.quotientChartedSpaceOfIsClosed (Unitary.model (Matrix ι ι ℂ))
      (isClosed_realSubgroup ι)
    Diffeomorph 𝓘(ℝ, Subgroup.QuotientModelSpace (Unitary.model (Matrix ι ι ℂ)) (realSubgroup ι))
      𝓘(ℝ, selfAdjoint (Matrix ι ι ℝ)) (unitaryGroup ι ℂ ⧸ realSubgroup ι) (ℒ ι) ∞ :=
  -- The map `[U] ↦ U • {y = 0}` out of the quotient by the stabilizer `O(n)` of `{y = 0}` is an
  -- immersion, by Tau Ceti's theorem on orbit maps of smooth actions.
  have key (K : Subgroup (unitaryGroup ι ℂ)) (hK : IsClosed (K : Set (unitaryGroup ι ℂ)))
      (hKx : MulAction.stabilizer (unitaryGroup ι ℂ) (horizontal ι) = K)
      (f : unitaryGroup ι ℂ ⧸ K → ℒ ι) (hf : ∀ U, f (QuotientGroup.mk U) = unitaryFrame U) :
      letI := Subgroup.quotientChartedSpaceOfIsClosed (Unitary.model (Matrix ι ι ℂ)) hK
      Manifold.IsImmersion 𝓘(ℝ, Subgroup.QuotientModelSpace (Unitary.model (Matrix ι ι ℂ)) K)
        𝓘(ℝ, selfAdjoint (Matrix ι ι ℝ)) ∞ f := by
    subst hKx
    have hf' : f = MulAction.ofQuotientStabilizer (unitaryGroup ι ℂ) (horizontal ι) := by
      ext q
      induction q using QuotientGroup.induction_on with
      | H U => rw [hf, MulAction.ofQuotientStabilizer_mk, unitaryFrame_def]
    exact hf' ▸ isImmersion_ofQuotientStabilizer hK
  letI := Subgroup.quotientChartedSpaceOfIsClosed (Unitary.model (Matrix ι ι ℂ))
    (isClosed_realSubgroup ι)
  (quotientHomeomorph ι).diffeomorphOfImmersions
    (key _ _ stabilizer_horizontal _ quotientHomeomorph_mk) Manifold.IsImmersion.id
    (Function.id_comp _)

/-- The diffeomorphism `U(n) ⧸ O(n) ≃ ℒ ι` has `quotientHomeomorph ι` as its homeomorphism. -/
theorem toHomeomorph_quotientDiffeomorph :
    letI := Subgroup.quotientChartedSpaceOfIsClosed (Unitary.model (Matrix ι ι ℂ))
      (isClosed_realSubgroup ι)
    (quotientDiffeomorph ι).toHomeomorph = quotientHomeomorph ι :=
  letI := Subgroup.quotientChartedSpaceOfIsClosed (Unitary.model (Matrix ι ι ℂ))
    (isClosed_realSubgroup ι)
  Homeomorph.diffeomorphOfImmersions_toHomeomorph _ _ _ _

/-- The diffeomorphism `U(n) ⧸ O(n) ≃ ℒ ι` sends the coset of `U` to `unitaryFrame U`. -/
theorem quotientDiffeomorph_mk (U : unitaryGroup ι ℂ) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed (Unitary.model (Matrix ι ι ℂ))
      (isClosed_realSubgroup ι)
    quotientDiffeomorph ι (QuotientGroup.mk U) = unitaryFrame U :=
  letI := Subgroup.quotientChartedSpaceOfIsClosed (Unitary.model (Matrix ι ι ℂ))
    (isClosed_realSubgroup ι)
  (Homeomorph.diffeomorphOfImmersions_apply _ _ _ _ _).trans (quotientHomeomorph_mk U)

end LagrangianGrassmannian

end SymplecticGeometry

end
