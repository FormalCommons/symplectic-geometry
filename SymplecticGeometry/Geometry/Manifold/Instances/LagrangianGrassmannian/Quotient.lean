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
import SymplecticGeometry.Geometry.Manifold.Instances.LagrangianGrassmannian.UnitarySection
import TauCeti.Geometry.Manifold.Submersion.Basic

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

The map is smooth because its composite with the projection `U(n) → U(n) ⧸ O(n)`, a surjective
smooth submersion (`Subgroup.isSubmersion_quotientMk`), is the smooth unitary frame map
(`contMDiff_unitaryFrame`). Its inverse is smooth because, on the domain of the chart of `ℒ ι`
at `Λ`, it is the chart followed by the smooth local section
`S ↦ chartUnitary Λ * graphYUnitary S` of the unitary frame map and by the projection.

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
  letI := Subgroup.quotientChartedSpaceOfIsClosed (Unitary.model (Matrix ι ι ℂ))
    (isClosed_realSubgroup ι)
  have hq := Subgroup.isSubmersion_quotientMk (I := Unitary.model (Matrix ι ι ℂ))
    (isClosed_realSubgroup ι)
  { toEquiv := (quotientHomeomorph ι).toEquiv
    contMDiff_toFun := (hq.contMDiff_comp_iff QuotientGroup.mk_surjective le_rfl).1 <|
      contMDiff_unitaryFrame.congr fun U ↦ quotientHomeomorph_mk U
    contMDiff_invFun := fun Λ ↦ by
      -- On the chart at `Λ`, the inverse is the chart followed by a smooth local section of the
      -- unitary frame map and by the projection.
      let c := chartAt (selfAdjoint (Matrix ι ι ℝ)) Λ
      have hs : ContMDiffOn 𝓘(ℝ, selfAdjoint (Matrix ι ι ℝ))
          𝓘(ℝ, Subgroup.QuotientModelSpace (Unitary.model (Matrix ι ι ℂ)) (realSubgroup ι)) ∞
          (fun Λ' ↦ (QuotientGroup.mk (chartUnitary Λ * graphYUnitary (c Λ')) :
            unitaryGroup ι ℂ ⧸ realSubgroup ι)) c.source :=
        (hq.contMDiff.comp (contMDiff_chartUnitary_mul_graphYUnitary Λ)).comp_contMDiffOn
          contMDiffOn_chart
      have hΛ := c.open_source.mem_nhds (mem_chart_source _ Λ)
      refine (hs.contMDiffAt hΛ).congr_of_eventuallyEq ?_
      filter_upwards [hΛ] with Λ' hΛ'
      rw [Equiv.symm_apply_eq, Homeomorph.coe_toEquiv, quotientHomeomorph_mk,
        unitaryFrame_chartUnitary_mul_graphYUnitary, c.left_inv hΛ'] }

/-- The diffeomorphism `U(n) ⧸ O(n) ≃ ℒ ι` has `quotientHomeomorph ι` as its homeomorphism. -/
theorem toHomeomorph_quotientDiffeomorph :
    letI := Subgroup.quotientChartedSpaceOfIsClosed (Unitary.model (Matrix ι ι ℂ))
      (isClosed_realSubgroup ι)
    (quotientDiffeomorph ι).toHomeomorph = quotientHomeomorph ι :=
  (rfl)

/-- The diffeomorphism `U(n) ⧸ O(n) ≃ ℒ ι` sends the coset of `U` to `unitaryFrame U`. -/
theorem quotientDiffeomorph_mk (U : unitaryGroup ι ℂ) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed (Unitary.model (Matrix ι ι ℂ))
      (isClosed_realSubgroup ι)
    quotientDiffeomorph ι (QuotientGroup.mk U) = unitaryFrame U :=
  quotientHomeomorph_mk U

end LagrangianGrassmannian

end SymplecticGeometry

end
