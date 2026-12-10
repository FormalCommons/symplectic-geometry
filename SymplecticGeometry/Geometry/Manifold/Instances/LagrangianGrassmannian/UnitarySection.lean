/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Instances.LagrangianGrassmannian
public import TauCeti.Geometry.Manifold.Instances.Unitary
import SymplecticGeometry.Analysis.Matrix.RealOrthonormalize

/-!
# Smooth local sections of the unitary frame map

The unitary frame map `U ↦ U • {y = 0}` from the unitary group onto the Lagrangian Grassmannian
`ℒ ι` has a smooth section over the domain of each chart of `ℒ ι`. For a real symmetric matrix
`S`, the unitary matrix `graphYUnitary S` is the real orthonormalization `M Re (Mᴴ M) ^ (-1/2)`
of the complex frame `M = S + i` of the Lagrangian frame `fromRows S 1`, and it frames the chart
point `{(S y, y)}`. It depends smoothly on `S`, since `Re (Mᴴ M)` is positive definite and real
powers of positive definite matrices are smooth. Translating by the unitary matrix
`chartUnitary Λ` gives a smooth map from the model space to the unitary group whose composite
with the unitary frame map is the inverse of the chart at `Λ`.

The unitary group carries Tau Ceti's Lie group structure on `unitary (Matrix ι ι ℂ)`
(`TauCeti/Geometry/Manifold/Instances/Unitary.lean`), for the `ℓ²` operator norm on matrices,
seen as a normed `ℝ`-algebra through `Matrix.l2OpNormedAlgebraReal`.

## Main definitions and results

* `SymplecticGeometry.LagrangianGrassmannian.graphYUnitary`: the unitary frame of the chart
  point `graphY S` obtained by orthonormalizing the frame `fromRows S 1`.
* `SymplecticGeometry.LagrangianGrassmannian.contMDiff_graphYUnitary`: it is smooth in `S`.
* `SymplecticGeometry.LagrangianGrassmannian.contMDiff_chartUnitary_mul_graphYUnitary` and
  `SymplecticGeometry.LagrangianGrassmannian.unitaryFrame_chartUnitary_mul_graphYUnitary`: the
  map `S ↦ chartUnitary Λ * graphYUnitary S` is smooth, and its unitary frame is the inverse of
  the chart at `Λ`.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §2.3.
-/

public section

namespace SymplecticGeometry

open Matrix TauCeti
open scoped Manifold ContDiff Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "ℒ" ι => LagrangianGrassmannian (stdForm ι)

namespace LagrangianGrassmannian

attribute [local instance] Matrix.l2OpNormedAlgebraReal

/-- The unitary frame of the chart point `graphY S = {(S y, y)}`: the unitary matrix
`unitaryOfFrame` of the Lagrangian frame `fromRows S 1`, that is, the real orthonormalization of
the complex frame `S + i`. -/
noncomputable def graphYUnitary (S : selfAdjoint (Matrix ι ι ℝ)) : unitaryGroup ι ℂ :=
  unitaryOfFrame (isLagrangian_range_fromRows_one (isHermitian_iff_isSymm.1 S.property))

theorem graphYUnitary_def (S : selfAdjoint (Matrix ι ι ℝ)) :
    graphYUnitary S =
      unitaryOfFrame (isLagrangian_range_fromRows_one (isHermitian_iff_isSymm.1 S.property)) :=
  (rfl)

/-- The unitary matrix `graphYUnitary S` frames the chart point `graphY S`. -/
@[simp]
theorem unitaryFrame_graphYUnitary (S : selfAdjoint (Matrix ι ι ℝ)) :
    unitaryFrame (graphYUnitary S) = graphY S :=
  (graphY_eq_unitaryFrame S).symm

/-- The unitary frame `graphYUnitary S` of the chart point `graphY S` depends smoothly on the
real symmetric matrix `S`. -/
theorem contMDiff_graphYUnitary :
    ContMDiff 𝓘(ℝ, selfAdjoint (Matrix ι ι ℝ)) (Unitary.model (Matrix ι ι ℂ)) ∞
      (graphYUnitary (ι := ι)) := by
  let ofReal : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℂ :=
    LinearMap.toContinuousLinearMap Complex.ofRealAm.toLinearMap.mapMatrix
  have hF : ContDiff ℝ ∞ fun S : selfAdjoint (Matrix ι ι ℝ) ↦
      (S : Matrix ι ι ℝ).map Complex.ofReal + Complex.I • (1 : Matrix ι ι ℝ).map Complex.ofReal :=
    (ofReal.contDiff.comp (selfAdjoint.contDiff_subtype_val ℝ)).add contDiff_const
  have hG : ContMDiff 𝓘(ℝ, selfAdjoint (Matrix ι ι ℝ)) 𝓘(ℝ, Matrix ι ι ℂ) ∞
      fun S : selfAdjoint (Matrix ι ι ℝ) ↦ GeneralLinearGroup.mkOfDetNeZero _
        (det_ne_zero_of_isLagrangian_range_fromRows
          (isLagrangian_range_fromRows_one (isHermitian_iff_isSymm.1 S.property))) :=
    ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val <|
      hF.contMDiff.congr fun S ↦ GeneralLinearGroup.val_mkOfDetNeZero _ _
  exact Unitary.contMDiff_iff.2 <|
    (GeneralLinearGroup.contMDiff_coe_realOrthonormalize.comp hG).congr fun S ↦ by
      rw [graphYUnitary_def, coe_unitaryOfFrame, Function.comp_apply]

/-- **Smooth local sections of the unitary frame map.** For each `Λ : ℒ ι`, the map
`S ↦ chartUnitary Λ * graphYUnitary S` from the model space to the unitary group is smooth.
Its unitary frame is the inverse of the chart at `Λ`
(`unitaryFrame_chartUnitary_mul_graphYUnitary`). -/
theorem contMDiff_chartUnitary_mul_graphYUnitary (Λ : ℒ ι) :
    ContMDiff 𝓘(ℝ, selfAdjoint (Matrix ι ι ℝ)) (Unitary.model (Matrix ι ι ℂ)) ∞
      fun S ↦ chartUnitary Λ * graphYUnitary S :=
  contMDiff_const.mul contMDiff_graphYUnitary

/-- The unitary frame of `chartUnitary Λ * graphYUnitary S` is the inverse of the chart at `Λ`
applied to `S`: the map `S ↦ chartUnitary Λ * graphYUnitary S` is a section of the unitary frame
map over the domain of that chart. -/
theorem unitaryFrame_chartUnitary_mul_graphYUnitary (Λ : ℒ ι) (S : selfAdjoint (Matrix ι ι ℝ)) :
    unitaryFrame (chartUnitary Λ * graphYUnitary S) =
      (chartAt (selfAdjoint (Matrix ι ι ℝ)) Λ).symm S := by
  rw [unitaryFrame_mul, unitaryFrame_graphYUnitary, chartAt_symm_apply]

end LagrangianGrassmannian

end SymplecticGeometry

end
