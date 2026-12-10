/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.LinearAlgebra.Symplectic.Lagrangian.Stratum
public import SymplecticGeometry.Topology.Grassmannian.Lagrangian.Basic
import SymplecticGeometry.Topology.Grassmannian.Lagrangian.Quotient
import Mathlib.Analysis.Convex.PathConnected

/-!
# Lagrangians meeting `{y = 0}` in a fixed coordinate subspace

In the Lagrangian Grassmannian `ℒ ι` of the standard model `(StdSpace ι, ω₀)`, with the topology
of orthogonal projections, this file shows that for each finite set `s` of indices, the
Lagrangians `Λ` with `Λ ∩ {y = 0} = E s = span {eᵢ | i ∈ s}` form a path-connected set. These
sets lie in the strata `Σ_k(V) = {Λ | dim (Λ ∩ V) = k}` of [RobbinSalamon1993], §4, for
`V = {y = 0}` and `k` the size of `s`; this is a step towards the connectedness of the strata.

## Main results

* `SymplecticGeometry.LagrangianGrassmannian.continuous_graphYOn`: the Lagrangian
  `graphYOn s S` depends continuously on the symmetric matrix `S`.
* `SymplecticGeometry.LagrangianGrassmannian.isPathConnected_setOf_inf_horizontal_eq`: the
  Lagrangians that meet `{y = 0}` in `StdSpace.horizontalOn s` form a nonempty path-connected
  set.

The proof writes that set as the image of the vector space of symmetric matrices under
`S ↦ graphYOn s S` (`LagrangianGrassmannian.range_graphYOn`), which is continuous since it is
the Lagrangian spanned by a frame that depends continuously on `S`
(`LagrangianGrassmannian.continuous_ofFrame`).

## References

* [J. Robbin, D. Salamon, *The Maslov index for paths*][RobbinSalamon1993], §4.
-/

public section

namespace SymplecticGeometry

open Matrix TauCeti StdSpace

variable {ι : Type*} [Fintype ι]

local notation "ℒ" ι => LagrangianGrassmannian (stdForm ι)

namespace LagrangianGrassmannian

/-- The Lagrangian `graphYOn s S` depends continuously on the symmetric matrix `S`. -/
@[continuity, fun_prop]
theorem continuous_graphYOn (s : Finset ι) :
    Continuous (graphYOn s : selfAdjoint (Matrix ι ι ℝ) → ℒ ι) := by
  classical
  rw [show (graphYOn s : selfAdjoint (Matrix ι ι ℝ) → ℒ ι) = _ from funext (graphYOn_eq_ofFrame s)]
  refine continuous_ofFrame ?_ continuous_const _
  simp only [graphYOnFrameX_def]
  exact continuous_const.add ((continuous_const.matrix_mul continuous_subtypeVal).matrix_mul
    continuous_const)

/-- **Lagrangians with a fixed intersection with `{y = 0}`.** For every finite set `s` of indices,
the Lagrangian subspaces `Λ` with `Λ ∩ {y = 0} = span {eᵢ | i ∈ s}` form a nonempty
path-connected subset of the Lagrangian Grassmannian. -/
theorem isPathConnected_setOf_inf_horizontal_eq (s : Finset ι) :
    IsPathConnected
      {Λ : ℒ ι | (Λ : Submodule ℝ (StdSpace ι)) ⊓ horizontal ι = horizontalOn s} := by
  have : PathConnectedSpace (selfAdjoint (Matrix ι ι ℝ)) := isPathConnected_iff_pathConnectedSpace.1
    (selfAdjoint.submodule ℝ (Matrix ι ι ℝ)).isPathConnected
  rw [← range_graphYOn]
  exact isPathConnected_range (continuous_graphYOn s)

end LagrangianGrassmannian

end SymplecticGeometry

end
