/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.ChainComplex
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Basic

/-!
# The boundary of an ordered simplicial chain, indexed by vertices

Supplementary API for Tau Ceti's ordered simplicial chain complex
(`TauCeti.AlgebraicTopology.SimplicialComplex.ChainComplex`). Tau Ceti's
`TauCeti.OrderedSimplicialChain.boundary_single` writes the boundary of a multiple of a cell as a
sum over the positions `j : Fin (n + 2)` of its vertices, with the sign `(-1) ^ j`. This file
writes the same sum over the vertices themselves, so that it can be compared with sums over finite
sets of vertices.

## Main results

* `TauCeti.OrderedSimplicialChain.boundary_single_eq_sum_vertices`: for any ring of coefficients,
  the boundary of a multiple of a cell is a sum over its vertices `v`, of the face without `v`
  with the sign `(-1) ^ k`, where `k` is the number of vertices below `v`. It is Tau Ceti's
  `TauCeti.OrderedSimplicialChain.boundary_single` reindexed along `Finset.orderIsoOfFin`.
-/

public section

namespace TauCeti.OrderedSimplicialChain

open _root_.AbstractSimplicialComplex Finset

variable {α : Type*} [LinearOrder α] {K : _root_.AbstractSimplicialComplex α} {R : Type*} [Ring R]
  {n : ℕ}

/-- The boundary of a multiple of a cell `c` as a sum over its vertices: the vertex `v` contributes
the face of `c` without `v` (`RealizationCell.face_val_orderIsoOfFin_symm`), with the sign
`(-1) ^ k` for the number `k` of vertices of `c` below `v`. This is Tau Ceti's `boundary_single`
reindexed by the vertices of `c` in increasing order. -/
theorem boundary_single_eq_sum_vertices (c : RealizationCell K (n + 1)) (r : R) :
    boundary R n (Finsupp.single c r) =
      ∑ v : c.val.val, (-1 : R) ^ #{w ∈ c.val.val | w < v.val} •
        Finsupp.single (c.face ((c.val.val.orderIsoOfFin c.property).symm v)) r := by
  rw [boundary_single]
  refine Fintype.sum_equiv (c.val.val.orderIsoOfFin c.property).toEquiv _ _ fun j ↦ ?_
  rw [OrderIso.coe_toEquiv, OrderIso.symm_apply_apply, Finset.coe_orderIsoOfFin_apply,
    ← RealizationCell.coe_vertexEmbedding, RealizationCell.card_filter_lt_vertexEmbedding]

end TauCeti.OrderedSimplicialChain

end
