/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.Stratification.CellLike
import TauCeti.Geometry.Manifold.Boundary.Model

/-!
# The boundary of a topological manifold with boundary

For a topological manifold with boundary `(Y, B)` of dimension `n` inside a space `X`
(`TauCeti.IsManifoldBoundaryPair`), the boundary `B` is itself a topological manifold of
dimension `n - 1` with empty boundary
(`TauCeti.IsManifoldBoundaryPair.boundary`). Near a point of `B`, a
boundary chart of `Y` reads `B` as the hyperplane `x₀ = 0` of the half-space; deleting the
coordinate `x₀` (`EuclideanHalfSpace.boundaryProj`) turns its restriction to `B` into a chart of
`B` with values in `ℝ^(n - 1)`. The restriction is `OpenPartialHomeomorph.subtypeCoord`.

A manifold with boundary is a `T₁` space (`TauCeti.IsManifoldBoundaryPair.t1Space`), since every
point has a chart into a `T₁` space; it need not be Hausdorff.

In a cell-like stratification this applies to the closed strata: the boundary `X^<u` of the
closed stratum of `u` is a manifold of dimension `dim u - 1` without boundary.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), Section 6.1][Pardon2016]
-/

public section

open Set Topology

namespace TauCeti

namespace IsManifoldBoundaryPair

variable {X : Type*} [TopologicalSpace X] {Y B : Set X} {n : ℤ}

/-- **The boundary of a manifold with boundary is a manifold without boundary.** If `Y` is an
`n`-dimensional topological manifold whose boundary is `B`, then `B` is an `(n - 1)`-dimensional
topological manifold whose boundary is empty. -/
theorem boundary (h : IsManifoldBoundaryPair Y B n) :
    IsManifoldBoundaryPair B ∅ (n - 1) := by
  refine isManifoldBoundaryPair_iff.2 ⟨empty_subset _, fun y hy ↦ Or.inl ?_⟩
  rcases (isManifoldBoundaryPair_iff.1 h).2 y (h.subset hy) with
    ⟨m, -, e, hye, heB⟩ | ⟨m, hm, e, hye, heB⟩
  · exact (heB _ hye hy).elim
  -- Restrict the boundary chart `e` to the points of `B`, read in the hyperplane `x₀ = 0`.
  have hne : Nonempty (Subtype.val ⁻¹' B : Set Y) := ⟨⟨⟨y, h.subset hy⟩, hy⟩⟩
  let c := e.subtypeCoord (Subtype.val ⁻¹' B) hne (EuclideanHalfSpace.boundaryParam m)
    (EuclideanHalfSpace.boundaryProj m)
    (fun {v} hv ↦ by
      rw [mem_preimage, heB _ (e.map_target hv), e.right_inv hv,
        EuclideanHalfSpace.boundaryParam_coe]
      simp)
    (fun {z} hz hzB ↦ by
      rw [EuclideanHalfSpace.boundaryProj_coe]
      exact EuclideanHalfSpace.boundaryParam_boundaryProj ((heB z hz).1 hzB))
    (fun v _ ↦ EuclideanHalfSpace.boundaryProj_boundaryParam v)
    EuclideanHalfSpace.continuous_boundaryParam
    EuclideanHalfSpace.continuous_boundaryProj.continuousOn
  -- The points of `B` are those of the subspace `Y` lying in `B`.
  let ψ := IsEmbedding.subtypeVal.homeomorphOfSubsetRange
    (f := (Subtype.val : Y → X)) (s := B) (by simpa using h.subset)
  have hψ : ψ.symm ⟨y, hy⟩ = ⟨⟨y, h.subset hy⟩, hy⟩ :=
    ψ.symm_apply_eq.2 (Subtype.ext (by simp [ψ]))
  refine ⟨m, by omega, ψ.symm.toOpenPartialHomeomorph.trans c, ?_, fun _ _ ↦ notMem_empty _⟩
  rw [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source, univ_inter,
    mem_preimage, Homeomorph.toOpenPartialHomeomorph_apply, hψ]
  rw [show c.source = Subtype.val ⁻¹' e.source from OpenPartialHomeomorph.subtypeCoord_source ..]
  exact hye

/-- **A manifold with boundary is a `T₁` space.** If `y` specializes to `z` in `Y`, then `y` lies
in the source of a chart at `z`, and the chart, continuous at `z` with values in a `T₁` space,
takes the same value at `y` and at `z`, so `y = z`. -/
theorem t1Space (h : IsManifoldBoundaryPair Y B n) : T1Space Y := by
  refine t1Space_iff_specializes_imp_eq.2 fun y z hyz ↦ ?_
  have key {F : Type} [TopologicalSpace F] [T1Space F] (e : OpenPartialHomeomorph Y F)
      (hz : z ∈ e.source) : y = z :=
    e.injOn (hyz.mem_open e.open_source hz) hz (hyz.map_of_continuousAt (e.continuousAt hz)).eq
  rcases (isManifoldBoundaryPair_iff.1 h).2 z z.property with
    ⟨m, -, e, hz, -⟩ | ⟨m, -, e, hz, -⟩
  · exact key e hz
  · exact key e hz

end IsManifoldBoundaryPair

end TauCeti

end
