/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Topology.Homotopy.Basic
import TauCeti.Geometry.Manifold.Boundary.FundamentalGroupoid

/-!
# Pushing a compact manifold with boundary into its interior

Let `M` be a compact Hausdorff charted space over a finite-dimensional real model `I`. Tau Ceti
gives a map `g : M → M` homotopic to the identity whose image lies in the interior of `M`
(`ModelWithCorners.exists_homotopyRel_id_mapsTo_interior`, applied to the compact set `M` and the
empty set). This file records what that gives: the image `K` of `g` is a compact subset of the
interior, and the rest of the interior is an open set disjoint from `K`, nonempty when the boundary
is, since the boundary lies outside the closed set `K` and the interior is dense
(`ModelWithCorners.exists_homotopy_push`).

## Main results

* `ModelWithCorners.exists_homotopy_push`: a compact Hausdorff manifold with boundary is pushed,
  by a map homotopic to the identity, into a compact subset of its interior that misses a
  nonempty open subset of the interior when the boundary is not empty.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.3, proof of Theorem 3.43.
-/

public section

namespace ModelWithCorners

open Set

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]

variable (M) in
/-- **Pushing a compact manifold with boundary into its interior.** Let `M` be a compact Hausdorff
charted space over a finite-dimensional real model `I`. There are a compact subset `K` of the
interior of `M`, an open subset `U` of the interior, disjoint from `K` and nonempty when the
boundary is, and a map `g : M → M` homotopic to the identity with image in `K`. -/
theorem exists_homotopy_push [CompactSpace M] [T2Space M] :
    ∃ (K U : Set M) (g : C(M, M)), IsCompact K ∧ K ⊆ I.interior M ∧ IsOpen U ∧
      U ⊆ I.interior M ∧ Disjoint U K ∧ ((I.boundary M).Nonempty → U.Nonempty) ∧
      range g ⊆ K ∧ (ContinuousMap.id M).Homotopic g := by
  obtain ⟨g, F, -, hg⟩ :=
    I.exists_homotopyRel_id_mapsTo_interior (M := M) isCompact_univ isClosed_empty (empty_subset _)
  have hK : IsCompact (range g) := isCompact_range g.continuous
  have hKI : range g ⊆ I.interior M := range_subset_iff.2 fun x ↦ hg (mem_univ x)
  refine ⟨range g, I.interior M \ range g, g, hK, hKI,
    (I.isOpen_interior_of_finiteDimensional M).sdiff hK.isClosed, sdiff_subset,
    disjoint_sdiff_left, ?_, subset_rfl, ⟨F.toHomotopy⟩⟩
  rintro ⟨b, hb⟩
  -- The boundary point `b` lies outside `range g`, an open set that the dense interior meets.
  have hbK : b ∈ (range g)ᶜ := fun h ↦ by
    rw [← I.compl_interior] at hb
    exact hb (hKI h)
  obtain ⟨y, hyK, hyI⟩ :=
    I.dense_interior_of_finiteDimensional.inter_open_nonempty _ hK.isClosed.isOpen_compl ⟨b, hbK⟩
  exact ⟨y, hyI, hyK⟩

end ModelWithCorners

end
