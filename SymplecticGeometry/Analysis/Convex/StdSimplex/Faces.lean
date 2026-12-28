/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Convex.StdSimplex.Faces

/-!
# Faces of the standard simplex by coordinate sums

Tau Ceti's `TauCeti/Analysis/Convex/StdSimplex/Faces.lean` describes the face of the standard
simplex on a finite type `ι` spanned by a set of vertices `V`, the convex hull of the coordinate
vertices `Pi.single i 1` with `i ∈ V`, as the points of the simplex whose coordinates vanish off
`V` (`TauCeti.mem_convexHull_pi_single_iff`). This file restates that description for a finite set
`V` with the sum of the coordinates taken over `V` only.

## Main results

* `SymplecticGeometry.mem_convexHull_pi_single_iff_sum`: the face spanned by a finite set of
  vertices `V` consists of the nonnegative vectors that vanish off `V` and whose coordinates in `V`
  sum to one.
-/

public section

open Convexity TauCeti

namespace SymplecticGeometry

variable {R ι : Type*} [Semifield R] [LinearOrder R] [IsStrictOrderedRing R] [Finite ι]
  [DecidableEq ι]

/-- The face of the standard simplex spanned by a finite set of vertices `V`, the convex hull of
the coordinate vertices `Pi.single i 1` with `i ∈ V`, consists of the vectors with nonnegative
coordinates that vanish off `V` and whose coordinates in `V` sum to one. -/
theorem mem_convexHull_pi_single_iff_sum {V : Finset ι} {x : ι → R} :
    x ∈ convexHull R ((fun i : ι => Pi.single i (1 : R)) '' (V : Set ι)) ↔
      (∀ i, 0 ≤ x i) ∧ (∀ i ∉ V, x i = 0) ∧ ∑ i ∈ V, x i = 1 := by
  have := Fintype.ofFinite ι
  rw [mem_convexHull_pi_single_iff, StdSimplex.mem_range_toFun_comp_weights_iff]
  simp only [Finset.mem_coe]
  have hsum (hV : ∀ i ∉ V, x i = 0) : ∑ i ∈ V, x i = ∑ i, x i :=
    Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hV i hi
  exact ⟨fun ⟨⟨h0, h1⟩, hV⟩ => ⟨h0, hV, (hsum hV).trans h1⟩,
    fun ⟨h0, hV, h1⟩ => ⟨⟨h0, (hsum hV).symm.trans h1⟩, hV⟩⟩

end SymplecticGeometry

end
