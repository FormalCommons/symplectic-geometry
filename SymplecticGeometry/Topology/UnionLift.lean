/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.LocallyFinite
public import SymplecticGeometry.Data.Set.UnionLift

/-!
# Continuity of maps glued along a locally finite family of closed inducing maps

The map `Set.liftCoverRange e a hcover`, glued from maps `a i : X i → Z` along maps
`e i : X i → Y` whose ranges cover `Y` (`SymplecticGeometry/Data/Set/UnionLift`), is continuous
when each `e i` is inducing with closed range, the ranges form a locally finite family (for
instance a finite one), and each `a i` is continuous. The hypotheses are weaker than those of
Tau Ceti's `ContinuousMap.glueClosedEmbeddings`, which glues along two closed embeddings.

The proof is Mathlib's `LocallyFinite.continuous`, applied to the cover by the ranges, as in the
proof of Tau Ceti's `TopCat.exists_glue_of_isClosedEmbedding`.

## Main results

* `Set.continuous_liftCoverRange`: the glued map is continuous when the `e i` are inducing with
  closed ranges forming a locally finite family and the `a i` are continuous.
-/

public section

open Topology

namespace Set

variable {ι Y Z : Type*} {X : ι → Type*} {e : ∀ i, X i → Y} {a : ∀ i, X i → Z}

/-- **The glued map is continuous** when every `e i` is inducing with closed range, the ranges
form a locally finite family, and every `a i` is continuous. -/
theorem continuous_liftCoverRange [TopologicalSpace Y] [TopologicalSpace Z]
    [∀ i, TopologicalSpace (X i)] (hcover : ⋃ i, range (e i) = univ)
    (hae : ∀ i j x x', e i x = e j x' → a i x = a j x')
    (he : ∀ i, IsInducing (e i)) (hclosed : ∀ i, IsClosed (range (e i)))
    (hlf : LocallyFinite fun i ↦ range (e i)) (ha : ∀ i, Continuous (a i)) :
    Continuous (liftCoverRange e a hcover) := by
  refine hlf.continuous hcover hclosed fun i ↦ ?_
  rw [← image_univ, (he i).continuousOn_image_iff]
  exact ((continuous_congr (liftCoverRange_apply hcover hae i)).2 (ha i)).continuousOn

end Set
