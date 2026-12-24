/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Set.Lattice.Bounded

/-!
# Gluing maps along a family of maps whose ranges cover

Let `e i : X i → Y` be a family of maps whose ranges cover `Y`, and let `a i : X i → Z` be maps
that agree wherever two of the `e i` meet: `e i x = e j x'` implies `a i x = a j x'`. They glue to
a map `Set.liftCoverRange e a hcover : Y → Z` that reads as `a i` along `e i`. It is the only such
map, since a map on `Y` is determined by its values along the `e i`
(`Set.eq_of_iUnion_range_eq_univ`). Its continuity is in `SymplecticGeometry/Topology/UnionLift`.

Mathlib's `Set.liftCover` in `Mathlib/Data/Set/UnionLift.lean` glues maps on the members of a
cover of `Y` by subsets; here the pieces are the ranges of arbitrary maps, which need not be
injective.

This extends Tau Ceti's `ContinuousMap.glueClosedEmbeddings`, which glues along two closed
embeddings: the evaluation lemma `Set.liftCoverRange_apply`, the uniqueness `Set.eq_liftCoverRange`
and the extensionality `Set.eq_of_iUnion_range_eq_univ` adapt its
`glueClosedEmbeddings_apply_left`, `eq_glueClosedEmbeddings` and `ext_of_range_union_range`. The
glued function is defined by choosing, at each point, a piece through which it passes, as in the
proof of Tau Ceti's `TopCat.exists_glue_of_isClosedEmbedding`.

## Main definitions

* `Set.liftCoverRange`: the map glued from the maps `a i` along the maps `e i`.

## Main results

* `Set.liftCoverRange_apply`: the glued map reads as `a i` along `e i`.
* `Set.eq_of_iUnion_range_eq_univ`: maps that agree along every `e i` are equal.
* `Set.eq_liftCoverRange`: the glued map is the only map that reads as every `a i` along `e i`.
-/

public section

namespace Set

variable {ι Y Z : Type*} {X : ι → Type*} {e : ∀ i, X i → Y}

/-- **Maps on a space covered by the ranges of maps `e i` are equal** when they agree along every
`e i`. -/
theorem eq_of_iUnion_range_eq_univ (hcover : ⋃ i, range (e i) = univ) {u v : Y → Z}
    (h : ∀ i x, u (e i x) = v (e i x)) : u = v := by
  funext y
  obtain ⟨i, x, rfl⟩ := mem_iUnion.1 (hcover.symm ▸ mem_univ y : y ∈ ⋃ i, range (e i))
  exact h i x

/-- **The map glued from maps `a i : X i → Z` along maps `e i : X i → Y` whose ranges cover
`Y`.** At a point `y`, it is the value of some `a i` at some `x` with `e i x = y`. When the `a i`
agree wherever two of the `e i` meet, it reads as `a i` along `e i` (`Set.liftCoverRange_apply`).
-/
noncomputable def liftCoverRange (e : ∀ i, X i → Y) (a : ∀ i, X i → Z)
    (hcover : ⋃ i, range (e i) = univ) (y : Y) : Z :=
  have h := iUnion_eq_univ_iff.1 hcover y
  a h.choose h.choose_spec.choose

variable {a : ∀ i, X i → Z} (hcover : ⋃ i, range (e i) = univ)

/-- **The glued map reads as `a i` along `e i`**, when the maps `a i` agree wherever two of the
maps `e i` meet. -/
theorem liftCoverRange_apply (hae : ∀ i j x x', e i x = e j x' → a i x = a j x') (i : ι)
    (x : X i) : liftCoverRange e a hcover (e i x) = a i x :=
  have h := iUnion_eq_univ_iff.1 hcover (e i x)
  hae _ _ _ _ h.choose_spec.choose_spec

/-- **The glued map is the only map that reads as every `a i` along `e i`**, when the maps `a i`
agree wherever two of the maps `e i` meet. -/
theorem eq_liftCoverRange (hae : ∀ i j x x', e i x = e j x' → a i x = a j x') {u : Y → Z}
    (hu : ∀ i x, u (e i x) = a i x) : u = liftCoverRange e a hcover :=
  eq_of_iUnion_range_eq_univ hcover fun i x ↦ by rw [hu, liftCoverRange_apply hcover hae]

end Set
