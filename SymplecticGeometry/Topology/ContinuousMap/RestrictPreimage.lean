/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.LocalAtTarget

/-!
# Inclusions of preimages written with `↓∩`

For sets `s` and `t` of a topological space `X`, the set `s ↓∩ t` of points of `s` that lie in
`t` includes into `t`, and for `s ⊆ t` and a set `u` of `X`, the set `s ↓∩ u` includes into
`t ↓∩ u`. These inclusions are `ContinuousMap.restrictPreimage` of the inclusions
`ContinuousMap.subtypeVal s : C(s, X)` and `ContinuousMap.inclusion h : C(s, t)`. This file names
them with their sources written `s ↓∩ t` and `s ↓∩ u`, as other maps out of these sets are
written, rather than as the preimages that `ContinuousMap.restrictPreimage` gives them: the two
types agree only once the coercion of the continuous map to a function is unfolded, so maps
written over one could not be composed and rewritten together with maps written over the other.

## Main definitions

* `ContinuousMap.preimageValInclusion s t : C(s ↓∩ t, t)`;
* `ContinuousMap.preimageValInclusionOfSubset h u : C(s ↓∩ u, t ↓∩ u)` for `h : s ⊆ t`.

## Main results

* `ContinuousMap.coe_preimageValInclusion_apply` and
  `ContinuousMap.coe_coe_preimageValInclusionOfSubset_apply`: both inclusions keep the underlying
  point of `X`.
* `ContinuousMap.isEmbedding_preimageValInclusion` and
  `ContinuousMap.isEmbedding_preimageValInclusionOfSubset`: both inclusions are embeddings.
* `ContinuousMap.subtypeVal_comp_preimageValInclusion` and
  `ContinuousMap.subtypeVal_comp_preimageValInclusionOfSubset`: the squares that they make with
  the inclusions of subsets, with their forms `TopCat.ofHom_preimageValInclusion_comp_subtypeVal`
  and `TopCat.ofHom_preimageValInclusionOfSubset_comp_subtypeVal` in `TopCat`. They are the
  squares of Tau Ceti's `ContinuousMap.comp_subtypeVal_eq_subtypeVal_comp_restrictPreimage`, read
  with the sources written with `↓∩`.
-/

public section

open Set.Notation Topology

namespace ContinuousMap

variable {X : Type*} [TopologicalSpace X]

/-- The inclusion `s ↓∩ t → t` of the points of `s` that lie in `t`: the restriction
`ContinuousMap.restrictPreimage` of the inclusion `s → X` to `t`, with its source written
`s ↓∩ t`. -/
abbrev preimageValInclusion (s t : Set X) : C(s ↓∩ t, t) :=
  (subtypeVal s).restrictPreimage t

/-- The function underlying `preimageValInclusion s t` is `Set.restrictPreimage` of
`Subtype.val : s → X` to `t`. -/
theorem coe_preimageValInclusion (s t : Set X) :
    ⇑(preimageValInclusion s t) = t.restrictPreimage ((↑) : s → X) :=
  (rfl)

/-- `preimageValInclusion s t` keeps the underlying point of `X`. -/
@[simp]
theorem coe_preimageValInclusion_apply (s t : Set X) (x : s ↓∩ t) :
    (preimageValInclusion s t x : X) = x :=
  (rfl)

/-- `preimageValInclusion s t` is an embedding of `s ↓∩ t` into `t`. -/
theorem isEmbedding_preimageValInclusion (s t : Set X) :
    IsEmbedding (preimageValInclusion s t) :=
  IsEmbedding.subtypeVal.restrictPreimage t

/-- The square of inclusions of `s ↓∩ t` into `X`: through `t` and through `s`. -/
theorem subtypeVal_comp_preimageValInclusion (s t : Set X) :
    (subtypeVal t).comp (preimageValInclusion s t) = (subtypeVal s).comp (subtypeVal (s ↓∩ t)) :=
  (rfl)

/-- The inclusion `s ↓∩ u → t ↓∩ u` of the points of `s` and of `t ⊇ s` that lie in `u`: the
restriction `ContinuousMap.restrictPreimage` of the inclusion `s → t` to `t ↓∩ u`, with its source
written `s ↓∩ u`. -/
abbrev preimageValInclusionOfSubset {s t : Set X} (h : s ⊆ t) (u : Set X) :
    C(s ↓∩ u, t ↓∩ u) :=
  (inclusion h).restrictPreimage (t ↓∩ u)

/-- The function underlying `preimageValInclusionOfSubset h u` is `Set.restrictPreimage` of
`Set.inclusion h` to `t ↓∩ u`. -/
theorem coe_preimageValInclusionOfSubset {s t : Set X} (h : s ⊆ t) (u : Set X) :
    ⇑(preimageValInclusionOfSubset h u) = (t ↓∩ u).restrictPreimage (Set.inclusion h) :=
  (rfl)

/-- `preimageValInclusionOfSubset h u` keeps the underlying point of `X`. -/
@[simp]
theorem coe_coe_preimageValInclusionOfSubset_apply {s t : Set X} (h : s ⊆ t) (u : Set X)
    (x : s ↓∩ u) : ((preimageValInclusionOfSubset h u x : t) : X) = x :=
  (rfl)

/-- `preimageValInclusionOfSubset h u` is an embedding of `s ↓∩ u` into `t ↓∩ u`. -/
theorem isEmbedding_preimageValInclusionOfSubset {s t : Set X} (h : s ⊆ t) (u : Set X) :
    IsEmbedding (preimageValInclusionOfSubset h u) :=
  (IsEmbedding.inclusion h).restrictPreimage (t ↓∩ u)

/-- The square of inclusions of `s ↓∩ u` into `t`: through `t ↓∩ u` and through `s`. -/
theorem subtypeVal_comp_preimageValInclusionOfSubset {s t : Set X} (h : s ⊆ t) (u : Set X) :
    (subtypeVal (t ↓∩ u)).comp (preimageValInclusionOfSubset h u) =
      (inclusion h).comp (subtypeVal (s ↓∩ u)) :=
  (rfl)

end ContinuousMap

namespace TopCat

open CategoryTheory ContinuousMap

variable {X : Type*} [TopologicalSpace X]

/-- The square of inclusions of `s ↓∩ t` into `X`, in `TopCat`: through `t` and through `s`. -/
theorem ofHom_preimageValInclusion_comp_subtypeVal (s t : Set X) :
    ofHom (preimageValInclusion s t) ≫ ofHom (subtypeVal t) =
      ofHom (subtypeVal (s ↓∩ t)) ≫ ofHom (subtypeVal s) :=
  (rfl)

/-- The square of inclusions of `s ↓∩ u` into `t`, in `TopCat`: through `t ↓∩ u` and through
`s`. -/
theorem ofHom_preimageValInclusionOfSubset_comp_subtypeVal {s t : Set X} (h : s ⊆ t)
    (u : Set X) :
    ofHom (preimageValInclusionOfSubset h u) ≫ ofHom (subtypeVal (t ↓∩ u)) =
      ofHom (subtypeVal (s ↓∩ u)) ≫ ofHom (inclusion h) :=
  (rfl)

end TopCat

end
