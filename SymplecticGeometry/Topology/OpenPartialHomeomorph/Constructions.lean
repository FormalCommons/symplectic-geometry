/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# The disjoint union of two open partial homeomorphisms

API for Mathlib's `OpenPartialHomeomorph.disjointUnion`, which glues two open partial
homeomorphisms `e`, `e'` with disjoint sources and disjoint targets into one with source
`e.source ∪ e'.source` and target `e.target ∪ e'.target`. Mathlib gives this API only for the
underlying `PartialEquiv.disjointUnion`.

## Main results

* `OpenPartialHomeomorph.disjointUnion_toPartialEquiv`: the underlying partial equivalence is
  `PartialEquiv.disjointUnion`; the other lemmas are derived from it and the API of
  `PartialEquiv.disjointUnion`.
* `OpenPartialHomeomorph.disjointUnion_source`, `_target`: its source and target.
* `OpenPartialHomeomorph.coe_disjointUnion`, `coe_disjointUnion_symm`: the map and its inverse
  are `Set.piecewise` of those of `e` and `e'`.
* `OpenPartialHomeomorph.disjointUnion_apply_of_mem_left`, `_right`,
  `OpenPartialHomeomorph.disjointUnion_symm_apply_of_mem_left`, `_right`: the map agrees with `e`
  on the source of `e` and with `e'` on that of `e'`, and its inverse with the inverse of `e` on
  the target of `e` and with that of `e'` on the target of `e'`.
-/

public section

open Set

namespace OpenPartialHomeomorph

section disjointUnion

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e e' : OpenPartialHomeomorph X Y)
  [∀ x, Decidable (x ∈ e.source)] [∀ y, Decidable (y ∈ e.target)]
  (Hs : Disjoint e.source e'.source) (Ht : Disjoint e.target e'.target)

/-- The partial equivalence underlying the disjoint union of two open partial homeomorphisms is
the disjoint union of their partial equivalences. -/
@[simp]
theorem disjointUnion_toPartialEquiv :
    (e.disjointUnion e' Hs Ht).toPartialEquiv =
      e.toPartialEquiv.disjointUnion e'.toPartialEquiv Hs Ht :=
  (rfl)

theorem disjointUnion_source : (e.disjointUnion e' Hs Ht).source = e.source ∪ e'.source := by
  rw [disjointUnion_toPartialEquiv, PartialEquiv.disjointUnion_source]

theorem disjointUnion_target : (e.disjointUnion e' Hs Ht).target = e.target ∪ e'.target := by
  rw [disjointUnion_toPartialEquiv, PartialEquiv.disjointUnion_target]

/-- The disjoint union of `e` and `e'` is `e` on the source of `e` and `e'` elsewhere. -/
@[simp]
theorem coe_disjointUnion : ⇑(e.disjointUnion e' Hs Ht) = e.source.piecewise e e' := by
  rw [← coe_toPartialEquiv, disjointUnion_toPartialEquiv, PartialEquiv.disjointUnion_apply,
    coe_toPartialEquiv, coe_toPartialEquiv]

/-- The inverse of the disjoint union of `e` and `e'` is the inverse of `e` on the target of `e`
and that of `e'` elsewhere. -/
@[simp]
theorem coe_disjointUnion_symm :
    ⇑(e.disjointUnion e' Hs Ht).symm = e.target.piecewise e.symm e'.symm := by
  rw [← coe_toPartialEquiv_symm, disjointUnion_toPartialEquiv,
    PartialEquiv.disjointUnion_symm_apply, coe_toPartialEquiv_symm, coe_toPartialEquiv_symm]

/-- On the source of `e`, the disjoint union of `e` and `e'` is `e`. -/
theorem disjointUnion_apply_of_mem_left {x : X} (hx : x ∈ e.source) :
    e.disjointUnion e' Hs Ht x = e x := by
  rw [coe_disjointUnion, piecewise_eq_of_mem _ _ _ hx]

/-- On the source of `e'`, the disjoint union of `e` and `e'` is `e'`. -/
theorem disjointUnion_apply_of_mem_right {x : X} (hx : x ∈ e'.source) :
    e.disjointUnion e' Hs Ht x = e' x := by
  rw [coe_disjointUnion, piecewise_eq_of_notMem _ _ _ (disjoint_right.1 Hs hx)]

/-- On the target of `e`, the inverse of the disjoint union of `e` and `e'` is the inverse
of `e`. -/
theorem disjointUnion_symm_apply_of_mem_left {y : Y} (hy : y ∈ e.target) :
    (e.disjointUnion e' Hs Ht).symm y = e.symm y := by
  rw [coe_disjointUnion_symm, piecewise_eq_of_mem _ _ _ hy]

/-- On the target of `e'`, the inverse of the disjoint union of `e` and `e'` is the inverse
of `e'`. -/
theorem disjointUnion_symm_apply_of_mem_right {y : Y} (hy : y ∈ e'.target) :
    (e.disjointUnion e' Hs Ht).symm y = e'.symm y := by
  rw [coe_disjointUnion_symm, piecewise_eq_of_notMem _ _ _ (disjoint_right.1 Ht hy)]

end disjointUnion

end OpenPartialHomeomorph

end
