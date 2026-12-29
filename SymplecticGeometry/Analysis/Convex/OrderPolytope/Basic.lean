/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import TauCeti.Combinatorics.PosetPolytope.Basic
import Mathlib.Algebra.Order.Pi
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
public import TauCeti.Combinatorics.PosetPolytope.Vertices
public import TauCeti.Combinatorics.PosetPolytope.Facets

/-!
# Convexity and topology of the order polytope

Tau Ceti's `TauCeti.orderPolytope P` is the set of monotone functions `P → ℝ` with values in
`[0, 1]`. It is first written as `Icc 0 1 ∩ {f | Monotone f}` in the pointwise order
(`TauCeti.orderPolytope_eq_Icc_inter`), the form that Tau Ceti's
`TauCeti.volume_Icc_inter_setOf_monotone` uses, and each coordinate of one of its points lies in
`[0, 1]` (`TauCeti.apply_mem_Icc_of_mem_orderPolytope`), and each of its points is a monotone
function (`TauCeti.monotone_of_mem_orderPolytope`). Tau Ceti shows that it is convex and
compact (`TauCeti.convex_orderPolytope`, `TauCeti.isCompact_orderPolytope`). From the first form,
this file shows that it is closed in the product topology (`TauCeti.isClosed_orderPolytope`, and
the `CompactSpace` instance on it), that it contains each constant function with value in `[0, 1]`
(`TauCeti.const_mem_orderPolytope`), so that it is nonempty, since it contains `0`
(`TauCeti.zero_mem_orderPolytope`, and the `Nonempty` instance on it). For a finite partial
order it has nonempty interior, by Tau Ceti's `TauCeti.interior_orderPolytope_nonempty`. For
`P = Fin n` it is the `n`-simplex in ordered coordinates, `0 ≤ x 0 ≤ ⋯ ≤ x (n - 1) ≤ 1`. For an
empty `P` it is all of `P → ℝ`
(`TauCeti.orderPolytope_eq_univ`).

The coordinates of a point of the order polytope that are equal to `1`, and those that are
positive, form upper sets of `P` (`TauCeti.isUpperSet_setOfPred_apply_eq_one`,
`TauCeti.isUpperSet_setOfPred_apply_pos`).

## References

* R. P. Stanley, *Two poset polytopes*, Discrete Comput. Geom. 1 (1986), 9–23, Definition 1.1.
-/

public section

open Set

namespace TauCeti

variable {P : Type*} [Preorder P]

/-- The order polytope is the intersection of the unit cube, the interval `Icc 0 1` in the
pointwise order, with the set of monotone functions. -/
theorem orderPolytope_eq_Icc_inter : orderPolytope P = Icc 0 1 ∩ {f | Monotone f} := by
  ext f
  simp [mem_orderPolytope, Pi.le_def, forall_and]

/-- Over an empty preorder, every function lies in the order polytope. -/
theorem orderPolytope_eq_univ [IsEmpty P] : orderPolytope P = univ :=
  eq_univ_of_forall fun _ ↦ mem_orderPolytope.2 ⟨isEmptyElim, fun a ↦ isEmptyElim a⟩

/-- Every coordinate of a point of the order polytope lies in `[0, 1]`. -/
theorem apply_mem_Icc_of_mem_orderPolytope {x : P → ℝ} (hx : x ∈ orderPolytope P) (p : P) :
    x p ∈ Icc 0 1 :=
  (mem_orderPolytope.1 hx).1 p

/-- A point of the order polytope is a monotone function. -/
theorem monotone_of_mem_orderPolytope {x : P → ℝ} (hx : x ∈ orderPolytope P) : Monotone x :=
  (mem_orderPolytope.1 hx).2

theorem isClosed_orderPolytope : IsClosed (orderPolytope P) := by
  rw [orderPolytope_eq_Icc_inter]
  exact isClosed_Icc.inter isClosed_monotone

/-- The order polytope, with the subspace topology of the product topology on `P → ℝ`, is a
compact space. -/
instance : CompactSpace (orderPolytope P) :=
  isCompact_iff_compactSpace.1 isCompact_orderPolytope

/-- A constant function with value in `[0, 1]` lies in the order polytope. -/
theorem const_mem_orderPolytope {c : ℝ} (hc : c ∈ Icc 0 1) :
    (fun _ ↦ c : P → ℝ) ∈ orderPolytope P :=
  mem_orderPolytope.2 ⟨fun _ ↦ hc, monotone_const⟩

/-- The zero function lies in the order polytope. -/
theorem zero_mem_orderPolytope : (0 : P → ℝ) ∈ orderPolytope P :=
  const_mem_orderPolytope (left_mem_Icc.2 zero_le_one)

/-- The order polytope is nonempty: it contains the zero function. -/
instance : Nonempty (orderPolytope P) :=
  ⟨⟨0, zero_mem_orderPolytope⟩⟩

/-- The coordinates equal to `1` of a point of the order polytope form an upper set. -/
theorem isUpperSet_setOfPred_apply_eq_one {x : P → ℝ} (hx : x ∈ orderPolytope P) :
    IsUpperSet {p | x p = 1} := fun _ q hpq hp ↦
  le_antisymm (apply_mem_Icc_of_mem_orderPolytope hx q).2
    (hp ▸ monotone_of_mem_orderPolytope hx hpq)

/-- The positive coordinates of a point of the order polytope form an upper set. -/
theorem isUpperSet_setOfPred_apply_pos {x : P → ℝ} (hx : x ∈ orderPolytope P) :
    IsUpperSet {p | 0 < x p} := fun _ _ hpq hp ↦
  hp.trans_le (monotone_of_mem_orderPolytope hx hpq)

end TauCeti

end
