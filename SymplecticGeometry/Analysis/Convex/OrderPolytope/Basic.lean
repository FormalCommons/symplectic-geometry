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
import Mathlib.Tactic.Positivity
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import TauCeti.Data.Fintype.Sort

/-!
# Convexity and topology of the order polytope

Tau Ceti's `TauCeti.orderPolytope P` is the set of monotone functions `P → ℝ` with values in
`[0, 1]`. It is first written as `Icc 0 1 ∩ {f | Monotone f}` in the pointwise order
(`TauCeti.orderPolytope_eq_Icc_inter`), the form that Tau Ceti's
`TauCeti.volume_Icc_inter_setOf_monotone` uses, and each coordinate of one of its points lies in
`[0, 1]` (`TauCeti.apply_mem_Icc_of_mem_orderPolytope`), and each of its points is a monotone
function (`TauCeti.monotone_of_mem_orderPolytope`). From the first form, this file shows
that it is convex (`TauCeti.convex_orderPolytope`), closed and compact in the product topology
(`TauCeti.isClosed_orderPolytope`, `TauCeti.isCompact_orderPolytope`, and the
`CompactSpace` instance on it), that it contains each constant function with value in `[0, 1]`
(`TauCeti.const_mem_orderPolytope`), so that it is nonempty, since it contains `0`
(`TauCeti.zero_mem_orderPolytope`, and the `Nonempty` instance on it),
and, for a finite partial order, that it has nonempty interior
(`TauCeti.interior_orderPolytope_nonempty`). For `P = Fin n` it is the `n`-simplex in ordered
coordinates, `0 ≤ x 0 ≤ ⋯ ≤ x (n - 1) ≤ 1`. For an empty `P` it is all of `P → ℝ`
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

theorem convex_orderPolytope : Convex ℝ (orderPolytope P) := by
  rw [orderPolytope_eq_Icc_inter]
  exact (convex_Icc 0 1).inter fun f hf g hg a b ha hb _ ↦
    (hf.const_smul ha).add (hg.const_smul hb)

theorem isClosed_orderPolytope : IsClosed (orderPolytope P) := by
  rw [orderPolytope_eq_Icc_inter]
  exact isClosed_Icc.inter isClosed_monotone

theorem isCompact_orderPolytope : IsCompact (orderPolytope P) := by
  rw [orderPolytope_eq_Icc_inter]
  exact isCompact_Icc.inter_right isClosed_monotone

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

/-- The order polytope of a finite partial order has nonempty interior in `P → ℝ`: it contains
the open set of the functions with values in `(0, 1)` that are strictly monotone. -/
theorem interior_orderPolytope_nonempty {P : Type*} [PartialOrder P] [Finite P] :
    (interior (orderPolytope P)).Nonempty := by
  classical
  have := Fintype.ofFinite P
  let O : Set (P → ℝ) := (⋂ i, ⋂ j, ⋂ (_ : i < j), {x | x i < x j}) ∩
    ((⋂ i, {x | 0 < x i}) ∩ ⋂ i, {x | x i < 1})
  have hO : IsOpen O :=
    (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      isOpen_iInter_of_finite fun _ ↦ isOpen_lt (continuous_apply i) (continuous_apply j)).inter
    ((isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)).inter
      (isOpen_iInter_of_finite fun i ↦ isOpen_lt (continuous_apply i) continuous_const))
  have hsub : O ⊆ orderPolytope P := by
    intro x hx
    simp only [O, mem_inter_iff, mem_iInter, mem_ofPred_eq] at hx
    exact mem_orderPolytope.2 ⟨fun i ↦ ⟨(hx.2.1 i).le, (hx.2.2 i).le⟩,
      fun i j hij ↦ hij.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun h ↦ (hx.1 i j h).le⟩
  -- A monotone bijection `P ≃ Fin (card P)`, that is, a linear extension of the order of `P`.
  obtain ⟨e, he, -⟩ :=
    (monotone_const (α := P) (β := ℕ) (c := 0)).exists_monotone_equiv_fin_monotone_comp_symm
  have hr : StrictMono fun i ↦ (e i : ℕ) :=
    Fin.val_strictMono.comp (he.strictMono_of_injective e.injective)
  refine ⟨fun i ↦ (((e i : ℕ) : ℝ) + 1) / (Fintype.card P + 1), interior_maximal hsub hO ?_⟩
  have hn : (0 : ℝ) < Fintype.card P + 1 := by positivity
  simp only [O, mem_inter_iff, mem_iInter, mem_ofPred_eq]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ by positivity, fun i ↦ ?_⟩
  · have : ((e i : ℕ) : ℝ) < (e j : ℕ) := by exact_mod_cast hr hij
    exact div_lt_div_of_pos_right (by linarith) hn
  · rw [div_lt_one hn]
    have : ((e i : ℕ) : ℝ) < Fintype.card P := by exact_mod_cast (e i).isLt
    linarith

end TauCeti

end
