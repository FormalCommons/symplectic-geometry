/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import TauCeti.Combinatorics.PosetPolytope.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Positivity
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed

/-!
# Convexity and topology of the order polytope

Tau Ceti's `TauCeti.orderPolytope P` is the set of monotone functions `P → ℝ` with values in
`[0, 1]`. This file shows that it is convex (`TauCeti.convex_orderPolytope`), closed and compact
in the product topology (`TauCeti.isClosed_orderPolytope`, `TauCeti.isCompact_orderPolytope`),
and, for a finite partial order, that it has nonempty interior
(`TauCeti.interior_orderPolytope_nonempty`). For `P = Fin n` it is the `n`-simplex in ordered
coordinates, `0 ≤ x 0 ≤ ⋯ ≤ x (n - 1) ≤ 1`.

## References

* R. P. Stanley, *Two poset polytopes*, Discrete Comput. Geom. 1 (1986), 9–23, Definition 1.1.
-/

public section

open Set

namespace TauCeti

variable {P : Type*} [Preorder P]

theorem convex_orderPolytope : Convex ℝ (orderPolytope P) := by
  intro x hx y hy a b ha hb hab
  rw [mem_orderPolytope] at hx hy ⊢
  refine ⟨fun i ↦ ⟨?_, ?_⟩, fun i j hij ↦ ?_⟩ <;> simp only [Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  · exact add_nonneg (mul_nonneg ha (hx.1 i).1) (mul_nonneg hb (hy.1 i).1)
  · calc a * x i + b * y i ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (hx.1 i).2 ha)
            (mul_le_mul_of_nonneg_left (hy.1 i).2 hb)
      _ = 1 := by rw [mul_one, mul_one, hab]
  · exact add_le_add (mul_le_mul_of_nonneg_left (hx.2 hij) ha)
      (mul_le_mul_of_nonneg_left (hy.2 hij) hb)

theorem orderPolytope_subset_pi_Icc : orderPolytope P ⊆ Set.pi univ fun _ ↦ Icc (0 : ℝ) 1 :=
  fun _ hx i _ ↦ (mem_orderPolytope.1 hx).1 i

theorem isClosed_orderPolytope : IsClosed (orderPolytope P) := by
  have : orderPolytope P = (Set.pi univ fun _ ↦ Icc (0 : ℝ) 1) ∩ {x | Monotone x} := by
    ext x
    simp only [mem_orderPolytope, mem_inter_iff, mem_pi, mem_univ, forall_const, mem_Icc,
      mem_ofPred_eq]
  rw [this]
  exact (isClosed_set_pi fun _ _ ↦ isClosed_Icc).inter isClosed_monotone

theorem isCompact_orderPolytope : IsCompact (orderPolytope P) :=
  (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset isClosed_orderPolytope
    orderPolytope_subset_pi_Icc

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
  -- The number of elements below `i` is strictly monotone in `i` and less than `card P`.
  let r : P → ℕ := fun i ↦ (Finset.univ.filter (· < i)).card
  have hr : StrictMono r := fun i j hij ↦ Finset.card_lt_card <|
    Finset.ssubset_iff_of_subset (fun k hk ↦ by
      simp only [Finset.mem_filter] at hk ⊢; exact ⟨hk.1, hk.2.trans hij⟩) |>.2
      ⟨i, by simp [hij], by simp⟩
  have hrc : ∀ i, r i < Fintype.card P := fun i ↦ Finset.card_lt_card <|
    Finset.ssubset_iff_of_subset (Finset.subset_univ _) |>.2 ⟨i, by simp, by simp⟩
  refine ⟨fun i ↦ ((r i : ℝ) + 1) / (Fintype.card P + 1), interior_maximal hsub hO ?_⟩
  have hn : (0 : ℝ) < Fintype.card P + 1 := by positivity
  simp only [O, mem_inter_iff, mem_iInter, mem_ofPred_eq]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ by positivity, fun i ↦ ?_⟩
  · have : (r i : ℝ) < r j := by exact_mod_cast hr hij
    exact div_lt_div_of_pos_right (by linarith) hn
  · rw [div_lt_one hn]
    have : (r i : ℝ) < Fintype.card P := by exact_mod_cast hrc i
    linarith

end TauCeti

end
