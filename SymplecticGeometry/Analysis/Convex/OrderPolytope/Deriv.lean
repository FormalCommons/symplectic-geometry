/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import TauCeti.Combinatorics.PosetPolytope.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import SymplecticGeometry.Analysis.Convex.OrderPolytope.Basic

/-!
# Derivatives of curves in the order polytope

Let `γ : ℝ → P → ℝ` be a curve that stays in Tau Ceti's `TauCeti.orderPolytope P`, for a finite
preorder `P`, with derivative `γ'` at `t`. A coordinate that is `0` or `1` at `t` has a local
extremum there, so its derivative vanishes (`HasDerivAt.apply_eq_zero_of_mem_orderPolytope`).
Two coordinates `j ≤ k` that are equal at `t` have the same derivative there, since
`γ τ k - γ τ j` is nonnegative and vanishes at `t`
(`HasDerivAt.apply_eq_apply_of_mem_orderPolytope`). So the velocity lies in the tangent space
of the smallest face of the order polytope that contains `γ t`.
-/

public section

open Filter TauCeti

variable {P : Type*} [Preorder P] [Finite P] {γ : ℝ → P → ℝ} {γ' : P → ℝ} {t : ℝ}

/-- For a curve in the order polytope, the derivative of a coordinate that is `0` or `1` at `t`
vanishes at `t`. -/
theorem HasDerivAt.apply_eq_zero_of_mem_orderPolytope (hγ : HasDerivAt γ γ' t)
    (hmem : ∀ τ, γ τ ∈ orderPolytope P) {p : P} (hp : γ t p = 0 ∨ γ t p = 1) : γ' p = 0 := by
  have := Fintype.ofFinite P
  have hγp : HasDerivAt (fun τ ↦ γ τ p) (γ' p) t := hasDerivAt_pi.1 hγ p
  rcases hp with hp | hp
  · refine IsLocalMin.hasDerivAt_eq_zero (Eventually.of_forall fun τ ↦ ?_) hγp
    rw [hp]
    exact (apply_mem_Icc_of_mem_orderPolytope (hmem τ) p).1
  · refine IsLocalMax.hasDerivAt_eq_zero (Eventually.of_forall fun τ ↦ ?_) hγp
    rw [hp]
    exact (apply_mem_Icc_of_mem_orderPolytope (hmem τ) p).2

/-- For a curve in the order polytope, two coordinates `j ≤ k` that are equal at `t` have the
same derivative at `t`. -/
theorem HasDerivAt.apply_eq_apply_of_mem_orderPolytope (hγ : HasDerivAt γ γ' t)
    (hmem : ∀ τ, γ τ ∈ orderPolytope P) {j k : P} (hjk : j ≤ k) (h : γ t j = γ t k) :
    γ' j = γ' k := by
  have := Fintype.ofFinite P
  -- The difference of the two coordinates is nonnegative, by monotonicity, and vanishes at `t`.
  have hmin : IsLocalMin (fun τ ↦ γ τ k - γ τ j) t :=
    Eventually.of_forall fun τ ↦ by
      simp only [h, sub_self, sub_nonneg]
      exact monotone_of_mem_orderPolytope (hmem τ) hjk
  exact (sub_eq_zero.1
    (hmin.hasDerivAt_eq_zero ((hasDerivAt_pi.1 hγ k).sub (hasDerivAt_pi.1 hγ j)))).symm
