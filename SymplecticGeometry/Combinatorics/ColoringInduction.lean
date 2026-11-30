/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith

/-!
# Induction over the colour classes of a coloured finite set

Let `S` be a finite set coloured by `c : X → Fin N`. A sum `Σ_{x ∈ S} f x (w x)` can be built
one colour class `{x ∈ S | c x = j}` at a time. This file states the bookkeeping of that
induction for a real quantity `Q` that is to be bounded below near every point of `S`: if
adding the terms of one colour raises `Q` to `a j` near the points of that colour and lowers it
by at most `e j` elsewhere, then lower bounds `b j` with `b (j + 1) ≤ a j` and
`b (j + 1) ≤ b j - e j` pass from one colour to the next. Donaldson's construction of
asymptotically holomorphic sections that are uniformly transverse corrects a section in this
way, one colour of a separated net at a time.

## Main results

* `SymplecticGeometry.exists_forall_le_sum_of_coloring`: the induction over the colours, with
  coefficients of norm at most `1`.
* `SymplecticGeometry.exists_forall_le_sub_sum_of_coloring`: the same induction starting from
  `u₀` and subtracting the terms, with coefficients of norm at most `δ j` at the points of
  colour `j`, where each colour can be treated on any subset of `S` with a property `P` that
  every colour class has.
* `Finset.forall_mem_filter_val_eq_of_forall_eq`: a relation between distinct points of one
  colour holds between distinct points of each colour class.

## References

* [S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*][Donaldson1996]
* [D. Auroux, *A remark about Donaldson's construction of symplectic submanifolds*][Auroux2002]
-/

public section

namespace SymplecticGeometry

/-- **The iteration over colours.** Let `S` be a finite set of centres coloured by
`c : X → Fin N`, let `f x w` be the correction at the centre `x` with coefficient `w`, and let
`Q v y` be a real quantity of `v` at the point `y`, to be bounded below on a region `K x` around
each centre. Suppose that, for every colour `j < N` and every partial sum
`v = Σ_{x ∈ U} f x (w x)` over `U ⊆ S` with coefficients of norm at most `1`, the colour class
`T = {x ∈ S | c x = j}` can be corrected, to `v + Σ_{x ∈ T} f x (w' x)` with `‖w' x‖ ≤ 1` on
`T`, so that `Q` is at least `a j` on the regions of the centres of `T` and drops by at most
`e j` on the regions of all centres of `S`. If `b (j + 1) ≤ a j` and `b (j + 1) ≤ b j - e j`
for `j < N`, then some coefficients `w` of norm at most `1` on `S` make
`Q (Σ_{x ∈ S} f x (w x))` at least `b N` on the region of every centre of `S`. -/
theorem exists_forall_le_sum_of_coloring {X Y V W : Type*} [AddCommMonoid V]
    [SeminormedAddGroup W] (f : X → W → V) (Q : V → Y → ℝ) (K : X → Set Y) {S : Finset X}
    {N : ℕ} (c : X → Fin N) {a b e : ℕ → ℝ} (hold : ∀ j < N, b (j + 1) ≤ b j - e j)
    (hnew : ∀ j < N, b (j + 1) ≤ a j)
    (hcorr : ∀ j < N, ∀ U ⊆ S, ∀ w : X → W, (∀ x ∈ U, ‖w x‖ ≤ 1) →
      ∃ w' : X → W, (∀ x ∈ S.filter fun x ↦ (c x : ℕ) = j, ‖w' x‖ ≤ 1) ∧
        (∀ x ∈ S.filter fun x ↦ (c x : ℕ) = j, ∀ y ∈ K x,
          a j ≤ Q (∑ x ∈ U, f x (w x) + ∑ x ∈ S.filter fun x ↦ (c x : ℕ) = j, f x (w' x)) y) ∧
        ∀ x ∈ S, ∀ y ∈ K x, Q (∑ x ∈ U, f x (w x)) y - e j ≤
          Q (∑ x ∈ U, f x (w x) + ∑ x ∈ S.filter fun x ↦ (c x : ℕ) = j, f x (w' x)) y) :
    ∃ w : X → W, (∀ x ∈ S, ‖w x‖ ≤ 1) ∧
      ∀ x ∈ S, ∀ y ∈ K x, b N ≤ Q (∑ x ∈ S, f x (w x)) y := by
  classical
  set U : ℕ → Finset X := fun j ↦ S.filter fun x ↦ (c x : ℕ) < j
  suffices h : ∀ j ≤ N, ∃ w : X → W, (∀ x ∈ S, ‖w x‖ ≤ 1) ∧
      ∀ x ∈ U j, ∀ y ∈ K x, b j ≤ Q (∑ x ∈ U j, f x (w x)) y by
    obtain ⟨w, hw, hb⟩ := h N le_rfl
    have hU : U N = S := Finset.filter_true_of_mem fun x _ ↦ (c x).isLt
    rw [hU] at hb
    exact ⟨w, hw, hb⟩
  intro j hj
  induction j with
  | zero => exact ⟨0, fun _ _ ↦ by simp, fun x hx ↦ by simp [U] at hx⟩
  | succ j ih =>
    obtain ⟨w, hw, hb⟩ := ih (by omega)
    have hjN : j < N := by omega
    set T := S.filter fun x ↦ (c x : ℕ) = j
    have hUS : U j ⊆ S := Finset.filter_subset _ _
    obtain ⟨w', hw', hT, hall⟩ := hcorr j hjN (U j) hUS w fun x hx ↦ hw x (hUS hx)
    set w'' : X → W := fun x ↦ if (c x : ℕ) = j then w' x else w x
    -- The corrected sum is the sum over the colours up to `j`.
    have hsum : ∑ x ∈ U j, f x (w x) + ∑ x ∈ T, f x (w' x) =
        ∑ x ∈ U (j + 1), f x (w'' x) := by
      rw [← Finset.sum_filter_add_sum_filter_not (U (j + 1)) fun x ↦ (c x : ℕ) = j]
      have h1 : (U (j + 1)).filter (fun x ↦ (c x : ℕ) = j) = T := by
        ext x
        simp only [U, T, Finset.mem_filter]
        exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, by omega⟩, h.2⟩⟩
      have h2 : (U (j + 1)).filter (fun x ↦ ¬(c x : ℕ) = j) = U j := by
        ext x
        simp only [U, Finset.mem_filter]
        exact ⟨fun h ↦ ⟨h.1.1, by omega⟩, fun h ↦ ⟨⟨h.1, by omega⟩, by omega⟩⟩
      have e1 : ∑ x ∈ T, f x (w'' x) = ∑ x ∈ T, f x (w' x) :=
        Finset.sum_congr rfl fun x hx ↦ by simp [w'', (Finset.mem_filter.1 hx).2]
      have e2 : ∑ x ∈ U j, f x (w'' x) = ∑ x ∈ U j, f x (w x) :=
        Finset.sum_congr rfl fun x hx ↦ by simp [w'', (Finset.mem_filter.1 hx).2.ne]
      rw [h1, h2, e1, e2, add_comm]
    refine ⟨w'', fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
    · simp only [w'']
      split_ifs with hcx
      · exact hw' x (Finset.mem_filter.2 ⟨hx, hcx⟩)
      · exact hw x hx
    · rw [← hsum]
      obtain ⟨hxS, hxj⟩ := Finset.mem_filter.1 hx
      by_cases hcx : (c x : ℕ) = j
      · exact (hnew j hjN).trans (hT x (Finset.mem_filter.2 ⟨hxS, hcx⟩) y hy)
      · have := hb x (Finset.mem_filter.2 ⟨hxS, by omega⟩) y hy
        have := hall x hxS y hy
        linarith [hold j hjN]

/-- **The iteration over colours, with sizes per colour.** Let `S` be a finite set of centres
coloured by `c : X → Fin N`, let `g x w` be the correction at the centre `x` with coefficient
`w`, let `Q v y` be a real quantity of `v` at the point `y`, to be bounded below on a region
`K x` around each centre, let `P` be a property of sets of centres that every colour class of
`S` has, and let `δ j > 0`. Suppose that, for every colour `j < N`, every `T ⊆ S` with `P T`,
and every `u = u₀ - Σ_{x ∈ U} g x (w x)` with `U ⊆ S` and `‖w x‖ ≤ δ (c x)` on `U`, some
coefficients `w'` of norm at most `δ j` on `T` make `Q (u - Σ_{x ∈ T} g x (w' x))` at least
`a j` on `K x` for every `x ∈ T`, and at least `Q u - e j` on `K x` for every `x ∈ S`. If
`b (j + 1) ≤ b j - e j` and `b (j + 1) ≤ a j` for `j < N`, then some coefficients `w` with
`‖w x‖ ≤ δ (c x)` on `S` make `Q (u₀ - Σ_{x ∈ S} g x (w x))` at least `b N` on `K x` for every
`x ∈ S`. -/
theorem exists_forall_le_sub_sum_of_coloring {X Y V W : Type*} [AddCommGroup V]
    [SeminormedAddCommGroup W] [NormedSpace ℝ W] (g : X → W → V) (Q : V → Y → ℝ)
    (K : X → Set Y) (P : Finset X → Prop) {S : Finset X} {N : ℕ} (c : X → Fin N) {u₀ : V}
    {a b e δ : ℕ → ℝ} (hδ : ∀ j, 0 < δ j) (hold : ∀ j < N, b (j + 1) ≤ b j - e j)
    (hnew : ∀ j < N, b (j + 1) ≤ a j) (hsep : ∀ j < N, P (S.filter fun x ↦ (c x : ℕ) = j))
    (hcorr : ∀ j < N, ∀ T ⊆ S, P T → ∀ U ⊆ S, ∀ w : X → W, (∀ x ∈ U, ‖w x‖ ≤ δ (c x)) →
      ∃ w' : X → W, (∀ x ∈ T, ‖w' x‖ ≤ δ j) ∧
        (∀ x ∈ T, ∀ y ∈ K x,
          a j ≤ Q (u₀ - ∑ x ∈ U, g x (w x) - ∑ x' ∈ T, g x' (w' x')) y) ∧
        ∀ x ∈ S, ∀ y ∈ K x, Q (u₀ - ∑ x ∈ U, g x (w x)) y - e j ≤
          Q (u₀ - ∑ x ∈ U, g x (w x) - ∑ x' ∈ T, g x' (w' x')) y) :
    ∃ w : X → W, (∀ x ∈ S, ‖w x‖ ≤ δ (c x)) ∧
      ∀ x ∈ S, ∀ y ∈ K x, b N ≤ Q (u₀ - ∑ x ∈ S, g x (w x)) y := by
  classical
  -- The coefficient `w` at a centre `x` stands for `δ (c x) • w`.
  set f : X → W → V := fun x w ↦ -g x (δ (c x) • w)
  have hf (U : Finset X) (w : X → W) :
      u₀ + ∑ x ∈ U, f x (w x) = u₀ - ∑ x ∈ U, g x (δ (c x) • w x) := by
    rw [Finset.sum_neg_distrib, ← sub_eq_add_neg]
  have hnorm {x : X} {w : W} (hw : ‖w‖ ≤ 1) : ‖δ (c x) • w‖ ≤ δ (c x) := by
    rw [norm_smul, Real.norm_of_nonneg (hδ _).le]
    exact mul_le_of_le_one_right (hδ _).le hw
  obtain ⟨w, hw, hlow⟩ := exists_forall_le_sum_of_coloring f (fun v y ↦ Q (u₀ + v) y) K c
    hold hnew (fun j hj U hUS w hw ↦ by
      set T := S.filter fun x ↦ (c x : ℕ) = j
      obtain ⟨w', hw', hT, hall⟩ := hcorr j hj T (Finset.filter_subset _ _) (hsep j hj)
        U hUS (fun x ↦ δ (c x) • w x) fun x hx ↦ hnorm (hw x hx)
      -- On the colour `j`, the coefficient `(δ j)⁻¹ • w' x` stands for `w' x`.
      have hT' : ∑ x ∈ T, f x ((δ j)⁻¹ • w' x) = -∑ x ∈ T, g x (w' x) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        simp only [f, (Finset.mem_filter.1 hx).2, smul_smul, mul_inv_cancel₀ (hδ j).ne',
          one_smul]
      have heq : u₀ + (∑ x ∈ U, f x (w x) + ∑ x ∈ T, f x ((δ j)⁻¹ • w' x)) =
          u₀ - ∑ x ∈ U, g x (δ (c x) • w x) - ∑ x ∈ T, g x (w' x) := by
        rw [hT', ← add_assoc, hf, sub_eq_add_neg _ (∑ x ∈ T, _)]
      refine ⟨fun x ↦ (δ j)⁻¹ • w' x, fun x hx ↦ ?_, fun x hx y hy ↦ ?_,
        fun x hx y hy ↦ ?_⟩
      · rw [norm_smul, norm_inv, Real.norm_of_nonneg (hδ j).le, inv_mul_le_iff₀ (hδ j),
          mul_one]
        exact hw' x hx
      · rw [heq]
        exact hT x hx y hy
      · rw [heq, hf]
        exact hall x hx y hy)
  refine ⟨fun x ↦ δ (c x) • w x, fun x hx ↦ hnorm (hw x hx), fun x hx y hy ↦ ?_⟩
  have := hlow x hx y hy
  rwa [hf] at this

/-- If a relation `r` holds between any two distinct points of `S` of the same colour under
`c : X → Fin N`, then it holds between any two distinct points of each colour class
`S.filter fun x ↦ (c x : ℕ) = j`. This turns a colouring with separated colour classes into
the hypothesis on the colour classes of `exists_forall_le_sub_sum_of_coloring`. -/
theorem _root_.Finset.forall_mem_filter_val_eq_of_forall_eq {X : Type*} {N : ℕ} {S : Finset X}
    {c : X → Fin N} {r : X → X → Prop}
    (h : ∀ x ∈ S, ∀ x' ∈ S, x ≠ x' → c x = c x' → r x x') (j : ℕ) :
    ∀ x ∈ S.filter (fun x ↦ (c x : ℕ) = j), ∀ x' ∈ S.filter (fun x ↦ (c x : ℕ) = j),
      x ≠ x' → r x x' := by
  intro x hx x' hx' hne
  rw [Finset.mem_filter] at hx hx'
  exact h x hx.1 x' hx'.1 hne (Fin.ext (hx.2.trans hx'.2.symm))

end SymplecticGeometry

end
