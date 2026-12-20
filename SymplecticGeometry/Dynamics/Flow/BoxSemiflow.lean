/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import SymplecticGeometry.Algebra.Order.Floor.Semiring

/-!
# Semiflows on a box

Let `Eₛ` and `Eᵤ` be seminormed additive groups and `Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ`. This file defines
when `Φ` is a semiflow on the box `closedBall 0 r ×ˢ closedBall 0 r`: `Φ 0` is the identity there,
and the semigroup law `Φ (a + b) = Φ a ∘ Φ b` holds for nonnegative times at the points of the box
that `Φ b` keeps in the box. The law is asked only there because `Φ` is typically a flow read
through a chart, which means nothing outside the chart. It is one of the hypotheses on the flow of
the continuous-time λ-lemma (`SymplecticGeometry.Dynamics.LambdaLemma.Flow`).

## Main definitions

* `SymplecticGeometry.IsBoxSemiflow`: `Φ` is a semiflow on the box of radius `r`.

## Main results

* `SymplecticGeometry.IsBoxSemiflow.swap`: a semiflow on the box, conjugated by `Prod.swap`, is
  a semiflow on the box of `Eᵤ × Eₛ`.
* `SymplecticGeometry.IsBoxSemiflow.forall_mem_Icc_of_step`: induction along the semiflow in
  steps of length at most one, over the times at which the orbit segments of a set of points lie
  in the box. It is `SymplecticGeometry.forall_mem_Icc_of_step` for `ℝ`, with the semigroup law
  supplied to the step.
* `SymplecticGeometry.isBoxSemiflow_and_isBoxSemiflow_neg`: if `Φ 0` is the identity on the box
  and the group law holds on the box for all real times, as for a flow read through a chart
  (`Flow.exists_semiflow_prod_of_isCompl`), then both `Φ` and the reversed `t ↦ Φ (-t)` are
  semiflows on the box.

## References

* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7.
-/

public section

open Metric Set

namespace SymplecticGeometry

variable {Eₛ Eᵤ : Type*} [SeminormedAddGroup Eₛ] [SeminormedAddGroup Eᵤ]
  {Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ} {r : ℝ}

/-- `Φ` is a semiflow on the box `‖x‖, ‖y‖ ≤ r` of `Eₛ × Eᵤ`: `Φ 0` is the identity on the box,
and `Φ (a + b) x = Φ a (Φ b x)` for all times `a, b ≥ 0` and every point `x` of the box such
that `Φ b x` also lies in the box. -/
structure IsBoxSemiflow (Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ) (r : ℝ) : Prop where
  /-- `Φ 0` is the identity on the box. -/
  map_zero : ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r, Φ 0 x = x
  /-- The semigroup law, at points of the box whose image at the inner time lies in the box. -/
  map_add : ∀ a ≥ (0 : ℝ), ∀ b ≥ (0 : ℝ), ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
    Φ b x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r → Φ (a + b) x = Φ a (Φ b x)

/-- A semiflow on the box `‖x‖, ‖y‖ ≤ r` of `Eₛ × Eᵤ`, conjugated by `Prod.swap`, is a semiflow
on the box of `Eᵤ × Eₛ` of the same radius. -/
theorem IsBoxSemiflow.swap (hΦ : IsBoxSemiflow Φ r) :
    IsBoxSemiflow (fun t (p : Eᵤ × Eₛ) ↦ (Φ t p.swap).swap) r where
  map_zero x hx := by simp [hΦ.map_zero x.swap ⟨hx.2, hx.1⟩]
  map_add a ha b hb x hx h := by
    simp only [Prod.swap_swap]
    rw [hΦ.map_add a ha b hb x.swap ⟨hx.2, hx.1⟩ ⟨h.2, h.1⟩]

/-- **Step-by-step induction along a semiflow on the box.** Let `s` be a set of points of the box
whose orbit segments over `[0, t]` lie in the box. A property `P u` of the time `u` that holds at
`0`, and passes from `u` to `v + u` whenever `0 ≤ u`, `0 < v ≤ 1` and `u + v ≤ t`, given that each
`x ∈ s` has `Φ u x` in the box and `Φ (v + u) x = Φ v (Φ u x)`, holds at every time of `[0, t]`. -/
theorem IsBoxSemiflow.forall_mem_Icc_of_step (hΦ : IsBoxSemiflow Φ r) {s : Set (Eₛ × Eᵤ)}
    (hs : s ⊆ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) {t : ℝ}
    (hst : ∀ x ∈ s, ∀ u ∈ Icc 0 t, Φ u x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)
    {P : ℝ → Prop} (h0 : P 0)
    (hstep : ∀ u ≥ (0 : ℝ), ∀ v ∈ Ioc (0 : ℝ) 1, u + v ≤ t →
      (∀ x ∈ s, Φ u x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r ∧
        Φ (v + u) x = Φ v (Φ u x)) → P u → P (v + u)) :
    ∀ u ∈ Icc 0 t, P u :=
  SymplecticGeometry.forall_mem_Icc_of_step h0 fun u hu v hv huv ↦ hstep u hu v hv huv fun x hx ↦
    have hux : u ∈ Icc 0 t := ⟨hu, by linarith [hv.1]⟩
    ⟨hst x hx u hux, hΦ.map_add v hv.1.le u hu x (hs hx) (hst x hx u hux)⟩

/-- If `Φ 0` is the identity on the box `‖x‖, ‖y‖ ≤ r` of `Eₛ × Eᵤ` and
`Φ (a + b) x = Φ a (Φ b x)` for all real times `a`, `b` and every point `x` of the box such that
`Φ b x` lies in the box, then `Φ` and the reversed `t ↦ Φ (-t)` are both semiflows on the box. -/
theorem isBoxSemiflow_and_isBoxSemiflow_neg
    (h₀ : ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r, Φ 0 x = x)
    (hadd : ∀ a b : ℝ, ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      Φ b x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r → Φ (a + b) x = Φ a (Φ b x)) :
    IsBoxSemiflow Φ r ∧ IsBoxSemiflow (fun t ↦ Φ (-t)) r :=
  ⟨⟨h₀, fun a _ b _ ↦ hadd a b⟩,
    ⟨fun x hx ↦ by simpa using h₀ x hx, fun a _ b _ x hx hb ↦ by
      simpa only [neg_add] using hadd (-a) (-b) x hx hb⟩⟩

end SymplecticGeometry

end
