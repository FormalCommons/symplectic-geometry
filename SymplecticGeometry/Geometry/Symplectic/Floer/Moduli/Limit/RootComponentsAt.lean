/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import SymplecticGeometry.Topology.Instances.AddCircle.EquivIco

/-!
# The root components of a forest at a point of a level

Let the sphere components of a sequence of Floer trajectories form a forest on a finite type `κ`,
with parent map `p : κ → Option κ`, each component `a` on the level `i a`, with shifted
attachment coordinates tending to `(s₀ a, t₀ a) ∈ ℝ × ℝ/ℤ`. This file names the finset
`rootComponentsAt p i s₀ t₀ j z` of the root components of the forest (those with `p a = none`)
on the level `j` with `(s₀ a, t₀ a)` equal to the point `z : ℝ × ℝ`, the second coordinate read
on the circle. The limit theorems of `RootComponentTrees.lean` and the files that
build on it sum over this finset and index families by it.

## Main definitions

* `SymplecticGeometry.Floer.rootComponentsAt`: the root components of level `j` at `z`.

## Main results

* `SymplecticGeometry.Floer.sum_parent_eq_none_eq_sum_sum_sum_rootComponentsAt`: a sum over the
  root components, regrouped by the finsets `rootComponentsAt p i s₀ t₀ j z` for `z` in given
  finite sets of points of the strip `ℝ × [0, 1)`; this is
  `Finset.sum_filter_eq_sum_sum_sum_filter_addCircle_of_eq_zero`
  (`Topology/Instances/AddCircle/EquivIco.lean`) stated with these finsets.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

namespace SymplecticGeometry.Floer

variable {κ : Type*} [Fintype κ] {N : ℕ}

open Classical in
/-- The root components of level `j` at the point `z`: the `a : κ` with `p a = none`, `i a = j`,
`s₀ a = z.1` and `t₀ a` the class of `z.2` on the circle `ℝ/ℤ`. -/
noncomputable def rootComponentsAt (p : κ → Option κ) (i : κ → Fin N) (s₀ : κ → ℝ)
    (t₀ : κ → AddCircle (1 : ℝ)) (j : Fin N) (z : ℝ × ℝ) : Finset κ :=
  {a | p a = none ∧ i a = j ∧ s₀ a = z.1 ∧ t₀ a = z.2}

variable {p : κ → Option κ} {i : κ → Fin N} {s₀ : κ → ℝ} {t₀ : κ → AddCircle (1 : ℝ)} {j : Fin N}
  {z : ℝ × ℝ} {a : κ}

/-- Membership in `rootComponentsAt p i s₀ t₀ j z`. -/
@[simp]
theorem mem_rootComponentsAt :
    a ∈ rootComponentsAt p i s₀ t₀ j z ↔ p a = none ∧ i a = j ∧ s₀ a = z.1 ∧ t₀ a = z.2 := by
  simp [rootComponentsAt]

open Classical in
/-- `rootComponentsAt p i s₀ t₀ j z` as a filter of `Finset.univ`, with the classical
decidability instance. -/
theorem rootComponentsAt_def :
    rootComponentsAt p i s₀ t₀ j z =
      ({a | p a = none ∧ i a = j ∧ s₀ a = z.1 ∧ t₀ a = z.2} : Finset κ) :=
  (rfl)

/-- The root components at two points with the same first coordinate and second coordinates
with the same class on the circle are the same. -/
theorem rootComponentsAt_congr {z' : ℝ × ℝ} (h₁ : z.1 = z'.1)
    (h₂ : (z.2 : AddCircle (1 : ℝ)) = z'.2) :
    rootComponentsAt p i s₀ t₀ j z = rootComponentsAt p i s₀ t₀ j z' := by
  ext a
  simp only [mem_rootComponentsAt, h₁, h₂]

/-- **The roots regrouped by their level and their point.** Let `Q j` be finite sets of points of
the strip `ℝ × [0, 1)`. If `G a = 0` at every root component `a` whose point `(s₀ a, t)`, with
`t` the representative in `[0, 1)` of `t₀ a`, is not in `Q (i a)`, then the sum of `G` over the
root components is the sum, over the levels `j` and the points `z ∈ Q j`, of the sums of `G` over
`rootComponentsAt p i s₀ t₀ j z`. -/
theorem sum_parent_eq_none_eq_sum_sum_sum_rootComponentsAt {β : Type*} [AddCommMonoid β]
    [DecidablePred fun a ↦ p a = none] (Q : Fin N → Finset (ℝ × ℝ))
    (hQ : ∀ j, ∀ z ∈ Q j, z.2 ∈ Set.Ico 0 1) (G : κ → β)
    (hG : ∀ a, p a = none → (s₀ a, (AddCircle.equivIco 1 0 (t₀ a) : ℝ)) ∉ Q (i a) → G a = 0) :
    ∑ a with p a = none, G a = ∑ j, ∑ z ∈ Q j, ∑ a ∈ rootComponentsAt p i s₀ t₀ j z, G a := by
  classical
  rw [Finset.sum_filter_eq_sum_sum_sum_filter_addCircle_of_eq_zero (fun a ↦ p a = none) i s₀ t₀
    0 Q (fun j z hz ↦ by rw [zero_add]; exact hQ j z hz) G hG]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun z _ ↦
    Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext a
  simp

end SymplecticGeometry.Floer

end
