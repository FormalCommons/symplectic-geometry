/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# The root components of a forest at a point of a level

Let the sphere components of a sequence of Floer trajectories form a forest on a finite type `κ`,
with parent map `p : κ → Option κ`, each component `a` on the level `i a`, with shifted
attachment coordinates tending to `(s₀ a, t₀ a) ∈ ℝ × ℝ/ℤ`. This file names the finset
`rootComponentsAt p i s₀ t₀ j z` of the root components of the forest (those with `p a = none`)
on the level `j` whose attachment coordinates tend to the point `z : ℝ × ℝ`, the second
coordinate read on the circle. The limit theorems of `RootComponentTrees.lean` and the files that
build on it sum over this finset and index families by it.

## Main definitions

* `SymplecticGeometry.Floer.rootComponentsAt`: the root components of level `j` at `z`.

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

/-- A component in `rootComponentsAt p i s₀ t₀ j z` is a root. -/
theorem parent_eq_none_of_mem_rootComponentsAt (h : a ∈ rootComponentsAt p i s₀ t₀ j z) :
    p a = none :=
  (mem_rootComponentsAt.1 h).1

/-- A component in `rootComponentsAt p i s₀ t₀ j z` lies on the level `j`. -/
theorem level_eq_of_mem_rootComponentsAt (h : a ∈ rootComponentsAt p i s₀ t₀ j z) : i a = j :=
  (mem_rootComponentsAt.1 h).2.1

/-- A component `a` in `rootComponentsAt p i s₀ t₀ j z` has `s₀ a = z.1`. -/
theorem fst_eq_of_mem_rootComponentsAt (h : a ∈ rootComponentsAt p i s₀ t₀ j z) : s₀ a = z.1 :=
  (mem_rootComponentsAt.1 h).2.2.1

/-- A component `a` in `rootComponentsAt p i s₀ t₀ j z` has `t₀ a` equal to the class of
`z.2`. -/
theorem snd_eq_of_mem_rootComponentsAt (h : a ∈ rootComponentsAt p i s₀ t₀ j z) :
    t₀ a = z.2 :=
  (mem_rootComponentsAt.1 h).2.2.2

/-- The root components at two points with the same first coordinate and second coordinates
with the same class on the circle are the same. -/
theorem rootComponentsAt_congr {z' : ℝ × ℝ} (h₁ : z.1 = z'.1)
    (h₂ : (z.2 : AddCircle (1 : ℝ)) = z'.2) :
    rootComponentsAt p i s₀ t₀ j z = rootComponentsAt p i s₀ t₀ j z' := by
  ext a
  simp only [mem_rootComponentsAt, h₁, h₂]

end SymplecticGeometry.Floer

end
