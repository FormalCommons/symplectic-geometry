/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeCurve

/-!
# Stable attached trees of spheres with a given root value

Maps `U : R.ι → OnePoint ℂ → M` on the spheres of the levels of a tree of bubble levels
`R : BubbleLevelTree w₀` are stable (`SymplecticGeometry.Floer.BubbleLevelTree.IsStable`) when
every level whose sphere is a constant map has at least two children. They form a stable attached
tree of spheres with root value `m` (`SymplecticGeometry.Floer.BubbleLevelTree.IsStableAttached`)
when moreover the maps are attached at the nodes (`IsAttached`) and the root sphere takes the
value `m` at `∞`. These are the trees of spheres that a limit of pseudoholomorphic curves leaves
at a point, with `m` the value there of the limit of the curves.

The statements of `Limit/` that build such trees, by joining trees under one root, hanging them
on a tree or contracting an unstable root, carry these three properties together, with others
of their spheres, such as smoothness, pseudoholomorphy, or the sums of functions over them. The
steps of those constructions, such as grafting trees onto a tree or replacing its leaves, keep
stability alone, and state it through `IsStable`.

## Main definitions

* `SymplecticGeometry.Floer.BubbleLevelTree.IsStable`: at least two children at every level with
  a constant sphere.
* `SymplecticGeometry.Floer.BubbleLevelTree.IsStableAttached`: stable attached spheres whose root
  sphere takes a given value at `∞`.

## Main results

* `SymplecticGeometry.Floer.BubbleLevelTree.isStable_recenter_iff`,
  `SymplecticGeometry.Floer.BubbleLevelTree.isStableAttached_recenter_iff`: pinning the root of
  the tree at another point changes neither property.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1.
-/

public section

open scoped OnePoint

namespace SymplecticGeometry.Floer.BubbleLevelTree

variable {w₀ : ℝ × ℝ} {M : Type*}

/-- **Stable spheres on a tree of bubble levels**: maps `U` on the spheres of the levels of `R`
such that every level whose sphere is a constant map has at least two children. -/
structure IsStable (R : BubbleLevelTree w₀) (U : R.ι → OnePoint ℂ → M) : Prop where
  /-- Every level whose sphere is constant has at least two children. -/
  two_le_natCard : ∀ c, (∀ z z', U c z = U c z') → 2 ≤ Nat.card {d // R.parent d = some c}

theorem isStable_iff {R : BubbleLevelTree w₀} {U : R.ι → OnePoint ℂ → M} :
    R.IsStable U ↔ ∀ c, (∀ z z', U c z = U c z') → 2 ≤ Nat.card {d // R.parent d = some c} :=
  ⟨fun h ↦ h.two_le_natCard, fun h ↦ ⟨h⟩⟩

/-- **Pinning the root does not change stability**: `U` is stable on `R.recenter w₁` exactly when
it is on `R`, since `recenter` changes neither the levels nor their parents. -/
@[simp]
theorem isStable_recenter_iff {R : BubbleLevelTree w₀} {U : R.ι → OnePoint ℂ → M}
    (w₁ : ℝ × ℝ) : (R.recenter w₁).IsStable U ↔ R.IsStable U := by
  simp only [isStable_iff]

/-- **A stable attached tree of spheres with root value `m`**: maps `U` on the spheres of the
levels of `R` that are attached at the nodes (`IsAttached`), whose root sphere takes the value `m`
at `∞`, and in which every level whose sphere is a constant map has at least two children
(`IsStable`). -/
structure IsStableAttached (R : BubbleLevelTree w₀) (U : R.ι → OnePoint ℂ → M) (m : M) : Prop where
  /-- The spheres are attached at the nodes. -/
  isAttached : R.IsAttached U
  /-- The root sphere takes the value `m` at `∞`. -/
  apply_root_infty : U R.root ∞ = m
  /-- Every level whose sphere is constant has at least two children. -/
  isStable : R.IsStable U

theorem isStableAttached_iff {R : BubbleLevelTree w₀} {U : R.ι → OnePoint ℂ → M} {m : M} :
    R.IsStableAttached U m ↔ R.IsAttached U ∧ U R.root ∞ = m ∧ R.IsStable U :=
  ⟨fun h ↦ ⟨h.isAttached, h.apply_root_infty, h.isStable⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

/-- **Pinning the root does not change stability and attachment**: `U` is a stable attached tree
of spheres with root value `m` on `R.recenter w₁` exactly when it is on `R`, since `recenter`
changes neither the root nor the parents, and attachment does not depend on the pinned point
(`isAttached_recenter_iff`). -/
@[simp]
theorem isStableAttached_recenter_iff {R : BubbleLevelTree w₀} {U : R.ι → OnePoint ℂ → M}
    {m : M} (w₁ : ℝ × ℝ) : (R.recenter w₁).IsStableAttached U m ↔ R.IsStableAttached U m := by
  simp only [isStableAttached_iff, isAttached_recenter_iff, isStable_recenter_iff]

end SymplecticGeometry.Floer.BubbleLevelTree

end
