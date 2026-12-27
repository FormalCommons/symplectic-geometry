/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeCurve

/-!
# Stable attached trees of spheres with a given root value

A tree of bubble levels `R : BubbleLevelTree w₀` with maps `U : R.ι → OnePoint ℂ → M` on the
spheres of its levels is a stable attached tree of spheres with root value `m`
(`SymplecticGeometry.Floer.BubbleLevelTree.IsStableAttached`) when the maps are attached at the
nodes (`IsAttached`), the root sphere takes the value `m` at `∞`, and every level whose sphere is
a constant map has at least two children. These are the trees of spheres that a limit of
pseudoholomorphic curves leaves at a point, with `m` the value there of the limit of the curves.

The statements of `Limit/` that build such trees, by joining trees under one root, hanging them
on a tree or contracting an unstable root, carry these three properties together, with others
of their spheres, such as smoothness, pseudoholomorphy, or the sums of functions over them.

## Main definitions

* `SymplecticGeometry.Floer.BubbleLevelTree.IsStableAttached`: attached spheres whose root sphere
  takes a given value at `∞`, with at least two children at every level with a constant sphere.

## Main results

* `SymplecticGeometry.Floer.BubbleLevelTree.isStableAttached_recenter_iff`: pinning the root of
  the tree at another point does not change the property.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1.
-/

public section

open scoped OnePoint

namespace SymplecticGeometry.Floer.BubbleLevelTree

variable {w₀ : ℝ × ℝ} {M : Type*}

/-- **A stable attached tree of spheres with root value `m`**: maps `U` on the spheres of the
levels of `R` that are attached at the nodes (`IsAttached`), whose root sphere takes the value `m`
at `∞`, and in which every level whose sphere is a constant map has at least two children. -/
structure IsStableAttached (R : BubbleLevelTree w₀) (U : R.ι → OnePoint ℂ → M) (m : M) : Prop where
  /-- The spheres are attached at the nodes. -/
  isAttached : R.IsAttached U
  /-- The root sphere takes the value `m` at `∞`. -/
  apply_root_infty : U R.root ∞ = m
  /-- Every level whose sphere is constant has at least two children. -/
  two_le_natCard : ∀ c, (∀ z z', U c z = U c z') → 2 ≤ Nat.card {d // R.parent d = some c}

theorem isStableAttached_iff {R : BubbleLevelTree w₀} {U : R.ι → OnePoint ℂ → M} {m : M} :
    R.IsStableAttached U m ↔ R.IsAttached U ∧ U R.root ∞ = m ∧
      ∀ c, (∀ z z', U c z = U c z') → 2 ≤ Nat.card {d // R.parent d = some c} :=
  ⟨fun h ↦ ⟨h.isAttached, h.apply_root_infty, h.two_le_natCard⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

/-- **Pinning the root does not change stability and attachment**: `U` is a stable attached tree
of spheres with root value `m` on `R.recenter w₁` exactly when it is on `R`, since `recenter`
changes neither the root nor the parents, and attachment does not depend on the pinned point
(`isAttached_recenter_iff`). -/
@[simp]
theorem isStableAttached_recenter_iff {R : BubbleLevelTree w₀} {U : R.ι → OnePoint ℂ → M}
    {m : M} (w₁ : ℝ × ℝ) : (R.recenter w₁).IsStableAttached U m ↔ R.IsStableAttached U m := by
  simp only [isStableAttached_iff, isAttached_recenter_iff]

end SymplecticGeometry.Floer.BubbleLevelTree

end
