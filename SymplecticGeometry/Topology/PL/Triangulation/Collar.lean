/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.PL.Map
public import Mathlib.Topology.Homeomorph.Defs
import TauCeti.Analysis.Convex.Polyhedron.Basic

/-!
# The corner-rounding map of the plane

Collars of the boundaries of two spaces give a collar of the boundary of their product by
rounding the corner where the two collars meet. This file gives the piecewise-linear map of the
plane that does it, stated without cells.

The map `SymplecticGeometry.cornerRounding` is the homeomorphism of `ℝ × ℝ` given by
`(x, y) ↦ (y, max x (y + x / 2))`, with inverse `(a, b) ↦ (min b (2 * (b - a)), a)`. The line
`y = x / 2` cuts the plane into two closed half-planes, and the map is affine on each: it is
`(x, y) ↦ (y, x)` where `y ≤ x / 2` (`SymplecticGeometry.cornerRounding_of_le`) and
`(x, y) ↦ (y, y + x / 2)` where `x / 2 ≤ y` (`SymplecticGeometry.cornerRounding_of_ge`). So it is
piecewise linear, and so is its inverse (`SymplecticGeometry.isPLOn_cornerRounding`,
`SymplecticGeometry.isPLOn_cornerRounding_symm`).

On the rectangle `[0, 1] × [0, 1/2]`, cut by its diagonal through `(0, 0)` into two triangles, it
is the map affine on each triangle that sends the corners `(0, 0)`, `(1, 0)`, `(0, 1/2)`,
`(1, 1/2)` to `(0, 0)`, `(0, 1)`, `(1/2, 1/2)`, `(1/2, 1)`. It carries the rectangle onto the
trapezoid `{(a, b) | 0 ≤ a ≤ 1/2, a ≤ b ≤ 1}`
(`SymplecticGeometry.image_cornerRounding_Icc_prod_Icc`), and its values on three edges of the
rectangle are `(b, 0) ↦ (0, b)`, `(1, u) ↦ (u, 1)` and `(0, u) ↦ (u, u)`
(`SymplecticGeometry.cornerRounding_mk_zero`, `SymplecticGeometry.cornerRounding_one_mk`,
`SymplecticGeometry.cornerRounding_zero_mk`). These are what the gluing of two collars uses.

Tau Ceti's `TauCeti.quadrantFoldHomeomorph`, `(a, b, z) ↦ (min a b, a - b, z)`, is a corner fold
of another shape. It is a homeomorphism of `ℝ × (ℝ × E)` for an arbitrary topological space `E`,
with no statement of piecewise linearity, and composing it with affine maps to get the values
above would take more than the direct definition, so the map is defined directly.

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapter 2
-/

public section

open Set TauCeti

namespace SymplecticGeometry

/-- The affine map `(x, y) ↦ (y, x)`: the corner-rounding map where `y ≤ x / 2`, and its inverse
where `2 * a ≤ b`. -/
private noncomputable def cornerRoundingSwap : ℝ × ℝ →ᴬ[ℝ] ℝ × ℝ :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)).toContinuousAffineMap

/-- The affine map `(x, y) ↦ (y, y + x / 2)`: the corner-rounding map where `x / 2 ≤ y`. -/
private noncomputable def cornerRoundingAbove : ℝ × ℝ →ᴬ[ℝ] ℝ × ℝ :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ +
    (1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ)).toContinuousAffineMap

/-- The affine map `(a, b) ↦ (2 * (b - a), a)`: the inverse of the corner-rounding map where
`b ≤ 2 * a`. -/
private noncomputable def cornerRoundingSymmBelow : ℝ × ℝ →ᴬ[ℝ] ℝ × ℝ :=
  (((2 : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
    (ContinuousLinearMap.fst ℝ ℝ ℝ)).toContinuousAffineMap

/-- The functional `(x, y) ↦ y - x / 2`. -/
private noncomputable def cornerRoundingSide : ℝ × ℝ →ᴬ[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ -
    (1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap

/-- The functional `(a, b) ↦ 2 * a - b`. -/
private noncomputable def cornerRoundingSymmSide : ℝ × ℝ →ᴬ[ℝ] ℝ :=
  ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ -
    ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap

private theorem cornerRoundingSwap_apply (p : ℝ × ℝ) : cornerRoundingSwap p = (p.2, p.1) := by
  simp [cornerRoundingSwap]

private theorem cornerRoundingAbove_apply (p : ℝ × ℝ) :
    cornerRoundingAbove p = (p.2, p.2 + p.1 / 2) := by
  simp [cornerRoundingAbove, div_eq_inv_mul]

private theorem cornerRoundingSymmBelow_apply (q : ℝ × ℝ) :
    cornerRoundingSymmBelow q = (2 * (q.2 - q.1), q.1) := by
  simp [cornerRoundingSymmBelow]

private theorem cornerRoundingSide_apply (p : ℝ × ℝ) :
    cornerRoundingSide p = p.2 - p.1 / 2 := by
  simp [cornerRoundingSide, div_eq_inv_mul]

private theorem cornerRoundingSymmSide_apply (q : ℝ × ℝ) :
    cornerRoundingSymmSide q = 2 * q.1 - q.2 := by
  simp [cornerRoundingSymmSide]

/-- The corner-rounding map: the homeomorphism `(x, y) ↦ (y, max x (y + x / 2))` of the plane,
with inverse `(a, b) ↦ (min b (2 * (b - a)), a)`. It is affine on each side of the line
`y = x / 2`, and carries the rectangle `[0, 1] × [0, 1/2]` onto the trapezoid
`{(a, b) | 0 ≤ a ≤ 1/2, a ≤ b ≤ 1}`. -/
noncomputable def cornerRounding : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun p := (p.2, max p.1 (p.2 + p.1 / 2))
  invFun q := (min q.2 (2 * (q.2 - q.1)), q.1)
  left_inv p := by
    obtain ⟨x, y⟩ := p
    ext
    · rcases le_total y (x / 2) with h | h
      · simp only [max_eq_left (by linarith : y + x / 2 ≤ x)]
        exact min_eq_left (by linarith)
      · simp only [max_eq_right (by linarith : x ≤ y + x / 2)]
        rw [min_eq_right (by linarith)]
        ring
    · rfl
  right_inv q := by
    obtain ⟨a, b⟩ := q
    ext
    · rfl
    · rcases le_total (2 * a) b with h | h
      · simp only [min_eq_left (by linarith : b ≤ 2 * (b - a))]
        exact max_eq_left (by linarith)
      · simp only [min_eq_right (by linarith : 2 * (b - a) ≤ b)]
        rw [max_eq_right (by linarith)]
        ring
  continuous_toFun :=
    continuous_snd.prodMk (continuous_fst.max (continuous_snd.add (continuous_fst.div_const _)))
  continuous_invFun :=
    (continuous_snd.min (continuous_const.mul (continuous_snd.sub continuous_fst))).prodMk
      continuous_fst

@[simp]
theorem cornerRounding_apply (p : ℝ × ℝ) :
    cornerRounding p = (p.2, max p.1 (p.2 + p.1 / 2)) :=
  (rfl)

@[simp]
theorem cornerRounding_symm_apply (q : ℝ × ℝ) :
    cornerRounding.symm q = (min q.2 (2 * (q.2 - q.1)), q.1) :=
  (rfl)

/-- Where `y ≤ x / 2`, the corner-rounding map is `(x, y) ↦ (y, x)`. -/
theorem cornerRounding_of_le {p : ℝ × ℝ} (hp : p.2 ≤ p.1 / 2) :
    cornerRounding p = (p.2, p.1) := by
  rw [cornerRounding_apply, max_eq_left (by linarith)]

/-- Where `x / 2 ≤ y`, the corner-rounding map is `(x, y) ↦ (y, y + x / 2)`. -/
theorem cornerRounding_of_ge {p : ℝ × ℝ} (hp : p.1 / 2 ≤ p.2) :
    cornerRounding p = (p.2, p.2 + p.1 / 2) := by
  rw [cornerRounding_apply, max_eq_right (by linarith)]

/-- The corner-rounding map is piecewise linear. -/
theorem isPLOn_cornerRounding : IsPLOn cornerRounding univ := by
  refine isPLOn_of_inter_of_inter (isConvexPolyhedron_setOf_le cornerRoundingSide)
    (isConvexPolyhedron_setOf_le (-cornerRoundingSide)) (fun p _ => ?_)
    ((isPLOn_continuousAffineMap cornerRoundingSwap _).congr fun p hp => ?_)
    ((isPLOn_continuousAffineMap cornerRoundingAbove _).congr fun p hp => ?_)
  · simpa using le_total (cornerRoundingSide p) 0
  · have hp : p.2 - p.1 / 2 ≤ 0 := cornerRoundingSide_apply p ▸ hp.2
    rw [cornerRoundingSwap_apply, cornerRounding_of_le (by linarith)]
  · have hp : -(p.2 - p.1 / 2) ≤ 0 := cornerRoundingSide_apply p ▸ hp.2
    rw [cornerRoundingAbove_apply, cornerRounding_of_ge (by linarith)]

/-- The inverse of the corner-rounding map is piecewise linear. -/
theorem isPLOn_cornerRounding_symm : IsPLOn cornerRounding.symm univ := by
  refine isPLOn_of_inter_of_inter (isConvexPolyhedron_setOf_le cornerRoundingSymmSide)
    (isConvexPolyhedron_setOf_le (-cornerRoundingSymmSide)) (fun q _ => ?_)
    ((isPLOn_continuousAffineMap cornerRoundingSwap _).congr fun q hq => ?_)
    ((isPLOn_continuousAffineMap cornerRoundingSymmBelow _).congr fun q hq => ?_)
  · simpa using le_total (cornerRoundingSymmSide q) 0
  · have hq : 2 * q.1 - q.2 ≤ 0 := cornerRoundingSymmSide_apply q ▸ hq.2
    rw [cornerRoundingSwap_apply, cornerRounding_symm_apply, min_eq_left (by linarith)]
  · have hq : -(2 * q.1 - q.2) ≤ 0 := cornerRoundingSymmSide_apply q ▸ hq.2
    rw [cornerRoundingSymmBelow_apply, cornerRounding_symm_apply, min_eq_right (by linarith)]

/-- The corner-rounding map sends `(b, 0)` to `(0, b)` for `0 ≤ b`: it carries the edge
`[0, 1] × {0}` of the rectangle onto the edge `{0} × [0, 1]` of the trapezoid. -/
theorem cornerRounding_mk_zero {b : ℝ} (hb : 0 ≤ b) : cornerRounding (b, 0) = (0, b) :=
  cornerRounding_of_le (by simp only; linarith)

/-- The corner-rounding map sends `(1, u)` to `(u, 1)` for `u ≤ 1/2`: it carries the edge
`{1} × [0, 1/2]` of the rectangle onto the edge `[0, 1/2] × {1}` of the trapezoid. -/
theorem cornerRounding_one_mk {u : ℝ} (hu : u ≤ 1 / 2) : cornerRounding (1, u) = (u, 1) :=
  cornerRounding_of_le hu

/-- The corner-rounding map sends `(0, u)` to `(u, u)` for `0 ≤ u`: it carries the edge
`{0} × [0, 1/2]` of the rectangle onto the diagonal edge of the trapezoid. -/
theorem cornerRounding_zero_mk {u : ℝ} (hu : 0 ≤ u) : cornerRounding (0, u) = (u, u) := by
  rw [cornerRounding_of_ge (by simpa using hu)]
  simp

/-- The corner-rounding map carries the rectangle `[0, 1] × [0, 1/2]` onto the trapezoid
`{(a, b) | 0 ≤ a ≤ 1/2, a ≤ b ≤ 1}`. -/
theorem image_cornerRounding_Icc_prod_Icc :
    cornerRounding '' (Icc 0 1 ×ˢ Icc 0 (1 / 2)) =
      {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ 1 / 2 ∧ q.1 ≤ q.2 ∧ q.2 ≤ 1} := by
  rw [cornerRounding.image_eq_preimage_symm]
  ext ⟨a, b⟩
  simp only [mem_preimage, cornerRounding_symm_apply, mem_prod, mem_Icc, le_min_iff,
    min_le_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨⟨-, h2⟩, h3⟩, h4, h5⟩
    refine ⟨h4, h5, by linarith, ?_⟩
    rcases h3 with h3 | h3 <;> linarith
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨⟨by linarith, by linarith⟩, Or.inl h4⟩, h1, h2⟩

end SymplecticGeometry

end
