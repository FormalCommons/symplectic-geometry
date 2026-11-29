/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Order.Monotone.Defs
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Glued
import SymplecticGeometry.Analysis.Calculus.ContDiff.Prod
import SymplecticGeometry.Analysis.Calculus.Deriv.Inverse
import SymplecticGeometry.Analysis.Calculus.Deriv.MeanValue
import SymplecticGeometry.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import SymplecticGeometry.Analysis.Calculus.InverseFunctionTheorem.Family
import TauCeti.Analysis.Calculus.ContDiff.Prod

/-!
# The leaves near the cylinder over the radius `R`

A step of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle.lean`). Let `ψ` be a family of
leaves `r ↦ ψ u r` that is smooth in `(u, r)` on `[u₀, u₂] × [r₁, ∞)` with `∂ψ/∂u > 0` there, as
`exists_smoothed_gluedLeafFamily` (`CylinderLeaves/Smoothing.lean`) gives with `u₀ = -64 δ²`.
At a radius `rₐ ≥ r₁`, the height `R_a u = ψ u rₐ` that the leaf `u` reaches there is then
smooth and strictly increasing in `u` on `[u₀, u₂]`.

The leaves are then read as curves over the height `R`. For `δ ≤ rₐ` and a leaf `u₃'` up to
which the smoothed family keeps the glued one (`ψ u = gluedLeafFamily χ u` for `u ≤ u₃'`),
`leafOverR ψ δ rₐ u₃' u` is the inverse of `ψ u` on `(δ, ∞)` for `u ≤ u₃'`, and on `(rₐ, ∞)`
beyond: the range of radii is stated once, by the test `u ≤ u₃'`. The one hypothesis on the whole
of `S = (u₀, u₃'] × (δ, ∞) ∪ (u₀, u₂) × (rₐ, ∞)` is that the leaves are `i`-convex shapes there,
hence strictly increasing in `r`, so that `leafOverR` inverts them; the facts about one leaf ask
this of that leaf only, above its corner. Smoothness of `ψ` is asked only at the point
considered. The smoothness, the partial derivatives `∂/∂R = (∂ψ/∂r)⁻¹` and
`∂/∂u = -(∂ψ/∂u) / (∂ψ/∂r)`, and their signs hold at the heights of the points of the open set
`(u₀, u₃') × (δ, ∞) ∪ (u₀, u₂) × (rₐ, ∞)`, since they need the inverse on a neighbourhood; they
follow from `ContDiffAt.uncurry_to_local_left_inverse` and its companions
(`Analysis/Calculus/InverseFunctionTheorem/Family.lean`), which need no continuity of the
inverse.

## Main results

* `SymplecticGeometry.contDiffOn_and_strictMonoOn_apply_right`: `u ↦ ψ u rₐ` is smooth and
  strictly increasing on `[u₀, u₂]`.
* `SymplecticGeometry.leafOverR`: the leaf `ψ u` as a curve over `R`, and
  `SymplecticGeometry.leafOverR_apply_apply`: it inverts `ψ u` above its corner, as soon as
  that one leaf is an `i`-convex shape there, with its case `u > u₃'`
  `SymplecticGeometry.leafOverR_apply_apply_of_lt`; `SymplecticGeometry.lt_leafOverR`,
  `SymplecticGeometry.lt_leafOverR_of_le`, `SymplecticGeometry.le_leafOverR_of_apply_le`: at a
  height that `ψ u` takes above its corner, the leaf over `R` lies above that corner, so above
  `δ`, and is at least `rₐ` from `ψ u rₐ` on; `SymplecticGeometry.leafOverR_mem_Ioc_and_le_add_div`:
  just past `ψ u rₐ`, for `δ ≤ rₐ`, a slope at least `m` of `ψ u` bounds the leaf over `R` by
  `rₐ + (R - ψ u rₐ) / m`;
  `SymplecticGeometry.add_mul_sub_le_apply_of_le`: from a slope at least `m` on `(rₐ, r₂)`,
  every radius `r ≥ r₂` is reached at a height at least `ψ u rₐ + m (r₂ - rₐ)`, so
  (`SymplecticGeometry.apply_apply_eq_of_eq_leafOverR`) a curve `ρ` that is the leaf over `R`
  from such a height on has `ρ (ψ u r) = r`, as for the leaf `1` past the crossing;
  `SymplecticGeometry.deriv_leafOverR_of_contDiffAt`:
  its slope `(∂ψ/∂r)⁻¹`, with `ψ u` only `C¹` in `r`. These are stated leaf by leaf, so that
  they hold for the end leaves `u₀` and `u₂` too;
  `SymplecticGeometry.forall_isConvexShapeAt_and_lt_of_mem_union` gives their hypotheses at the
  points of `S`.
* `SymplecticGeometry.contDiffAt_uncurry_leafOverR`: `(u, R) ↦ leafOverR ψ δ rₐ u₃' u R` is
  smooth; `SymplecticGeometry.deriv_leafOverR` and `SymplecticGeometry.deriv_leafOverR_left`:
  its partial derivatives, so that (`SymplecticGeometry.deriv_leafOverR_pos`,
  `SymplecticGeometry.deriv_leafOverR_left_neg`) it increases in `R` and, where `∂ψ/∂u > 0`,
  decreases in `u`.
* `SymplecticGeometry.isConvexShapeOverRAt_leafOverR`: each leaf over `R` satisfies the
  convexity criterion over `R` (`IsConvexShapeOverRAt`) at the heights above its corner where
  `ψ u` is `C²`, by `isConvexShapeAt_iff_isConvexShapeOverRAt`.
* The leaf over `R` clamped at `δ`, `max δ (leafOverR ψ δ rₐ u₃' u)`. At every height that
  `ψ u` takes above its corner, it is the leaf over `R` near that height
  (`SymplecticGeometry.max_leafOverR_eventuallyEq_right`, leaf by leaf), so it is as smooth as
  `ψ u` there (`SymplecticGeometry.contDiffAt_max_leafOverR_right`), a convex shape
  over `R` (`SymplecticGeometry.isConvexShapeOverRAt_max_leafOverR`), and increases in `R`
  (`SymplecticGeometry.deriv_max_leafOverR_pos`). Where moreover `(u, leafOverR ψ δ rₐ u₃' u R)`
  lies in the open set, as `SymplecticGeometry.mk_leafOverR_mem_union` gives for `u ≠ u₃'`, it
  is the leaf over `R` near `(u, R)` (`SymplecticGeometry.max_leafOverR_eventuallyEq`), so it is
  smooth in `(u, R)` (`SymplecticGeometry.contDiffAt_max_leafOverR`) and, where `∂ψ/∂u > 0`,
  decreases in `u` (`SymplecticGeometry.deriv_max_leafOverR_left_neg`). The heights that
  `ψ u` takes above its corner are given by `IsConvexShapeAt.Ioi_subset_image_Ioi`.
  So it is smooth in `(u, R)` at every height `R > ψ u rₐ` of a leaf `u₀ < u < u₂`
  (`SymplecticGeometry.contDiffAt_max_leafOverR_of_apply_lt`), at the radius that
  `SymplecticGeometry.exists_lt_apply_eq_and_leafOverR_eq` gives it.
  For one leaf on its own, continuous from the right at `rₐ` and tending to `∞`, every height
  `R > ψ u rₐ` is `ψ u r` at a radius `r > rₐ`, above the corner of the leaf, where the leaf
  over `R` takes the value `r` (`SymplecticGeometry.exists_lt_apply_eq_leafOverR_of_apply_lt`);
  there the clamped leaf is smooth
  (`SymplecticGeometry.contDiffAt_max_leafOverR_right_of_apply_lt`), a convex shape over `R`
  (`SymplecticGeometry.isConvexShapeOverRAt_max_leafOverR_of_apply_lt`), and has the slope of
  the leaf over `R` (`SymplecticGeometry.deriv_max_leafOverR_of_apply_lt`),
  which is `(∂ψ/∂r (u, r))⁻¹ > 0` (`SymplecticGeometry.deriv_leafOverR_of_apply_lt`,
  `SymplecticGeometry.deriv_max_leafOverR_pos_of_apply_lt`). Read the other way, a slope at most
  `m` of the leaf over `R` at the heights of `(ψ u rₐ, ψ u r₂]` gives `m⁻¹ ≤ ∂ψ/∂r` on `(rₐ, r₂]`
  (`SymplecticGeometry.inv_le_deriv_of_deriv_leafOverR_le`).
* `SymplecticGeometry.contDiffAt_isConvexShapeAt_deriv_pos_of_eq_gluedLeafFamily`: a family
  with the conclusions of `exists_smoothed_gluedLeafFamily` that keeps the glued family on the
  leaves `u ≤ u₃''`, for `u₃' < u₃'' < -ℓ₃²`, satisfies these hypotheses with `u₀ = -64 δ²` and
  `rₐ = r₁`, and has `∂ψ/∂u > 0` at the points of `S`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.5–4.6.
-/

public section

open Set Filter Topology
open scoped ContDiff

namespace SymplecticGeometry

variable {ψ : ℝ → ℝ → ℝ} {u₀ u₂ r₁ rₐ : ℝ}

/-- **The height of the leaves at a radius.** If a family of leaves `ψ` is smooth in `(u, r)` on
`[u₀, u₂] × [r₁, ∞)` with `∂ψ/∂u > 0` there, then for `rₐ ≥ r₁` the height `u ↦ ψ u rₐ` of the
leaves at the radius `rₐ` is smooth and strictly increasing on `[u₀, u₂]`. -/
theorem contDiffOn_and_strictMonoOn_apply_right
    (hψ : ContDiffOn ℝ ∞ (Function.uncurry ψ) (Icc u₀ u₂ ×ˢ Ici r₁))
    (hpos : ∀ x ∈ Icc u₀ u₂ ×ˢ Ici r₁, 0 < deriv (fun u' ↦ ψ u' x.2) x.1) (hrₐ : r₁ ≤ rₐ) :
    ContDiffOn ℝ ∞ (fun u ↦ ψ u rₐ) (Icc u₀ u₂) ∧ StrictMonoOn (fun u ↦ ψ u rₐ) (Icc u₀ u₂) :=
  have hs := hψ.uncurry_right rₐ (mem_Ici.2 hrₐ)
  ⟨hs, .of_forall_deriv_pos (convex_Icc u₀ u₂) fun u hu ↦ hpos (u, rₐ) ⟨hu, mem_Ici.2 hrₐ⟩⟩

/-! ### The leaves as curves over `R` -/

/-- **The leaves over `R`.** The leaf `ψ u` read as a curve over the height `R`: the inverse of
`ψ u` on the radii above its corner, `(δ, ∞)` for `u ≤ u₃'` and `(rₐ, ∞)` for `u > u₃'`. It
inverts `ψ u` where `ψ u` is injective there (`leafOverR_apply_apply`). -/
noncomputable def leafOverR (ψ : ℝ → ℝ → ℝ) (δ rₐ u₃' u : ℝ) : ℝ → ℝ :=
  Function.invFunOn (ψ u) (Ioi (if u ≤ u₃' then δ else rₐ))

variable {δ u₃' : ℝ}

theorem leafOverR_def (u : ℝ) : leafOverR ψ δ rₐ u₃' u =
    Function.invFunOn (ψ u) (Ioi (if u ≤ u₃' then δ else rₐ)) := (rfl)

theorem leafOverR_of_le {u : ℝ} (hu : u ≤ u₃') :
    leafOverR ψ δ rₐ u₃' u = Function.invFunOn (ψ u) (Ioi δ) := by
  rw [leafOverR_def, ite_eq_left hu]

theorem leafOverR_of_lt {u : ℝ} (hu : u₃' < u) :
    leafOverR ψ δ rₐ u₃' u = Function.invFunOn (ψ u) (Ioi rₐ) := by
  rw [leafOverR_def, ite_eq_right hu.not_ge]

/-- **The corner of a leaf is at most `rₐ`.** For `δ ≤ rₐ`, the corner of the leaf `u`, `δ` for
`u ≤ u₃'` and `rₐ` for `u > u₃'`, is at most `rₐ`. -/
theorem ite_le_of_le (hδ : δ ≤ rₐ) {u : ℝ} : (if u ≤ u₃' then δ else rₐ) ≤ rₐ :=
  (ite_le_sup δ rₐ _).trans (sup_le hδ le_rfl)

/-- **A leaf that is convex above its corner is convex above `rₐ`.** For `δ ≤ rₐ`, if the leaf
`ψ u` is an `i`-convex shape at every radius above its corner, `δ` for `u ≤ u₃'` and `rₐ` for
`u > u₃'`, then it is an `i`-convex shape at every radius above `rₐ`. -/
theorem forall_isConvexShapeAt_of_ite (hδ : δ ≤ rₐ) {u : ℝ}
    (hconv : ∀ r', (if u ≤ u₃' then δ else rₐ) < r' → IsConvexShapeAt (ψ u) r') :
    ∀ r', rₐ < r' → IsConvexShapeAt (ψ u) r' := fun r' h ↦
  hconv r' ((ite_le_of_le hδ).trans_lt h)

/-- **`leafOverR` inverts each leaf above its corner.** Let the leaf `ψ u` be an `i`-convex shape
at every radius above its corner, `δ` for `u ≤ u₃'` and `rₐ` for `u > u₃'`. Then
`leafOverR ψ δ rₐ u₃' u (ψ u r) = r` for every radius `r` above the corner. This holds for each
leaf on its own, the end leaves of a family included. -/
theorem leafOverR_apply_apply {u r : ℝ}
    (hconv : ∀ r', (if u ≤ u₃' then δ else rₐ) < r' → IsConvexShapeAt (ψ u) r')
    (hr : (if u ≤ u₃' then δ else rₐ) < r) :
    leafOverR ψ δ rₐ u₃' u (ψ u r) = r := by
  rw [leafOverR_def]
  exact (StrictMonoOn.of_forall_deriv_pos (convex_Ioi _) fun r' hr' ↦
    (hconv r' hr').deriv_pos).injOn.leftInvOn_invFunOn hr

/-- **`leafOverR` inverts a leaf past `u₃'` above `rₐ`.** For `u > u₃'`, let the leaf `ψ u` be
an `i`-convex shape at every radius above `rₐ`. Then `leafOverR ψ δ rₐ u₃' u (ψ u r) = r` for
every `r > rₐ`. -/
theorem leafOverR_apply_apply_of_lt {u r : ℝ} (hu : u₃' < u)
    (hconv : ∀ r', rₐ < r' → IsConvexShapeAt (ψ u) r') (hr : rₐ < r) :
    leafOverR ψ δ rₐ u₃' u (ψ u r) = r :=
  leafOverR_apply_apply (fun r' h ↦ hconv r' (by rwa [ite_eq_right hu.not_ge] at h))
    (by rwa [ite_eq_right hu.not_ge])

/-- At a height `R` that the leaf `ψ u` takes above its corner (`δ` for `u ≤ u₃'`, `rₐ`
beyond), the leaf over `R` lies above that corner. -/
theorem lt_leafOverR {u R : ℝ} (hR : R ∈ ψ u '' Ioi (if u ≤ u₃' then δ else rₐ)) :
    (if u ≤ u₃' then δ else rₐ) < leafOverR ψ δ rₐ u₃' u R := by
  rw [leafOverR_def]
  exact Function.invFunOn_mem hR

/-- At a height `R` that the leaf `ψ u` takes above its corner, the leaf over `R` is above `δ`,
for `δ ≤ rₐ`. -/
theorem lt_leafOverR_of_le (hδ : δ ≤ rₐ) {u R : ℝ}
    (hR : R ∈ ψ u '' Ioi (if u ≤ u₃' then δ else rₐ)) : δ < leafOverR ψ δ rₐ u₃' u R := by
  refine lt_of_le_of_lt ?_ (lt_leafOverR hR)
  split_ifs
  exacts [le_rfl, hδ]

/-- **The leaf over `R` from `ψ u rₐ` on.** Let the leaf `ψ u` be an `i`-convex shape above its
corner (`δ` for `u ≤ u₃'`, `rₐ` beyond). At a height `R ≥ ψ u rₐ` that `ψ u` takes above its
corner, the leaf over `R` is at least `rₐ`. -/
theorem le_leafOverR_of_apply_le {u R : ℝ}
    (hconv : ∀ r', (if u ≤ u₃' then δ else rₐ) < r' → IsConvexShapeAt (ψ u) r')
    (hR : R ∈ ψ u '' Ioi (if u ≤ u₃' then δ else rₐ)) (hRₐ : ψ u rₐ ≤ R) :
    rₐ ≤ leafOverR ψ δ rₐ u₃' u R := by
  obtain ⟨r, hr, rfl⟩ := hR
  rw [leafOverR_apply_apply hconv hr]
  by_contra! h
  -- Then `rₐ` lies above the corner, where `ψ u` is strictly increasing.
  have hmono := StrictMonoOn.of_forall_deriv_pos (convex_Ioi _) fun r' hr' ↦
    (hconv r' hr').deriv_pos
  linarith [hmono hr (hr.trans h) h]

/-- **The leaf over `R` just past `ψ u rₐ`.** Let `δ ≤ rₐ`, and let the leaf `ψ u` be an
`i`-convex shape at every radius above its corner, `δ` for `u ≤ u₃'` and `rₐ` for `u > u₃'`,
continuous on `[rₐ, r₂]`, with slope at least `m > 0` on `(rₐ, r₂)`. Then at every height
`R ∈ (ψ u rₐ, ψ u rₐ + m (r₂ - rₐ)]` the leaf over `R` takes a value `r ∈ (rₐ, r₂]` with
`ψ u r = R` and `r ≤ rₐ + (R - ψ u rₐ) / m`. The height `ψ u rₐ` itself is left out, as for
`u > u₃'` the leaf over `R` is the inverse of `ψ u` on `(rₐ, ∞)` only. -/
theorem leafOverR_mem_Ioc_and_le_add_div {u m r₂ R : ℝ} (hδ : δ ≤ rₐ) (hm : 0 < m)
    (hconv : ∀ r', (if u ≤ u₃' then δ else rₐ) < r' → IsConvexShapeAt (ψ u) r')
    (hc : ContinuousOn (ψ u) (Icc rₐ r₂)) (hd : ∀ r ∈ Ioo rₐ r₂, m ≤ deriv (ψ u) r)
    (hR : R ∈ Ioc (ψ u rₐ) (ψ u rₐ + m * (r₂ - rₐ))) :
    leafOverR ψ δ rₐ u₃' u R ∈ Ioc rₐ r₂ ∧ ψ u (leafOverR ψ δ rₐ u₃' u R) = R ∧
      leafOverR ψ δ rₐ u₃' u R ≤ rₐ + (R - ψ u rₐ) / m := by
  have hκ : (if u ≤ u₃' then δ else rₐ) ≤ rₐ := ite_le_of_le hδ
  obtain ⟨r, hr, rfl, hle⟩ := exists_mem_Ioc_eq_and_le_add_div hm hc hd hR
  rw [leafOverR_apply_apply hconv (hκ.trans_lt hr.1)]
  exact ⟨hr, rfl, hle⟩

/-- **The heights of a leaf past a radius `r₂`.** Let the leaf `ψ u` be an `i`-convex shape at
every radius above `rₐ < r₂`, continuous on `[rₐ, r₂]`, with slope at least `m` on `(rₐ, r₂)`.
Then `ψ u rₐ + m (r₂ - rₐ) ≤ ψ u r` at every radius `r ≥ r₂`. -/
theorem add_mul_sub_le_apply_of_le {u m r₂ r : ℝ} (hr₂ : rₐ < r₂)
    (hconv : ∀ r', rₐ < r' → IsConvexShapeAt (ψ u) r') (hc : ContinuousOn (ψ u) (Icc rₐ r₂))
    (hd : ∀ r ∈ Ioo rₐ r₂, m ≤ deriv (ψ u) r) (hr : r₂ ≤ r) :
    ψ u rₐ + m * (r₂ - rₐ) ≤ ψ u r :=
  add_mul_sub_le_of_le_deriv_of_monotoneOn hr₂.le hc
    (fun r' h ↦ (differentiableAt_of_deriv_ne_zero
      (hconv r' h.1).deriv_pos.ne').differentiableWithinAt) hd
    ((StrictMonoOn.of_forall_deriv_pos (convex_Ioi rₐ) fun r' h ↦
      (hconv r' h).deriv_pos).monotoneOn.mono fun _ h ↦ hr₂.trans_le h) hr

/-- **A curve that is the leaf over `R` from a height on, past a radius `r₂`.** For `u > u₃'`,
let the leaf `ψ u` be an `i`-convex shape at every radius above `rₐ < r₂`, continuous on
`[rₐ, r₂]`, with slope at least `m` on `(rₐ, r₂)`, and let `ρ` be the leaf over `R` from a
height `R₀ ≤ ψ u rₐ + m (r₂ - rₐ)` on. Then `ρ (ψ u r) = r` at every radius `r ≥ r₂`. -/
theorem apply_apply_eq_of_eq_leafOverR {u m r₂ r R₀ : ℝ} {ρ : ℝ → ℝ} (hu : u₃' < u)
    (hr₂ : rₐ < r₂) (hconv : ∀ r', rₐ < r' → IsConvexShapeAt (ψ u) r')
    (hc : ContinuousOn (ψ u) (Icc rₐ r₂)) (hd : ∀ r ∈ Ioo rₐ r₂, m ≤ deriv (ψ u) r)
    (hR₀ : R₀ ≤ ψ u rₐ + m * (r₂ - rₐ))
    (hρ : ∀ R, R₀ ≤ R → ρ R = leafOverR ψ δ rₐ u₃' u R) (hr : r₂ ≤ r) :
    ρ (ψ u r) = r := by
  rw [hρ _ (hR₀.trans (add_mul_sub_le_apply_of_le hr₂ hconv hc hd hr)),
    leafOverR_apply_apply_of_lt hu hconv (hr₂.trans_le hr)]

/-- Under the hypotheses of `leafOverR_apply_apply`, `leafOverR ψ δ rₐ u₃' u` inverts `ψ u` on
a neighbourhood of `r`. -/
theorem eventually_leafOverR_apply_apply_right {u r : ℝ}
    (hconv : ∀ r', (if u ≤ u₃' then δ else rₐ) < r' → IsConvexShapeAt (ψ u) r')
    (hr : (if u ≤ u₃' then δ else rₐ) < r) :
    ∀ᶠ y in 𝓝 r, leafOverR ψ δ rₐ u₃' u (ψ u y) = y := by
  filter_upwards [Ioi_mem_nhds hr] with y hy using leafOverR_apply_apply hconv hy

/-- **The leaf through a point of `S`.** Let `δ ≤ rₐ`, let `I₁` be a set of leaves `u ≤ u₃'` and
`I₂` one whose leaves `u ≤ u₃'` lie in `I₁`, and let the leaves `ψ u` be `i`-convex shapes at the
points of `S = I₁ × (δ, ∞) ∪ I₂ × (rₐ, ∞)`. For `(u, r) ∈ S`, the leaf `ψ u` is then an
`i`-convex shape at every radius above its corner, `δ` for `u ≤ u₃'` and `rₐ` beyond, and `r`
lies above that corner: these are the hypotheses of `leafOverR_apply_apply`. Examples are
`I₁ = [u₀, u₃']`, `I₂ = [u₀, u₂]` and `I₁ = (u₀, u₃']`, `I₂ = (u₀, u₂)`. -/
theorem forall_isConvexShapeAt_and_lt_of_mem_union {I₁ I₂ : Set ℝ} (hδ : δ ≤ rₐ)
    (hconv : ∀ x ∈ I₁ ×ˢ Ioi δ ∪ I₂ ×ˢ Ioi rₐ, IsConvexShapeAt (ψ x.1) x.2)
    {u r : ℝ} (hx : (u, r) ∈ I₁ ×ˢ Ioi δ ∪ I₂ ×ˢ Ioi rₐ) (hI₁ : I₁ ⊆ Iic u₃')
    (hI₂ : I₂ ∩ Iic u₃' ⊆ I₁) :
    (∀ r', (if u ≤ u₃' then δ else rₐ) < r' → IsConvexShapeAt (ψ u) r') ∧
      (if u ≤ u₃' then δ else rₐ) < r := by
  by_cases hu : u ≤ u₃'
  · have hu₁ : u ∈ I₁ := by
      rcases hx with h | h
      exacts [h.1, hI₂ ⟨h.1, hu⟩]
    simp only [hu, ↓reduceIte]
    refine ⟨fun r' hr' ↦ hconv (u, r') (Or.inl ⟨hu₁, hr'⟩), ?_⟩
    rcases hx with h | h
    exacts [h.2, hδ.trans_lt h.2]
  · obtain ⟨hu₂, hr⟩ : u ∈ I₂ ∧ rₐ < r := by
      rcases hx with h | h
      exacts [absurd (hI₁ h.1) hu, h]
    simp only [hu, ↓reduceIte]
    exact ⟨fun r' hr' ↦ hconv (u, r') (Or.inr ⟨hu₂, hr'⟩), hr⟩

/-- **The slope of one leaf over `R`.** Under the hypotheses of `leafOverR_apply_apply`, if `ψ u`
is `C¹` at `r`, then the slope of `leafOverR ψ δ rₐ u₃' u` at `ψ u r` is `(∂ψ/∂r (u, r))⁻¹`.
Unlike `deriv_leafOverR`, this asks for no smoothness in `u`. -/
theorem deriv_leafOverR_of_contDiffAt {u r : ℝ}
    (hconv : ∀ r', (if u ≤ u₃' then δ else rₐ) < r' → IsConvexShapeAt (ψ u) r')
    (hr : (if u ≤ u₃' then δ else rₐ) < r) (hs : ContDiffAt ℝ 1 (ψ u) r) :
    deriv (leafOverR ψ δ rₐ u₃' u) (ψ u r) = (deriv (ψ u) r)⁻¹ :=
  hs.deriv_to_local_left_inverse one_ne_zero (hconv r hr).deriv_pos.ne'
    (eventually_leafOverR_apply_apply_right hconv hr)

/-- **The leaves over `R` are convex shapes over `R`.** Under the hypotheses of
`leafOverR_apply_apply`, if `ψ u` is `C²` at `r`, then `leafOverR ψ δ rₐ u₃' u` satisfies the
criterion over `R` at the height `ψ u r`. -/
theorem isConvexShapeOverRAt_leafOverR {u r : ℝ}
    (hconv : ∀ r', (if u ≤ u₃' then δ else rₐ) < r' → IsConvexShapeAt (ψ u) r')
    (hr : (if u ≤ u₃' then δ else rₐ) < r) (hs : ContDiffAt ℝ 2 (ψ u) r) :
    IsConvexShapeOverRAt (leafOverR ψ δ rₐ u₃' u) (ψ u r) :=
  (isConvexShapeAt_iff_isConvexShapeOverRAt hs (hconv r hr).deriv_pos
    (eventually_leafOverR_apply_apply_right hconv hr)).1 (hconv r hr)

/-- Let `δ ≤ rₐ`, and let the leaves `ψ u` be `i`-convex shapes at the points of
`(u₀, u₃'] × (δ, ∞) ∪ (u₀, u₂) × (rₐ, ∞)`. Then `leafOverR ψ δ rₐ u₃'` inverts the family near
every point of the open set `(u₀, u₃') × (δ, ∞) ∪ (u₀, u₂) × (rₐ, ∞)`. -/
theorem eventually_leafOverR_apply_apply (hδ : δ ≤ rₐ)
    (hconv : ∀ x ∈ Ioc u₀ u₃' ×ˢ Ioi δ ∪ Ioo u₀ u₂ ×ˢ Ioi rₐ, IsConvexShapeAt (ψ x.1) x.2)
    {u r : ℝ} (hx : (u, r) ∈ Ioo u₀ u₃' ×ˢ Ioi δ ∪ Ioo u₀ u₂ ×ˢ Ioi rₐ) :
    ∀ᶠ p in 𝓝 (u, r), leafOverR ψ δ rₐ u₃' p.1 (ψ p.1 p.2) = p.2 := by
  filter_upwards [((isOpen_Ioo.prod isOpen_Ioi).union (isOpen_Ioo.prod isOpen_Ioi)).mem_nhds hx]
    with p hp
  obtain ⟨hc, hr⟩ := forall_isConvexShapeAt_and_lt_of_mem_union hδ hconv
    (union_subset_union_left _ (prod_mono Ioo_subset_Ioc_self subset_rfl) hp) (fun _ h ↦ h.2)
    fun _ h ↦ ⟨h.1.1, h.2⟩
  exact leafOverR_apply_apply hc hr

/-- **The leaves over `R` are smooth in `(u, R)`.** Let `δ ≤ rₐ`, let the leaves `ψ u` be
`i`-convex shapes at the points of `(u₀, u₃'] × (δ, ∞) ∪ (u₀, u₂) × (rₐ, ∞)`, and let `(u, r)` be
in the open set `(u₀, u₃') × (δ, ∞) ∪ (u₀, u₂) × (rₐ, ∞)`, with `ψ` of class `C^n`, `n ≠ 0`, in
`(u, r)` there. Then `(u, R) ↦ leafOverR ψ δ rₐ u₃' u R` is `C^n` at `(u, ψ u r)`. -/
theorem contDiffAt_uncurry_leafOverR {n : WithTop ℕ∞} (hn : n ≠ 0) (hδ : δ ≤ rₐ)
    (hconv : ∀ x ∈ Ioc u₀ u₃' ×ˢ Ioi δ ∪ Ioo u₀ u₂ ×ˢ Ioi rₐ, IsConvexShapeAt (ψ x.1) x.2)
    {u r : ℝ} (hx : (u, r) ∈ Ioo u₀ u₃' ×ˢ Ioi δ ∪ Ioo u₀ u₂ ×ˢ Ioi rₐ)
    (hs : ContDiffAt ℝ n (Function.uncurry ψ) (u, r)) :
    ContDiffAt ℝ n (Function.uncurry (leafOverR ψ δ rₐ u₃')) (u, ψ u r) :=
  hs.uncurry_to_local_left_inverse hn
    (hconv _ (union_subset_union_left _ (prod_mono Ioo_subset_Ioc_self subset_rfl)
      hx)).deriv_pos.ne'
    (eventually_leafOverR_apply_apply hδ hconv hx)

/-- **The slope of the leaves over `R`.** Under the hypotheses of
`contDiffAt_uncurry_leafOverR`, `∂/∂R leafOverR ψ δ rₐ u₃' u` at `ψ u r` is `(∂ψ/∂r (u, r))⁻¹`. -/
theorem deriv_leafOverR {n : WithTop ℕ∞} (hn : n ≠ 0) (hδ : δ ≤ rₐ)
    (hconv : ∀ x ∈ Ioc u₀ u₃' ×ˢ Ioi δ ∪ Ioo u₀ u₂ ×ˢ Ioi rₐ, IsConvexShapeAt (ψ x.1) x.2)
    {u r : ℝ} (hx : (u, r) ∈ Ioo u₀ u₃' ×ˢ Ioi δ ∪ Ioo u₀ u₂ ×ˢ Ioi rₐ)
    (hs : ContDiffAt ℝ n (Function.uncurry ψ) (u, r)) :
    deriv (leafOverR ψ δ rₐ u₃' u) (ψ u r) = (deriv (ψ u) r)⁻¹ := by
  obtain ⟨hc, hr⟩ := forall_isConvexShapeAt_and_lt_of_mem_union hδ hconv
    (union_subset_union_left _ (prod_mono Ioo_subset_Ioc_self subset_rfl) hx) (fun _ h ↦ h.2)
    fun _ h ↦ ⟨h.1.1, h.2⟩
  exact deriv_leafOverR_of_contDiffAt hc hr
    (hs.uncurry_left.of_le (ENat.one_le_iff_ne_zero_withTop.2 hn))

/-- **The leaves over `R` increase in `R`.** Under the hypotheses of
`contDiffAt_uncurry_leafOverR`, `∂/∂R leafOverR ψ δ rₐ u₃' u > 0` at `ψ u r`. -/
theorem deriv_leafOverR_pos {n : WithTop ℕ∞} (hn : n ≠ 0) (hδ : δ ≤ rₐ)
    (hconv : ∀ x ∈ Ioc u₀ u₃' ×ˢ Ioi δ ∪ Ioo u₀ u₂ ×ˢ Ioi rₐ, IsConvexShapeAt (ψ x.1) x.2)
    {u r : ℝ} (hx : (u, r) ∈ Ioo u₀ u₃' ×ˢ Ioi δ ∪ Ioo u₀ u₂ ×ˢ Ioi rₐ)
    (hs : ContDiffAt ℝ n (Function.uncurry ψ) (u, r)) :
    0 < deriv (leafOverR ψ δ rₐ u₃' u) (ψ u r) := by
  rw [deriv_leafOverR hn hδ hconv hx hs]
  exact inv_pos.2
    (hconv _ (union_subset_union_left _ (prod_mono Ioo_subset_Ioc_self subset_rfl) hx)).deriv_pos

/-- **The leaves over `R` in the parameter.** Under the hypotheses of
`contDiffAt_uncurry_leafOverR`, `∂/∂u leafOverR ψ δ rₐ u₃' u (ψ u r)`, the height `R = ψ u r`
being fixed, is `-∂ψ/∂u (u, r) / ∂ψ/∂r (u, r)`. -/
theorem deriv_leafOverR_left {n : WithTop ℕ∞} (hn : n ≠ 0) (hδ : δ ≤ rₐ)
    (hconv : ∀ x ∈ Ioc u₀ u₃' ×ˢ Ioi δ ∪ Ioo u₀ u₂ ×ˢ Ioi rₐ, IsConvexShapeAt (ψ x.1) x.2)
    {u r : ℝ} (hx : (u, r) ∈ Ioo u₀ u₃' ×ˢ Ioi δ ∪ Ioo u₀ u₂ ×ˢ Ioi rₐ)
    (hs : ContDiffAt ℝ n (Function.uncurry ψ) (u, r)) :
    deriv (fun u' ↦ leafOverR ψ δ rₐ u₃' u' (ψ u r)) u =
      -deriv (fun u' ↦ ψ u' r) u / deriv (ψ u) r :=
  hs.deriv_left_to_local_left_inverse hn
    (hconv _ (union_subset_union_left _ (prod_mono Ioo_subset_Ioc_self subset_rfl)
      hx)).deriv_pos.ne'
    (eventually_leafOverR_apply_apply hδ hconv hx)

/-- **The leaves over `R` decrease in `u`.** Under the hypotheses of
`contDiffAt_uncurry_leafOverR`, if moreover `∂ψ/∂u (u, r) > 0`, then
`∂/∂u leafOverR ψ δ rₐ u₃' u (ψ u r) < 0`, the height `R = ψ u r` being fixed. -/
theorem deriv_leafOverR_left_neg {n : WithTop ℕ∞} (hn : n ≠ 0) (hδ : δ ≤ rₐ)
    (hconv : ∀ x ∈ Ioc u₀ u₃' ×ˢ Ioi δ ∪ Ioo u₀ u₂ ×ˢ Ioi rₐ, IsConvexShapeAt (ψ x.1) x.2)
    {u r : ℝ} (hx : (u, r) ∈ Ioo u₀ u₃' ×ˢ Ioi δ ∪ Ioo u₀ u₂ ×ˢ Ioi rₐ)
    (hs : ContDiffAt ℝ n (Function.uncurry ψ) (u, r)) (hpos : 0 < deriv (fun u' ↦ ψ u' r) u) :
    deriv (fun u' ↦ leafOverR ψ δ rₐ u₃' u' (ψ u r)) u < 0 := by
  rw [deriv_leafOverR_left hn hδ hconv hx hs]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hpos)
    (hconv _ (union_subset_union_left _ (prod_mono Ioo_subset_Ioc_self subset_rfl) hx)).deriv_pos

/-! ### The leaves over `R` clamped at `δ`

Below the height of its corner, `leafOverR ψ δ rₐ u₃' u` is an arbitrary value of `invFunOn`,
so the leaves near the cylinder use `max δ (leafOverR ψ δ rₐ u₃' u)` instead. At the heights
that `ψ u` takes above its corner, this is the leaf over `R` near the height, so it has the
smoothness, the convexity over `R` and the signs of the derivatives of the leaves over `R`. -/

/-- At a height `R` that the leaf `ψ u` takes above its corner, `ψ u` sends the leaf over `R`
back to `R`. -/
theorem apply_leafOverR {u R : ℝ} (hR : R ∈ ψ u '' Ioi (if u ≤ u₃' then δ else rₐ)) :
    ψ u (leafOverR ψ δ rₐ u₃' u R) = R := by
  rw [leafOverR_def]
  obtain ⟨r, hr, rfl⟩ := hR
  exact Function.invFunOn_eq ⟨r, hr, rfl⟩

/-- For a leaf `u` with `u₀ < u < u₃'` or `u₀, u₃' < u < u₂`, and a height `R` that `ψ u` takes
above its corner, the point `(u, leafOverR ψ δ rₐ u₃' u R)` lies in the open set
`(u₀, u₃') × (δ, ∞) ∪ (u₀, u₂) × (rₐ, ∞)` of `contDiffAt_uncurry_leafOverR`. -/
theorem mk_leafOverR_mem_union {u R : ℝ}
    (hu : u ∈ Ioo u₀ u₃' ∪ Ioo u₀ u₂ ∩ Ioi u₃')
    (hR : R ∈ ψ u '' Ioi (if u ≤ u₃' then δ else rₐ)) :
    (u, leafOverR ψ δ rₐ u₃' u R) ∈ Ioo u₀ u₃' ×ˢ Ioi δ ∪ Ioo u₀ u₂ ×ˢ Ioi rₐ := by
  have h := lt_leafOverR hR
  rcases hu with hu | ⟨hu, hu₃⟩
  · rw [ite_eq_left hu.2.le] at h
    exact Or.inl ⟨hu, h⟩
  · rw [ite_eq_right (not_le.2 hu₃)] at h
    exact Or.inr ⟨hu, h⟩

/-- **One clamped leaf over `R` near a height past the corner.** Let `δ ≤ rₐ`, let the leaf
`ψ u` be an `i`-convex shape at every radius above its corner, `δ` for `u ≤ u₃'` and `rₐ` for
`u > u₃'`, and let `ψ u` be `C¹` at a radius `r` above the corner. Then
`max δ (leafOverR ψ δ rₐ u₃' u)` agrees with `leafOverR ψ δ rₐ u₃' u` near the height `ψ u r`.
This holds for each leaf on its own, the end leaves of a family included. -/
theorem max_leafOverR_eventuallyEq_right (hδ : δ ≤ rₐ) {u r : ℝ}
    (hconv : ∀ r', (if u ≤ u₃' then δ else rₐ) < r' → IsConvexShapeAt (ψ u) r')
    (hr : (if u ≤ u₃' then δ else rₐ) < r) (hs : ContDiffAt ℝ 1 (ψ u) r) :
    (fun R' ↦ max δ (leafOverR ψ δ rₐ u₃' u R')) =ᶠ[𝓝 (ψ u r)] leafOverR ψ δ rₐ u₃' u := by
  have hc := (hs.hasStrictDerivAt_to_local_left_inverse one_ne_zero (hconv r hr).deriv_pos.ne'
    (eventually_leafOverR_apply_apply_right hconv hr)).hasDerivAt.continuousAt
  filter_upwards [hc.eventually (lt_mem_nhds (lt_leafOverR_of_le hδ (mem_image_of_mem _ hr)))]
    with R' hR' using max_eq_right hR'.le

/-- **One clamped leaf over `R` is smooth near a height past the corner.** Under the hypotheses
of `max_leafOverR_eventuallyEq_right` with `ψ u` of class `C^n`, `n ≠ 0`, at `r`, the clamped leaf
`max δ (leafOverR ψ δ rₐ u₃' u)` is `C^n` at the height `ψ u r`. Unlike
`contDiffAt_max_leafOverR`, this asks for no smoothness in `u`. -/
theorem contDiffAt_max_leafOverR_right {n : WithTop ℕ∞} (hn : n ≠ 0) (hδ : δ ≤ rₐ) {u r : ℝ}
    (hconv : ∀ r', (if u ≤ u₃' then δ else rₐ) < r' → IsConvexShapeAt (ψ u) r')
    (hr : (if u ≤ u₃' then δ else rₐ) < r) (hs : ContDiffAt ℝ n (ψ u) r) :
    ContDiffAt ℝ n (fun R' ↦ max δ (leafOverR ψ δ rₐ u₃' u R')) (ψ u r) :=
  (hs.to_local_left_inverse ((hs.differentiableAt hn).hasDerivAt.hasFDerivAt_equiv
    (hconv r hr).deriv_pos.ne') hn
      (eventually_leafOverR_apply_apply_right hconv hr)).congr_of_eventuallyEq
    (max_leafOverR_eventuallyEq_right hδ hconv hr
      (hs.of_le (ENat.one_le_iff_ne_zero_withTop.2 hn)))

/-- **One clamped leaf over `R` is a convex shape over `R`.** Under the hypotheses of
`max_leafOverR_eventuallyEq_right` with `ψ u` of class `C²` at `r`, the clamped leaf
`max δ (leafOverR ψ δ rₐ u₃' u)` satisfies the criterion over `R` at the height `ψ u r`. -/
theorem isConvexShapeOverRAt_max_leafOverR (hδ : δ ≤ rₐ) {u r : ℝ}
    (hconv : ∀ r', (if u ≤ u₃' then δ else rₐ) < r' → IsConvexShapeAt (ψ u) r')
    (hr : (if u ≤ u₃' then δ else rₐ) < r) (hs : ContDiffAt ℝ 2 (ψ u) r) :
    IsConvexShapeOverRAt (fun R' ↦ max δ (leafOverR ψ δ rₐ u₃' u R')) (ψ u r) :=
  (isConvexShapeOverRAt_leafOverR hconv hr hs).congr_of_eventuallyEq
    (max_leafOverR_eventuallyEq_right hδ hconv hr (hs.of_le one_le_two))

/-- **One clamped leaf over `R` increases in `R`.** Under the hypotheses of
`max_leafOverR_eventuallyEq_right`, `∂/∂R max δ (leafOverR ψ δ rₐ u₃' u R) > 0` at the height
`ψ u r`. -/
theorem deriv_max_leafOverR_pos (hδ : δ ≤ rₐ) {u r : ℝ}
    (hconv : ∀ r', (if u ≤ u₃' then δ else rₐ) < r' → IsConvexShapeAt (ψ u) r')
    (hr : (if u ≤ u₃' then δ else rₐ) < r) (hs : ContDiffAt ℝ 1 (ψ u) r) :
    0 < deriv (fun R' ↦ max δ (leafOverR ψ δ rₐ u₃' u R')) (ψ u r) := by
  rw [(max_leafOverR_eventuallyEq_right hδ hconv hr hs).deriv_eq,
    deriv_leafOverR_of_contDiffAt hconv hr hs]
  exact inv_pos.2 (hconv r hr).deriv_pos

/-- **The radius where one leaf reaches a height past `ψ u rₐ`.** Let `δ ≤ rₐ`, let the leaf
`ψ u` be an `i`-convex shape at every radius above its corner, `δ` for `u ≤ u₃'` and `rₐ` for
`u > u₃'`, continuous from the right at `rₐ` and tending to `∞`. Then every height
`R > ψ u rₐ` is `ψ u r` for a radius `r > rₐ`, which lies above the corner of the leaf, and
`leafOverR ψ δ rₐ u₃' u R = r`. -/
theorem exists_lt_apply_eq_leafOverR_of_apply_lt (hδ : δ ≤ rₐ) {u R : ℝ}
    (hconv : ∀ r', (if u ≤ u₃' then δ else rₐ) < r' → IsConvexShapeAt (ψ u) r')
    (hψc : ContinuousWithinAt (ψ u) (Ici rₐ) rₐ) (htop : Tendsto (ψ u) atTop atTop)
    (hR : ψ u rₐ < R) :
    ∃ r, rₐ < r ∧ (if u ≤ u₃' then δ else rₐ) < r ∧ ψ u r = R ∧
      leafOverR ψ δ rₐ u₃' u R = r := by
  have hκ : (if u ≤ u₃' then δ else rₐ) ≤ rₐ := ite_le_of_le hδ
  obtain ⟨r, hr, rfl⟩ := IsConvexShapeAt.Ioi_subset_image_Ioi
    (forall_isConvexShapeAt_of_ite hδ hconv) hψc htop hR
  exact ⟨r, hr, hκ.trans_lt hr, rfl, leafOverR_apply_apply hconv (hκ.trans_lt hr)⟩

/-- **One clamped leaf over `R` is smooth past `ψ u rₐ`.** Under the hypotheses of
`exists_lt_apply_eq_leafOverR_of_apply_lt`, with `ψ u` of class `C^n`, `n ≠ 0`, at every radius
above `rₐ`, the clamped leaf `max δ (leafOverR ψ δ rₐ u₃' u)` is `C^n` at every height
`R > ψ u rₐ`. -/
theorem contDiffAt_max_leafOverR_right_of_apply_lt {n : WithTop ℕ∞} (hn : n ≠ 0) (hδ : δ ≤ rₐ)
    {u R : ℝ} (hconv : ∀ r', (if u ≤ u₃' then δ else rₐ) < r' → IsConvexShapeAt (ψ u) r')
    (hψc : ContinuousWithinAt (ψ u) (Ici rₐ) rₐ) (htop : Tendsto (ψ u) atTop atTop)
    (hs : ∀ r, rₐ < r → ContDiffAt ℝ n (ψ u) r) (hR : ψ u rₐ < R) :
    ContDiffAt ℝ n (fun R' ↦ max δ (leafOverR ψ δ rₐ u₃' u R')) R := by
  obtain ⟨r, hr, hr', rfl, -⟩ := exists_lt_apply_eq_leafOverR_of_apply_lt hδ hconv hψc htop hR
  exact contDiffAt_max_leafOverR_right hn hδ hconv hr' (hs r hr)

/-- **One clamped leaf over `R` is a convex shape over `R` past `ψ u rₐ`.** Under the hypotheses
of `exists_lt_apply_eq_leafOverR_of_apply_lt`, with `ψ u` of class `C²` at every radius above
`rₐ`, the clamped leaf `max δ (leafOverR ψ δ rₐ u₃' u)` satisfies the criterion over `R` at every
height `R > ψ u rₐ`. -/
theorem isConvexShapeOverRAt_max_leafOverR_of_apply_lt (hδ : δ ≤ rₐ) {u R : ℝ}
    (hconv : ∀ r', (if u ≤ u₃' then δ else rₐ) < r' → IsConvexShapeAt (ψ u) r')
    (hψc : ContinuousWithinAt (ψ u) (Ici rₐ) rₐ) (htop : Tendsto (ψ u) atTop atTop)
    (hs : ∀ r, rₐ < r → ContDiffAt ℝ 2 (ψ u) r) (hR : ψ u rₐ < R) :
    IsConvexShapeOverRAt (fun R' ↦ max δ (leafOverR ψ δ rₐ u₃' u R')) R := by
  obtain ⟨r, hr, hr', rfl, -⟩ := exists_lt_apply_eq_leafOverR_of_apply_lt hδ hconv hψc htop hR
  exact isConvexShapeOverRAt_max_leafOverR hδ hconv hr' (hs r hr)

/-- **The slope of one leaf over `R` past `ψ u rₐ`.** Under the hypotheses of
`exists_lt_apply_eq_leafOverR_of_apply_lt`, with `ψ u` of class `C¹` at every radius above `rₐ`,
at every height `R > ψ u rₐ` the slope of `leafOverR ψ δ rₐ u₃' u` is `(∂ψ/∂r (u, r))⁻¹` at the
radius `r = leafOverR ψ δ rₐ u₃' u R`. -/
theorem deriv_leafOverR_of_apply_lt (hδ : δ ≤ rₐ) {u R : ℝ}
    (hconv : ∀ r', (if u ≤ u₃' then δ else rₐ) < r' → IsConvexShapeAt (ψ u) r')
    (hψc : ContinuousWithinAt (ψ u) (Ici rₐ) rₐ) (htop : Tendsto (ψ u) atTop atTop)
    (hs : ∀ r, rₐ < r → ContDiffAt ℝ 1 (ψ u) r) (hR : ψ u rₐ < R) :
    deriv (leafOverR ψ δ rₐ u₃' u) R = (deriv (ψ u) (leafOverR ψ δ rₐ u₃' u R))⁻¹ := by
  obtain ⟨r, hr, hr', rfl, he⟩ := exists_lt_apply_eq_leafOverR_of_apply_lt hδ hconv hψc htop hR
  rw [he]
  exact deriv_leafOverR_of_contDiffAt hconv hr' (hs r hr)

/-- **A slope bound over `R` is a slope bound below for the leaf.** Let the leaf `ψ u` be as in
`exists_lt_apply_eq_leafOverR_of_apply_lt`, `C¹` at every radius above `rₐ`, and let the leaf
over `R`, `leafOverR ψ δ rₐ u₃' u`, have slope at most `m` at the heights of `(ψ u rₐ, ψ u r₂]`.
Then `m⁻¹ ≤ ∂ψ/∂r (u, r)` for `r ∈ (rₐ, r₂]`. -/
theorem inv_le_deriv_of_deriv_leafOverR_le (hδ : δ ≤ rₐ) {u m r₂ r : ℝ}
    (hconv : ∀ r', (if u ≤ u₃' then δ else rₐ) < r' → IsConvexShapeAt (ψ u) r')
    (hψc : ContinuousWithinAt (ψ u) (Ici rₐ) rₐ) (htop : Tendsto (ψ u) atTop atTop)
    (hs : ∀ r, rₐ < r → ContDiffAt ℝ 1 (ψ u) r)
    (hd : ∀ R, ψ u rₐ < R → R ≤ ψ u r₂ → deriv (leafOverR ψ δ rₐ u₃' u) R ≤ m)
    (hr : r ∈ Ioc rₐ r₂) : m⁻¹ ≤ deriv (ψ u) r := by
  have hκ : (if u ≤ u₃' then δ else rₐ) ≤ rₐ := ite_le_of_le hδ
  have hconv' := forall_isConvexShapeAt_of_ite hδ hconv
  have hmono := strictMonoOn_Ici_of_isConvexShapeAt
    (IsConvexShapeAt.continuousOn_Ici hconv' hψc) hconv'
  have hR : ψ u rₐ < ψ u r := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hr.1.le) hr.1
  have h := hd (ψ u r) hR
    (hmono.monotoneOn (mem_Ici.2 hr.1.le) (mem_Ici.2 (hr.1.le.trans hr.2)) hr.2)
  rw [deriv_leafOverR_of_apply_lt hδ hconv hψc htop hs hR,
    leafOverR_apply_apply hconv (hκ.trans_lt hr.1)] at h
  exact inv_le_of_inv_le₀ (hconv' r hr.1).deriv_pos h

/-- **The slope of one clamped leaf over `R` past `ψ u rₐ`.** Under the hypotheses of
`deriv_leafOverR_of_apply_lt`, at every height `R > ψ u rₐ` the clamped leaf
`max δ (leafOverR ψ δ rₐ u₃' u)` has the slope of the leaf over `R`. -/
theorem deriv_max_leafOverR_of_apply_lt (hδ : δ ≤ rₐ) {u R : ℝ}
    (hconv : ∀ r', (if u ≤ u₃' then δ else rₐ) < r' → IsConvexShapeAt (ψ u) r')
    (hψc : ContinuousWithinAt (ψ u) (Ici rₐ) rₐ) (htop : Tendsto (ψ u) atTop atTop)
    (hs : ∀ r, rₐ < r → ContDiffAt ℝ 1 (ψ u) r) (hR : ψ u rₐ < R) :
    deriv (fun R' ↦ max δ (leafOverR ψ δ rₐ u₃' u R')) R =
      deriv (leafOverR ψ δ rₐ u₃' u) R := by
  obtain ⟨r, hr, hr', rfl, -⟩ := exists_lt_apply_eq_leafOverR_of_apply_lt hδ hconv hψc htop hR
  exact (max_leafOverR_eventuallyEq_right hδ hconv hr' (hs r hr)).deriv_eq

/-- **One clamped leaf over `R` increases past `ψ u rₐ`.** Under the hypotheses of
`deriv_leafOverR_of_apply_lt`, `∂/∂R max δ (leafOverR ψ δ rₐ u₃' u R) > 0` at every height
`R > ψ u rₐ`. -/
theorem deriv_max_leafOverR_pos_of_apply_lt (hδ : δ ≤ rₐ) {u R : ℝ}
    (hconv : ∀ r', (if u ≤ u₃' then δ else rₐ) < r' → IsConvexShapeAt (ψ u) r')
    (hψc : ContinuousWithinAt (ψ u) (Ici rₐ) rₐ) (htop : Tendsto (ψ u) atTop atTop)
    (hs : ∀ r, rₐ < r → ContDiffAt ℝ 1 (ψ u) r) (hR : ψ u rₐ < R) :
    0 < deriv (fun R' ↦ max δ (leafOverR ψ δ rₐ u₃' u R')) R := by
  obtain ⟨r, hr, hr', rfl, -⟩ := exists_lt_apply_eq_leafOverR_of_apply_lt hδ hconv hψc htop hR
  exact deriv_max_leafOverR_pos hδ hconv hr' (hs r hr)

/-- **The clamped leaves over `R` near a height past the corner.** Let `δ ≤ rₐ`, let the leaves
`ψ u` be `i`-convex shapes at the points of `(u₀, u₃'] × (δ, ∞) ∪ (u₀, u₂) × (rₐ, ∞)`, and let
`R` be a height that `ψ u` takes above its corner, with `(u, leafOverR ψ δ rₐ u₃' u R)` in the
open set `(u₀, u₃') × (δ, ∞) ∪ (u₀, u₂) × (rₐ, ∞)` (`mk_leafOverR_mem_union` gives this for
`u ≠ u₃'`) and `ψ` of class `C^n`, `n ≠ 0`, in `(u, r)` there. Then
`(u', R') ↦ max δ (leafOverR ψ δ rₐ u₃' u' R')` agrees with
`(u', R') ↦ leafOverR ψ δ rₐ u₃' u' R'` near `(u, R)`. -/
theorem max_leafOverR_eventuallyEq {n : WithTop ℕ∞} (hn : n ≠ 0) (hδ : δ ≤ rₐ)
    (hconv : ∀ x ∈ Ioc u₀ u₃' ×ˢ Ioi δ ∪ Ioo u₀ u₂ ×ˢ Ioi rₐ, IsConvexShapeAt (ψ x.1) x.2)
    {u R : ℝ} (hR : R ∈ ψ u '' Ioi (if u ≤ u₃' then δ else rₐ))
    (hx : (u, leafOverR ψ δ rₐ u₃' u R) ∈ Ioo u₀ u₃' ×ˢ Ioi δ ∪ Ioo u₀ u₂ ×ˢ Ioi rₐ)
    (hs : ContDiffAt ℝ n (Function.uncurry ψ) (u, leafOverR ψ δ rₐ u₃' u R)) :
    (fun p : ℝ × ℝ ↦ max δ (leafOverR ψ δ rₐ u₃' p.1 p.2)) =ᶠ[𝓝 (u, R)]
      Function.uncurry (leafOverR ψ δ rₐ u₃') := by
  have hc := (contDiffAt_uncurry_leafOverR hn hδ hconv hx hs).continuousAt
  rw [apply_leafOverR hR] at hc
  filter_upwards [hc.eventually (lt_mem_nhds (lt_leafOverR_of_le hδ hR))] with p hp
  exact max_eq_right hp.le

/-- **The clamped leaves over `R` are smooth in `(u, R)`.** Under the hypotheses of
`max_leafOverR_eventuallyEq`, `(u', R') ↦ max δ (leafOverR ψ δ rₐ u₃' u' R')` is `C^n` at
`(u, R)`. -/
theorem contDiffAt_max_leafOverR {n : WithTop ℕ∞} (hn : n ≠ 0) (hδ : δ ≤ rₐ)
    (hconv : ∀ x ∈ Ioc u₀ u₃' ×ˢ Ioi δ ∪ Ioo u₀ u₂ ×ˢ Ioi rₐ, IsConvexShapeAt (ψ x.1) x.2)
    {u R : ℝ} (hR : R ∈ ψ u '' Ioi (if u ≤ u₃' then δ else rₐ))
    (hx : (u, leafOverR ψ δ rₐ u₃' u R) ∈ Ioo u₀ u₃' ×ˢ Ioi δ ∪ Ioo u₀ u₂ ×ˢ Ioi rₐ)
    (hs : ContDiffAt ℝ n (Function.uncurry ψ) (u, leafOverR ψ δ rₐ u₃' u R)) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ ↦ max δ (leafOverR ψ δ rₐ u₃' p.1 p.2)) (u, R) := by
  have h := contDiffAt_uncurry_leafOverR hn hδ hconv hx hs
  rw [apply_leafOverR hR] at h
  exact h.congr_of_eventuallyEq (max_leafOverR_eventuallyEq hn hδ hconv hR hx hs)

/-- **The radius of a height past `ψ u rₐ`.** Let `δ ≤ rₐ`, let the leaves `ψ u` be `i`-convex
shapes at the points of `(u₀, u₃'] × (δ, ∞) ∪ (u₀, u₂) × (rₐ, ∞)`, and let `u₀ < u < u₂`, with
`ψ u` continuous from the right at `rₐ` and `ψ u r → ∞` as `r → ∞`. Then every height
`R > ψ u rₐ` is `ψ u r` for a radius `r > rₐ`; this `r` lies above the corner of the leaf `u`,
the leaf is an `i`-convex shape at every radius above that corner, and
`leafOverR ψ δ rₐ u₃' u R = r`. -/
theorem exists_lt_apply_eq_and_leafOverR_eq (hδ : δ ≤ rₐ)
    (hconv : ∀ x ∈ Ioc u₀ u₃' ×ˢ Ioi δ ∪ Ioo u₀ u₂ ×ˢ Ioi rₐ, IsConvexShapeAt (ψ x.1) x.2)
    {u R : ℝ} (hu : u ∈ Ioo u₀ u₂) (hc : ContinuousWithinAt (ψ u) (Ici rₐ) rₐ)
    (htop : Tendsto (ψ u) atTop atTop) (hR : ψ u rₐ < R) :
    ∃ r, rₐ < r ∧ ψ u r = R ∧
      (∀ r', (if u ≤ u₃' then δ else rₐ) < r' → IsConvexShapeAt (ψ u) r') ∧
      (if u ≤ u₃' then δ else rₐ) < r ∧ leafOverR ψ δ rₐ u₃' u R = r := by
  obtain ⟨hconv', -⟩ := forall_isConvexShapeAt_and_lt_of_mem_union hδ hconv
    (Or.inr ⟨hu, lt_add_one rₐ⟩ : (u, rₐ + 1) ∈ Ioc u₀ u₃' ×ˢ Ioi δ ∪ Ioo u₀ u₂ ×ˢ Ioi rₐ)
    (fun _ h ↦ h.2) fun _ h ↦ ⟨h.1.1, h.2⟩
  obtain ⟨r, hr, hr', rfl, he⟩ := exists_lt_apply_eq_leafOverR_of_apply_lt hδ hconv' hc htop hR
  exact ⟨r, hr, rfl, hconv', hr', he⟩

/-- **The clamped leaves over `R` are smooth past `ψ u rₐ`.** Let `δ ≤ rₐ`, let the leaves
`ψ u` be `i`-convex shapes at the points of `(u₀, u₃'] × (δ, ∞) ∪ (u₀, u₂) × (rₐ, ∞)`, and let
`u₀ < u < u₂`, with `ψ u` continuous from the right at `rₐ`, `ψ u r → ∞` as `r → ∞`, and `ψ`
of class `C^n`, `n ≠ 0`, in `(u, r)` at every `(u, r)` with `r > rₐ`. Then at every height
`R > ψ u rₐ`, `(u', R') ↦ max δ (leafOverR ψ δ rₐ u₃' u' R')` is `C^n` at `(u, R)`. Unlike
`contDiffAt_max_leafOverR`, nothing is asked of the value of `leafOverR` at `R`. -/
theorem contDiffAt_max_leafOverR_of_apply_lt {n : WithTop ℕ∞} (hn : n ≠ 0) (hδ : δ ≤ rₐ)
    (hconv : ∀ x ∈ Ioc u₀ u₃' ×ˢ Ioi δ ∪ Ioo u₀ u₂ ×ˢ Ioi rₐ, IsConvexShapeAt (ψ x.1) x.2)
    {u R : ℝ} (hu : u ∈ Ioo u₀ u₂) (hc : ContinuousWithinAt (ψ u) (Ici rₐ) rₐ)
    (htop : Tendsto (ψ u) atTop atTop)
    (hs : ∀ r, rₐ < r → ContDiffAt ℝ n (Function.uncurry ψ) (u, r)) (hR : ψ u rₐ < R) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ ↦ max δ (leafOverR ψ δ rₐ u₃' p.1 p.2)) (u, R) := by
  obtain ⟨r, hr, rfl, -, hr', he⟩ := exists_lt_apply_eq_and_leafOverR_eq hδ hconv hu hc htop hR
  exact contDiffAt_max_leafOverR hn hδ hconv (mem_image_of_mem _ hr')
    (by rw [he]; exact Or.inr ⟨hu, hr⟩) (by rw [he]; exact hs r hr)

/-- Under the hypotheses of `max_leafOverR_eventuallyEq`, the clamped leaves over `R` at the
height `R` agree with the leaves over `R` there for `u'` near `u`. -/
theorem max_leafOverR_eventuallyEq_left {n : WithTop ℕ∞} (hn : n ≠ 0) (hδ : δ ≤ rₐ)
    (hconv : ∀ x ∈ Ioc u₀ u₃' ×ˢ Ioi δ ∪ Ioo u₀ u₂ ×ˢ Ioi rₐ, IsConvexShapeAt (ψ x.1) x.2)
    {u R : ℝ} (hR : R ∈ ψ u '' Ioi (if u ≤ u₃' then δ else rₐ))
    (hx : (u, leafOverR ψ δ rₐ u₃' u R) ∈ Ioo u₀ u₃' ×ˢ Ioi δ ∪ Ioo u₀ u₂ ×ˢ Ioi rₐ)
    (hs : ContDiffAt ℝ n (Function.uncurry ψ) (u, leafOverR ψ δ rₐ u₃' u R)) :
    (fun u' ↦ max δ (leafOverR ψ δ rₐ u₃' u' R)) =ᶠ[𝓝 u]
      fun u' ↦ leafOverR ψ δ rₐ u₃' u' R :=
  (max_leafOverR_eventuallyEq hn hδ hconv hR hx hs).comp_tendsto
    ((continuous_id.prodMk continuous_const).tendsto' u (u, R) rfl)

/-- **The clamped leaves over `R` decrease in `u`.** Under the hypotheses of
`max_leafOverR_eventuallyEq`, if moreover `∂ψ/∂u > 0` at `(u, r)`, `r` the radius of the leaf
over `R`, then `∂/∂u max δ (leafOverR ψ δ rₐ u₃' u R) < 0`, the height `R` being fixed. -/
theorem deriv_max_leafOverR_left_neg {n : WithTop ℕ∞} (hn : n ≠ 0) (hδ : δ ≤ rₐ)
    (hconv : ∀ x ∈ Ioc u₀ u₃' ×ˢ Ioi δ ∪ Ioo u₀ u₂ ×ˢ Ioi rₐ, IsConvexShapeAt (ψ x.1) x.2)
    {u R : ℝ} (hR : R ∈ ψ u '' Ioi (if u ≤ u₃' then δ else rₐ))
    (hx : (u, leafOverR ψ δ rₐ u₃' u R) ∈ Ioo u₀ u₃' ×ˢ Ioi δ ∪ Ioo u₀ u₂ ×ˢ Ioi rₐ)
    (hs : ContDiffAt ℝ n (Function.uncurry ψ) (u, leafOverR ψ δ rₐ u₃' u R))
    (hpos : 0 < deriv (fun u' ↦ ψ u' (leafOverR ψ δ rₐ u₃' u R)) u) :
    deriv (fun u' ↦ max δ (leafOverR ψ δ rₐ u₃' u' R)) u < 0 := by
  have h := deriv_leafOverR_left_neg hn hδ hconv hx hs hpos
  rw [apply_leafOverR hR] at h
  rwa [(max_leafOverR_eventuallyEq_left hn hδ hconv hR hx hs).deriv_eq]

/-! ### The smoothed family near the cylinder -/

/-- **The hypotheses on the smoothed family.** Let `χ` have the clauses of
`exists_isOpen_gluedLeafFamily`, for some `ℓ₃ ∈ (-8 δ, 0)`, with leaves `ℓ ∈ [-8 δ, 1]` that are
`i`-convex shapes on `(δ, ∞)`. Let `ψ` be smooth in `(u, r)` on `[-64 δ², u₂] × [r₁, ∞)`, with
`∂ψ/∂u > 0` there and `i`-convex shapes as leaves on `[-64 δ², u₂] × (r₁, ∞)`, and let `ψ` keep
the glued family on the leaves `u ≤ u₃''`, where `u₃' < u₃'' < -ℓ₃²`: as
`exists_smoothed_gluedLeafFamily` gives. Then at every point of
`(-64 δ², u₃'] × (δ, ∞) ∪ (-64 δ², u₂) × (r₁, ∞)`, `ψ` is smooth in `(u, r)`, its leaf is an
`i`-convex shape, and `∂ψ/∂u > 0`: the hypotheses of `contDiffAt_uncurry_leafOverR` and the
results after it, with `u₀ = -64 δ²` and `rₐ = r₁`. -/
theorem contDiffAt_isConvexShapeAt_deriv_pos_of_eq_gluedLeafFamily {χ : ℝ → ℝ → ℝ}
    {γ ℓ₃ u₃'' : ℝ} (h1 : ContDiffOn ℝ ∞ (χ 1) (Ioi δ))
    (hconvχ : ∀ ℓ ∈ Icc (-8 * δ) 1, ∀ r, δ < r → IsConvexShapeAt (χ ℓ) r)
    (hstd : ∀ ℓ ∈ Icc (-8 * δ) 1, ∀ r, γ ≤ r → χ ℓ r = √(64 * r ^ 2 + ℓ * |ℓ|))
    (hℓ₃ : ℓ₃ ∈ Ioo (-8 * δ) 0) {V : Set (ℝ × ℝ)} (hV : V ∈ 𝓝ˢ (Icc (-8 * δ) ℓ₃ ×ˢ Ioi δ))
    (hVχ : ContDiffOn ℝ ∞ (Function.uncurry χ) V)
    (hposχ : ∀ ℓ ∈ Icc (-8 * δ) ℓ₃, ∀ r, δ < r → 0 < deriv (fun ℓ' ↦ χ ℓ' r) ℓ)
    (hψ : ContDiffOn ℝ ∞ (Function.uncurry ψ) (Icc (-64 * δ ^ 2) u₂ ×ˢ Ici r₁))
    (hpos : ∀ x ∈ Icc (-64 * δ ^ 2) u₂ ×ˢ Ici r₁, 0 < deriv (fun u' ↦ ψ u' x.2) x.1)
    (hconv : ∀ x ∈ Icc (-64 * δ ^ 2) u₂ ×ˢ Ioi r₁, IsConvexShapeAt (ψ x.1) x.2)
    (hkeep : ∀ u ≤ u₃'', ψ u = gluedLeafFamily χ u) (hu₃' : u₃' < u₃'')
    (hu₃'' : u₃'' < -ℓ₃ ^ 2) :
    ∀ x ∈ Ioc (-64 * δ ^ 2) u₃' ×ˢ Ioi δ ∪ Ioo (-64 * δ ^ 2) u₂ ×ˢ Ioi r₁,
      ContDiffAt ℝ ∞ (Function.uncurry ψ) x ∧ IsConvexShapeAt (ψ x.1) x.2 ∧
        0 < deriv (fun u' ↦ ψ u' x.2) x.1 := by
  have hδ : 0 < δ := by linarith [hℓ₃.1, hℓ₃.2]
  obtain ⟨U, hUo, hUsub, hUs, hUm⟩ := exists_isOpen_gluedLeafFamily h1 hstd hℓ₃ hV hVχ hposχ
  rintro ⟨u, r⟩ (⟨⟨hu₀, hu⟩, hr⟩ | ⟨hu, hr⟩)
  · have hu1 : u ≤ 1 := by linarith [sq_nonneg ℓ₃]
    have hU : (u, r) ∈ U := hUsub (Or.inl (Or.inl ⟨⟨hu₀.le, by linarith⟩, hr⟩))
    -- Near the leaf `u`, `ψ` is the glued family.
    have hev : Function.uncurry ψ =ᶠ[𝓝 (u, r)] Function.uncurry (gluedLeafFamily χ) := by
      filter_upwards [continuous_fst.continuousAt.eventually
        (eventually_lt_nhds (hu.trans_lt hu₃'))] with p hp
      simp only [Function.uncurry_def, hkeep p.1 hp.le]
    refine ⟨(hUs.contDiffAt (hUo.mem_nhds hU)).congr_of_eventuallyEq hev, ?_, ?_⟩
    · rw [hkeep u (hu.trans hu₃'.le)]
      exact isConvexShapeAt_gluedLeafFamily hδ.le hconvχ ⟨hu₀.le, hu1⟩ hr
    · have hevu : (fun u' ↦ ψ u' r) =ᶠ[𝓝 u] fun u' ↦ gluedLeafFamily χ u' r := by
        filter_upwards [eventually_lt_nhds (hu.trans_lt hu₃')] with u' hu'
        rw [hkeep u' hu'.le]
      rw [hevu.deriv_eq]
      exact hUm _ hU hu₀.le
  · exact ⟨hψ.contDiffAt (prod_mem_nhds (Icc_mem_nhds hu.1 hu.2) (Ici_mem_nhds hr)),
      hconv _ ⟨Ioo_subset_Icc_self hu, hr⟩, hpos _ ⟨Ioo_subset_Icc_self hu, hr.out.le⟩⟩

end SymplecticGeometry

end
