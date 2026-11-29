/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Order.Monotone.Defs
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Glued
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import SymplecticGeometry.Analysis.Calculus.ContDiff.Prod
import SymplecticGeometry.Analysis.Calculus.Deriv.Inverse
import SymplecticGeometry.Analysis.Calculus.Deriv.MeanValue
import SymplecticGeometry.Analysis.Calculus.InverseFunctionTheorem.Family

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
hence strictly increasing in `r`, so that `leafOverR` inverts them; smoothness of `ψ` is asked
only at the point considered. The smoothness, the partial derivatives `∂/∂R = (∂ψ/∂r)⁻¹` and
`∂/∂u = -(∂ψ/∂u) / (∂ψ/∂r)`, and their signs hold at the heights of the points of the open set
`(u₀, u₃') × (δ, ∞) ∪ (u₀, u₂) × (rₐ, ∞)`, since they need the inverse on a neighbourhood; they
follow from `ContDiffAt.uncurry_to_local_left_inverse` and its companions
(`Analysis/Calculus/InverseFunctionTheorem/Family.lean`), which need no continuity of the
inverse.

## Main results

* `SymplecticGeometry.contDiffOn_and_strictMonoOn_apply_right`: `u ↦ ψ u rₐ` is smooth and
  strictly increasing on `[u₀, u₂]`.
* `SymplecticGeometry.leafOverR`: the leaf `ψ u` as a curve over `R`, and
  `SymplecticGeometry.leafOverR_apply_apply`: it inverts `ψ u` above its corner;
  `SymplecticGeometry.leafOverR_apply_apply_of_mem_Icc` and
  `SymplecticGeometry.deriv_leafOverR_of_contDiffAt`: the inverse and its slope `(∂ψ/∂r)⁻¹`
  leaf by leaf, for `u` in closed intervals and with `ψ u` only `C¹` in `r`.
* `SymplecticGeometry.contDiffAt_uncurry_leafOverR`: `(u, R) ↦ leafOverR ψ δ rₐ u₃' u R` is
  smooth; `SymplecticGeometry.deriv_leafOverR` and `SymplecticGeometry.deriv_leafOverR_left`:
  its partial derivatives, so that (`SymplecticGeometry.deriv_leafOverR_pos`,
  `SymplecticGeometry.deriv_leafOverR_left_neg`) it increases in `R` and, where `∂ψ/∂u > 0`,
  decreases in `u`.
* `SymplecticGeometry.isConvexShapeOverRAt_leafOverR`: each leaf over `R` satisfies the
  convexity criterion over `R` (`IsConvexShapeOverRAt`) at the heights of the points of `S` where
  `ψ u` is `C²`, by
  `isConvexShapeAt_iff_isConvexShapeOverRAt`.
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
  ⟨hs, strictMonoOn_of_deriv_pos (convex_Icc u₀ u₂) hs.continuousOn
    fun u hu ↦ hpos (u, rₐ) ⟨interior_subset hu, mem_Ici.2 hrₐ⟩⟩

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

/-- **`leafOverR` inverts the leaves above their corners.** Let `δ ≤ rₐ`, and let the leaves
`ψ u` be `i`-convex shapes at the points of `S = (u₀, u₃'] × (δ, ∞) ∪ (u₀, u₂) × (rₐ, ∞)`. Then
`leafOverR ψ δ rₐ u₃' u (ψ u r) = r` for `(u, r) ∈ S`. -/
theorem leafOverR_apply_apply (hδ : δ ≤ rₐ)
    (hconv : ∀ x ∈ Ioc u₀ u₃' ×ˢ Ioi δ ∪ Ioo u₀ u₂ ×ˢ Ioi rₐ, IsConvexShapeAt (ψ x.1) x.2)
    {u r : ℝ} (hx : (u, r) ∈ Ioc u₀ u₃' ×ˢ Ioi δ ∪ Ioo u₀ u₂ ×ˢ Ioi rₐ) :
    leafOverR ψ δ rₐ u₃' u (ψ u r) = r := by
  have key : ∀ c, (∀ r', c < r' → (u, r') ∈ Ioc u₀ u₃' ×ˢ Ioi δ ∪ Ioo u₀ u₂ ×ˢ Ioi rₐ) →
      c < r → Function.invFunOn (ψ u) (Ioi c) (ψ u r) = r := fun c hcS hr ↦
    (StrictMonoOn.of_forall_deriv_pos (convex_Ioi c) fun r' hr' ↦
      (hconv _ (hcS r' hr')).deriv_pos).injOn.leftInvOn_invFunOn hr
  by_cases hu : u ≤ u₃'
  · rw [leafOverR_of_le hu]
    have hu₀ : u₀ < u := by rcases hx with h | h <;> exact h.1.1
    refine key δ (fun r' hr' ↦ Or.inl ⟨⟨hu₀, hu⟩, hr'⟩) ?_
    rcases hx with h | h
    exacts [h.2, hδ.trans_lt h.2]
  · rw [leafOverR_of_lt (not_le.1 hu)]
    rcases hx with h | h
    · exact absurd h.1.2 hu
    · exact key rₐ (fun r' hr' ↦ Or.inr ⟨h.1, hr'⟩) h.2

/-- **`leafOverR` inverts the end leaves too.** Let `δ ≤ rₐ`, and let the leaves `ψ u` be
`i`-convex shapes at the points of `S = [u₀, u₃'] × (δ, ∞) ∪ [u₀, u₂] × (rₐ, ∞)`. Then
`leafOverR ψ δ rₐ u₃' u (ψ u r) = r` for `(u, r) ∈ S`, the leaves `u₀` and `u₂` included. -/
theorem leafOverR_apply_apply_of_mem_Icc (hδ : δ ≤ rₐ)
    (hconv : ∀ x ∈ Icc u₀ u₃' ×ˢ Ioi δ ∪ Icc u₀ u₂ ×ˢ Ioi rₐ, IsConvexShapeAt (ψ x.1) x.2)
    {u r : ℝ} (hx : (u, r) ∈ Icc u₀ u₃' ×ˢ Ioi δ ∪ Icc u₀ u₂ ×ˢ Ioi rₐ) :
    leafOverR ψ δ rₐ u₃' u (ψ u r) = r := by
  have key : ∀ c, (∀ r', c < r' → (u, r') ∈ Icc u₀ u₃' ×ˢ Ioi δ ∪ Icc u₀ u₂ ×ˢ Ioi rₐ) →
      c < r → Function.invFunOn (ψ u) (Ioi c) (ψ u r) = r := fun c hcS hr ↦
    (StrictMonoOn.of_forall_deriv_pos (convex_Ioi c) fun r' hr' ↦
      (hconv _ (hcS r' hr')).deriv_pos).injOn.leftInvOn_invFunOn hr
  by_cases hu : u ≤ u₃'
  · rw [leafOverR_of_le hu]
    have hu₀ : u₀ ≤ u := by rcases hx with h | h <;> exact h.1.1
    refine key δ (fun r' hr' ↦ Or.inl ⟨⟨hu₀, hu⟩, hr'⟩) ?_
    rcases hx with h | h
    exacts [h.2, hδ.trans_lt h.2]
  · rw [leafOverR_of_lt (not_le.1 hu)]
    rcases hx with h | h
    · exact absurd h.1.2 hu
    · exact key rₐ (fun r' hr' ↦ Or.inr ⟨h.1, hr'⟩) h.2

/-- **The slope of one leaf over `R`.** Let `δ ≤ rₐ`, and let the leaves `ψ u` be `i`-convex
shapes at the points of `S = [u₀, u₃'] × (δ, ∞) ∪ [u₀, u₂] × (rₐ, ∞)`. If `(u, r) ∈ S` and `ψ u`
is `C¹` at `r`, then the slope of `leafOverR ψ δ rₐ u₃' u` at `ψ u r` is `(∂ψ/∂r (u, r))⁻¹`.
Unlike `deriv_leafOverR`, this asks for no smoothness in `u`, and holds at the end leaves `u₀`
and `u₂` too. -/
theorem deriv_leafOverR_of_contDiffAt (hδ : δ ≤ rₐ)
    (hconv : ∀ x ∈ Icc u₀ u₃' ×ˢ Ioi δ ∪ Icc u₀ u₂ ×ˢ Ioi rₐ, IsConvexShapeAt (ψ x.1) x.2)
    {u r : ℝ} (hx : (u, r) ∈ Icc u₀ u₃' ×ˢ Ioi δ ∪ Icc u₀ u₂ ×ˢ Ioi rₐ)
    (hs : ContDiffAt ℝ 1 (ψ u) r) :
    deriv (leafOverR ψ δ rₐ u₃' u) (ψ u r) = (deriv (ψ u) r)⁻¹ := by
  refine hs.deriv_to_local_left_inverse one_ne_zero (hconv _ hx).deriv_pos.ne' ?_
  rcases hx with h | h
  · filter_upwards [Ioi_mem_nhds h.2] with y hy
    exact leafOverR_apply_apply_of_mem_Icc hδ hconv (Or.inl ⟨h.1, hy⟩)
  · filter_upwards [Ioi_mem_nhds h.2] with y hy
    exact leafOverR_apply_apply_of_mem_Icc hδ hconv (Or.inr ⟨h.1, hy⟩)

/-- Let `δ ≤ rₐ`, and let the leaves `ψ u` be `i`-convex shapes at the points of
`(u₀, u₃'] × (δ, ∞) ∪ (u₀, u₂) × (rₐ, ∞)`. Then `leafOverR ψ δ rₐ u₃'` inverts the family near
every point of the open set `(u₀, u₃') × (δ, ∞) ∪ (u₀, u₂) × (rₐ, ∞)`. -/
theorem eventually_leafOverR_apply_apply (hδ : δ ≤ rₐ)
    (hconv : ∀ x ∈ Ioc u₀ u₃' ×ˢ Ioi δ ∪ Ioo u₀ u₂ ×ˢ Ioi rₐ, IsConvexShapeAt (ψ x.1) x.2)
    {u r : ℝ} (hx : (u, r) ∈ Ioo u₀ u₃' ×ˢ Ioi δ ∪ Ioo u₀ u₂ ×ˢ Ioi rₐ) :
    ∀ᶠ p in 𝓝 (u, r), leafOverR ψ δ rₐ u₃' p.1 (ψ p.1 p.2) = p.2 := by
  filter_upwards [((isOpen_Ioo.prod isOpen_Ioi).union (isOpen_Ioo.prod isOpen_Ioi)).mem_nhds hx]
    with p hp
  exact leafOverR_apply_apply hδ hconv
    (union_subset_union_left _ (prod_mono Ioo_subset_Ioc_self subset_rfl) hp)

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
    deriv (leafOverR ψ δ rₐ u₃' u) (ψ u r) = (deriv (ψ u) r)⁻¹ :=
  hs.deriv_right_to_local_left_inverse hn
    (hconv _ (union_subset_union_left _ (prod_mono Ioo_subset_Ioc_self subset_rfl)
      hx)).deriv_pos.ne'
    (eventually_leafOverR_apply_apply hδ hconv hx)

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

/-- **The leaves over `R` are convex shapes over `R`.** Let `δ ≤ rₐ`, and let the leaves `ψ u`
be `i`-convex shapes at the points of `S = (u₀, u₃'] × (δ, ∞) ∪ (u₀, u₂) × (rₐ, ∞)`. If
`(u, r) ∈ S` and `ψ u` is `C²` at `r`, then `leafOverR ψ δ rₐ u₃' u` satisfies the criterion
over `R` at the height `ψ u r`. -/
theorem isConvexShapeOverRAt_leafOverR (hδ : δ ≤ rₐ)
    (hconv : ∀ x ∈ Ioc u₀ u₃' ×ˢ Ioi δ ∪ Ioo u₀ u₂ ×ˢ Ioi rₐ, IsConvexShapeAt (ψ x.1) x.2)
    {u r : ℝ} (hx : (u, r) ∈ Ioc u₀ u₃' ×ˢ Ioi δ ∪ Ioo u₀ u₂ ×ˢ Ioi rₐ)
    (hs : ContDiffAt ℝ 2 (ψ u) r) :
    IsConvexShapeOverRAt (leafOverR ψ δ rₐ u₃' u) (ψ u r) := by
  refine (isConvexShapeAt_iff_isConvexShapeOverRAt hs (hconv _ hx).deriv_pos ?_).1 (hconv _ hx)
  rcases hx with h | h
  · filter_upwards [Ioi_mem_nhds h.2] with y hy
    exact leafOverR_apply_apply hδ hconv (Or.inl ⟨h.1, hy⟩)
  · filter_upwards [Ioi_mem_nhds h.2] with y hy
    exact leafOverR_apply_apply hδ hconv (Or.inr ⟨h.1, hy⟩)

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
    · rw [hkeep u (hu.trans hu₃'.le), gluedLeafFamily_of_le_one hu1]
      exact hconvχ _ (signedSqrt_mem_Icc_neg_eight_mul hδ.le ⟨hu₀.le, hu1⟩) r hr
    · have hevu : (fun u' ↦ ψ u' r) =ᶠ[𝓝 u] fun u' ↦ gluedLeafFamily χ u' r := by
        filter_upwards [eventually_lt_nhds (hu.trans_lt hu₃')] with u' hu'
        rw [hkeep u' hu'.le]
      rw [hevu.deriv_eq]
      exact hUm _ hU hu₀.le
  · exact ⟨hψ.contDiffAt (prod_mem_nhds (Icc_mem_nhds hu.1 hu.2) (Ici_mem_nhds hr)),
      hconv _ ⟨Ioo_subset_Icc_self hu, hr⟩, hpos _ ⟨Ioo_subset_Icc_self hu, hr.out.le⟩⟩

end SymplecticGeometry

end
