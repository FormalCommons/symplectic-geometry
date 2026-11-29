/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.OverR
import TauCeti.Topology.Order.IntermediateValue

/-!
# The leaves with a low corner, and their slope over `R`

A step of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle.lean`). Let `χ` be a family as
given by `exists_convexShapeFamily_surround` for a constant `N`, with its radius `r₀`, and
`χ̃ = gluedLeafFamily χ`. The slope clause of that theorem gives `2 / 3 ≤ ∂χ/∂r` on `(δ, ∞)` for
the leaves whose corner `χ ℓ δ` lies below `N * (r₀ + δ)`. This file finds the first leaf `u_B`
past a leaf `u₃` at which `χ̃ · rₐ` reaches `N * (r₀ + δ)`, so that every leaf `u ∈ [u₃, u_B]`
has this slope bound, and carries the bound to the smoothed family `ψ` of
`exists_smoothed_gluedLeafFamily` (`CylinderLeaves/Smoothing.lean`) for `u ≤ u_B - ε`, and to
its leaves over `R` (`leafOverR`, `CylinderLeaves/OverR.lean`): their slope is below `1.55`.
For the other leaves, `u > u_B - ε`, it bounds the height `ψ u rₐ` from below instead.

## Main results

* `SymplecticGeometry.exists_gluedLeafFamily_apply_eq_forall_lt`: the leaf `u_B ∈ (u₃, 1)`, with
  `χ̃ u_B rₐ = N * (r₀ + δ)` and `χ̃ u rₐ < N * (r₀ + δ)` for `u ∈ [u₃, u_B)`.
* `SymplecticGeometry.two_div_three_le_deriv_gluedLeafFamily`: a leaf `u ∈ [-64 δ², 1]` with
  `χ̃ u rₐ ≤ N * (r₀ + δ)` has slope at least `2 / 3` on `(δ, ∞)`.
* `SymplecticGeometry.two_div_three_sub_le_deriv_of_le_sub`: the leaves `u ≤ u_B - ε` of the
  smoothed family have slope at least `2 / 3 - ε` on `(rₐ, ∞)`.
* `SymplecticGeometry.deriv_leafOverR_lt_of_le_sub`: for `ε ≤ 1 / 50`, their leaves over `R`
  have slope below `1.55` above the height `ψ u rₐ`.
* `SymplecticGeometry.exists_pos_forall_le_apply_of_sub_lt`: for `ε` small, given before the
  smoothing, and `ε ≤ δ`, the leaves `u > u_B - ε` of `ψ` have `N * (r₀ + δ) - 2 * δ ≤ ψ u rₐ`.
* `SymplecticGeometry.apply_one_lt_apply_of_lt`: the leaves `u > u₄` of `ψ` lie above `χ 1`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.5–4.6.
-/

public section

open Set Filter Topology
open scoped ContDiff

namespace SymplecticGeometry

variable {χ : ℝ → ℝ → ℝ} {δ N r₀ rₐ : ℝ}

/-- If `χ` is continuous on `[-8 δ, 1] × (δ, ∞)`, then for `δ < r` the glued family at the radius
`r`, `u ↦ gluedLeafFamily χ u r`, is continuous on `[-64 δ², 1]`. -/
theorem continuousOn_gluedLeafFamily_apply {r : ℝ} (hδ : 0 ≤ δ)
    (hcont : ContinuousOn (Function.uncurry χ) (Icc (-8 * δ) 1 ×ˢ Ioi δ)) (hr : δ < r) :
    ContinuousOn (fun u ↦ gluedLeafFamily χ u r) (Icc (-64 * δ ^ 2) 1) := by
  refine (hcont.comp ((continuous_signedSqrt.prodMk continuous_const).continuousOn)
    fun u hu ↦ ⟨signedSqrt_mem_Icc_neg_eight_mul hδ hu, hr⟩).congr fun u hu ↦ ?_
  simp [gluedLeafFamily_of_le_one hu.2]

/-- **The leaf `u_B`.** Let the leaves `ℓ ∈ [-8 δ, 1]` of `χ` be nondecreasing on
`[δ, ∞)`, with `χ` continuous on `[-8 δ, 1] × (δ, ∞)` and `1 < χ 1 δ`. Let `δ < rₐ ≤ r₀`,
`8 ≤ N` and `N * (r₀ + δ) ≤ 1`, and let `u₃ ∈ [-64 δ², 0]` be a leaf of the glued family that is
standard at `r₀`. Then there is a leaf `u_B ∈ (u₃, 1)` at which `u ↦ gluedLeafFamily χ u rₐ`
first reaches `N * (r₀ + δ)`: it equals `N * (r₀ + δ)` at `u_B`, and is smaller on `[u₃, u_B)`. -/
theorem exists_gluedLeafFamily_apply_eq_forall_lt {u₃ : ℝ} (hδ : 0 < δ)
    (hcont : ContinuousOn (Function.uncurry χ) (Icc (-8 * δ) 1 ×ˢ Ioi δ))
    (hmono : ∀ ℓ ∈ Icc (-8 * δ) 1, MonotoneOn (χ ℓ) (Ici δ)) (h1 : 1 < χ 1 δ)
    (hrₐ : δ < rₐ) (hrₐr₀ : rₐ ≤ r₀) (hN : 8 ≤ N) (hN1 : N * (r₀ + δ) ≤ 1)
    (hu₃ : u₃ ∈ Icc (-64 * δ ^ 2) 0) (hstd : gluedLeafFamily χ u₃ r₀ = √(64 * r₀ ^ 2 + u₃)) :
    ∃ uB ∈ Ioo u₃ 1, gluedLeafFamily χ uB rₐ = N * (r₀ + δ) ∧
      ∀ u ∈ Ico u₃ uB, gluedLeafFamily χ u rₐ < N * (r₀ + δ) := by
  have h1mem : (1 : ℝ) ∈ Icc (-8 * δ) 1 := ⟨by linarith, le_rfl⟩
  have hℓ₃ := signedSqrt_mem_Icc_neg_eight_mul hδ.le ⟨hu₃.1, hu₃.2.trans zero_le_one⟩
  have hc : ContinuousOn (fun u ↦ gluedLeafFamily χ u rₐ) (Icc u₃ 1) :=
    (continuousOn_gluedLeafFamily_apply hδ.le hcont hrₐ).mono (Icc_subset_Icc_left hu₃.1)
  have hlow : gluedLeafFamily χ u₃ rₐ < N * (r₀ + δ) := by
    have hr₀ : 0 < r₀ := hδ.trans (hrₐ.trans_le hrₐr₀)
    calc gluedLeafFamily χ u₃ rₐ ≤ gluedLeafFamily χ u₃ r₀ := by
          rw [gluedLeafFamily_of_le_one (hu₃.2.trans zero_le_one)]
          exact hmono _ hℓ₃ (mem_Ici.2 hrₐ.le) (mem_Ici.2 (hrₐ.le.trans hrₐr₀))
            hrₐr₀
      _ = √(64 * r₀ ^ 2 + u₃) := hstd
      _ ≤ √((8 * r₀) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [hu₃.2])
      _ = 8 * r₀ := Real.sqrt_sq (by positivity)
      _ < N * (r₀ + δ) := by nlinarith
  have hhigh : N * (r₀ + δ) < gluedLeafFamily χ 1 rₐ := by
    rw [gluedLeafFamily_one]
    exact hN1.trans_lt (h1.trans_le (hmono 1 h1mem (mem_Ici.2 le_rfl) (mem_Ici.2 hrₐ.le) hrₐ.le))
  -- The first crossing: Tau Ceti's first-crossing lemma, applied to `-χ̃ · rₐ`.
  have hu₃1 : u₃ < 1 := hu₃.2.trans_lt zero_lt_one
  obtain ⟨uB, huB, heq, hgt⟩ := (hc.neg.mono Ioo_subset_Icc_self).exists_mem_Ioo_eq_and_forall_gt
    (c := -(N * (r₀ + δ)))
    ((((hc u₃ (left_mem_Icc.2 hu₃1.le)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGT hu₃1)).eventually (eventually_lt_nhds hlow)).mono fun _ h ↦ neg_lt_neg h)
    (by
      obtain ⟨u, hu, hu'⟩ := intermediate_value_Ioo hu₃1.le hc ⟨hlow, hhigh⟩
      exact ⟨u, hu, by simp [hu']⟩)
  refine ⟨uB, huB, neg_injective heq, fun u hu ↦ ?_⟩
  rcases hu.1.eq_or_lt with rfl | h
  · exact hlow
  · exact neg_lt_neg_iff.1 (hgt u ⟨h, hu.2⟩)

/-- **The leaves with a low corner are steep.** Let the leaves `ℓ ∈ [-8 δ, 1]` of `χ` be
nondecreasing on `[δ, ∞)`, with slope at least `2 / 3` on `(δ, ∞)` wherever
`χ ℓ δ ≤ N * (r₀ + δ)`, as `exists_convexShapeFamily_surround` gives. For `δ ≤ rₐ`, a leaf
`u ∈ [-64 δ², 1]` of the glued family with `gluedLeafFamily χ u rₐ ≤ N * (r₀ + δ)` then has
slope at least `2 / 3` on `(δ, ∞)`. -/
theorem two_div_three_le_deriv_gluedLeafFamily {u : ℝ} (hδ : 0 ≤ δ)
    (hmono : ∀ ℓ ∈ Icc (-8 * δ) 1, MonotoneOn (χ ℓ) (Ici δ))
    (hslope : ∀ ℓ ∈ Icc (-8 * δ) 1, χ ℓ δ ≤ N * (r₀ + δ) → ∀ r, δ < r → 2 / 3 ≤ deriv (χ ℓ) r)
    (hu : u ∈ Icc (-64 * δ ^ 2) 1) (hrₐ : δ ≤ rₐ) (hle : gluedLeafFamily χ u rₐ ≤ N * (r₀ + δ))
    {r : ℝ} (hr : δ < r) : 2 / 3 ≤ deriv (gluedLeafFamily χ u) r := by
  rw [gluedLeafFamily_of_le_one hu.2] at hle ⊢
  have hℓ := signedSqrt_mem_Icc_neg_eight_mul hδ hu
  exact hslope _ hℓ (((hmono _ hℓ) (mem_Ici.2 le_rfl) (mem_Ici.2 hrₐ) hrₐ).trans hle)
    r hr

variable {ψ : ℝ → ℝ → ℝ} {u₃ u₃' u₄ r₂ uB ε : ℝ}

/-- **The slope of the smoothed leaves below `u_B - ε`.** Let `χ` be as in
`two_div_three_le_deriv_gluedLeafFamily` with `δ ≤ rₐ`, and let `ψ` be a family with the
clauses of `exists_smoothed_gluedLeafFamily` used here, on the rectangle `[u₃, u₄] × [rₐ, r₂]` and
for some `ε ≥ 0`: it is the glued family outside the rectangle and on the leaves `u ≤ u₃'`, where
`u₃ ≤ u₃'`; it is nondecreasing in `u` at the radius `rₐ` on `[-64 δ², u₃]`; and its slopes on
the rectangle lose at most `ε` against those of the leaves `u'` of the glued family with
`u₃ ≤ u' ≤ min u₄ (u + ε)`. Let `-64 δ² ≤ u₃ ≤ u_B ≤ min u₄ 1` with
`gluedLeafFamily χ u rₐ ≤ N * (r₀ + δ)` for `u ∈ [u₃, u_B]`, as
`exists_gluedLeafFamily_apply_eq_forall_lt` gives. Then every leaf `u ∈ [-64 δ², u_B - ε]` of
`ψ` has slope at least `2 / 3 - ε` on `(rₐ, ∞)`. -/
theorem two_div_three_sub_le_deriv_of_le_sub (hδ : 0 ≤ δ)
    (hmono : ∀ ℓ ∈ Icc (-8 * δ) 1, MonotoneOn (χ ℓ) (Ici δ))
    (hslope : ∀ ℓ ∈ Icc (-8 * δ) 1, χ ℓ δ ≤ N * (r₀ + δ) → ∀ r, δ < r → 2 / 3 ≤ deriv (χ ℓ) r)
    (hrₐ : δ ≤ rₐ) (hglued : ∀ x ∉ Icc u₃ u₄ ×ˢ Icc rₐ r₂, ψ x.1 x.2 = gluedLeafFamily χ x.1 x.2)
    (hkeep : ∀ u ≤ u₃', ψ u = gluedLeafFamily χ u) (hu₃' : u₃ ≤ u₃')
    (hmonoψ : MonotoneOn (fun u ↦ ψ u rₐ) (Icc (-64 * δ ^ 2) u₃))
    (hψslope : ∀ u ∈ Icc u₃ u₄, ∀ r ∈ Ioc rₐ r₂, ∀ μ : ℝ,
      (∀ u' ∈ Icc u₃ (min u₄ (u + ε)), μ ≤ deriv (gluedLeafFamily χ u') r) →
        μ - ε ≤ deriv (ψ u) r)
    (hε : 0 ≤ ε) (hu₃ : -64 * δ ^ 2 ≤ u₃) (hu₃B : u₃ ≤ uB) (hB₄ : uB ≤ u₄) (hB1 : uB ≤ 1)
    (hB : ∀ u ∈ Icc u₃ uB, gluedLeafFamily χ u rₐ ≤ N * (r₀ + δ))
    {u : ℝ} (hu : u ∈ Icc (-64 * δ ^ 2) (uB - ε)) {r : ℝ} (hr : rₐ < r) :
    2 / 3 - ε ≤ deriv (ψ u) r := by
  -- Every leaf `u' ∈ [-64 δ², u_B]` of the glued family has slope at least `2 / 3`.
  have hsteep : ∀ u' ∈ Icc (-64 * δ ^ 2) uB, ∀ r', δ < r' →
      2 / 3 ≤ deriv (gluedLeafFamily χ u') r' := by
    intro u' hu' r' hr'
    refine two_div_three_le_deriv_gluedLeafFamily hδ hmono hslope ⟨hu'.1, hu'.2.trans hB1⟩ hrₐ
      ?_ hr'
    rcases le_total u' u₃ with h | h
    · calc gluedLeafFamily χ u' rₐ = ψ u' rₐ := by rw [hkeep u' (h.trans hu₃')]
        _ ≤ ψ u₃ rₐ := hmonoψ ⟨hu'.1, h⟩ ⟨hu₃, le_rfl⟩ h
        _ = gluedLeafFamily χ u₃ rₐ := by rw [hkeep u₃ hu₃']
        _ ≤ N * (r₀ + δ) := hB u₃ ⟨le_rfl, hu₃B⟩
    · exact hB u' ⟨h, hu'.2⟩
  have huB : u ≤ uB := hu.2.trans (by linarith)
  have hr' : δ < r := hrₐ.trans_lt hr
  rcases lt_or_ge u u₃ with h | h
  · rw [hkeep u (h.le.trans hu₃')]
    linarith [hsteep u ⟨hu.1, huB⟩ r hr']
  rcases le_or_gt r r₂ with hr₂ | hr₂
  · refine hψslope u ⟨h, huB.trans hB₄⟩ r ⟨hr, hr₂⟩ _ fun u' hu' ↦ hsteep u' ?_ r hr'
    exact ⟨hu₃.trans hu'.1, hu'.2.trans ((min_le_right _ _).trans (by linarith [hu.2]))⟩
  · -- Beyond `r₂`, `ψ u` is the glued leaf near `r`.
    have hev : ψ u =ᶠ[𝓝 r] gluedLeafFamily χ u := by
      filter_upwards [eventually_gt_nhds hr₂] with r' hr'
      exact hglued (u, r') fun hx ↦ hr'.not_ge hx.2.2
    rw [hev.deriv_eq]
    linarith [hsteep u ⟨hu.1, huB⟩ r hr']

/-- **The slope of the smoothed leaves over `R` below `u_B - ε`.** Under the hypotheses of
`two_div_three_sub_le_deriv_of_le_sub`, let moreover `ε ≤ 1 / 50`, `u₄ < u₂`, let `ψ` be smooth
in `(u, r)` on `[-64 δ², u₂] × [rₐ, ∞)`, and let its leaves be `i`-convex shapes at the points of
`(-64 δ², u₃'] × (δ, ∞) ∪ (-64 δ², u₂) × (rₐ, ∞)`. Then for every `u ∈ (-64 δ², u_B - ε]` and
`r > rₐ`, the slope of the leaf over `R`, `leafOverR ψ δ rₐ u₃' u`, at the height `ψ u r` is
below `1.55`. -/
theorem deriv_leafOverR_apply_lt_of_le_sub {u₂ : ℝ} (hδ : 0 ≤ δ)
    (hmono : ∀ ℓ ∈ Icc (-8 * δ) 1, MonotoneOn (χ ℓ) (Ici δ))
    (hslope : ∀ ℓ ∈ Icc (-8 * δ) 1, χ ℓ δ ≤ N * (r₀ + δ) → ∀ r, δ < r → 2 / 3 ≤ deriv (χ ℓ) r)
    (hrₐ : δ ≤ rₐ) (hglued : ∀ x ∉ Icc u₃ u₄ ×ˢ Icc rₐ r₂, ψ x.1 x.2 = gluedLeafFamily χ x.1 x.2)
    (hkeep : ∀ u ≤ u₃', ψ u = gluedLeafFamily χ u) (hu₃' : u₃ ≤ u₃')
    (hmonoψ : MonotoneOn (fun u ↦ ψ u rₐ) (Icc (-64 * δ ^ 2) u₃))
    (hψslope : ∀ u ∈ Icc u₃ u₄, ∀ r ∈ Ioc rₐ r₂, ∀ μ : ℝ,
      (∀ u' ∈ Icc u₃ (min u₄ (u + ε)), μ ≤ deriv (gluedLeafFamily χ u') r) →
        μ - ε ≤ deriv (ψ u) r)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 50) (hu₃ : -64 * δ ^ 2 ≤ u₃) (hu₃B : u₃ ≤ uB) (hB₄ : uB ≤ u₄)
    (hB1 : uB ≤ 1) (hB : ∀ u ∈ Icc u₃ uB, gluedLeafFamily χ u rₐ ≤ N * (r₀ + δ))
    (hu₄ : u₄ < u₂) (hψ : ContDiffOn ℝ ∞ (Function.uncurry ψ) (Icc (-64 * δ ^ 2) u₂ ×ˢ Ici rₐ))
    (hconv : ∀ x ∈ Ioc (-64 * δ ^ 2) u₃' ×ˢ Ioi δ ∪ Ioo (-64 * δ ^ 2) u₂ ×ˢ Ioi rₐ,
      IsConvexShapeAt (ψ x.1) x.2)
    {u : ℝ} (hu : u ∈ Ioc (-64 * δ ^ 2) (uB - ε)) {r : ℝ} (hr : rₐ < r) :
    deriv (leafOverR ψ δ rₐ u₃' u) (ψ u r) < 1.55 := by
  have hu₂ : u < u₂ := by linarith [hu.2]
  have hx : (u, r) ∈ Ioo (-64 * δ ^ 2) u₃' ×ˢ Ioi δ ∪ Ioo (-64 * δ ^ 2) u₂ ×ˢ Ioi rₐ :=
    Or.inr ⟨⟨hu.1, hu₂⟩, hr⟩
  have hs : ContDiffAt ℝ ∞ (Function.uncurry ψ) (u, r) :=
    hψ.contDiffAt (prod_mem_nhds (Icc_mem_nhds hu.1 hu₂) (Ici_mem_nhds hr))
  rw [deriv_leafOverR (by simp) hrₐ hconv hx hs]
  have h := two_div_three_sub_le_deriv_of_le_sub hδ hmono hslope hrₐ hglued hkeep hu₃' hmonoψ
    hψslope hε hu₃ hu₃B hB₄ hB1 hB (Ioc_subset_Icc_self hu) hr
  have h0 : (0 : ℝ) < 2 / 3 - ε := by linarith
  calc (deriv (ψ u) r)⁻¹ ≤ (2 / 3 - ε)⁻¹ := inv_anti₀ h0 h
    _ ≤ (2 / 3 - 1 / 50)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    _ < 1.55 := by norm_num

/-- **The slope of the smoothed leaves over `R` below `u_B - ε`, at every height.** Under the
hypotheses of `deriv_leafOverR_apply_lt_of_le_sub`, let moreover the leaves `u ≥ -64 δ²` of `ψ`
be the standard leaves `√(64 r² + u)` from `r₂` on. Then for every `u ∈ (-64 δ², u_B - ε]`, the
slope of the leaf over `R`, `leafOverR ψ δ rₐ u₃' u`, is below `1.55` at every height
`R > ψ u rₐ`. -/
theorem deriv_leafOverR_lt_of_le_sub {u₂ : ℝ} (hδ : 0 ≤ δ)
    (hmono : ∀ ℓ ∈ Icc (-8 * δ) 1, MonotoneOn (χ ℓ) (Ici δ))
    (hslope : ∀ ℓ ∈ Icc (-8 * δ) 1, χ ℓ δ ≤ N * (r₀ + δ) → ∀ r, δ < r → 2 / 3 ≤ deriv (χ ℓ) r)
    (hrₐ : δ ≤ rₐ) (hglued : ∀ x ∉ Icc u₃ u₄ ×ˢ Icc rₐ r₂, ψ x.1 x.2 = gluedLeafFamily χ x.1 x.2)
    (hkeep : ∀ u ≤ u₃', ψ u = gluedLeafFamily χ u) (hu₃' : u₃ ≤ u₃')
    (hmonoψ : MonotoneOn (fun u ↦ ψ u rₐ) (Icc (-64 * δ ^ 2) u₃))
    (hψslope : ∀ u ∈ Icc u₃ u₄, ∀ r ∈ Ioc rₐ r₂, ∀ μ : ℝ,
      (∀ u' ∈ Icc u₃ (min u₄ (u + ε)), μ ≤ deriv (gluedLeafFamily χ u') r) →
        μ - ε ≤ deriv (ψ u) r)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 50) (hu₃ : -64 * δ ^ 2 ≤ u₃) (hu₃B : u₃ ≤ uB) (hB₄ : uB ≤ u₄)
    (hB1 : uB ≤ 1) (hB : ∀ u ∈ Icc u₃ uB, gluedLeafFamily χ u rₐ ≤ N * (r₀ + δ))
    (hu₄ : u₄ < u₂) (hψ : ContDiffOn ℝ ∞ (Function.uncurry ψ) (Icc (-64 * δ ^ 2) u₂ ×ˢ Ici rₐ))
    (hconv : ∀ x ∈ Ioc (-64 * δ ^ 2) u₃' ×ˢ Ioi δ ∪ Ioo (-64 * δ ^ 2) u₂ ×ˢ Ioi rₐ,
      IsConvexShapeAt (ψ x.1) x.2)
    (hstd : ∀ u, -64 * δ ^ 2 ≤ u → ∀ r, r₂ ≤ r → ψ u r = √(64 * r ^ 2 + u))
    {u : ℝ} (hu : u ∈ Ioc (-64 * δ ^ 2) (uB - ε)) {R : ℝ} (hR : ψ u rₐ < R) :
    deriv (leafOverR ψ δ rₐ u₃' u) R < 1.55 := by
  -- The leaf `ψ u` reaches the height `R` at some radius `r > rₐ`, by the intermediate value
  -- theorem on `[rₐ, ρ]`, where the standard leaf is above `R`.
  set ρ := max (max r₂ rₐ) (|R| + δ)
  have hρR : R ≤ ψ u ρ := by
    rw [hstd u hu.1.le ρ ((le_max_left _ _).trans (le_max_left _ _))]
    have hρ : |R| + δ ≤ ρ := le_max_right _ _
    refine (le_abs_self R).trans (Real.abs_le_sqrt ?_)
    nlinarith [abs_nonneg R, sq_abs R, hu.1]
  have hu₂ : u ∈ Icc (-64 * δ ^ 2) u₂ := ⟨hu.1.le, by linarith [hu.2]⟩
  have hcont : ContinuousOn (ψ u) (Icc rₐ ρ) :=
    (ContinuousOn.uncurry_left u hu₂ hψ.continuousOn).mono fun r hr ↦ hr.1
  obtain ⟨r, hr, rfl⟩ := intermediate_value_Icc ((le_max_right _ _).trans (le_max_left _ _))
    hcont ⟨hR.le, hρR⟩
  exact deriv_leafOverR_apply_lt_of_le_sub hδ hmono hslope hrₐ hglued hkeep hu₃' hmonoψ hψslope
    hε hε' hu₃ hu₃B hB₄ hB1 hB hu₄ hψ hconv hu (lt_of_le_of_ne hr.1 fun h ↦ hR.ne (h ▸ rfl))

/-- **The smoothed leaves past `u_B - ε` are high at `rₐ`.** Let `χ` be continuous on
`[-8 δ, 1] × (δ, ∞)`, with its leaves `ℓ ∈ [-8 δ, 1]` below the top leaf `χ 1` on `(δ, ∞)`, let
`0 < δ < rₐ`, and let `-64 δ² ≤ u₃ < u_B ≤ 1` with `gluedLeafFamily χ u_B rₐ = N * (r₀ + δ)`, as
`exists_gluedLeafFamily_apply_eq_forall_lt` gives. Then there is `ε₀ > 0` with the following
property, for every `ε ≤ min ε₀ δ`. Let `ψ` be a family with the clauses of
`exists_smoothed_gluedLeafFamily` used here, on the rectangle `[u₃, u₄] × [rₐ, r₂]` with
`1 ≤ u₄` and `rₐ ≤ r₂`, for this `ε`: it is the glued family outside the rectangle, and on the
rectangle `gluedLeafFamily χ u' r - ε ≤ ψ u r` for `u' ∈ [u₃, u - ε]`. Then
`N * (r₀ + δ) - 2 * δ ≤ ψ u rₐ` for every `u > u_B - ε`. -/
theorem exists_pos_forall_le_apply_of_sub_lt {uB : ℝ} (hδ : 0 < δ)
    (hcont : ContinuousOn (Function.uncurry χ) (Icc (-8 * δ) 1 ×ˢ Ioi δ))
    (htop : ∀ ℓ ∈ Icc (-8 * δ) 1, ∀ r, δ < r → χ ℓ r ≤ χ 1 r) (hrₐ : δ < rₐ)
    (hu₃ : -64 * δ ^ 2 ≤ u₃) (hu₃B : u₃ < uB) (hB1 : uB ≤ 1)
    (hB : gluedLeafFamily χ uB rₐ = N * (r₀ + δ)) :
    ∃ ε₀ > 0, ∀ ε ≤ ε₀, ε ≤ δ → ∀ (ψ : ℝ → ℝ → ℝ) (u₄ r₂ : ℝ), 1 ≤ u₄ → rₐ ≤ r₂ →
      (∀ x ∉ Icc u₃ u₄ ×ˢ Icc rₐ r₂, ψ x.1 x.2 = gluedLeafFamily χ x.1 x.2) →
      (∀ u ∈ Icc u₃ u₄, ∀ u' ∈ Icc u₃ (u - ε), ∀ r ∈ Icc rₐ r₂,
        gluedLeafFamily χ u' r - ε ≤ ψ u r) →
      ∀ u, uB - ε < u → N * (r₀ + δ) - 2 * δ ≤ ψ u rₐ := by
  -- `u' ↦ χ̃ u' rₐ` stays above `N * (r₀ + δ) - δ` within `η` of `u_B`, on `[-64 δ², 1]`.
  obtain ⟨η, hη, hηB⟩ := Metric.continuousWithinAt_iff.1
    (continuousOn_gluedLeafFamily_apply hδ.le hcont hrₐ uB ⟨hu₃.trans hu₃B.le, hB1⟩) δ hδ
  refine ⟨min (η / 3) ((uB - u₃) / 2), lt_min (by positivity) (by linarith), ?_⟩
  intro ε hε hεδ ψ u₄ r₂ hu₄ hr₂ hglued hval u hu
  have hεη : ε ≤ η / 3 := hε.trans (min_le_left _ _)
  have hεB : ε ≤ (uB - u₃) / 2 := hε.trans (min_le_right _ _)
  rcases le_or_gt u u₄ with hu₄' | hu₄'
  · -- On the rectangle, the value bound with `u' = min u_B (u - ε)`.
    have hu' : min uB (u - ε) ∈ Icc u₃ (u - ε) :=
      ⟨le_min hu₃B.le (by linarith), min_le_right _ _⟩
    have hd : dist (min uB (u - ε)) uB < η := by
      rw [Real.dist_eq, abs_lt]
      constructor
      · rcases min_cases uB (u - ε) with h | h <;> linarith [h.1]
      · linarith [min_le_left uB (u - ε)]
    have h := hηB ⟨hu₃.trans hu'.1, (min_le_left _ _).trans hB1⟩ hd
    rw [Real.dist_eq, abs_lt, hB] at h
    linarith [hval u ⟨by linarith, hu₄'⟩ _ hu' rₐ ⟨le_rfl, hr₂⟩, h.1]
  · -- Past `u₄ ≥ 1`, `ψ u` is the leaf `u > 1` of the glued family, above the leaf `u_B`.
    rw [hglued (u, rₐ) fun h ↦ hu₄'.not_ge h.1.2]
    have h := gluedLeafFamily_lt hδ.le htop (hu₄.trans_lt hu₄')
      ⟨hu₃.trans hu₃B.le, hB1.trans_lt (hu₄.trans_lt hu₄')⟩ hrₐ
    rw [hB] at h
    linarith

/-- **The smoothed leaves past `u₄` lie above the top leaf.** Let `ψ` be the glued family
outside a rectangle `[u₃, u₄] × [r₁, r₂]` with `1 ≤ u₄`, as `exists_smoothed_gluedLeafFamily`
gives. Then every leaf `u > u₄` of `ψ` lies strictly above the top leaf `χ 1`. -/
theorem apply_one_lt_apply_of_lt {r₁ : ℝ}
    (hglued : ∀ x ∉ Icc u₃ u₄ ×ˢ Icc r₁ r₂, ψ x.1 x.2 = gluedLeafFamily χ x.1 x.2)
    (hu₄ : 1 ≤ u₄) {u : ℝ} (hu : u₄ < u) (r : ℝ) : χ 1 r < ψ u r := by
  rw [hglued (u, r) fun h ↦ hu.not_ge h.1.2, gluedLeafFamily_of_one_le (hu₄.trans hu.le)]
  exact lt_leafContinuation (hu₄.trans_lt hu)

end SymplecticGeometry

end
