/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Glued
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ShapeFoliation.Smoothing
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.SpecialShape
import SymplecticGeometry.Topology.Constructions.SumProd

/-!
# The smoothed family of leaves near the cylinder

A step of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle.lean`), which the book does not
have. The glued family `gluedLeafFamily χ` (`CylinderLeaves/Glued.lean`) of a family `χ` as given
by `exists_convexShapeFamily_surround` is smooth in `(u, r)` near the low leaves, past `u = 1`
and where the leaves are standard, but not in between. This file smooths it once, by
`exists_shapeFoliation_bounded_below` (`Surround/ShapeFoliation/Smoothing.lean`), on a rectangle
`Q = [u₃, u₄] × [r₁, r₂]` with `-64 δ² < u₃ < -ℓ₃²`, `δ < r₁ < r₂`, `r₂` above the radius from
which the leaves are standard and `u₄ > 1` close to `1`, and keeps the glued family outside `Q`.

## Main results

* `SymplecticGeometry.exists_smoothed_gluedLeafFamily`: the smoothed family `ψ`. It is the glued
  family outside `Q`; it is smooth in `(u, r)` on `[-64 δ², u₂] × [r₁, ∞)`, with `∂ψ/∂u > 0`
  there, and its leaves are `i`-convex shapes on `(r₁, ∞)` and standard from `r₂` on. It keeps
  the glued family on the leaves `u ≤ u₃'` for every `u₃'` a little above `u₃`, and on
  `[r₃, ∞)` for every `r₃` a little below `r₂`. On `Q` it has the two bounds from below of
  `exists_shapeFoliation_bounded_below`, in value and in slope, for a given `ε > 0`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Proposition 3.25 and §4.6.
-/

public section

open Set Filter Topology
open scoped ContDiff

namespace SymplecticGeometry

variable {χ : ℝ → ℝ → ℝ} {δ : ℝ}

/-- **The smoothed family of leaves near the cylinder.** Let `χ` be a family with the clauses
of `exists_convexShapeFamily_surround` that are listed as hypotheses here, for a radius `γ` from
which its leaves are standard and some `ℓ₃ ∈ (-8 δ, 0)`. Let `-64 δ² < u₃ < -ℓ₃²`,
`δ < r₁ < r₂` and `γ < r₂`, and write `Q = [u₃, u₄] × [r₁, r₂]`. For every `u₂ > 1` close enough
to `1`, every `u₄ ∈ (1, u₂)` and every `ε > 0` there is a family `ψ` such that
* `ψ` is the glued family `gluedLeafFamily χ` outside `Q`;
* `ψ` is smooth in `(u, r)` on `[-64 δ², u₂] × [r₁, ∞)`, with `∂ψ/∂u > 0` there, and its leaves
  are `i`-convex shapes at every point of `[-64 δ², u₂] × (r₁, ∞)`;
* the leaves `u ≥ -64 δ²` of `ψ` are the standard leaves `√(64 r² + u)` from `r₂` on;
* for every `u₃'` a little above `u₃`, the leaves `u ≤ u₃'` of `ψ` are those of the glued
  family, and for every `r₃` a little below `r₂`, `ψ` is the glued family on `ℝ × [r₃, ∞)`;
* on `Q`, `ψ u r ≥ gluedLeafFamily χ u' r - ε` for `u' ∈ [u₃, u - ε]`, and for `r ∈ (r₁, r₂]`
  the slope of `ψ u` at `r` is at least `μ - ε` for every lower bound `μ` of the slopes at `r`
  of the leaves `u' ∈ [u₃, min u₄ (u + ε)]` of the glued family. -/
theorem exists_smoothed_gluedLeafFamily {γ ℓ₃ u₃ r₁ r₂ : ℝ}
    (hcont : ∀ k ≤ 2, ContinuousOn (fun q : ℝ × ℝ ↦ iteratedDeriv k (χ q.1) q.2)
      (Icc (-8 * δ) 1 ×ˢ Ioi δ))
    (hχ : ∀ ℓ ∈ Icc (-8 * δ) 1, ContDiffOn ℝ ∞ (χ ℓ) (Ioi δ))
    (hconv : ∀ ℓ ∈ Icc (-8 * δ) 1, ∀ r, δ < r → IsConvexShapeAt (χ ℓ) r)
    (hstd : ∀ ℓ ∈ Icc (-8 * δ) 1, ∀ r, γ ≤ r → χ ℓ r = √(64 * r ^ 2 + ℓ * |ℓ|))
    (hℓ₃ : ℓ₃ ∈ Ioo (-8 * δ) 0) {V : Set (ℝ × ℝ)} (hV : V ∈ 𝓝ˢ (Icc (-8 * δ) ℓ₃ ×ˢ Ioi δ))
    (hVχ : ContDiffOn ℝ ∞ (Function.uncurry χ) V)
    (hpos : ∀ ℓ ∈ Icc (-8 * δ) ℓ₃, ∀ r, δ < r → 0 < deriv (fun ℓ' ↦ χ ℓ' r) ℓ)
    (htop : ∀ ℓ ∈ Icc (-8 * δ) 1, ∀ r, δ < r → χ ℓ r ≤ χ 1 r)
    (hu₃ : u₃ ∈ Ioo (-64 * δ ^ 2) (-ℓ₃ ^ 2)) (hr₁ : δ < r₁) (hr₂ : γ < r₂) (hr : r₁ < r₂) :
    ∀ᶠ u₂ in 𝓝[>] 1, ∀ u₄ ∈ Ioo 1 u₂, ∀ ε > 0, ∃ ψ : ℝ → ℝ → ℝ,
      (∀ x ∉ Icc u₃ u₄ ×ˢ Icc r₁ r₂, ψ x.1 x.2 = gluedLeafFamily χ x.1 x.2) ∧
      ContDiffOn ℝ ∞ (Function.uncurry ψ) (Icc (-64 * δ ^ 2) u₂ ×ˢ Ici r₁) ∧
      (∀ x ∈ Icc (-64 * δ ^ 2) u₂ ×ˢ Ici r₁, 0 < deriv (fun u' ↦ ψ u' x.2) x.1) ∧
      (∀ x ∈ Icc (-64 * δ ^ 2) u₂ ×ˢ Ioi r₁, IsConvexShapeAt (ψ x.1) x.2) ∧
      (∀ u, -64 * δ ^ 2 ≤ u → ∀ r, r₂ ≤ r → ψ u r = √(64 * r ^ 2 + u)) ∧
      (∀ᶠ u₃' in 𝓝[>] u₃, ∀ u ≤ u₃', ψ u = gluedLeafFamily χ u) ∧
      (∀ᶠ r₃ in 𝓝[<] r₂, ∀ u r, r₃ ≤ r → ψ u r = gluedLeafFamily χ u r) ∧
      (∀ u ∈ Icc u₃ u₄, ∀ u' ∈ Icc u₃ (u - ε), ∀ r ∈ Icc r₁ r₂,
        gluedLeafFamily χ u' r - ε ≤ ψ u r) ∧
      (∀ u ∈ Icc u₃ u₄, ∀ r ∈ Ioc r₁ r₂, ∀ μ : ℝ,
        (∀ u' ∈ Icc u₃ (min u₄ (u + ε)), μ ≤ deriv (gluedLeafFamily χ u') r) →
          μ - ε ≤ deriv (ψ u) r) := by
  classical
  have hδ : 0 < δ := by linarith [hℓ₃.1, hℓ₃.2]
  have h1 : (1 : ℝ) ∈ Icc (-8 * δ) 1 := ⟨by linarith, le_rfl⟩
  have hu₃0 : u₃ < 0 := hu₃.2.trans_le (by nlinarith [sq_nonneg ℓ₃])
  have hsub : Icc r₁ r₂ ⊆ Ioi δ := fun r hr ↦ hr₁.trans_le hr.1
  -- The open set on which the glued family is smooth and increasing in `u`.
  obtain ⟨G, hGo, hGsub, hGs, hGm⟩ := exists_isOpen_gluedLeafFamily (hχ 1 h1) hstd hℓ₃ hV hVχ hpos
  -- The leaves of the continuation near `u = 1` are convex shapes on `[r₁, r₂]`.
  obtain ⟨η, hη, hη'⟩ := exists_forall_isConvexShapeAt_leafContinuation (χ₁ := χ 1)
    (fun r hr ↦ ((hχ 1 h1).of_le (by simp)).contDiffAt (Ioi_mem_nhds (hsub hr)))
    fun r hr ↦ hconv 1 h1 r (hsub hr)
  obtain ⟨b, hb1, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (eventually_gluedLeafFamily_hypotheses hcont hχ hconv hstd hℓ₃ hV hVχ hpos htop hu₃ hr₁ hr₂
      hr.le)
  filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < min b (1 + η) from lt_min hb1 (by linarith))]
    with u₂ hu₂ u₄ hu₄ ε hε
  have hu₂b : u₂ < b := hu₂.2.trans_le (min_le_left _ _)
  have hu₂η : u₂ < 1 + η := hu₂.2.trans_le (min_le_right _ _)
  -- The leaves of the glued family are convex shapes on `[-64 δ², u₂] × (r₁, ∞)`.
  have hglconv : ∀ x ∈ Icc (-64 * δ ^ 2) u₂ ×ˢ Ioi r₁,
      IsConvexShapeAt (gluedLeafFamily χ x.1) x.2 := by
    rintro ⟨u, r⟩ ⟨hu, hr'⟩
    simp only [mem_Ioi] at hr' ⊢
    rcases le_or_gt u 1 with h | h
    · rw [gluedLeafFamily_of_le_one h]
      exact hconv _ (signedSqrt_mem_Icc_neg_eight_mul hδ.le ⟨hu.1, h⟩) _ (hr₁.trans hr')
    rcases le_or_gt r r₂ with h' | h'
    · rw [gluedLeafFamily_of_one_le h.le]
      exact hη' _ (by rw [abs_of_pos (by linarith)]; linarith [hu.2]) _ ⟨hr'.le, h'⟩
    · refine IsConvexShapeAt.congr_of_eventuallyEq ?_ (show gluedLeafFamily χ u =ᶠ[𝓝 r]
          fun r ↦ √(64 * r ^ 2 - -u) from ?_)
      · exact isConvexShapeAt_sqrt_sub (by norm_num) (hδ.trans (hr₁.trans hr')) (by
          nlinarith [hu.1, hr₁.trans hr'])
      · filter_upwards [Ioi_mem_nhds (hr₂.trans h')] with r' hr''
        rw [sub_neg_eq_add]
        exact gluedLeafFamily_eq_sqrt hδ.le hstd hu.1 hr''.out.le
  -- The hypotheses of the smoothing on `Q`, and the smoothing `ψ₀`.
  obtain ⟨hC2, hc, hcont', htop', U, hU, hUs, hUm⟩ := hb ⟨hu₄.1, hu₄.2.trans hu₂b⟩
  set Q := Icc u₃ u₄ ×ˢ Icc r₁ r₂ with hQ
  set E : Set (ℝ × ℝ) := {u₃, u₄} ×ˢ Icc r₁ r₂ ∪ Icc u₃ u₄ ×ˢ {r₂} with hE
  have hu₃₄ : u₃ < u₄ := hu₃0.trans (zero_lt_one.trans hu₄.1)
  obtain ⟨ψ₀, hs₀, hc₀, hm₀, heq₀, hval₀, hslope₀⟩ :=
    exists_shapeFoliation_bounded_below (hδ.trans hr₁) hu₃₄ hr hC2 hc hcont' htop' hU hUs hUm hε
  -- An open `W ⊇ E` on which `ψ₀` is the glued family, which is smooth and increasing there.
  obtain ⟨W, hWo, hEW, hWsub⟩ := mem_nhdsSet_iff_exists.1 (inter_mem heq₀ hU)
  have hW0 : ∀ x ∈ W, ψ₀ x.1 x.2 = gluedLeafFamily χ x.1 x.2 := fun x hx ↦ (hWsub hx).1
  obtain ⟨U', -, hU'W, r₃, hr₃, hband, hstrip⟩ :=
    exists_isOpen_band_strips_subset_of_mem_nhdsSet hu₃₄ hr (hWo.mem_nhdsSet.2 hEW)
  -- The smoothed family: `ψ₀` on `Q`, the glued family outside.
  set ψ : ℝ → ℝ → ℝ := fun u r ↦ if (u, r) ∈ Q then ψ₀ u r else gluedLeafFamily χ u r with hψ
  have hψQ : ∀ x ∈ Q, ψ x.1 x.2 = ψ₀ x.1 x.2 := fun x hx ↦ by simp [hψ, hx]
  have hψQc : ∀ x ∉ Q, ψ x.1 x.2 = gluedLeafFamily χ x.1 x.2 := fun x hx ↦ by simp [hψ, hx]
  have hψW : ∀ x ∈ W, ψ x.1 x.2 = gluedLeafFamily χ x.1 x.2 := fun x hx ↦ by
    by_cases h : x ∈ Q
    · rw [hψQ x h, hW0 x hx]
    · exact hψQc x h
  have hQc : IsClosed Q := isClosed_Icc.prod isClosed_Icc
  -- Near a point of `W` or outside `Q`, `ψ` is the glued family.
  have hevW : ∀ x ∈ W, Function.uncurry ψ =ᶠ[𝓝 x] Function.uncurry (gluedLeafFamily χ) :=
    fun x hx ↦ by
      filter_upwards [hWo.mem_nhds hx] with y hy
      exact hψW y hy
  have hevQc : ∀ x ∉ Q, Function.uncurry ψ =ᶠ[𝓝 x] Function.uncurry (gluedLeafFamily χ) :=
    fun x hx ↦ by
      filter_upwards [hQc.isOpen_compl.mem_nhds hx] with y hy
      exact hψQc y hy
  -- Outside `Q`, a point of `[-64 δ², u₂] × [r₁, ∞)` lies in `G`.
  have hQcG : ∀ x ∈ Icc (-64 * δ ^ 2) u₂ ×ˢ Ici r₁, x ∉ Q → x ∈ G := by
    rintro ⟨u, r⟩ ⟨hu, hr'⟩ hx
    simp only [mem_Ici] at hr'
    refine hGsub ?_
    rcases lt_or_ge u u₃ with h | h
    · exact Or.inl (Or.inl ⟨⟨hu.1, h.trans hu₃.2⟩, hr₁.trans_le hr'⟩)
    rcases lt_or_ge u₄ u with h' | h'
    · exact Or.inl (Or.inr ⟨hu₄.1.trans h', hr₁.trans_le hr'⟩)
    have : r₂ < r := lt_of_not_ge fun h'' ↦ hx ⟨⟨h, h'⟩, hr', h''⟩
    exact Or.inr ⟨hu₃.1.trans_le h, max_lt (hr₂.trans this) (hr₁.trans (hr.trans this))⟩
  -- A point of `Q` outside `W` lies in the open set `(u₃, u₄) × (-∞, r₂)`.
  have hQW : ∀ x ∈ Q, x ∉ W → x ∈ Ioo u₃ u₄ ×ˢ Iio r₂ := by
    rintro ⟨u, r⟩ ⟨hu, hr'⟩ hx
    refine ⟨⟨lt_of_le_of_ne hu.1 ?_, lt_of_le_of_ne hu.2 ?_⟩, lt_of_le_of_ne hr'.2 ?_⟩
    · rintro rfl; exact hx (hEW (Or.inl ⟨Or.inl rfl, hr'⟩))
    · rintro rfl; exact hx (hEW (Or.inl ⟨Or.inr rfl, hr'⟩))
    · rintro rfl; exact hx (hEW (Or.inr ⟨hu, rfl⟩))
  have hO : IsOpen (Ioo u₃ u₄ ×ˢ Iio r₂) := isOpen_Ioo.prod isOpen_Iio
  have hOQ : ∀ y ∈ Ioo u₃ u₄ ×ˢ Iio r₂, r₁ ≤ y.2 → y ∈ Q := fun y hy hy' ↦
    ⟨Ioo_subset_Icc_self hy.1, hy', hy.2.out.le⟩
  -- The band at the top and the strip at `u₃`, which `ψ` keeps.
  have hkeep' : ∀ u r, ((u, r) ∈ Q → (u, r) ∈ W) → ψ u r = gluedLeafFamily χ u r :=
    fun u r h ↦ by
      by_cases hq : (u, r) ∈ Q
      · exact hψW (u, r) (h hq)
      · exact hψQc (u, r) hq
  have htopband : ∀ᶠ r₃' in 𝓝[<] r₂, ∀ u r, r₃' ≤ r → ψ u r = gluedLeafFamily χ u r := by
    filter_upwards [Ioo_mem_nhdsLT hr₃.2] with r₃' hr₃' u r hr'
    exact hkeep' u r fun hq ↦ hU'W (hband ⟨hq.1, hr₃'.1.le.trans hr', hq.2.2⟩)
  refine ⟨ψ, fun x hx ↦ hψQc x hx, ?_, ?_, ?_, ?_, ?_, htopband, ?_, ?_⟩
  · -- Smoothness on `[-64 δ², u₂] × [r₁, ∞)`.
    intro x hx
    by_cases hxW : x ∈ W
    · exact ((hUs.contDiffAt (mem_of_superset (hWo.mem_nhds hxW) fun y hy ↦ (hWsub hy).2)
        ).congr_of_eventuallyEq (hevW x hxW)).contDiffWithinAt
    by_cases hxQ : x ∈ Q
    · have hxO := hQW x hxQ hxW
      refine (contDiffWithinAt_inter (hO.mem_nhds hxO)).1 ?_
      have hDO : Icc (-64 * δ ^ 2) u₂ ×ˢ Ici r₁ ∩ Ioo u₃ u₄ ×ˢ Iio r₂ ⊆ Q :=
        fun y hy ↦ hOQ y hy.2 hy.1.2
      exact ((hs₀ x hxQ).mono hDO).congr (fun y hy ↦ hψQ y (hDO hy)) (hψQ x hxQ)
    · exact ((hGs.contDiffAt (hGo.mem_nhds (hQcG x hx hxQ))).congr_of_eventuallyEq
        (hevQc x hxQ)).contDiffWithinAt
  · -- `∂ψ/∂u > 0` on `[-64 δ², u₂] × [r₁, ∞)`.
    intro x hx
    by_cases hxW : x ∈ W
    · rw [(hevW x hxW).uncurry_right.deriv_eq]
      exact hUm x (hWsub hxW).2
    by_cases hxQ : x ∈ Q
    · have hxO := hQW x hxQ hxW
      have hev : (fun u' ↦ ψ u' x.2) =ᶠ[𝓝 x.1] fun u' ↦ ψ₀ u' x.2 := by
        filter_upwards [isOpen_Ioo.mem_nhds hxO.1] with u' hu'
        exact hψQ (u', x.2) ⟨Ioo_subset_Icc_self hu', hxQ.2⟩
      rw [hev.deriv_eq]
      exact hm₀ x hxQ
    · rw [(hevQc x hxQ).uncurry_right.deriv_eq]
      exact hGm x (hQcG x hx hxQ) hx.1.1
  · -- The leaves are convex shapes on `[-64 δ², u₂] × (r₁, ∞)`.
    intro x hx
    by_cases hxW : x ∈ W
    · exact (hglconv x hx).congr_of_eventuallyEq (hevW x hxW).uncurry_left
    by_cases hxQ : x ∈ Q
    · have hxO := hQW x hxQ hxW
      refine (hc₀ x hxQ).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hx.2.out, hxO.2.out⟩] with r' hr'
      exact hψQ (x.1, r') ⟨hxQ.1, Ioo_subset_Icc_self hr'⟩
    · exact (hglconv x hx).congr_of_eventuallyEq (hevQc x hxQ).uncurry_left
  · -- The leaves are standard from `r₂` on.
    intro u hu r hr'
    obtain ⟨r₃', hr₃'⟩ := (htopband.and self_mem_nhdsWithin).exists
    rw [hr₃'.1 u r (hr₃'.2.le.trans hr')]
    exact gluedLeafFamily_eq_sqrt hδ.le hstd hu (hr₂.le.trans hr')
  · -- The strip at `u₃`.
    obtain ⟨s, ⟨hs0, -⟩, -, hLU, -⟩ := hstrip 1 one_pos
    filter_upwards [Ioo_mem_nhdsGT (show u₃ < u₃ + s by linarith)] with u₃' hu₃' u hu
    funext r
    exact hkeep' u r fun hq ↦ hU'W (hLU ⟨⟨hq.1.1, hu.trans hu₃'.2.le⟩, hq.2⟩)
  · -- The bound in value.
    intro u hu u' hu' r hr'
    rw [hψQ (u, r) ⟨hu, hr'⟩]
    exact hval₀ u hu u' hu' r hr'
  · -- The bound in slope.
    intro u hu r hr' μ hμ
    have hev : ψ u =ᶠ[𝓝 r] ψ₀ u := by
      rcases hr'.2.lt_or_eq with h | rfl
      · filter_upwards [isOpen_Ioo.mem_nhds ⟨hr'.1, h⟩] with r' hr''
        exact hψQ (u, r') ⟨hu, Ioo_subset_Icc_self hr''⟩
      · have hxW : (u, r) ∈ W := hEW (Or.inr ⟨hu, rfl⟩)
        have hev' : ∀ᶠ r' in 𝓝 r, (u, r') ∈ W :=
          (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
            (hWo.mem_nhds hxW)
        filter_upwards [hev'] with r' hr''
        exact (hψW _ hr'').trans (hW0 _ hr'').symm
    rw [hev.deriv_eq]
    exact hslope₀ u hu r ⟨hr'.1.le, hr'.2⟩ μ hμ

end SymplecticGeometry

end
