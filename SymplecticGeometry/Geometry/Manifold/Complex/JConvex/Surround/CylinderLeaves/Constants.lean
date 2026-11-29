/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.OverR
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.SurroundFamily
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.BendHeight
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.LowCorner
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Relabel
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.SlopeBound
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Smoothing
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.StruweSlope

/-!
# The family, its smoothing and their constants

A step of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle.lean`), which the book does not
have. For `γ > 0` and every small `δ > 0` it chooses, in the order in which they depend on each
other, the family `χ` of `exists_convexShapeFamily_surround` (with the constant `N = 100` of its
slope clause), the leaf `u₃` at which the smoothing starts, the leaf `u_B` of
`exists_gluedLeafFamily_apply_eq_forall_lt`, the leaf `u₁` of `exists_forall_add_lt_apply`, the
loss `ε` of the smoothing (below the thresholds that these give and that of
`exists_pos_forall_le_apply_of_sub_lt`), the leaves `1 < u₄ < u₂` and the smoothed family `ψ` of
`exists_smoothed_gluedLeafFamily` on `[u₃, u₄] × [5 δ / 4, γ]`, the strip `[u₃, u₃']` that the
smoothing keeps, and the bound `M₀` of `exists_deriv_leafOverR_le` at the radius `3 δ`. It
states, in terms of heights, the three bounds on the slopes of the leaves over `R`
(`leafOverR`) that the later steps use: `M₀` from the height `ψ u (3 δ)` on, `15 / 14` between
the heights `ψ u (5 δ / 4)` and `ψ u (3 δ)`, and `1.55` from the height `ψ u (5 δ / 4)` on for
the leaves `u ≤ u_B - ε`.

The family is taken with a radius `γ' / 8`, `γ' = min γ (1 / 25)`, for its standard leaves, so
that the corner height `100 (r₀ + δ)` of its slope clause is at most `1`, below the corner of the
top leaf, as `exists_gluedLeafFamily_apply_eq_forall_lt` needs. Its clauses for `γ' / 8` give
those for `γ / 8`.

## Main results

* `SymplecticGeometry.eventually_exists_smoothed_convexShapeFamily_surround`: the data, with
  their inequalities.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Proposition 4.27 and §4.6.
-/

public section

open Real Set Filter Topology
open scoped ContDiff

namespace SymplecticGeometry

/-- **The family, its smoothing and their constants.** For `γ > 0` and every small `δ > 0`,
write `u₀ = -64 δ²` and `rₐ = 5 δ / 4`. There are
* a family `χ ℓ`, `ℓ ∈ [-8 δ, 1]`, with the clauses of `exists_convexShapeFamily_surround` for
  `γ / 8` and `N = 100` (that on the leaves near `-8 δ` in the form below, through `v`), its
  radius `r₀ ∈ (δ, γ / 8)` with `3 δ ≤ r₀`, and its label `ℓ₃ ∈ (-8 δ, 0)` below which it is
  smooth in `(ℓ, r)` with `∂χ/∂ℓ > 0`;
* leaves `u₀ < u₃ < u₃' < v < 0` with `u₃' < -ℓ₃²`, such that the leaves `u ∈ [u₀, v]` of the
  glued family are standard from `r₀` on;
* the leaf `u_B ∈ (u₃, 1)` at which `u ↦ gluedLeafFamily χ u rₐ` first reaches `100 (r₀ + δ)`,
  and a leaf `u₁ ∈ (u_B, 1)`;
* `0 < ε ≤ min (1 / 100) δ`, `1 < u₄ < u₂` with `u₂ < 1 + γ` and `u₂ ≤ 1 + δ² / 64`, and the
  smoothing `ψ` of the glued family on `[u₃, u₄] × [rₐ, γ]` with loss `ε`, with the clauses of
  `exists_smoothed_gluedLeafFamily`, which keeps the glued family on the leaves `u ≤ u₃'` and is
  strictly increasing in `u` on `[u₀, u₂]` at every radius `r ≥ rₐ`;
* the heights: `100 (r₀ + δ) - 2 δ ≤ ψ u rₐ` for `u > u_B - ε`, and `χ 1 δ + δ < ψ u rₐ` for
  `u ≥ u₁`;
* `M₀ ≥ 2` such that, for the leaves over `R`, `leafOverR ψ δ rₐ u₃' u`, the slope of the leaf
  `u ∈ [u₀, u₂]` is at most `M₀` at every height `R ≥ ψ u (3 δ)`, that of the leaf
  `u ∈ (u₀, u₂)` is at most `15 / 14` at the heights `R ∈ (ψ u rₐ, ψ u (3 δ)]`, and that of the
  leaf `u ∈ (u₀, u_B - ε]` is below `1.55` at every height `R > ψ u rₐ`. -/
theorem eventually_exists_smoothed_convexShapeFamily_surround {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ δ in 𝓝[>] 0, ∃ χ : ℝ → ℝ → ℝ,
      -- The family `χ` and its clauses.
      (∀ k : ℕ, ContinuousOn (fun q : ℝ × ℝ ↦ iteratedDeriv k (χ q.1) q.2)
        (Icc (-8 * δ) 1 ×ˢ Ioi δ)) ∧
      (∀ ℓ ∈ Icc (-8 * δ) 1, ContDiffOn ℝ ∞ (χ ℓ) (Ioi δ)) ∧
      (∀ ℓ ∈ Icc (-8 * δ) 1, ContinuousOn (χ ℓ) (Ici δ)) ∧
      (∀ ℓ ∈ Icc (-8 * δ) 1, StrictMonoOn (χ ℓ) (Ici δ)) ∧
      (∀ ℓ ∈ Icc (-8 * δ) 1, ∀ r, δ < r → IsConvexShapeAt (χ ℓ) r) ∧
      (∀ r, χ (-8 * δ) r = √(64 * r ^ 2 - 64 * δ ^ 2)) ∧
      (∀ ℓ ∈ Icc (-8 * δ) 1, ∀ r, γ / 8 ≤ r → χ ℓ r = √(64 * r ^ 2 + ℓ * |ℓ|)) ∧
      (∀ ℓ ∈ Icc (-8 * δ) 1, Tendsto (deriv (χ ℓ)) (𝓝[>] δ) atTop) ∧
      (∀ ℓ ∈ Icc (-8 * δ) 1, ∀ r ∈ Ioc δ (3 * δ), 1 / √(log (r / δ)) ≤ deriv (χ ℓ) r) ∧
      (∀ ℓ ∈ Icc (-8 * δ) 1, ∀ r, δ < r → χ ℓ r ≤ χ 1 r) ∧
      1 < χ 1 δ ∧ χ 1 δ < 1 + γ / 8 ∧
      ∃ r₀ ∈ Ioo δ (γ / 8), 3 * δ ≤ r₀ ∧
      (∀ ℓ ∈ Icc (-8 * δ) 1, χ ℓ δ ≤ 100 * (r₀ + δ) → ∀ r, δ < r → 2 / 3 ≤ deriv (χ ℓ) r) ∧
      ∃ ℓ₃ ∈ Ioo (-8 * δ) 0,
      (∃ U ∈ 𝓝ˢ (Icc (-8 * δ) ℓ₃ ×ˢ Ioi δ), ContDiffOn ℝ ∞ (Function.uncurry χ) U) ∧
      (∀ ℓ ∈ Icc (-8 * δ) ℓ₃, ∀ r, δ < r → 0 < deriv (fun ℓ' ↦ χ ℓ' r) ℓ) ∧
      -- The leaves `u₃ < u₃' < v` and the standard low leaves.
      ∃ u₃ u₃' v : ℝ, -64 * δ ^ 2 < u₃ ∧ u₃ < u₃' ∧ u₃' < -ℓ₃ ^ 2 ∧ u₃' < v ∧ v < 0 ∧
      (∀ u ∈ Icc (-64 * δ ^ 2) v, ∀ r, r₀ ≤ r → gluedLeafFamily χ u r = √(64 * r ^ 2 + u)) ∧
      -- The leaves `u_B` and `u₁`.
      ∃ uB ∈ Ioo u₃ 1, gluedLeafFamily χ uB (5 * δ / 4) = 100 * (r₀ + δ) ∧
      (∀ u ∈ Ico u₃ uB, gluedLeafFamily χ u (5 * δ / 4) < 100 * (r₀ + δ)) ∧
      ∃ u₁ ∈ Ioo uB 1,
      -- The smoothing.
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ min (1 / 100) δ ∧
      ∃ u₄ u₂ : ℝ, 1 < u₄ ∧ u₄ < u₂ ∧ u₂ < 1 + γ ∧ u₂ ≤ 1 + δ ^ 2 / 64 ∧
      ∃ ψ : ℝ → ℝ → ℝ,
      (∀ x ∉ Icc u₃ u₄ ×ˢ Icc (5 * δ / 4) γ, ψ x.1 x.2 = gluedLeafFamily χ x.1 x.2) ∧
      ContDiffOn ℝ ∞ (Function.uncurry ψ) (Icc (-64 * δ ^ 2) u₂ ×ˢ Ici (5 * δ / 4)) ∧
      (∀ x ∈ Icc (-64 * δ ^ 2) u₂ ×ˢ Ici (5 * δ / 4), 0 < deriv (fun u' ↦ ψ u' x.2) x.1) ∧
      (∀ r, 5 * δ / 4 ≤ r → StrictMonoOn (fun u ↦ ψ u r) (Icc (-64 * δ ^ 2) u₂)) ∧
      (∀ x ∈ Icc (-64 * δ ^ 2) u₂ ×ˢ Ioi (5 * δ / 4), IsConvexShapeAt (ψ x.1) x.2) ∧
      (∀ u, -64 * δ ^ 2 ≤ u → ∀ r, γ ≤ r → ψ u r = √(64 * r ^ 2 + u)) ∧
      (∀ u ≤ u₃', ψ u = gluedLeafFamily χ u) ∧
      (∀ᶠ r₃ in 𝓝[<] γ, ∀ u r, r₃ ≤ r → ψ u r = gluedLeafFamily χ u r) ∧
      (∀ u ∈ Icc u₃ u₄, ∀ u' ∈ Icc u₃ (u - ε), ∀ r ∈ Icc (5 * δ / 4) γ,
        gluedLeafFamily χ u' r - ε ≤ ψ u r) ∧
      (∀ u ∈ Icc u₃ u₄, ∀ r ∈ Ioc (5 * δ / 4) γ, ∀ μ : ℝ,
        (∀ u' ∈ Icc u₃ (min u₄ (u + ε)), μ ≤ deriv (gluedLeafFamily χ u') r) →
          μ - ε ≤ deriv (ψ u) r) ∧
      -- The heights at `rₐ`.
      (∀ u, uB - ε < u → 100 * (r₀ + δ) - 2 * δ ≤ ψ u (5 * δ / 4)) ∧
      (∀ u, u₁ ≤ u → χ 1 δ + δ < ψ u (5 * δ / 4)) ∧
      -- The slopes over `R`.
      ∃ M₀, 2 ≤ M₀ ∧
      (∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, ψ u (3 * δ) ≤ R →
        deriv (leafOverR ψ δ (5 * δ / 4) u₃' u) R ≤ M₀) ∧
      (∀ u ∈ Ioo (-64 * δ ^ 2) u₂, ∀ R, ψ u (5 * δ / 4) < R → R ≤ ψ u (3 * δ) →
        deriv (leafOverR ψ δ (5 * δ / 4) u₃' u) R ≤ 15 / 14) ∧
      (∀ u ∈ Ioc (-64 * δ ^ 2) (uB - ε), ∀ R, ψ u (5 * δ / 4) < R →
        deriv (leafOverR ψ δ (5 * δ / 4) u₃' u) R < 1.55) := by
  set γ' := min γ (1 / 25)
  have hγ'γ : γ' ≤ γ := min_le_left _ _
  have hγ'25 : γ' ≤ 1 / 25 := min_le_right _ _
  filter_upwards [exists_convexShapeFamily_surround (by positivity : 0 < γ' / 8) 100,
    self_mem_nhdsWithin] with δ hδχ hδ
  replace hδ : 0 < δ := hδ
  obtain ⟨χ, hcont, hsm, hcont₁, hmono, hconv, hbot, hstd, ⟨r₀, hr₀, hr₀δ, hr₀std, hslope⟩,
    ⟨ℓ₃, hℓ₃, ⟨U, hU, hUs⟩, hpos⟩, htend, hstruwe, htop, h1, h1γ⟩ := hδχ
  have h1mem : (1 : ℝ) ∈ Icc (-8 * δ) 1 := ⟨by linarith, le_rfl⟩
  have hcont0 : ContinuousOn (Function.uncurry χ) (Icc (-8 * δ) 1 ×ˢ Ioi δ) := by
    have h := hcont 0
    simp only [iteratedDeriv_zero] at h
    exact h
  have hmono' : ∀ ℓ ∈ Icc (-8 * δ) 1, MonotoneOn (χ ℓ) (Ici δ) := fun ℓ h ↦ (hmono ℓ h).monotoneOn
  have hrₐ : δ < 5 * δ / 4 := by linarith
  have hγ8 : γ' / 8 < γ := by linarith
  have hr₀γ : r₀ < γ / 8 := hr₀.2.trans_le (by linarith)
  have hN1 : 100 * (r₀ + δ) ≤ 1 := by linarith [hr₀.1, hr₀.2]
  -- The leaves `u ≤ v` of the glued family are standard from `r₀` on.
  obtain ⟨v, hv, hvstd⟩ := exists_comp_signedSqrt_eq_sqrt hδ hr₀std
  have hvstd' : ∀ u ∈ Icc (-64 * δ ^ 2) v, ∀ r, r₀ ≤ r →
      gluedLeafFamily χ u r = √(64 * r ^ 2 + u) := fun u hu r hr ↦ by
    rw [gluedLeafFamily_of_le_one (by linarith [hu.2, hv.2])]
    exact hvstd u hu r hr
  -- The leaf `u₃`, between `u₀` and `min (-ℓ₃²) v`.
  have hℓ₃sq : -64 * δ ^ 2 < -ℓ₃ ^ 2 := by nlinarith [hℓ₃.1, hℓ₃.2]
  set m := min (-ℓ₃ ^ 2) v
  have hm₀ : -64 * δ ^ 2 < m := lt_min hℓ₃sq hv.1
  set u₃ := (-64 * δ ^ 2 + m) / 2 with hu₃
  have hu₃₀ : -64 * δ ^ 2 < u₃ := by linarith
  have hu₃m : u₃ < m := by linarith
  have hu₃ℓ : u₃ < -ℓ₃ ^ 2 := hu₃m.trans_le (min_le_left _ _)
  have hu₃v : u₃ < v := hu₃m.trans_le (min_le_right _ _)
  -- The leaves `u_B` and `u₁`.
  obtain ⟨uB, huB, hBeq, hBlt⟩ := exists_gluedLeafFamily_apply_eq_forall_lt (N := 100) hδ hcont0
    hmono' h1 hrₐ (by linarith) (by norm_num) hN1 ⟨hu₃₀.le, by linarith [hv.2]⟩
    (hvstd' u₃ ⟨hu₃₀.le, hu₃v.le⟩ r₀ le_rfl)
  obtain ⟨u₁, hu₁, ε₁, hε₁, hε₁b⟩ := exists_forall_add_lt_apply hδ hcont0 (hcont₁ 1 h1mem)
    (hstruwe 1 h1mem) huB.1.le huB.2
  obtain ⟨ε₂, hε₂, hε₂b⟩ := exists_pos_forall_le_apply_of_sub_lt (r₀ := r₀) (N := 100) hδ hcont0
    htop hrₐ hu₃₀.le huB.1 huB.2.le hBeq
  -- The loss `ε` of the smoothing, and the smoothing.
  set ε := min (min ε₁ ε₂) (min (1 / 100) δ)
  have hε0 : 0 < ε := lt_min (lt_min hε₁ hε₂) (lt_min (by norm_num) hδ)
  have hεm : ε ≤ min (1 / 100) δ := min_le_right _ _
  have hεε₁ : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hεε₂ : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hε100 : ε ≤ 1 / 100 := hεm.trans (min_le_left _ _)
  have hεδ : ε ≤ δ := hεm.trans (min_le_right _ _)
  have hsmooth := exists_smoothed_gluedLeafFamily (u₃ := u₃) (r₁ := 5 * δ / 4) (r₂ := γ)
    (fun k _ ↦ hcont k) hsm hconv hstd hℓ₃ hU hUs hpos htop ⟨hu₃₀, hu₃ℓ⟩ hrₐ hγ8 (by linarith)
  have hγδ : 0 < min γ (δ ^ 2 / 64) := lt_min hγ (by positivity)
  obtain ⟨u₂, hu₂s, hu₂⟩ :=
    (hsmooth.and (Ioo_mem_nhdsGT (show (1 : ℝ) < 1 + min γ (δ ^ 2 / 64) by linarith))).exists
  have hu₂γ : u₂ < 1 + γ := hu₂.2.trans_le (by linarith [min_le_left γ (δ ^ 2 / 64)])
  have hu₂δ : u₂ ≤ 1 + δ ^ 2 / 64 := hu₂.2.le.trans (by linarith [min_le_right γ (δ ^ 2 / 64)])
  set u₄ := (1 + u₂) / 2 with hu₄
  have hu₄1 : 1 < u₄ := by linarith [hu₂.1]
  have hu₄2 : u₄ < u₂ := by linarith [hu₂.1]
  obtain ⟨ψ, hglued, hψs, hψpos, hψconv, hψstd, hkeepev, htopband, hval, hψslope⟩ :=
    hu₂s u₄ ⟨hu₄1, hu₄2⟩ ε hε0
  -- The kept strip `[u₃, u₃']`, below `-ℓ₃²` and `v`.
  obtain ⟨u₃', hkeep, hu₃'m⟩ := (hkeepev.and (Ioo_mem_nhdsGT hu₃m)).exists
  have hu₃'ℓ : u₃' < -ℓ₃ ^ 2 := hu₃'m.2.trans_le (min_le_left _ _)
  have hu₃' : u₃' ∈ Ioo u₃ v := ⟨hu₃'m.1, hu₃'m.2.trans_le (min_le_right _ _)⟩
  have hu₃'2 : u₃' ≤ u₂ := by linarith [hu₃'.2, hv.2, hu₂.1]
  have hψ1 : ContDiffOn ℝ 1 (Function.uncurry ψ) (Icc (-64 * δ ^ 2) u₂ ×ˢ Ici (5 * δ / 4)) :=
    hψs.of_le (by simp)
  have hψmono : ∀ r, 5 * δ / 4 ≤ r → StrictMonoOn (fun u ↦ ψ u r) (Icc (-64 * δ ^ 2) u₂) :=
    fun r hr ↦ (contDiffOn_and_strictMonoOn_apply_right hψs hψpos hr).2
  -- The leaves `ψ u` are convex shapes on `(δ, ∞)` for `u ≤ u₃'`, and on `(rₐ, ∞)`.
  have hconvψ : ∀ x ∈ Icc (-64 * δ ^ 2) u₃' ×ˢ Ioi δ ∪ Icc (-64 * δ ^ 2) u₂ ×ˢ Ioi (5 * δ / 4),
      IsConvexShapeAt (ψ x.1) x.2 := by
    rintro x (⟨hu, hr⟩ | hx)
    · rw [hkeep x.1 hu.2, gluedLeafFamily_of_le_one (by linarith [hu.2, hu₃'.2, hv.2])]
      exact hconv _ (signedSqrt_mem_Icc_neg_eight_mul hδ.le
        ⟨hu.1, by linarith [hu.2, hu₃'.2, hv.2]⟩) _ hr
    · exact hψconv x hx
  have hconvψ' : ∀ x ∈ Ioc (-64 * δ ^ 2) u₃' ×ˢ Ioi δ ∪ Ioo (-64 * δ ^ 2) u₂ ×ˢ Ioi (5 * δ / 4),
      IsConvexShapeAt (ψ x.1) x.2 := fun x hx ↦ hconvψ x (union_subset_union
        (prod_mono Ioc_subset_Icc_self subset_rfl) (prod_mono Ioo_subset_Icc_self subset_rfl) hx)
  -- The bound `M₀`.
  obtain ⟨M₀, hM₀, hM₀b⟩ := exists_deriv_leafOverR_le (c := 3 * δ) hrₐ.le (by linarith)
    (hψ1.mono (prod_mono subset_rfl Ioi_subset_Ici_self)) hconvψ
    (fun u hu r hr ↦ hψstd u hu.1 r hr)
  have hB : ∀ u ∈ Icc u₃ uB, gluedLeafFamily χ u (5 * δ / 4) ≤ 100 * (r₀ + δ) := fun u hu ↦ by
    rcases hu.2.lt_or_eq with h | rfl
    · exact (hBlt u ⟨hu.1, h⟩).le
    · exact hBeq.le
  refine ⟨χ, hcont, hsm, hcont₁, hmono, hconv, hbot,
    fun ℓ hℓ r hr ↦ hstd ℓ hℓ r (by linarith), htend, hstruwe, htop, h1, by linarith,
    r₀, ⟨hr₀.1, hr₀γ⟩, hr₀δ, hslope, ℓ₃, hℓ₃, ⟨U, hU, hUs⟩, hpos,
    u₃, u₃', v, hu₃₀, hu₃'.1, hu₃'ℓ, hu₃'.2, hv.2, hvstd', uB, huB, hBeq, hBlt, u₁, hu₁,
    ε, hε0, hεm, u₄, u₂, hu₄1, hu₄2, hu₂γ, hu₂δ, ψ, hglued, hψs, hψpos, hψmono, hψconv,
    hψstd, hkeep, htopband, hval, hψslope,
    hε₂b ε hεε₂ hεδ ψ u₄ γ hu₄1.le (by linarith) hglued hval,
    hε₁b ε hεε₁ ψ u₄ γ hu₄1.le (by linarith) hglued hval, M₀, hM₀, hM₀b, ?_, ?_⟩
  · -- The bound `15 / 14`: the height `R` is reached at a radius `r ∈ (rₐ, 3 δ]`.
    intro u hu R hR hR'
    have hc : ContinuousOn (ψ u) (Icc (5 * δ / 4) (3 * δ)) :=
      hψ1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun r hr ↦ ⟨Ioo_subset_Icc_self hu, hr.1⟩
    obtain ⟨r, hr, rfl⟩ := intermediate_value_Icc (by linarith) hc ⟨hR.le, hR'⟩
    have hr' : 5 * δ / 4 < r := lt_of_le_of_ne hr.1 fun h ↦ hR.ne (h ▸ rfl)
    have hs : ContDiffAt ℝ 1 (Function.uncurry ψ) (u, r) :=
      hψ1.contDiffAt (mem_of_superset (prod_mem_nhds (Icc_mem_nhds hu.1 hu.2) (Ioi_mem_nhds hr'))
        (prod_mono subset_rfl Ioi_subset_Ici_self))
    exact deriv_leafOverR_le_fifteen_div_fourteen one_ne_zero hδ
      ((hsm 1 h1mem).differentiableOn (by simp)) hstruwe hu₃₀.le hrₐ.le (by linarith) hu₃'2
      hu₄2.le hu₂δ hε100 hglued hψslope hkeep hconvψ' (Or.inr ⟨hu, hr', hr.2⟩) hs
  · -- The bound `1.55` for the leaves `u ≤ u_B - ε`.
    intro u hu R hR
    exact deriv_leafOverR_lt_of_le_sub hδ.le hmono' hslope hrₐ.le hglued hkeep hu₃'.1.le
      ((hψmono _ le_rfl).monotoneOn.mono (Icc_subset_Icc_right (by linarith [hu₂.1])))
      hψslope hε0.le (by linarith) hu₃₀.le huB.1.le (by linarith [huB.2]) huB.2.le hB hu₄2
      hψs hconvψ' hψstd hu hR

end SymplecticGeometry

end
