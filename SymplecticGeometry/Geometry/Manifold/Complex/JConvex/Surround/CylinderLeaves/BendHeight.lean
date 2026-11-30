/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Glued
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Smoothing

/-!
# The height of the bend at the top

Two steps of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle/Basic.lean`). The first is the
height that the leaves of `exists_convexShapeFamily_surround` (`Surround/SurroundFamily.lean`)
gain between `δ` and `5 δ / 4`, from their slope clause. The second turns this, for the top leaf
`χ 1`, into a lower bound on the height `ψ u rₐ` of the top leaves of the smoothed family `ψ` of
`exists_smoothed_gluedLeafFamily` (`CylinderLeaves/Smoothing.lean`).

## Main results

* `SymplecticGeometry.add_lt_of_one_div_sqrt_log_le_deriv`: for `0 < δ`, a function `f`
  continuous on `[δ, 5 δ / 4]` whose slope is at least `1 / √(log (r / δ))` on
  `(δ, 5 δ / 4)` satisfies `f δ + δ < f (5 δ / 4)`.
* `SymplecticGeometry.exists_forall_lt_apply_of_lt_apply_one`: if `b < χ 1 rₐ`, then there are
  a leaf `u₁ ∈ (u_B, 1)` and an `ε₀ > 0`, both found before the smoothing, such that for every
  `ε ≤ ε₀` every leaf `u ≥ u₁` of `ψ` has `b < ψ u rₐ`.
* `SymplecticGeometry.exists_forall_add_lt_apply`: the case `rₐ = 5 δ / 4` and `b = χ 1 δ + δ`,
  for a top leaf with at least the Struwe slope.

Since `log x < x - 1` for `x ≠ 1`, the slope of `f` is more than `√(δ / (r - δ))`, the
derivative of `r ↦ 2 √(δ (r - δ))`, which rises by `δ` from `δ` to `5 δ / 4`. The difference of
the two functions is then strictly increasing. No differentiability hypothesis is needed: the
slope bound makes `deriv f r` nonzero, so `f` is differentiable at `r`.

For the second step: the glued family at `rₐ` is continuous in `u` and above `b` at `u = 1`,
hence on `[u₁', 1]` for some `u₁' < 1`. The value bound of the smoothing with `u' = u₁'` gives
`b < ψ u rₐ` for `u ∈ [u₁, u₄]` once `ε ≤ u₁ - u₁'` and `ε < gluedLeafFamily χ u₁' rₐ - b`.
Beyond `u₄` the leaves of `ψ` are those of the continuation, which lie above `χ 1`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.6.
-/

public section

namespace SymplecticGeometry

open Real Set

/-- A function that is continuous on `[δ, 5 δ / 4]` and whose slope is at least the Struwe slope
`1 / √(log (r / δ))` on `(δ, 5 δ / 4)` rises by more than `δ` between `δ` and `5 δ / 4`. -/
theorem add_lt_of_one_div_sqrt_log_le_deriv {f : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hf : ContinuousOn f (Icc δ (5 * δ / 4)))
    (hf' : ∀ r ∈ Ioo δ (5 * δ / 4), 1 / √(log (r / δ)) ≤ deriv f r) :
    f δ + δ < f (5 * δ / 4) := by
  set g : ℝ → ℝ := fun r ↦ f r - 2 * √(δ * (r - δ)) with hg
  have hmono : StrictMonoOn g (Icc δ (5 * δ / 4)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
    · exact hf.sub (by fun_prop)
    intro r hr
    rw [interior_Icc] at hr
    have hr₀ : 0 < r - δ := sub_pos.2 hr.1
    have hpos : 0 < δ * (r - δ) := mul_pos hδ hr₀
    -- `log (r / δ) < r / δ - 1 = (r - δ) / δ`, so the Struwe slope exceeds `√(δ / (r - δ))`.
    have hlog : log (r / δ) < (r - δ) / δ := by
      have h := log_lt_sub_one_of_pos (div_pos (hδ.trans hr.1) hδ)
        ((one_lt_div hδ).2 hr.1).ne'
      rwa [div_sub_one hδ.ne'] at h
    have hlog₀ : 0 < log (r / δ) := log_pos ((one_lt_div hδ).2 hr.1)
    have hlt : δ / √(δ * (r - δ)) < 1 / √(log (r / δ)) := by
      rw [div_lt_div_iff₀ (sqrt_pos.2 hpos) (sqrt_pos.2 hlog₀), one_mul]
      have hδl : δ * √(log (r / δ)) = √(δ ^ 2 * log (r / δ)) := by
        rw [sqrt_mul (sq_nonneg δ), sqrt_sq hδ.le]
      rw [hδl]
      refine sqrt_lt_sqrt (by positivity) ?_
      have := (lt_div_iff₀ hδ).1 hlog
      nlinarith
    have hderiv := hf' r hr
    have hfd : DifferentiableAt ℝ f r :=
      differentiableAt_of_deriv_ne_zero ((one_div_pos.2 (sqrt_pos.2 hlog₀)).trans_le hderiv).ne'
    have hs : HasDerivAt (fun r ↦ 2 * √(δ * (r - δ))) (2 * (δ / (2 * √(δ * (r - δ))))) r := by
      have h := ((hasDerivAt_id r).sub_const δ).const_mul δ
      simp only [id, mul_one] at h
      exact (h.sqrt hpos.ne').const_mul 2
    have hgd : HasDerivAt g (deriv f r - 2 * (δ / (2 * √(δ * (r - δ))))) r :=
      hfd.hasDerivAt.sub hs
    rw [hgd.deriv]
    have : 2 * (δ / (2 * √(δ * (r - δ)))) = δ / √(δ * (r - δ)) := by
      field_simp
    linarith
  have h := hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hq : √(δ * (5 * δ / 4 - δ)) = δ / 2 := by
    rw [show δ * (5 * δ / 4 - δ) = (δ / 2) * (δ / 2) by ring, sqrt_mul_self (by positivity)]
  simp only [hg, sub_self, mul_zero, sqrt_zero, sub_zero, hq] at h
  linarith


variable {χ : ℝ → ℝ → ℝ} {δ rₐ u₃ uB : ℝ}

/-- **The top leaves of the smoothed family are high at `rₐ`.** Let `χ` be continuous on
`[-8 δ, 1] × (δ, ∞)`, let `0 ≤ δ < rₐ`, `u₃ ≤ u_B < 1`, and let `b < χ 1 rₐ`. Then there are
a leaf `u₁ ∈ (u_B, 1)` and an `ε₀ > 0` with the following property, for every `ε ≤ ε₀`. Let `ψ`
be a family with the clauses of `exists_smoothed_gluedLeafFamily` used here, on the rectangle
`[u₃, u₄] × [rₐ, r₂]` with `1 ≤ u₄` and `rₐ ≤ r₂`, for this `ε`: it is the glued family outside
the rectangle, and on the rectangle `gluedLeafFamily χ u' r - ε ≤ ψ u r` for
`u' ∈ [u₃, u - ε]`. Then `b < ψ u rₐ` for every `u ≥ u₁`. -/
theorem exists_forall_lt_apply_of_lt_apply_one {b : ℝ} (hδ : 0 ≤ δ)
    (hcont : ContinuousOn (Function.uncurry χ) (Icc (-8 * δ) 1 ×ˢ Ioi δ)) (hrₐ : δ < rₐ)
    (hu₃B : u₃ ≤ uB) (hB1 : uB < 1) (hb : b < χ 1 rₐ) :
    ∃ u₁ ∈ Ioo uB 1, ∃ ε₀ > 0, ∀ ε ≤ ε₀, ∀ (ψ : ℝ → ℝ → ℝ) (u₄ r₂ : ℝ), 1 ≤ u₄ → rₐ ≤ r₂ →
      (∀ x ∉ Icc u₃ u₄ ×ˢ Icc rₐ r₂, ψ x.1 x.2 = gluedLeafFamily χ x.1 x.2) →
      (∀ u ∈ Icc u₃ u₄, ∀ u' ∈ Icc u₃ (u - ε), ∀ r ∈ Icc rₐ r₂,
        gluedLeafFamily χ u' r - ε ≤ ψ u r) →
      ∀ u, u₁ ≤ u → b < ψ u rₐ := by
  -- `u ↦ χ̃ u rₐ` stays above `b` within `η` of `1`, on `[-64 δ², 1]`.
  have h1 : (1 : ℝ) ∈ Icc (-64 * δ ^ 2) 1 := ⟨by nlinarith [sq_nonneg δ], le_rfl⟩
  obtain ⟨η, hη, hηb⟩ := Metric.continuousWithinAt_iff.1
    (continuousOn_gluedLeafFamily_apply hδ hcont hrₐ 1 h1) (χ 1 rₐ - b) (by linarith)
  -- The leaves `u₁' < u₁` between `max u_B (max (1 - η) (-64 δ²))` and `1`.
  set m := max uB (max (1 - η) (-64 * δ ^ 2))
  have hmB : uB ≤ m := le_max_left _ _
  have hmη : 1 - η ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hmδ : -64 * δ ^ 2 ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have hm1 : m < 1 := max_lt hB1 (max_lt (by linarith) (by nlinarith [sq_nonneg δ]))
  set u₁' := (m + 1) / 2 with hu₁'
  have hu₁'b : b < gluedLeafFamily χ u₁' rₐ := by
    have hd : dist u₁' 1 < η := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have h := hηb ⟨by linarith, by linarith⟩ hd
    rw [Real.dist_eq, abs_lt, gluedLeafFamily_one] at h
    linarith [h.1]
  have hBu₁' : uB < u₁' := by linarith
  refine ⟨(u₁' + 1) / 2, ⟨by linarith, by linarith⟩,
    min ((1 - u₁') / 2) ((gluedLeafFamily χ u₁' rₐ - b) / 2),
    lt_min (by linarith) (by linarith), ?_⟩
  intro ε hε ψ u₄ r₂ hu₄ hr₂ hglued hval u hu
  have hε₁ : ε ≤ (1 - u₁') / 2 := hε.trans (min_le_left _ _)
  have hε₂ : ε ≤ (gluedLeafFamily χ u₁' rₐ - b) / 2 := hε.trans (min_le_right _ _)
  rcases le_or_gt u u₄ with hu₄' | hu₄'
  · -- On the rectangle, the value bound with `u' = u₁'`.
    have h := hval u ⟨by linarith, hu₄'⟩ u₁' ⟨by linarith, by linarith⟩ rₐ ⟨le_rfl, hr₂⟩
    linarith
  · -- Past `u₄ ≥ 1`, `ψ u` lies above the top leaf `χ 1`.
    exact hb.trans (apply_one_lt_apply_of_lt hglued hu₄ hu₄' rₐ)

/-- **The height of the bend at the top.** Let `χ` be continuous on `[-8 δ, 1] × (δ, ∞)`, with
its top leaf `χ 1` continuous on `[δ, ∞)` and of slope at least the Struwe slope
`1 / √(log (r / δ))` on `(δ, 3 δ]`, as `exists_convexShapeFamily_surround` gives. Let `0 < δ`
and `u₃ ≤ u_B < 1`. Then there are a leaf `u₁ ∈ (u_B, 1)` and an `ε₀ > 0` with the following
property, for every `ε ≤ ε₀`. Let `ψ` be a family with the clauses of
`exists_smoothed_gluedLeafFamily` used here, on the rectangle `[u₃, u₄] × [5 δ / 4, r₂]` with
`1 ≤ u₄` and `5 δ / 4 ≤ r₂`, for this `ε`: it is the glued family outside the rectangle, and on
the rectangle `gluedLeafFamily χ u' r - ε ≤ ψ u r` for `u' ∈ [u₃, u - ε]`. Then
`χ 1 δ + δ < ψ u (5 δ / 4)` for every `u ≥ u₁`. -/
theorem exists_forall_add_lt_apply (hδ : 0 < δ)
    (hcont : ContinuousOn (Function.uncurry χ) (Icc (-8 * δ) 1 ×ˢ Ioi δ))
    (hcont₁ : ContinuousOn (χ 1) (Ici δ))
    (hslope : ∀ r ∈ Ioc δ (3 * δ), 1 / √(log (r / δ)) ≤ deriv (χ 1) r)
    (hu₃B : u₃ ≤ uB) (hB1 : uB < 1) :
    ∃ u₁ ∈ Ioo uB 1, ∃ ε₀ > 0, ∀ ε ≤ ε₀, ∀ (ψ : ℝ → ℝ → ℝ) (u₄ r₂ : ℝ), 1 ≤ u₄ →
      5 * δ / 4 ≤ r₂ →
      (∀ x ∉ Icc u₃ u₄ ×ˢ Icc (5 * δ / 4) r₂, ψ x.1 x.2 = gluedLeafFamily χ x.1 x.2) →
      (∀ u ∈ Icc u₃ u₄, ∀ u' ∈ Icc u₃ (u - ε), ∀ r ∈ Icc (5 * δ / 4) r₂,
        gluedLeafFamily χ u' r - ε ≤ ψ u r) →
      ∀ u, u₁ ≤ u → χ 1 δ + δ < ψ u (5 * δ / 4) := by
  refine exists_forall_lt_apply_of_lt_apply_one hδ.le hcont (by linarith) hu₃B hB1 ?_
  refine add_lt_of_one_div_sqrt_log_le_deriv hδ (hcont₁.mono Icc_subset_Ici_self)
    fun r hr ↦ hslope r ⟨hr.1, by linarith [hr.2]⟩

end SymplecticGeometry

end
