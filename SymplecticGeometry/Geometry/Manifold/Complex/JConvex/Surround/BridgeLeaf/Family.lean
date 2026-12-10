/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.BridgeLeaf.Basic

import TauCeti.Analysis.SpecialFunctions.SmoothLowerTruncation
import SymplecticGeometry.Analysis.SpecialFunctions.Sqrt

/-!
# The glued bridge family

The bridge part of Cieliebak and Eliashberg's family of §4.6, made of the bridge leaves of
`SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.BridgeLeaf.Basic`.

`SymplecticGeometry.bridgeFamily L δ ℓ₀ M F` glues the three stages into one family of leaves
`ℓ ∈ [7 δ, 2 ℓ₀]`, with `ℓ₀ ≥ 24 δ` and shapes `F ℓ` for the last stage. Along `ℓ`, smooth
transitions first raise the shape of the first stage from `t₀ = 65 δ / 8 - S δ` to the height
`t₁ = SymplecticGeometry.bridgeHeight L δ ℓ₀`, then narrow the width of the second stage from
`δ / 200` to `η₁ = SymplecticGeometry.bridgeWidth δ M`, and last lower the shape of the third
stage from `t₁` to `8 δ`.

* `SymplecticGeometry.bridgeFamily_of_le`, `SymplecticGeometry.bridgeFamily_of_lt_of_le` and
  `SymplecticGeometry.bridgeFamily_of_lt`: the leaves `ℓ ≤ 15 δ / 2`, `15 δ / 2 < ℓ ≤ ℓ₀` and
  `ℓ₀ < ℓ` are, as functions on all of `ℝ`, the formulas of the first, second and last stage.
* `SymplecticGeometry.bridgeFamily_seven_mul_eqOn`, `SymplecticGeometry.bridgeFamily_eqOn_sqrt`,
  `SymplecticGeometry.bridgeFamily_eqOn_of_ge` and `SymplecticGeometry.bridgeFamily_two_mul_eqOn`:
  on `(δ, ∞)` the leaf `7 δ` is `struweSwitchLeaf L δ (7 δ)`, the leaves of the closed second
  and last stages are given by that stage's formula, so that consecutive stages agree at
  `15 δ / 2` and at `ℓ₀`, and the leaf `2 ℓ₀` is `F (2 ℓ₀)`.
* `SymplecticGeometry.isConvexShapeAt_bridgeFamily`: every leaf is an `i`-convex shape at every
  `r > δ`, stage by stage.

The regularity of the family, which the gluing of `exists_convexShapeFamily_surround` needs:

* A bridge leaf whose width, height and shape depend smoothly on `ℓ` is smooth in `(ℓ, r)` where
  `r > δ` and the width is nonzero (`SymplecticGeometry.contDiffAt_bridgeLeaf`, in
  `BridgeLeaf.Basic`, from `SymplecticGeometry.contDiffAt_smoothedMax`). Hence so are the
  formulas of the three stages
  (`SymplecticGeometry.contDiffAt_bridgeLeaf_sqrtAddLeaf`,
  `SymplecticGeometry.contDiffAt_bridgeLeaf_sqrt` and
  `SymplecticGeometry.contDiffAt_bridgeLeaf_bridgeWidth`), on all of
  `ℝ × (δ, ∞)` for the first two and where `(ℓ, r) ↦ F ℓ r` is smooth for the last.
* `SymplecticGeometry.exists_eqOn_bridgeFamily_struweShape`: on some `[δ, u)`, each leaf is a
  Struwe shape `struweShape δ 4 c`. In the first two stages the raised shape starts more than the
  width above the other shape at `δ` (`SymplecticGeometry.exists_eqOn_bridgeLeaf_struweShape`); in
  the last, `F ℓ` is itself a Struwe shape plus a constant there. Hence the slope of each leaf
  tends to `+∞` at `δ` (`SymplecticGeometry.tendsto_deriv_bridgeFamily`) and each leaf is
  continuous on `[δ, ∞)` (`SymplecticGeometry.continuousOn_bridgeFamily`).
* `SymplecticGeometry.contDiffOn_bridgeFamily`: each leaf is as smooth on `(δ, ∞)` as the
  shapes `F ℓ` are, the other shapes of the bridge leaves being smooth there.
* `SymplecticGeometry.bridgeFamily_eq_sqrt`: from `max R ((t₁ + 2 δ) / 6)` on, where every `F ℓ`
  is standard from `R` on, each leaf is the standard leaf, since there the raised shape lies more
  than the width below `8 r` (`SymplecticGeometry.bridgeLeaf_eq_sqrt`); for the first two stages
  this holds from `(t₁ + 2 δ) / 6` on (`SymplecticGeometry.bridgeFamily_eq_sqrt_of_le`).
* `SymplecticGeometry.bridgeFamily_le_or_eq`: on `[δ, (t₁ + 2 δ) / 6)` each leaf is at most
  `2 t₁ + 9 (2 ℓ₀)`, or, in the last stage, equal to `F ℓ`.
* Slopes: the leaves `ℓ ∈ [7 δ, 2 ℓ₀]` have at least the Struwe slope on `(δ, 3 δ]`, and
  those with `ℓ ≤ ℓ₀` have slope at least `2 / 3` on `(δ, ∞)`, as the slope of a smoothed
  maximum is at least the smaller slope of its pieces
  (`SymplecticGeometry.one_div_sqrt_log_le_deriv_bridgeFamily`,
  `SymplecticGeometry.two_div_three_le_deriv_bridgeFamily`, from
  `SymplecticGeometry.two_div_three_le_deriv_struweLineShape`); the leaves `ℓ ∈ [ℓ₀, 2 ℓ₀]`
  exceed `ℓ₀` at `δ` (`SymplecticGeometry.lt_bridgeFamily_self`).
* `SymplecticGeometry.bridgeFamily_le_sqrt_or_eq`: from `(t₁ + 2 δ) / 6` on, every leaf is at most
  the standard leaf `√(64 r² + ℓ²)`, or, in the last stage, equal to `F ℓ`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.6, Proposition 4.27.
-/

public section

noncomputable section

namespace SymplecticGeometry

open Real Set Filter Topology
open scoped ContDiff

variable {δ : ℝ}

/-! ### The glued bridge family -/

/-- The height `t₁ = 3 (2 ℓ₀) + 8 (3 + L) δ - S δ`, with `S = struweShape δ 4 0`, to which the
first stage of `SymplecticGeometry.bridgeFamily` raises the Struwe/line shape. -/
def bridgeHeight (L δ ℓ₀ : ℝ) : ℝ :=
  3 * (2 * ℓ₀) + 8 * (3 + L) * δ - struweShape δ 4 0 δ

theorem bridgeHeight_def (L δ ℓ₀ : ℝ) :
    bridgeHeight L δ ℓ₀ = 3 * (2 * ℓ₀) + 8 * (3 + L) * δ - struweShape δ 4 0 δ :=
  (rfl)

/-- Adding `S δ`, with `S = struweShape δ 4 0`, to the height `bridgeHeight L δ ℓ₀` gives
`6 ℓ₀ + 8 (3 + L) δ`. -/
theorem struweShape_add_bridgeHeight (L δ ℓ₀ : ℝ) :
    struweShape δ 4 0 δ + bridgeHeight L δ ℓ₀ = 6 * ℓ₀ + 8 * (3 + L) * δ := by
  rw [bridgeHeight_def]
  ring

/-- For `δ > 0`, the height `t₁ = bridgeHeight L δ ℓ₀` of the bridge family is at least
`6 ℓ₀ + 24 δ + 8 L δ`, since `S δ ≤ 0` for `S = struweShape δ 4 0`. -/
theorem add_le_bridgeHeight (L : ℝ) (hδ : 0 < δ) (ℓ₀ : ℝ) :
    6 * ℓ₀ + 24 * δ + 8 * L * δ ≤ bridgeHeight L δ ℓ₀ := by
  rw [bridgeHeight_def]
  linarith [(struweShape_four_zero_self_mem_Icc hδ).2]

/-- For `L ≥ 0`, `δ > 0` and `ℓ ≤ ℓ₀`, the height `bridgeHeight L δ ℓ₀` is at least
`6 ℓ + 24 δ`. -/
theorem six_mul_add_le_bridgeHeight {L ℓ₀ ℓ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ) (hℓ : ℓ ≤ ℓ₀) :
    6 * ℓ + 24 * δ ≤ bridgeHeight L δ ℓ₀ := by
  linarith [add_le_bridgeHeight L hδ ℓ₀, mul_nonneg hL hδ.le]

/-- For `L ≥ 0`, `δ > 0` and `ℓ₀ ≥ 0`, the height `bridgeHeight L δ ℓ₀` is at least `8 δ`, the
height to which the last stage of `SymplecticGeometry.bridgeFamily` lowers the shape. -/
theorem eight_mul_le_bridgeHeight {L ℓ₀ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ) (hℓ₀ : 0 ≤ ℓ₀) :
    8 * δ ≤ bridgeHeight L δ ℓ₀ := by
  linarith [add_le_bridgeHeight L hδ ℓ₀, mul_nonneg hL hδ.le]

/-- For `δ > 0`, the height `t₁ = bridgeHeight L δ ℓ₀` of the bridge family is at most
`6 ℓ₀ + (30 + 8 L) δ`, since `S δ ≥ -23 δ / 4 ≥ -6 δ` for `S = struweShape δ 4 0`. -/
theorem bridgeHeight_le (L : ℝ) (hδ : 0 < δ) (ℓ₀ : ℝ) :
    bridgeHeight L δ ℓ₀ ≤ 6 * ℓ₀ + (30 + 8 * L) * δ := by
  rw [bridgeHeight_def]
  linarith [neg_mul_le_struweShape_four_zero_self hδ]

/-- For `L, δ, ℓ₀ ≥ 0`, the height `t₀ = 65 δ / 8 - S δ`, with `S = struweShape δ 4 0`, from
which the first stage of the bridge family starts is at most the height
`t₁ = bridgeHeight L δ ℓ₀` to which it rises. -/
theorem sub_struweShape_le_bridgeHeight {L ℓ₀ : ℝ} (hL : 0 ≤ L) (hδ : 0 ≤ δ) (hℓ₀ : 0 ≤ ℓ₀) :
    65 * δ / 8 - struweShape δ 4 0 δ ≤ bridgeHeight L δ ℓ₀ := by
  linarith [struweShape_add_bridgeHeight L δ ℓ₀, mul_nonneg hL hδ]

/-- The width `η₁ = min (δ / 200) (6 δ / (2 + M))` of the last stage of
`SymplecticGeometry.bridgeFamily`, for a slope bound `M` of its shapes. -/
def bridgeWidth (δ M : ℝ) : ℝ :=
  min (δ / 200) (6 * δ / (2 + M))

theorem bridgeWidth_def (δ M : ℝ) : bridgeWidth δ M = min (δ / 200) (6 * δ / (2 + M)) :=
  (rfl)

theorem bridgeWidth_le (δ M : ℝ) : bridgeWidth δ M ≤ δ / 200 :=
  min_le_left _ _

theorem bridgeWidth_le_six_mul_div (δ M : ℝ) : bridgeWidth δ M ≤ 6 * δ / (2 + M) :=
  min_le_right _ _

theorem bridgeWidth_pos (hδ : 0 < δ) {M : ℝ} (hM : 0 ≤ M) : 0 < bridgeWidth δ M :=
  lt_min (by positivity) (by positivity)

/-- For `δ > 0` and `M ≥ 0`, the widths `δ / 200 - (δ / 200 - bridgeWidth δ M) * smoothTransition x`
of the second stage of the bridge family lie in `(0, δ / 200]`. -/
theorem sub_sub_bridgeWidth_mul_mem_Ioc (hδ : 0 < δ) {M : ℝ} (hM : 0 ≤ M) (x : ℝ) :
    δ / 200 - (δ / 200 - bridgeWidth δ M) * smoothTransition x ∈ Ioc 0 (δ / 200) :=
  have h := (uIcc_of_ge (bridgeWidth_le δ M)).le
    (TauCeti.add_sub_mul_smoothTransition_mem_uIcc (δ / 200) (bridgeWidth δ M) x)
  ⟨by linarith [bridgeWidth_pos hδ hM, h.1], by linarith [h.2]⟩

/-- **The glued bridge family** over the cylinder of radius `δ`, for `ℓ` from `7 δ` to
`ℓ₁ = 2 ℓ₀`, made of bridge leaves (`SymplecticGeometry.bridgeLeaf`). With
`S = struweShape δ 4 0`, `t₀ = 65 δ / 8 - S δ`, `t₁ = bridgeHeight L δ ℓ₀`,
`η₁ = bridgeWidth δ M` and `τ = Real.smoothTransition`, its leaf `ℓ` is
* for `ℓ ≤ 15 δ / 2`, the bridge leaf of width `δ / 200` of `sqrtAddLeaf L δ ℓ`, raised by
  `t₀ + (t₁ - t₀) τ ((ℓ - 7 δ) / (δ / 2))`;
* for `15 δ / 2 < ℓ ≤ ℓ₀`, the bridge leaf of the standard leaf `r ↦ √(64 r² + ℓ²)`, raised by
  `t₁`, of width `δ / 200 - (δ / 200 - η₁) τ ((ℓ - 15 δ / 2) / (ℓ₀ - 15 δ / 2))`;
* for `ℓ₀ < ℓ`, the bridge leaf of width `η₁` of `F ℓ`, raised by
  `t₁ - (t₁ - 8 δ) τ ((ℓ - ℓ₀) / ℓ₀)`. -/
def bridgeFamily (L δ ℓ₀ M : ℝ) (F : ℝ → ℝ → ℝ) (ℓ : ℝ) : ℝ → ℝ :=
  if ℓ ≤ 15 * δ / 2 then
    bridgeLeaf δ (δ / 200) (sqrtAddLeaf L δ ℓ)
      (65 * δ / 8 - struweShape δ 4 0 δ + (bridgeHeight L δ ℓ₀ -
        (65 * δ / 8 - struweShape δ 4 0 δ)) * smoothTransition ((ℓ - 7 * δ) / (δ / 2)))
  else if ℓ ≤ ℓ₀ then
    bridgeLeaf δ (δ / 200 - (δ / 200 - bridgeWidth δ M) *
        smoothTransition ((ℓ - 15 * δ / 2) / (ℓ₀ - 15 * δ / 2)))
      (fun r ↦ √(64 * r ^ 2 + ℓ ^ 2)) (bridgeHeight L δ ℓ₀)
  else
    bridgeLeaf δ (bridgeWidth δ M) (F ℓ)
      (bridgeHeight L δ ℓ₀ - (bridgeHeight L δ ℓ₀ - 8 * δ) *
        smoothTransition ((ℓ - ℓ₀) / ℓ₀))

theorem bridgeFamily_def (L δ ℓ₀ M : ℝ) (F : ℝ → ℝ → ℝ) (ℓ : ℝ) :
    bridgeFamily L δ ℓ₀ M F ℓ =
      if ℓ ≤ 15 * δ / 2 then
        bridgeLeaf δ (δ / 200) (sqrtAddLeaf L δ ℓ)
          (65 * δ / 8 - struweShape δ 4 0 δ + (bridgeHeight L δ ℓ₀ -
            (65 * δ / 8 - struweShape δ 4 0 δ)) * smoothTransition ((ℓ - 7 * δ) / (δ / 2)))
      else if ℓ ≤ ℓ₀ then
        bridgeLeaf δ (δ / 200 - (δ / 200 - bridgeWidth δ M) *
            smoothTransition ((ℓ - 15 * δ / 2) / (ℓ₀ - 15 * δ / 2)))
          (fun r ↦ √(64 * r ^ 2 + ℓ ^ 2)) (bridgeHeight L δ ℓ₀)
      else
        bridgeLeaf δ (bridgeWidth δ M) (F ℓ)
          (bridgeHeight L δ ℓ₀ - (bridgeHeight L δ ℓ₀ - 8 * δ) *
            smoothTransition ((ℓ - ℓ₀) / ℓ₀)) :=
  (rfl)

/-- The leaves `ℓ ≤ 15 δ / 2` of the bridge family: the first stage. -/
theorem bridgeFamily_of_le {L ℓ₀ M : ℝ} {F : ℝ → ℝ → ℝ} {ℓ : ℝ} (hℓ : ℓ ≤ 15 * δ / 2) :
    bridgeFamily L δ ℓ₀ M F ℓ = bridgeLeaf δ (δ / 200) (sqrtAddLeaf L δ ℓ)
      (65 * δ / 8 - struweShape δ 4 0 δ + (bridgeHeight L δ ℓ₀ -
        (65 * δ / 8 - struweShape δ 4 0 δ)) * smoothTransition ((ℓ - 7 * δ) / (δ / 2))) := by
  rw [bridgeFamily_def, ite_eq_left hℓ]

/-- The leaves `15 δ / 2 < ℓ ≤ ℓ₀` of the bridge family: the second stage. -/
theorem bridgeFamily_of_lt_of_le {L ℓ₀ M : ℝ} {F : ℝ → ℝ → ℝ} {ℓ : ℝ} (hℓ₁ : 15 * δ / 2 < ℓ)
    (hℓ₂ : ℓ ≤ ℓ₀) :
    bridgeFamily L δ ℓ₀ M F ℓ = bridgeLeaf δ (δ / 200 - (δ / 200 - bridgeWidth δ M) *
        smoothTransition ((ℓ - 15 * δ / 2) / (ℓ₀ - 15 * δ / 2)))
      (fun r ↦ √(64 * r ^ 2 + ℓ ^ 2)) (bridgeHeight L δ ℓ₀) := by
  rw [bridgeFamily_def, ite_eq_right hℓ₁.not_ge, ite_eq_left hℓ₂]

/-- The leaves `ℓ > ℓ₀` of the bridge family, for `15 δ / 2 < ℓ₀`: the last stage. -/
theorem bridgeFamily_of_lt {L ℓ₀ M : ℝ} {F : ℝ → ℝ → ℝ} {ℓ : ℝ} (hℓ₀ : 15 * δ / 2 < ℓ₀)
    (hℓ : ℓ₀ < ℓ) :
    bridgeFamily L δ ℓ₀ M F ℓ = bridgeLeaf δ (bridgeWidth δ M) (F ℓ)
      (bridgeHeight L δ ℓ₀ - (bridgeHeight L δ ℓ₀ - 8 * δ) *
        smoothTransition ((ℓ - ℓ₀) / ℓ₀)) := by
  rw [bridgeFamily_def, ite_eq_right (hℓ₀.trans hℓ).not_ge, ite_eq_right hℓ.not_ge]

/-- **The bridge family starts at the Struwe switch leaf.** For `δ > 0`, the leaf `7 δ` of the
bridge family is `struweSwitchLeaf L δ (7 δ)` on `(δ, ∞)`. -/
theorem bridgeFamily_seven_mul_eqOn (L : ℝ) (hδ : 0 < δ) (ℓ₀ M : ℝ) (F : ℝ → ℝ → ℝ) :
    EqOn (bridgeFamily L δ ℓ₀ M F (7 * δ)) (struweSwitchLeaf L δ (7 * δ)) (Ioi δ) := by
  rw [bridgeFamily_of_le (by linarith), sub_self, zero_div, smoothTransition.zero, mul_zero,
    add_zero]
  exact bridgeLeaf_sqrtAddLeaf_eqOn_struweSwitchLeaf L hδ

/-- The leaves `ℓ ∈ [15 δ / 2, ℓ₀]` of the bridge family, for `L, δ > 0`, are on `(δ, ∞)` the
bridge leaves of the second stage. At `ℓ = 15 δ / 2` this is the agreement of the first two
stages. -/
theorem bridgeFamily_eqOn_sqrt {L ℓ₀ ℓ : ℝ} (hL : 0 < L) (hδ : 0 < δ) (M : ℝ)
    (F : ℝ → ℝ → ℝ) (hℓ : ℓ ∈ Icc (15 * δ / 2) ℓ₀) :
    EqOn (bridgeFamily L δ ℓ₀ M F ℓ)
      (bridgeLeaf δ (δ / 200 - (δ / 200 - bridgeWidth δ M) *
          smoothTransition ((ℓ - 15 * δ / 2) / (ℓ₀ - 15 * δ / 2)))
        (fun r ↦ √(64 * r ^ 2 + ℓ ^ 2)) (bridgeHeight L δ ℓ₀)) (Ioi δ) := by
  obtain ⟨hℓ₁, hℓ₂⟩ := hℓ
  rcases hℓ₁.lt_or_eq with hℓ₁ | rfl
  · rw [bridgeFamily_of_lt_of_le hℓ₁ hℓ₂]
    exact eqOn_refl _ _
  · -- At `15 δ / 2` the first stage is raised to `t₁`, which hides the cutoff region.
    rw [bridgeFamily_of_le le_rfl, sub_self, zero_div, smoothTransition.zero, mul_zero, sub_zero,
      show (15 * δ / 2 - 7 * δ) / (δ / 2) = 1 by field_simp; ring, smoothTransition.one, mul_one,
      add_sub_cancel]
    refine bridgeLeaf_sqrtAddLeaf_eqOn_sqrt hL hδ (by positivity) ?_
    linarith [struweShape_add_bridgeHeight L δ ℓ₀]

/-- The leaves `ℓ ≥ ℓ₀` of the bridge family, for `L ≥ 0`, `δ > 0`, `15 δ / 2 < ℓ₀` and
`M ≥ 0`, are on `(δ, ∞)` the bridge leaves of the last stage, once `F ℓ₀` is an `i`-convex
shape at every `r > δ` and the standard leaf `r ↦ √(64 r² + ℓ₀²)` from `ℓ₀ / 4` on. At
`ℓ = ℓ₀` this is the agreement of the last two stages. -/
theorem bridgeFamily_eqOn_of_ge {L ℓ₀ M ℓ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ)
    (hℓ₀ : 15 * δ / 2 < ℓ₀) (hM : 0 ≤ M) {F : ℝ → ℝ → ℝ}
    (hFc : ∀ r, δ < r → IsConvexShapeAt (F ℓ₀) r)
    (hFs : ∀ r, ℓ₀ / 4 ≤ r → F ℓ₀ r = √(64 * r ^ 2 + ℓ₀ ^ 2)) (hℓ : ℓ₀ ≤ ℓ) :
    EqOn (bridgeFamily L δ ℓ₀ M F ℓ)
      (bridgeLeaf δ (bridgeWidth δ M) (F ℓ)
        (bridgeHeight L δ ℓ₀ - (bridgeHeight L δ ℓ₀ - 8 * δ) *
          smoothTransition ((ℓ - ℓ₀) / ℓ₀))) (Ioi δ) := by
  have h15 : ¬ℓ ≤ 15 * δ / 2 := by linarith
  rcases hℓ.lt_or_eq with hℓ | rfl
  · rw [bridgeFamily_of_lt hℓ₀ hℓ]
    exact eqOn_refl _ _
  · -- At `ℓ₀` the second stage has width `η₁`, and its raised shape at height `t₁` hides where
    -- `F ℓ₀` differs from the standard leaf.
    intro r hr
    rw [bridgeFamily_def, ite_eq_right h15, ite_eq_left le_rfl, sub_self, zero_div,
      smoothTransition.zero, mul_zero, sub_zero, div_self (by linarith),
      smoothTransition.one, mul_one, sub_sub_cancel]
    refine bridgeLeaf_sqrt_eq hδ (bridgeWidth_pos hδ hM) hFc hFs ?_ hr
    linarith [struweShape_add_bridgeHeight L δ ℓ₀, bridgeWidth_le δ M, mul_nonneg hL hδ.le]

/-- **The bridge family ends at `F ℓ₁`.** For `δ > 0`, `24 δ ≤ ℓ₀` and `M ≥ 0`, the leaf
`ℓ₁ = 2 ℓ₀` of the bridge family is `F ℓ₁` on `(δ, ∞)`, once `F ℓ₁ ≥ ℓ₁` on `(δ, ∞)` and
`F ℓ₁` is the standard leaf `r ↦ √(64 r² + ℓ₁²)` from `ℓ₁ / 4` on. -/
theorem bridgeFamily_two_mul_eqOn (L : ℝ) (hδ : 0 < δ) {ℓ₀ M : ℝ} (hℓ₀ : 24 * δ ≤ ℓ₀)
    (hM : 0 ≤ M) {F : ℝ → ℝ → ℝ} (hFℓ : ∀ r, δ < r → 2 * ℓ₀ ≤ F (2 * ℓ₀) r)
    (hFs : ∀ r, 2 * ℓ₀ / 4 ≤ r → F (2 * ℓ₀) r = √(64 * r ^ 2 + (2 * ℓ₀) ^ 2)) :
    EqOn (bridgeFamily L δ ℓ₀ M F (2 * ℓ₀)) (F (2 * ℓ₀)) (Ioi δ) := by
  intro r hr
  have hℓ₀' : 0 < ℓ₀ := by linarith
  rw [bridgeFamily_def, ite_eq_right (by linarith), ite_eq_right (by linarith),
    show (2 * ℓ₀ - ℓ₀) / ℓ₀ = 1 by field_simp; ring, smoothTransition.one, mul_one,
    sub_sub_cancel]
  exact bridgeLeaf_eq_of_le hδ (by linarith) ⟨bridgeWidth_pos hδ hM,
    (bridgeWidth_le δ M).trans (by linarith)⟩ le_rfl hFℓ hFs hr

/-- **The leaves of the bridge family are `i`-convex shapes.** Let `δ > 0`, `24 δ ≤ ℓ₀`,
`ℓ₁ = 2 ℓ₀` and `M ≥ 8`, let `L` be a cutoff scale, and let every `F ℓ`,
`ℓ ∈ [ℓ₀, ℓ₁]`, be `C²` on `(δ, ∞)` and an `i`-convex shape at every `r > δ`, a constant plus
`struweShape δ 4 0` on `(δ, 9 δ / 2]`, at least `ℓ` on `(δ, ∞)`, the standard leaf
`r ↦ √(64 r² + ℓ²)` from `ℓ / 4` on, and of slope at most `M` in absolute value on
`[3 δ, ℓ / 4]`. Then for `ℓ ∈ [7 δ, ℓ₁]` the leaf `ℓ` of the bridge family is an `i`-convex
shape at every `r > δ`. -/
theorem isConvexShapeAt_bridgeFamily {L ℓ₀ M ℓ r : ℝ}
    (hL : IsCutoffScale L) (hδ : 0 < δ) (hℓ₀ : 24 * δ ≤ ℓ₀)
    (hM : 8 ≤ M) {F : ℝ → ℝ → ℝ}
    (hFc : ∀ ℓ ∈ Icc ℓ₀ (2 * ℓ₀), ∀ r, δ < r → IsConvexShapeAt (F ℓ) r)
    (hF2 : ∀ ℓ ∈ Icc ℓ₀ (2 * ℓ₀), ContDiffOn ℝ 2 (F ℓ) (Ioi δ))
    (hFS : ∀ ℓ ∈ Icc ℓ₀ (2 * ℓ₀), ∃ c, ∀ r ∈ Ioc δ (9 * δ / 2), F ℓ r = c + struweShape δ 4 0 r)
    (hFℓ : ∀ ℓ ∈ Icc ℓ₀ (2 * ℓ₀), ∀ r, δ < r → ℓ ≤ F ℓ r)
    (hFs : ∀ ℓ ∈ Icc ℓ₀ (2 * ℓ₀), ∀ r, ℓ / 4 ≤ r → F ℓ r = √(64 * r ^ 2 + ℓ ^ 2))
    (hFd : ∀ ℓ ∈ Icc ℓ₀ (2 * ℓ₀), ∀ r ∈ Icc (3 * δ) (ℓ / 4), |deriv (F ℓ) r| ≤ M)
    (hℓ : ℓ ∈ Icc (7 * δ) (2 * ℓ₀)) (hr : δ < r) :
    IsConvexShapeAt (bridgeFamily L δ ℓ₀ M F ℓ) r := by
  obtain ⟨hℓ₇, hℓ₁⟩ := hℓ
  have hL₁ := hL.one_le
  have hη₀ := bridgeWidth_pos hδ (by linarith : (0 : ℝ) ≤ M)
  have hη₁ := bridgeWidth_le δ M
  rcases le_or_gt ℓ (15 * δ / 2) with h15 | h15
  · -- The first stage, raised at least to `t₀`.
    rw [bridgeFamily_of_le h15]
    refine isConvexShapeAt_bridgeLeaf_sqrtAddLeaf hL hδ ⟨hℓ₇, h15⟩ ?_ hr
    exact ((uIcc_of_le (sub_struweShape_le_bridgeHeight (ℓ₀ := ℓ₀)
      (by linarith) hδ.le (by linarith))).le
      (TauCeti.add_sub_mul_smoothTransition_mem_uIcc _ _ _)).1
  -- Beyond the first stage, the leaf is that of its stage on `(δ, ∞)`, a neighbourhood of `r`.
  have hev {f g : ℝ → ℝ} (h : EqOn f g (Ioi δ)) : f =ᶠ[𝓝 r] g :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hr) h
  rcases le_or_gt ℓ ℓ₀ with h0 | h0
  · -- The second stage, of width between `η₁` and `δ / 200`.
    refine IsConvexShapeAt.congr_of_eventuallyEq ?_
      (hev (bridgeFamily_eqOn_sqrt (by linarith) hδ M F ⟨h15.le, h0⟩))
    refine isConvexShapeAt_bridgeLeaf_sqrt hδ (by linarith)
      (sub_sub_bridgeWidth_mul_mem_Ioc hδ (by linarith) _) ?_ hr
    linarith [struweShape_add_bridgeHeight L δ ℓ₀, mul_nonneg (zero_le_one.trans hL₁) hδ.le]
  · -- The last stage, for the shape `F ℓ`.
    have hmem : ℓ ∈ Icc ℓ₀ (2 * ℓ₀) := ⟨h0.le, hℓ₁⟩
    have hmem₀ : ℓ₀ ∈ Icc ℓ₀ (2 * ℓ₀) := ⟨le_rfl, by linarith⟩
    refine IsConvexShapeAt.congr_of_eventuallyEq ?_
      (hev (bridgeFamily_eqOn_of_ge (by linarith) hδ (by linarith) (by linarith)
        (hFc ℓ₀ hmem₀) (hFs ℓ₀ hmem₀) h0.le))
    obtain ⟨c, hc⟩ := hFS ℓ hmem
    exact isConvexShapeAt_bridgeLeaf_of_eq_struweShape hδ (by linarith) hM (hFc ℓ hmem)
      (hF2 ℓ hmem) hc (hFℓ ℓ hmem) (hFs ℓ hmem) (hFd ℓ hmem)
      ⟨hη₀, bridgeWidth_le_six_mul_div δ M⟩ hr

/-! ### Regularity of the glued bridge family -/

/-- The formula of the first stage of `SymplecticGeometry.bridgeFamily` is smooth in `(ℓ, r)` at
every point with `r > δ`, for `δ > 0`. -/
theorem contDiffAt_bridgeLeaf_sqrtAddLeaf (L : ℝ) (hδ : 0 < δ) (ℓ₀ : ℝ) {p : ℝ × ℝ}
    (hp : δ < p.2) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ bridgeLeaf δ (δ / 200) (sqrtAddLeaf L δ q.1)
      (65 * δ / 8 - struweShape δ 4 0 δ + (bridgeHeight L δ ℓ₀ -
        (65 * δ / 8 - struweShape δ 4 0 δ)) * smoothTransition ((q.1 - 7 * δ) / (δ / 2))) q.2)
      p :=
  contDiffAt_bridgeLeaf (η := fun _ ↦ δ / 200) (G := sqrtAddLeaf L δ)
    (t := fun ℓ ↦ 65 * δ / 8 - struweShape δ 4 0 δ + (bridgeHeight L δ ℓ₀ -
      (65 * δ / 8 - struweShape δ 4 0 δ)) * smoothTransition ((ℓ - 7 * δ) / (δ / 2)))
    hδ contDiffAt_const (by positivity)
    (contDiffAt_uncurry_sqrtAddLeaf L hδ.le hp)
    (contDiffAt_const.add (contDiffAt_const.mul (smoothTransition.contDiffAt.comp _
      ((contDiffAt_id.sub contDiffAt_const).div_const _)))) hp

/-- The formula of the second stage of `SymplecticGeometry.bridgeFamily` is smooth in `(ℓ, r)` at
every point with `r > δ`, for `δ > 0` and `M ≥ 0`: its width lies between
`bridgeWidth δ M > 0` and `δ / 200`. -/
theorem contDiffAt_bridgeLeaf_sqrt (L : ℝ) (hδ : 0 < δ) (ℓ₀ : ℝ) {M : ℝ} (hM : 0 ≤ M)
    {p : ℝ × ℝ} (hp : δ < p.2) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ bridgeLeaf δ (δ / 200 - (δ / 200 - bridgeWidth δ M) *
        smoothTransition ((q.1 - 15 * δ / 2) / (ℓ₀ - 15 * δ / 2)))
      (fun r ↦ √(64 * r ^ 2 + q.1 ^ 2)) (bridgeHeight L δ ℓ₀) q.2) p := by
  have hp₀ : 0 < p.2 := hδ.trans hp
  refine contDiffAt_bridgeLeaf (η := fun ℓ ↦ δ / 200 - (δ / 200 - bridgeWidth δ M) *
      smoothTransition ((ℓ - 15 * δ / 2) / (ℓ₀ - 15 * δ / 2)))
    (G := fun ℓ r ↦ √(64 * r ^ 2 + ℓ ^ 2)) (t := fun _ ↦ bridgeHeight L δ ℓ₀) hδ
    (contDiffAt_const.sub (contDiffAt_const.mul (smoothTransition.contDiffAt.comp _
      ((contDiffAt_id.sub contDiffAt_const).div_const _))))
    (sub_sub_bridgeWidth_mul_mem_Ioc hδ hM _).1.ne' ?_ contDiffAt_const hp
  exact ((contDiffAt_const.mul (contDiffAt_snd.pow 2)).add (contDiffAt_fst.pow 2)).sqrt
    (by positivity)

/-- The formula of the last stage of `SymplecticGeometry.bridgeFamily` is smooth in `(ℓ, r)` at
every point `p` with `r > δ` where `(ℓ, r) ↦ F ℓ r` is smooth, for `δ > 0` and `M ≥ 0`. -/
theorem contDiffAt_bridgeLeaf_bridgeWidth (L : ℝ) (hδ : 0 < δ) {ℓ₀ M : ℝ} (hM : 0 ≤ M)
    {F : ℝ → ℝ → ℝ} {p : ℝ × ℝ} (hF : ContDiffAt ℝ ∞ (Function.uncurry F) p) (hp : δ < p.2) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ bridgeLeaf δ (bridgeWidth δ M) (F q.1)
      (bridgeHeight L δ ℓ₀ - (bridgeHeight L δ ℓ₀ - 8 * δ) *
        smoothTransition ((q.1 - ℓ₀) / ℓ₀)) q.2) p :=
  contDiffAt_bridgeLeaf (η := fun _ ↦ bridgeWidth δ M)
    (t := fun ℓ ↦ bridgeHeight L δ ℓ₀ - (bridgeHeight L δ ℓ₀ - 8 * δ) *
      smoothTransition ((ℓ - ℓ₀) / ℓ₀))
    hδ contDiffAt_const (bridgeWidth_pos hδ hM).ne' hF
    (contDiffAt_const.sub (contDiffAt_const.mul (smoothTransition.contDiffAt.comp _
      ((contDiffAt_id.sub contDiffAt_const).div_const _)))) hp

/-- **Each leaf of the bridge family is a Struwe shape near the cylinder.** Let `L ≥ 0`, `δ > 0`,
`15 δ / 2 < ℓ₀` and `M ≥ 0`, and let every `F ℓ`, `ℓ ∈ [ℓ₀, 2 ℓ₀]`, be a constant plus
`struweShape δ 4 0` on `[δ, 9 δ / 2]`. Then for `ℓ ∈ [0, 2 ℓ₀]` the leaf `ℓ` of the bridge
family is a Struwe shape `struweShape δ 4 c` on `[δ, u)`, for some `c` and `u > δ`. In the first
two stages the raised Struwe/line shape starts more than the width above the other shape; in the
last one the leaf is `F ℓ` plus a constant there. -/
theorem exists_eqOn_bridgeFamily_struweShape {L ℓ₀ M ℓ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ)
    (hℓ₀ : 15 * δ / 2 < ℓ₀) (hM : 0 ≤ M) {F : ℝ → ℝ → ℝ}
    (hFS : ∀ ℓ ∈ Icc ℓ₀ (2 * ℓ₀), ∃ c, ∀ r ∈ Icc δ (9 * δ / 2), F ℓ r = c + struweShape δ 4 0 r)
    (hℓ : ℓ ∈ Icc 0 (2 * ℓ₀)) :
    ∃ c u, δ < u ∧ EqOn (bridgeFamily L δ ℓ₀ M F ℓ) (struweShape δ 4 c) (Ico δ u) := by
  obtain ⟨hℓ₁, hℓ₂⟩ := hℓ
  have hη₀ := bridgeWidth_pos hδ hM
  have hη₁ := bridgeWidth_le δ M
  rcases le_or_gt ℓ (15 * δ / 2) with h15 | h15
  · -- At `δ` the leaf `sqrtAddLeaf L δ ℓ` is `δ / 8 + ℓ`, below the raised shape `≥ 65 δ / 8`.
    rw [bridgeFamily_of_le h15]
    have ht := ((uIcc_of_le (sub_struweShape_le_bridgeHeight (ℓ₀ := ℓ₀)
      hL hδ.le (by linarith))).le
      (TauCeti.add_sub_mul_smoothTransition_mem_uIcc _ _ ((ℓ - 7 * δ) / (δ / 2)))).1
    have hA : sqrtAddLeaf L δ ℓ δ = δ / 8 + ℓ := by
      rw [sqrtAddLeaf_of_le hL hδ.le (by linarith)]
      simp
    exact ⟨_, exists_eqOn_bridgeLeaf_struweShape hδ (by positivity)
      (continuous_sqrtAddLeaf L δ ℓ).continuousWithinAt (by rw [hA]; linarith)⟩
  rcases le_or_gt ℓ ℓ₀ with h0 | h0
  · -- At `δ` the standard leaf is at most `8 δ + ℓ₀`, below the raised shape `≥ 6 ℓ₀ + 24 δ`.
    rw [bridgeFamily_of_lt_of_le h15 h0]
    have hη := sub_sub_bridgeWidth_mul_mem_Ioc hδ hM ((ℓ - 15 * δ / 2) / (ℓ₀ - 15 * δ / 2))
    have hQ := sqrt_sixtyFour_mul_sq_add_le hℓ₁ hδ.le
    exact ⟨_, exists_eqOn_bridgeLeaf_struweShape hδ hη.1
      (by fun_prop : Continuous fun r : ℝ ↦ √(64 * r ^ 2 + ℓ ^ 2)).continuousWithinAt
      (by linarith [struweShape_add_bridgeHeight L δ ℓ₀, hη.2, mul_nonneg hL hδ.le])⟩
  · -- Up to `7 δ / 2` both pieces of the last stage are Struwe's shape plus constants.
    rw [bridgeFamily_of_lt (by linarith) h0]
    obtain ⟨c, hc⟩ := hFS ℓ ⟨h0.le, hℓ₂⟩
    refine ⟨smoothedMax (bridgeWidth δ M) c (bridgeHeight L δ ℓ₀ - (bridgeHeight L δ ℓ₀ - 8 * δ) *
      smoothTransition ((ℓ - ℓ₀) / ℓ₀)), 7 * δ / 2, by linarith, fun r hr ↦ ?_⟩
    rw [bridgeLeaf_def, struweLineShape_eq_struweShape hδ ⟨hr.1, hr.2.le⟩,
      hc r ⟨hr.1, by linarith [hr.2]⟩, add_comm (struweShape δ 4 0 r) _,
      smoothedMax_add_add_right, ← struweShape_eq_add_struweShape_zero]

/-- **The leaves of the bridge family meet the cylinder vertically.** Under the hypotheses of
`SymplecticGeometry.exists_eqOn_bridgeFamily_struweShape`, the slope of each leaf
`ℓ ∈ [0, 2 ℓ₀]` of the bridge family tends to `+∞` at `δ`. -/
theorem tendsto_deriv_bridgeFamily {L ℓ₀ M ℓ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ)
    (hℓ₀ : 15 * δ / 2 < ℓ₀) (hM : 0 ≤ M) {F : ℝ → ℝ → ℝ}
    (hFS : ∀ ℓ ∈ Icc ℓ₀ (2 * ℓ₀), ∃ c, ∀ r ∈ Icc δ (9 * δ / 2), F ℓ r = c + struweShape δ 4 0 r)
    (hℓ : ℓ ∈ Icc 0 (2 * ℓ₀)) :
    Tendsto (deriv (bridgeFamily L δ ℓ₀ M F ℓ)) (𝓝[>] δ) atTop := by
  obtain ⟨c, u, hu, h⟩ := exists_eqOn_bridgeFamily_struweShape hL hδ hℓ₀ hM hFS hℓ
  exact tendsto_deriv_of_eqOn_struweShape hδ (by norm_num) hu (h.mono Ioo_subset_Ico_self)

/-- **The leaves of the bridge family are smooth.** For `δ > 0`, if every `F ℓ`,
`ℓ ∈ [ℓ₀, 2 ℓ₀]`, is `Cⁿ` on `(δ, ∞)`, then so is each leaf `ℓ ≤ 2 ℓ₀` of the bridge family. -/
theorem contDiffOn_bridgeFamily {n : ℕ∞} {L ℓ₀ M ℓ : ℝ} (hδ : 0 < δ) {F : ℝ → ℝ → ℝ}
    (hF : ∀ ℓ ∈ Icc ℓ₀ (2 * ℓ₀), ContDiffOn ℝ n (F ℓ) (Ioi δ)) (hℓ : ℓ ≤ 2 * ℓ₀) :
    ContDiffOn ℝ n (bridgeFamily L δ ℓ₀ M F ℓ) (Ioi δ) := by
  rw [bridgeFamily_def]
  split_ifs with h15 h0
  · exact contDiffOn_bridgeLeaf hδ _
      (contDiffOn_sqrtAddLeaf L hδ.le ℓ) _
  · refine contDiffOn_bridgeLeaf hδ _ (fun r hr ↦ ?_) _
    have hr : 0 < r := hδ.trans hr
    exact (ContDiffAt.sqrt (by fun_prop) (by positivity)).contDiffWithinAt
  · exact contDiffOn_bridgeLeaf hδ _ (hF ℓ ⟨(not_le.1 h0).le, hℓ⟩) _

/-- **The leaves of the bridge family are continuous up to the cylinder.** Under the hypotheses
of `SymplecticGeometry.exists_eqOn_bridgeFamily_struweShape`, if moreover every `F ℓ`,
`ℓ ∈ [ℓ₀, 2 ℓ₀]`, is continuous on `(δ, ∞)`, then each leaf `ℓ ∈ [0, 2 ℓ₀]` of the bridge
family is continuous on `[δ, ∞)`. -/
theorem continuousOn_bridgeFamily {L ℓ₀ M ℓ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ)
    (hℓ₀ : 15 * δ / 2 < ℓ₀) (hM : 0 ≤ M) {F : ℝ → ℝ → ℝ}
    (hFS : ∀ ℓ ∈ Icc ℓ₀ (2 * ℓ₀), ∃ c, ∀ r ∈ Icc δ (9 * δ / 2), F ℓ r = c + struweShape δ 4 0 r)
    (hFc : ∀ ℓ ∈ Icc ℓ₀ (2 * ℓ₀), ContinuousOn (F ℓ) (Ioi δ)) (hℓ : ℓ ∈ Icc 0 (2 * ℓ₀)) :
    ContinuousOn (bridgeFamily L δ ℓ₀ M F ℓ) (Ici δ) := by
  obtain ⟨c, u, hu, h⟩ := exists_eqOn_bridgeFamily_struweShape hL hδ hℓ₀ hM hFS hℓ
  exact continuousOn_Ici_of_eqOn_struweShape hδ (by norm_num)
    (contDiffOn_bridgeFamily (n := 0) hδ (fun ℓ h ↦ contDiffOn_zero.2 (hFc ℓ h)) hℓ.2).continuousOn
    hu h

/-! ### The far part and the upper bound of the glued bridge family -/

/-- **The far part of the first two stages of the bridge family is standard.** Let `L, δ > 0`,
`15 δ / 2 < ℓ₀`, `M ≥ 0` and `t₁ = bridgeHeight L δ ℓ₀`. Then for `ℓ ≤ ℓ₀` and
`r ≥ (t₁ + 2 δ) / 6` the leaf `ℓ` of the bridge family is `√(64 r² + ℓ²)` at `r`. (The cutoff
region `r < (2 + L) δ` of the first stage ends below `(t₁ + 2 δ) / 6`.) -/
theorem bridgeFamily_eq_sqrt_of_le {L ℓ₀ M ℓ r : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    (hℓ₀ : 15 * δ / 2 < ℓ₀) (hM : 0 ≤ M) (F : ℝ → ℝ → ℝ) (hℓ : ℓ ≤ ℓ₀)
    (hr : (bridgeHeight L δ ℓ₀ + 2 * δ) / 6 ≤ r) :
    bridgeFamily L δ ℓ₀ M F ℓ r = √(64 * r ^ 2 + ℓ ^ 2) := by
  have h6 : bridgeHeight L δ ℓ₀ + 2 * δ ≤ 6 * r := by linarith
  have ht₁ := add_le_bridgeHeight L hδ ℓ₀
  have hLδ : 0 ≤ L * δ := by positivity
  have hrδ : δ ≤ r := by linarith
  have hη₀ := bridgeWidth_pos hδ hM
  have hη₁ := bridgeWidth_le δ M
  rcases le_or_gt ℓ (15 * δ / 2) with h15 | h15
  · -- The cutoff region of `sqrtAddLeaf` ends at `(2 + L) δ ≤ r`, and `t ≤ t₁`.
    rw [bridgeFamily_of_le h15]
    have ht := ((uIcc_of_le (sub_struweShape_le_bridgeHeight (ℓ₀ := ℓ₀)
      hL.le hδ.le (by linarith))).le
      (TauCeti.add_sub_mul_smoothTransition_mem_uIcc _ _ ((ℓ - 7 * δ) / (δ / 2)))).2
    exact bridgeLeaf_eq_sqrt hδ ⟨by positivity, by linarith⟩ hrδ (by linarith)
      (sqrtAddLeaf_of_ge hL hδ (by linarith))
  · rw [bridgeFamily_of_lt_of_le h15 hℓ]
    have hη := sub_sub_bridgeWidth_mul_mem_Ioc hδ hM ((ℓ - 15 * δ / 2) / (ℓ₀ - 15 * δ / 2))
    exact bridgeLeaf_eq_sqrt hδ ⟨hη.1, by linarith [hη.2]⟩ hrδ h6 rfl

/-- **The far part of the bridge family is standard.** Let `L, δ > 0`, `15 δ / 2 < ℓ₀`,
`M ≥ 0`, `t₁ = bridgeHeight L δ ℓ₀`, and let every `F ℓ`, `ℓ ∈ [ℓ₀, 2 ℓ₀]`, be the standard
leaf `r ↦ √(64 r² + ℓ²)` from `R` on. Then for `ℓ ≤ 2 ℓ₀` and `r ≥ max R ((t₁ + 2 δ) / 6)` the
leaf `ℓ` of the bridge family is `√(64 r² + ℓ²)` at `r`. -/
theorem bridgeFamily_eq_sqrt {L ℓ₀ M R ℓ r : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    (hℓ₀ : 15 * δ / 2 < ℓ₀) (hM : 0 ≤ M) {F : ℝ → ℝ → ℝ}
    (hFs : ∀ ℓ ∈ Icc ℓ₀ (2 * ℓ₀), ∀ r, R ≤ r → F ℓ r = √(64 * r ^ 2 + ℓ ^ 2)) (hℓ : ℓ ≤ 2 * ℓ₀)
    (hr : max R ((bridgeHeight L δ ℓ₀ + 2 * δ) / 6) ≤ r) :
    bridgeFamily L δ ℓ₀ M F ℓ r = √(64 * r ^ 2 + ℓ ^ 2) := by
  have hR := (le_max_left _ _).trans hr
  have h6 : bridgeHeight L δ ℓ₀ + 2 * δ ≤ 6 * r := by
    linarith [(le_max_right _ _).trans hr]
  have ht₁ := add_le_bridgeHeight L hδ ℓ₀
  have hLδ : 0 ≤ L * δ := by positivity
  have hrδ : δ ≤ r := by linarith
  have hη₀ := bridgeWidth_pos hδ hM
  have hη₁ := bridgeWidth_le δ M
  rcases le_or_gt ℓ ℓ₀ with h0 | h0
  · exact bridgeFamily_eq_sqrt_of_le hL hδ hℓ₀ hM F h0 ((le_max_right _ _).trans hr)
  · rw [bridgeFamily_of_lt (by linarith) h0]
    have ht := ((uIcc_of_ge (eight_mul_le_bridgeHeight (ℓ₀ := ℓ₀)
      hL.le hδ (by linarith))).le
      (TauCeti.add_sub_mul_smoothTransition_mem_uIcc _ _ ((ℓ - ℓ₀) / ℓ₀))).2
    exact bridgeLeaf_eq_sqrt hδ ⟨hη₀, by linarith⟩ hrδ (by linarith)
      (hFs ℓ ⟨h0.le, hℓ⟩ r hR)

/-- **The near part of the bridge family is bounded.** Let `L ≥ 0`, `δ > 0`, `15 δ / 2 < ℓ₀`,
`M ≥ 0` and `t₁ = bridgeHeight L δ ℓ₀`. Then for `ℓ ∈ [0, 2 ℓ₀]` and `δ ≤ r < (t₁ + 2 δ) / 6`
the leaf `ℓ` of the bridge family is at most `2 t₁ + 9 (2 ℓ₀)` at `r`, or `ℓ₀ < ℓ` and the leaf
is `F ℓ r` there. -/
theorem bridgeFamily_le_or_eq {L ℓ₀ M ℓ r : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ)
    (hℓ₀ : 15 * δ / 2 < ℓ₀) (hM : 0 ≤ M) (F : ℝ → ℝ → ℝ) (hℓ : ℓ ∈ Icc 0 (2 * ℓ₀))
    (hr₀ : δ ≤ r) (hr : r < (bridgeHeight L δ ℓ₀ + 2 * δ) / 6) :
    bridgeFamily L δ ℓ₀ M F ℓ r ≤ 2 * bridgeHeight L δ ℓ₀ + 9 * (2 * ℓ₀) ∨
      ℓ₀ < ℓ ∧ bridgeFamily L δ ℓ₀ M F ℓ r = F ℓ r := by
  obtain ⟨hℓ₁, hℓ₂⟩ := hℓ
  have ht₁ := add_le_bridgeHeight L hδ ℓ₀
  have hLδ : 0 ≤ L * δ := by positivity
  have hP := struweLineShape_le_two_mul_add hδ hr₀
  have hη₀ := bridgeWidth_pos hδ hM
  have hη₁ := bridgeWidth_le δ M
  -- A bridge leaf of width `η ≤ δ / 200` of `G ≤ 8 r + 2 ℓ + δ / 8` raised by `t ≤ t₁` is below
  -- the bound.
  have key {η t : ℝ} {G : ℝ → ℝ} (hη : η ∈ Ioc 0 (δ / 200)) (ht : t ≤ bridgeHeight L δ ℓ₀)
      (hG : G r ≤ 8 * r + 2 * ℓ + δ / 8) :
      bridgeLeaf δ η G t r ≤ 2 * bridgeHeight L δ ℓ₀ + 9 * (2 * ℓ₀) := by
    rw [bridgeLeaf_def]
    exact smoothedMax_le_of_le_sub hη.1 (by linarith [hη.2]) (by linarith [hη.2])
  have hr₀' : 0 ≤ r := by linarith
  rcases le_or_gt ℓ (15 * δ / 2) with h15 | h15
  · rw [bridgeFamily_of_le h15]
    have ht := ((uIcc_of_le (sub_struweShape_le_bridgeHeight (ℓ₀ := ℓ₀)
      hL hδ.le (by linarith))).le
      (TauCeti.add_sub_mul_smoothTransition_mem_uIcc _ _ ((ℓ - 7 * δ) / (δ / 2)))).2
    exact Or.inl (key ⟨by positivity, le_rfl⟩ ht
      (by linarith [sqrtAddLeaf_le L hδ.le hℓ₁ hr₀']))
  rcases le_or_gt ℓ ℓ₀ with h0 | h0
  · rw [bridgeFamily_of_lt_of_le h15 h0]
    have hQ := sqrt_sixtyFour_mul_sq_add_le hℓ₁ hr₀'
    exact Or.inl (key (sub_sub_bridgeWidth_mul_mem_Ioc hδ hM _) le_rfl (by linarith))
  · -- In the last stage the leaf is `F ℓ` where `F ℓ` lies `η₁` above the raised shape, and
    -- otherwise within `3 η₁ / 2` of the raised shape.
    rw [bridgeFamily_of_lt (by linarith) h0]
    have ht := ((uIcc_of_ge (eight_mul_le_bridgeHeight (ℓ₀ := ℓ₀)
      hL hδ (by linarith))).le
      (TauCeti.add_sub_mul_smoothTransition_mem_uIcc _ _ ((ℓ - ℓ₀) / ℓ₀))).2
    refine (bridgeLeaf_le_add_or_eq hη₀ (F ℓ) _ r).imp (fun h ↦ ?_) (⟨h0, ·⟩)
    linarith [struweLineShape_le_two_mul_add hδ hr₀]

/-- **The far part of the bridge family lies below the standard leaf.** Let `L, δ > 0`,
`15 δ / 2 < ℓ₀`, `M ≥ 0` and `t₁ = bridgeHeight L δ ℓ₀`. Then for every `ℓ` and
`r ≥ (t₁ + 2 δ) / 6` the leaf `ℓ` of the bridge family is at most `√(64 r² + ℓ²)` at `r`, or
`ℓ₀ < ℓ` and the leaf is `F ℓ r` there. In the first two stages the leaf is the standard leaf;
in the last one, unless `F ℓ` lies `η₁` above the raised shape, the leaf is at most
`3 η₁ / 2` above that shape, which lies below `8 r`. -/
theorem bridgeFamily_le_sqrt_or_eq {L ℓ₀ M ℓ r : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    (hℓ₀ : 15 * δ / 2 < ℓ₀) (hM : 0 ≤ M) (F : ℝ → ℝ → ℝ)
    (hr : (bridgeHeight L δ ℓ₀ + 2 * δ) / 6 ≤ r) :
    bridgeFamily L δ ℓ₀ M F ℓ r ≤ √(64 * r ^ 2 + ℓ ^ 2) ∨
      ℓ₀ < ℓ ∧ bridgeFamily L δ ℓ₀ M F ℓ r = F ℓ r := by
  have ht₁ := add_le_bridgeHeight L hδ ℓ₀
  have hLδ : 0 ≤ L * δ := by positivity
  have hrδ : δ ≤ r := by linarith
  have hη₀ := bridgeWidth_pos hδ hM
  have hη₁ := bridgeWidth_le δ M
  rcases le_or_gt ℓ ℓ₀ with h0 | h0
  · exact Or.inl (bridgeFamily_eq_sqrt_of_le hL hδ hℓ₀ hM F h0 hr).le
  · rw [bridgeFamily_of_lt (by linarith) h0]
    have ht := ((uIcc_of_ge (eight_mul_le_bridgeHeight (ℓ₀ := ℓ₀)
      hL.le hδ (by linarith))).le
      (TauCeti.add_sub_mul_smoothTransition_mem_uIcc _ _ ((ℓ - ℓ₀) / ℓ₀))).2
    refine (bridgeLeaf_le_add_or_eq hη₀ (F ℓ) _ r).imp (fun h ↦ ?_) (⟨h0, ·⟩)
    linarith [struweLineShape_le_two_mul_add hδ hrδ, eight_mul_le_sqrt_sixtyFour_mul_sq_add ℓ r]

/-! ### Lower bounds on the slopes of the glued bridge family -/

/-- **The slope of the bridge family near the cylinder.** Let `L` be a cutoff scale, `δ > 0`,
`15 δ / 2 < ℓ₀` and `M ≥ 0`, and let every `F ℓ`, `ℓ ∈ [ℓ₀, 2 ℓ₀]`, be a constant plus
`struweShape δ 4 0` on `(δ, 9 δ / 2]`. Then for `ℓ ∈ [7 δ, 2 ℓ₀]` and `r ∈ (δ, 3 δ]` the slope
of the leaf `ℓ` of the bridge family at `r` is at least the Struwe slope `1 / √(log (r / δ))`. -/
theorem one_div_sqrt_log_le_deriv_bridgeFamily {L ℓ₀ M ℓ r : ℝ} (hL : IsCutoffScale L)
    (hδ : 0 < δ) (hℓ₀ : 15 * δ / 2 < ℓ₀) (hM : 0 ≤ M) {F : ℝ → ℝ → ℝ}
    (hFS : ∀ ℓ ∈ Icc ℓ₀ (2 * ℓ₀), ∃ c, ∀ r ∈ Ioc δ (9 * δ / 2), F ℓ r = c + struweShape δ 4 0 r)
    (hℓ : ℓ ∈ Icc (7 * δ) (2 * ℓ₀)) (hr : r ∈ Ioc δ (3 * δ)) :
    1 / √(log (r / δ)) ≤ deriv (bridgeFamily L δ ℓ₀ M F ℓ) r := by
  obtain ⟨⟨hℓ₇, hℓ₁⟩, hr₁, hr₃⟩ := And.intro hℓ hr
  have hP := deriv_struweLineShape_of_lt hδ hr₁ (by linarith)
  rcases le_or_gt ℓ (15 * δ / 2) with h15 | h15
  · -- The first stage: both pieces have at least the Struwe slope.
    rw [bridgeFamily_of_le h15]
    refine le_trans (le_min ?_ hP.ge) (min_deriv_le_deriv_bridgeLeaf hδ _ _ hr₁ ?_)
    · exact one_div_sqrt_log_le_deriv_sqrtAddLeaf hL hδ ⟨by linarith, h15⟩ hr₁
    · exact ((contDiffOn_sqrtAddLeaf (n := 1) L hδ.le ℓ).contDiffAt
        (Ioi_mem_nhds hr₁)).differentiableAt one_ne_zero
  rcases le_or_gt ℓ ℓ₀ with h0 | h0
  · -- The second stage: near `r` the leaf is the raised Struwe/line shape.
    rw [bridgeFamily_of_lt_of_le h15 h0]
    have hη := sub_sub_bridgeWidth_mul_mem_Ioc hδ hM ((ℓ - 15 * δ / 2) / (ℓ₀ - 15 * δ / 2))
    have ht := six_mul_add_le_bridgeHeight (zero_le_one.trans hL.one_le) hδ h0
    rw [deriv_bridgeLeaf_sqrt_of_lt hδ (by linarith) ⟨hη.1, by linarith [hη.2]⟩ (by linarith) hr₁
      (by linarith)]
  · -- The last stage: up to `9 δ / 2` both pieces are Struwe's shape plus constants.
    rw [bridgeFamily_of_lt (by linarith) h0]
    obtain ⟨c, hc⟩ := hFS ℓ ⟨h0.le, hℓ₁⟩
    have hd := hasDerivAt_of_eqOn_struweShape hδ (by norm_num)
      ((eqOn_struweShape_of_eq_add hc).mono Ioo_subset_Ioc_self) ⟨hr₁, by linarith⟩
    exact le_trans (le_min hd.deriv.ge hP.ge)
      (min_deriv_le_deriv_bridgeLeaf hδ _ _ hr₁ hd.differentiableAt)

/-- **The slope of the first two stages of the bridge family.** Let `L` be a cutoff scale,
`δ > 0` and `M ≥ 0`. Then for `ℓ ∈ [7 δ, ℓ₀]` the slope of the leaf `ℓ` of the bridge family is
at least `2 / 3` at every `r > δ`. -/
theorem two_div_three_le_deriv_bridgeFamily {L ℓ₀ M ℓ r : ℝ} (hL : IsCutoffScale L)
    (hδ : 0 < δ) (hM : 0 ≤ M) (F : ℝ → ℝ → ℝ) (hℓ : ℓ ∈ Icc (7 * δ) ℓ₀) (hr : δ < r) :
    2 / 3 ≤ deriv (bridgeFamily L δ ℓ₀ M F ℓ) r := by
  obtain ⟨hℓ₇, h0⟩ := hℓ
  have hP := two_div_three_le_deriv_struweLineShape hδ hr
  rcases le_or_gt ℓ (15 * δ / 2) with h15 | h15
  · -- The first stage: the slopes of its pieces are at least `7` and `2 / 3`.
    rw [bridgeFamily_of_le h15]
    refine le_trans (le_min ?_ hP) (min_deriv_le_deriv_bridgeLeaf hδ _ _ hr ?_)
    · linarith [seven_le_deriv_sqrtAddLeaf hL hδ ⟨by linarith, h15⟩ hr]
    · exact ((contDiffOn_sqrtAddLeaf (n := 1) L hδ.le ℓ).contDiffAt
        (Ioi_mem_nhds hr)).differentiableAt one_ne_zero
  · -- The second stage, raised to `t₁ ≥ 6 ℓ₀ + 24 δ`.
    rw [bridgeFamily_of_lt_of_le h15 h0]
    have hη := sub_sub_bridgeWidth_mul_mem_Ioc hδ hM ((ℓ - 15 * δ / 2) / (ℓ₀ - 15 * δ / 2))
    have ht := six_mul_add_le_bridgeHeight (zero_le_one.trans hL.one_le) hδ h0
    exact two_div_three_le_deriv_bridgeLeaf_sqrt hδ (by linarith) ⟨hη.1, by linarith [hη.2]⟩
      (by linarith) hr

/-- **The corners of the last stage of the bridge family are high.** Let `δ > 0`,
`15 δ / 2 < ℓ₀` and `M ≥ 0`, and let every `F ℓ`, `ℓ ∈ [ℓ₀, 2 ℓ₀]`, be a constant plus
`struweShape δ 4 0` on `[δ, 9 δ / 2]` and at least `ℓ` on `(δ, ∞)`. Then for `ℓ ∈ [ℓ₀, 2 ℓ₀]`
the leaf `ℓ` of the bridge family is above `ℓ₀` at `δ`: the leaf `ℓ₀` is at least
`√(64 δ² + ℓ₀²)` there, and a later leaf at least `F ℓ δ ≥ ℓ`. -/
theorem lt_bridgeFamily_self {L ℓ₀ M ℓ : ℝ} (hδ : 0 < δ) (hℓ₀ : 15 * δ / 2 < ℓ₀) (hM : 0 ≤ M)
    {F : ℝ → ℝ → ℝ}
    (hFS : ∀ ℓ ∈ Icc ℓ₀ (2 * ℓ₀), ∃ c, ∀ r ∈ Icc δ (9 * δ / 2), F ℓ r = c + struweShape δ 4 0 r)
    (hFℓ : ∀ ℓ ∈ Icc ℓ₀ (2 * ℓ₀), ∀ r, δ < r → ℓ ≤ F ℓ r) (hℓ : ℓ ∈ Icc ℓ₀ (2 * ℓ₀)) :
    ℓ₀ < bridgeFamily L δ ℓ₀ M F ℓ δ := by
  rcases hℓ.1.lt_or_eq with h0 | rfl
  · rw [bridgeFamily_of_lt hℓ₀ h0]
    obtain ⟨c, hc⟩ := hFS ℓ ⟨h0.le, hℓ.2⟩
    -- `F ℓ` is continuous on `[δ, 9 δ / 2]`, so `F ℓ δ ≥ ℓ` too.
    have hF : ℓ ≤ F ℓ δ := by
      rw [hc δ ⟨le_rfl, by linarith⟩]
      refine ge_of_tendsto (((continuousOn_struweShape hδ (by norm_num) 0 δ self_mem_Ici).mono
        Ioi_subset_Ici_self).tendsto.const_add c) ?_
      filter_upwards [Ioo_mem_nhdsGT (by linarith : δ < 9 * δ / 2)] with x hx
      rw [← hc x ⟨hx.1.le, hx.2.le⟩]
      exact hFℓ ℓ ⟨h0.le, hℓ.2⟩ x hx.1
    exact h0.trans_le (hF.trans (le_bridgeLeaf_left (bridgeWidth_pos hδ hM) _ _ _))
  · rw [bridgeFamily_of_lt_of_le hℓ₀ le_rfl]
    exact (lt_sqrt_of_sq_lt (by nlinarith : ℓ₀ ^ 2 < 64 * δ ^ 2 + ℓ₀ ^ 2)).trans_le
      (le_bridgeLeaf_left (sub_sub_bridgeWidth_mul_mem_Ioc hδ hM _).1
        (fun r ↦ √(64 * r ^ 2 + ℓ₀ ^ 2)) _ δ)

end SymplecticGeometry

end
