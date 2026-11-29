/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.BridgeLeaf.Family
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CutoffLeaf
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ShapeFamily

import SymplecticGeometry.Analysis.Calculus.IteratedDeriv.Prod
import SymplecticGeometry.Topology.ContinuousOn

/-!
# The glued family of special `i`-convex shapes over the cylinder

The family of Cieliebak and Eliashberg's Proposition 4.27, glued from the families of
`Surround/ShapeFamily.lean`, `Surround/CutoffLeaf.lean` and `Surround/BridgeLeaf/Family.lean`.

* `SymplecticGeometry.surroundFamily`: the family of Proposition 4.27 over the cylinder of
  radius `δ`, glued from four pieces along `ℓ`: `sqrtSubLeaf` for `ℓ ≤ 0`, the Struwe switch
  leaves `struweSwitchLeaf` (`Surround/CutoffLeaf.lean`) up to `7 δ`, the bridge family
  `bridgeFamily` (`Surround/BridgeLeaf/Family.lean`) up to `2 ℓ₀`, and a given family `F` beyond.
  On `(δ, ∞)` neighbouring pieces agree at the junctions `0`, `7 δ` and `2 ℓ₀`
  (`SymplecticGeometry.surroundFamily_eq_struweSwitchLeaf`,
  `SymplecticGeometry.surroundFamily_eqOn_bridgeFamily`,
  `SymplecticGeometry.surroundFamily_eqOn_of_ge`). Where `ℓ < 0`, `δ < r` and `|ℓ| < 8 r`, the
  family is `sqrtSubLeaf L δ`, so it is jointly smooth there
  (`SymplecticGeometry.contDiffOn_uncurry_surroundFamily_of_neg`) and its derivative in `ℓ` is
  positive (`SymplecticGeometry.deriv_surroundFamily_param_pos`). Leaf by leaf, for
  `ℓ ∈ [-8 δ, ℓₜ]` and `F` with the properties that the bridge family asks of it on
  `[ℓ₀, ℓₜ]`, each leaf is an
  `i`-convex shape at every `r > δ` (`SymplecticGeometry.isConvexShapeAt_surroundFamily`),
  smooth on `(δ, ∞)`, continuous on `[δ, ∞)` with slope tending to `+∞` at `δ`, and strictly
  increasing on `[δ, ∞)` (`SymplecticGeometry.strictMonoOn_surroundFamily`); its leaf `-8 δ` is
  `√(64 r² - 64 δ²)` (`SymplecticGeometry.surroundFamily_neg_eight_mul`). Across the leaves,
  once `(ℓ, r) ↦ F ℓ r` is smooth on `[ℓ₀, ℓₜ] × (δ, ∞)`, every `r`-derivative of the family is
  jointly continuous on `[-8 δ, ℓₜ] × (δ, ∞)`
  (`SymplecticGeometry.continuousOn_iteratedDeriv_surroundFamily`): on each of the closed pieces
  `[-8 δ, 0]`, `[0, 7 δ]`, the three stages of the bridge family and `[2 ℓ₀, ℓₜ]`, the leaves
  agree on `(δ, ∞)` with a formula smooth in `(ℓ, r)`
  (`continuousOn_iteratedDeriv_prod_right_of_eqOn`), and the pieces are glued with
  `ContinuousOn.union_prod_of_isClosed`.
  Far out every leaf is the standard leaf `√(64 r² + ℓ |ℓ|)`: the leaves `ℓ ≤ 7 δ` from
  `(2 + L) δ` on (`SymplecticGeometry.surroundFamily_eq_sqrt_of_le`), and all leaves from
  `(t₁ + 2 δ) / 6` and the radius where `F` is standard on
  (`SymplecticGeometry.surroundFamily_eq_sqrt`), for `t₁ = bridgeHeight L δ ℓ₀`. When `t₁` and
  `ℓ₀` are small and `F 1` lies above `1` and above the other leaves `F ℓ`, every leaf lies below
  the leaf `1` (`SymplecticGeometry.surroundFamily_le_surroundFamily_one`): near the cylinder the
  bridge leaves are below `1` or equal to `F ℓ` (`SymplecticGeometry.bridgeFamily_le_or_eq`), and
  further out below the standard leaf `ℓ` or equal to `F ℓ`
  (`SymplecticGeometry.bridgeFamily_le_sqrt_or_eq`).
  The slopes of the leaves are bounded below piece by piece, from the bounds of the pieces: on
  `(δ, 3 δ]` every leaf `ℓ ∈ [-8 δ, ℓₜ]` has at least the Struwe slope `1 / √(log (r / δ))`
  (`SymplecticGeometry.one_div_sqrt_log_le_deriv_surroundFamily`), the leaves
  `ℓ ∈ [-8 δ, ℓ₀]` have slope at least `2 / 3` on `(δ, ∞)`
  (`SymplecticGeometry.two_div_three_le_deriv_surroundFamily`), and the leaves
  `ℓ ∈ [ℓ₀, ℓₜ]` are above `ℓ₀` at `δ` (`SymplecticGeometry.lt_surroundFamily_self`).

* `SymplecticGeometry.exists_convexShapeFamily_surround` (Proposition 4.27): for `0 < γ`, every
  `N` and every small enough `δ > 0`, the glued family with `L` large, `F` and `ℓ₀ = C δ` from
  `SymplecticGeometry.exists_convexShapeFamily_struweShape_sqrt`, with `C ≥ N (3 + L)`, and
  `ℓₜ = 1`. Its leaves are
  standard from `γ` on once `t₁ + 2 δ ≤ 6 γ`, lie below the top leaf once `2 t₁ + 18 ℓ₀ ≤ 1`,
  the leaves near the bottom one are standard from `r₀ = (2 + L) δ` on, the leaves whose value at
  `δ` is at most `N (r₀ + δ) ≤ ℓ₀` are leaves `ℓ < ℓ₀` and have slope at least `2 / 3`, and the
  family is jointly
  smooth on a neighbourhood of `[-8 δ, ℓ₃] × (δ, ∞)`, with a positive derivative in `ℓ` there,
  for `ℓ₃ = -4 δ`; both bounds on `t₁` hold for small `δ`, as `t₁ ≤ 6 ℓ₀ + (30 + 8 L) δ`
  (`SymplecticGeometry.bridgeHeight_le`).

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.6: Proposition 4.27.
-/

public section

namespace SymplecticGeometry

open Real Set Filter Topology
open scoped ContDiff

variable {δ : ℝ}

/-! ### The glued family over the cylinder -/

/-- **The glued family over the cylinder of radius `δ`** (Cieliebak–Eliashberg, Proposition 4.27),
for a cutoff parameter `L`, the parameters `ℓ₀` and `M` of the bridge family and a family `F` of
leaves beyond `2 ℓ₀`. Its leaf `ℓ` is
* `sqrtSubLeaf L δ ℓ` for `ℓ ≤ 0`;
* `struweSwitchLeaf L δ ℓ` for `0 < ℓ ≤ 7 δ`;
* the leaf `ℓ` of `bridgeFamily L δ ℓ₀ M F` for `7 δ < ℓ ≤ 2 ℓ₀`;
* `F ℓ` for `2 ℓ₀ < ℓ`. -/
noncomputable def surroundFamily (L δ ℓ₀ M : ℝ) (F : ℝ → ℝ → ℝ) (ℓ : ℝ) : ℝ → ℝ :=
  if ℓ ≤ 0 then sqrtSubLeaf L δ ℓ
  else if ℓ ≤ 7 * δ then struweSwitchLeaf L δ ℓ
  else if ℓ ≤ 2 * ℓ₀ then bridgeFamily L δ ℓ₀ M F ℓ
  else F ℓ

theorem surroundFamily_def (L δ ℓ₀ M : ℝ) (F : ℝ → ℝ → ℝ) (ℓ : ℝ) :
    surroundFamily L δ ℓ₀ M F ℓ =
      if ℓ ≤ 0 then sqrtSubLeaf L δ ℓ
      else if ℓ ≤ 7 * δ then struweSwitchLeaf L δ ℓ
      else if ℓ ≤ 2 * ℓ₀ then bridgeFamily L δ ℓ₀ M F ℓ
      else F ℓ :=
  (rfl)

section surroundFamily

variable {L ℓ₀ M ℓ : ℝ} {F : ℝ → ℝ → ℝ}

/-- The leaves `ℓ ≤ 0` of the glued family are the leaves `sqrtSubLeaf L δ ℓ`. -/
theorem surroundFamily_of_nonpos (hℓ : ℓ ≤ 0) :
    surroundFamily L δ ℓ₀ M F ℓ = sqrtSubLeaf L δ ℓ := by
  rw [surroundFamily_def, ite_eq_left hℓ]

/-- For `0 ≤ δ`, the glued family is smooth in `(ℓ, r)` where `ℓ < 0`, `δ < r` and `|ℓ| < 8 r`:
there it is the family `sqrtSubLeaf L δ`. -/
theorem contDiffOn_uncurry_surroundFamily_of_neg (hδ : 0 ≤ δ) :
    ContDiffOn ℝ ∞ (Function.uncurry (surroundFamily L δ ℓ₀ M F))
      ({p | δ < p.2 ∧ |p.1| < 8 * p.2} ∩ {p | p.1 < 0}) :=
  ((contDiffOn_uncurry_sqrtSubLeaf L hδ).mono inter_subset_left).congr fun p hp ↦ by
    rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair,
      surroundFamily_of_nonpos (le_of_lt hp.2)]

/-- At `r > δ`, for `0 ≤ δ`, the leaf `surroundFamily L δ ℓ₀ M F ℓ r` has a positive derivative
in `ℓ` at every `ℓ ∈ (-8 r, 0)`, where the family is `sqrtSubLeaf L δ`. -/
theorem deriv_surroundFamily_param_pos (hδ : 0 ≤ δ) {r : ℝ} (hr : δ < r) (hℓ₁ : -8 * r < ℓ)
    (hℓ₂ : ℓ < 0) : 0 < deriv (fun ℓ' ↦ surroundFamily L δ ℓ₀ M F ℓ' r) ℓ := by
  have e : (fun ℓ' ↦ surroundFamily L δ ℓ₀ M F ℓ' r) =ᶠ[𝓝 ℓ] fun ℓ' ↦ sqrtSubLeaf L δ ℓ' r := by
    filter_upwards [Iio_mem_nhds hℓ₂] with ℓ' hℓ'
    rw [surroundFamily_of_nonpos (le_of_lt hℓ')]
  rw [e.deriv_eq]
  exact deriv_sqrtSubLeaf_param_pos L hδ hr hℓ₁ hℓ₂

/-- The leaves `0 < ℓ ≤ 7 δ` of the glued family are the Struwe switch leaves. -/
theorem surroundFamily_of_pos_of_le (hℓ₁ : 0 < ℓ) (hℓ₂ : ℓ ≤ 7 * δ) :
    surroundFamily L δ ℓ₀ M F ℓ = struweSwitchLeaf L δ ℓ := by
  rw [surroundFamily_def, ite_eq_right hℓ₁.not_ge, ite_eq_left hℓ₂]

/-- The leaves `7 δ < ℓ ≤ 2 ℓ₀` of the glued family, for `0 ≤ δ`, are those of the bridge
family. -/
theorem surroundFamily_of_lt_of_le (hδ : 0 ≤ δ) (hℓ₁ : 7 * δ < ℓ) (hℓ₂ : ℓ ≤ 2 * ℓ₀) :
    surroundFamily L δ ℓ₀ M F ℓ = bridgeFamily L δ ℓ₀ M F ℓ := by
  rw [surroundFamily_def, ite_eq_right (by linarith), ite_eq_right hℓ₁.not_ge, ite_eq_left hℓ₂]

/-- The leaves `ℓ > max (7 δ) (2 ℓ₀)` of the glued family, for `0 ≤ δ`, are the leaves `F ℓ`. -/
theorem surroundFamily_of_lt (hδ : 0 ≤ δ) (hℓ₁ : 7 * δ < ℓ) (hℓ₂ : 2 * ℓ₀ < ℓ) :
    surroundFamily L δ ℓ₀ M F ℓ = F ℓ := by
  rw [surroundFamily_def, ite_eq_right (by linarith), ite_eq_right hℓ₁.not_ge,
    ite_eq_right hℓ₂.not_ge]

/-- For `0 ≤ δ`, the leaves `ℓ ∈ [0, 7 δ]` of the glued family are the Struwe switch leaves: at
`ℓ = 0` the leaf `sqrtSubLeaf L δ 0` is `sqrtAddLeaf L δ 0`, which is
`struweSwitchLeaf L δ 0`. -/
theorem surroundFamily_eq_struweSwitchLeaf (hδ : 0 ≤ δ) (hℓ : ℓ ∈ Icc 0 (7 * δ)) :
    surroundFamily L δ ℓ₀ M F ℓ = struweSwitchLeaf L δ ℓ := by
  rcases hℓ.1.eq_or_lt with rfl | hℓ₀
  · rw [surroundFamily_of_nonpos le_rfl, ← sqrtAddLeaf_zero, struweSwitchLeaf_of_le (by linarith)]
  · exact surroundFamily_of_pos_of_le hℓ₀ hℓ.2

/-- For `0 < δ`, the leaves `ℓ ∈ [7 δ, 2 ℓ₀]` of the glued family are those of the bridge family
on `(δ, ∞)`: at `ℓ = 7 δ` by `SymplecticGeometry.bridgeFamily_seven_mul_eqOn`. -/
theorem surroundFamily_eqOn_bridgeFamily (hδ : 0 < δ) (hℓ : ℓ ∈ Icc (7 * δ) (2 * ℓ₀)) :
    EqOn (surroundFamily L δ ℓ₀ M F ℓ) (bridgeFamily L δ ℓ₀ M F ℓ) (Ioi δ) := by
  rcases hℓ.1.eq_or_lt with rfl | h7
  · rw [surroundFamily_eq_struweSwitchLeaf hδ.le ⟨by linarith, le_rfl⟩]
    exact (bridgeFamily_seven_mul_eqOn L hδ ℓ₀ M F).symm
  · rw [surroundFamily_of_lt_of_le hδ.le h7 hℓ.2]
    exact eqOn_refl _ _

/-- For `0 < δ`, `24 δ ≤ ℓ₀` and `0 ≤ M`, the leaves `ℓ ≥ 2 ℓ₀` of the glued family are the
leaves `F ℓ` on `(δ, ∞)`, once `F (2 ℓ₀) ≥ 2 ℓ₀` on `(δ, ∞)` and `F (2 ℓ₀)` is the standard
leaf `r ↦ √(64 r² + (2 ℓ₀)²)` from `2 ℓ₀ / 4` on: at `ℓ = 2 ℓ₀` by
`SymplecticGeometry.bridgeFamily_two_mul_eqOn`. -/
theorem surroundFamily_eqOn_of_ge (hδ : 0 < δ) (hℓ₀ : 24 * δ ≤ ℓ₀) (hM : 0 ≤ M)
    (hFℓ : ∀ r, δ < r → 2 * ℓ₀ ≤ F (2 * ℓ₀) r)
    (hFs : ∀ r, 2 * ℓ₀ / 4 ≤ r → F (2 * ℓ₀) r = √(64 * r ^ 2 + (2 * ℓ₀) ^ 2))
    (hℓ : 2 * ℓ₀ ≤ ℓ) : EqOn (surroundFamily L δ ℓ₀ M F ℓ) (F ℓ) (Ioi δ) := by
  rcases hℓ.eq_or_lt with rfl | h
  · rw [surroundFamily_of_lt_of_le hδ.le (by linarith) le_rfl]
    exact bridgeFamily_two_mul_eqOn L hδ hℓ₀ hM hFℓ hFs
  · rw [surroundFamily_of_lt hδ.le (by linarith) h]
    exact eqOn_refl _ _

/-- The bottom leaf of the glued family: for `0 ≤ δ`, the leaf `-8 δ` is `√(64 r² - 64 δ²)`. -/
theorem surroundFamily_neg_eight_mul (hδ : 0 ≤ δ) (r : ℝ) :
    surroundFamily L δ ℓ₀ M F (-8 * δ) r = √(64 * r ^ 2 - 64 * δ ^ 2) := by
  rw [surroundFamily_of_nonpos (by linarith), sqrtSubLeaf_neg_eight_mul]

/-- **The leaves of the glued family are `i`-convex shapes.** Let `δ > 0`, `24 δ ≤ ℓ₀ ≤ ℓₜ / 2`
and `M ≥ 8`, let `L` be a cutoff scale, let every `F ℓ`, `ℓ ∈ [ℓ₀, ℓₜ]`, be an
`i`-convex shape at every `r > δ`, `C²` on `(δ, ∞)` and a constant plus `struweShape δ 4 0` on
`[δ, 9 δ / 2]`, and let every `F ℓ`, `ℓ ∈ [ℓ₀, 2 ℓ₀]`, be at least `ℓ` on `(δ, ∞)`, the standard
leaf `r ↦ √(64 r² + ℓ²)` from `ℓ / 4` on, and of slope at most `M` in absolute value on
`[3 δ, ℓ / 4]`. Then for `ℓ ∈ [-8 δ, ℓₜ]` the leaf `ℓ` of the glued family is an `i`-convex
shape at every `r > δ`. -/
theorem isConvexShapeAt_surroundFamily {ℓₜ r : ℝ}
    (hL : IsCutoffScale L) (hδ : 0 < δ) (hℓ₀ : 24 * δ ≤ ℓ₀)
    (hM : 8 ≤ M) (hℓₜ : 2 * ℓ₀ ≤ ℓₜ)
    (hFc : ∀ ℓ ∈ Icc ℓ₀ ℓₜ, ∀ r, δ < r → IsConvexShapeAt (F ℓ) r)
    (hF2 : ∀ ℓ ∈ Icc ℓ₀ ℓₜ, ContDiffOn ℝ 2 (F ℓ) (Ioi δ))
    (hFS : ∀ ℓ ∈ Icc ℓ₀ ℓₜ, ∃ c, ∀ r ∈ Icc δ (9 * δ / 2), F ℓ r = c + struweShape δ 4 0 r)
    (hFℓ : ∀ ℓ ∈ Icc ℓ₀ (2 * ℓ₀), ∀ r, δ < r → ℓ ≤ F ℓ r)
    (hFs : ∀ ℓ ∈ Icc ℓ₀ (2 * ℓ₀), ∀ r, ℓ / 4 ≤ r → F ℓ r = √(64 * r ^ 2 + ℓ ^ 2))
    (hFd : ∀ ℓ ∈ Icc ℓ₀ (2 * ℓ₀), ∀ r ∈ Icc (3 * δ) (ℓ / 4), |deriv (F ℓ) r| ≤ M)
    (hℓ : ℓ ∈ Icc (-8 * δ) ℓₜ) (hr : δ < r) :
    IsConvexShapeAt (surroundFamily L δ ℓ₀ M F ℓ) r := by
  obtain ⟨hℓ₁, hℓ₂⟩ := hℓ
  have hsub : Icc ℓ₀ (2 * ℓ₀) ⊆ Icc ℓ₀ ℓₜ := Icc_subset_Icc_right hℓₜ
  rcases le_or_gt ℓ 0 with h0 | h0
  · rw [surroundFamily_of_nonpos h0]
    exact isConvexShapeAt_sqrtSubLeaf hL hδ ⟨hℓ₁, h0⟩ hr
  rcases le_or_gt ℓ (7 * δ) with h7 | h7
  · rw [surroundFamily_of_pos_of_le h0 h7]
    exact isConvexShapeAt_struweSwitchLeaf hL hδ ⟨h0.le, h7⟩ hr
  rcases le_or_gt ℓ (2 * ℓ₀) with h2 | h2
  · rw [surroundFamily_of_lt_of_le hδ.le h7 h2]
    exact isConvexShapeAt_bridgeFamily hL hδ hℓ₀ hM (fun ℓ h ↦ hFc ℓ (hsub h))
      (fun ℓ h ↦ hF2 ℓ (hsub h))
      (fun ℓ h ↦ (hFS ℓ (hsub h)).imp fun _ hc r hr ↦ hc r ⟨hr.1.le, hr.2⟩)
      hFℓ hFs hFd ⟨h7.le, h2⟩ hr
  · rw [surroundFamily_of_lt hδ.le h7 h2]
    exact hFc ℓ ⟨by linarith, hℓ₂⟩ r hr

/-- **The leaves of the glued family are `Cⁿ`.** For `0 ≤ L`, `0 < δ` and `2 ℓ₀ ≤ ℓₜ`, if
every `F ℓ`, `ℓ ∈ [ℓ₀, ℓₜ]`, is `Cⁿ` on `(δ, ∞)`, then so is each leaf `ℓ ∈ [-8 δ, ℓₜ]` of the
glued family. -/
theorem contDiffOn_surroundFamily {n : ℕ∞} {ℓₜ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ)
    (hℓₜ : 2 * ℓ₀ ≤ ℓₜ) (hF : ∀ ℓ ∈ Icc ℓ₀ ℓₜ, ContDiffOn ℝ n (F ℓ) (Ioi δ))
    (hℓ : ℓ ∈ Icc (-8 * δ) ℓₜ) : ContDiffOn ℝ n (surroundFamily L δ ℓ₀ M F ℓ) (Ioi δ) := by
  obtain ⟨hℓ₁, hℓ₂⟩ := hℓ
  rcases le_or_gt ℓ 0 with h0 | h0
  · rw [surroundFamily_of_nonpos h0]
    exact contDiffOn_sqrtSubLeaf L hδ.le (by rw [abs_of_nonpos h0]; linarith)
  rcases le_or_gt ℓ (7 * δ) with h7 | h7
  · rw [surroundFamily_of_pos_of_le h0 h7]
    exact contDiffOn_struweSwitchLeaf hL hδ ℓ
  rcases le_or_gt ℓ (2 * ℓ₀) with h2 | h2
  · rw [surroundFamily_of_lt_of_le hδ.le h7 h2]
    exact contDiffOn_bridgeFamily hδ (fun ℓ h ↦ hF ℓ (Icc_subset_Icc_right hℓₜ h)) h2
  · rw [surroundFamily_of_lt hδ.le h7 h2]
    exact hF ℓ ⟨by linarith, hℓ₂⟩

/-- **The leaves of the glued family are continuous up to the cylinder.** Let `0 ≤ L`, `0 < δ`,
`15 δ / 2 < ℓ₀`, `0 ≤ M` and `2 ℓ₀ ≤ ℓₜ`, and let every `F ℓ`, `ℓ ∈ [ℓ₀, ℓₜ]`, be continuous on
`(δ, ∞)` and a constant plus `struweShape δ 4 0` on `[δ, 9 δ / 2]`. Then each leaf `ℓ ≤ ℓₜ` of
the glued family is continuous on `[δ, ∞)`. -/
theorem continuousOn_surroundFamily {ℓₜ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ)
    (hℓ₀ : 15 * δ / 2 < ℓ₀) (hM : 0 ≤ M) (hℓₜ : 2 * ℓ₀ ≤ ℓₜ)
    (hFS : ∀ ℓ ∈ Icc ℓ₀ ℓₜ, ∃ c, ∀ r ∈ Icc δ (9 * δ / 2), F ℓ r = c + struweShape δ 4 0 r)
    (hFc : ∀ ℓ ∈ Icc ℓ₀ ℓₜ, ContinuousOn (F ℓ) (Ioi δ)) (hℓ : ℓ ≤ ℓₜ) :
    ContinuousOn (surroundFamily L δ ℓ₀ M F ℓ) (Ici δ) := by
  have hsub : Icc ℓ₀ (2 * ℓ₀) ⊆ Icc ℓ₀ ℓₜ := Icc_subset_Icc_right hℓₜ
  rcases le_or_gt ℓ 0 with h0 | h0
  · rw [surroundFamily_of_nonpos h0]
    exact (continuous_sqrtSubLeaf L δ ℓ).continuousOn
  rcases le_or_gt ℓ (7 * δ) with h7 | h7
  · rw [surroundFamily_of_pos_of_le h0 h7]
    exact continuousOn_struweSwitchLeaf L hδ ℓ
  rcases le_or_gt ℓ (2 * ℓ₀) with h2 | h2
  · rw [surroundFamily_of_lt_of_le hδ.le h7 h2]
    exact continuousOn_bridgeFamily hL hδ hℓ₀ hM (fun ℓ h ↦ hFS ℓ (hsub h))
      (fun ℓ h ↦ hFc ℓ (hsub h)) ⟨h0.le, h2⟩
  · -- Near the cylinder `F ℓ` is a Struwe shape.
    rw [surroundFamily_of_lt hδ.le h7 h2]
    have hmem : ℓ ∈ Icc ℓ₀ ℓₜ := ⟨by linarith, hℓ⟩
    obtain ⟨c, hc⟩ := hFS ℓ hmem
    exact continuousOn_Ici_of_eqOn_struweShape hδ (K := 4) (by norm_num) (hFc ℓ hmem)
      (by linarith : δ < 9 * δ / 2) fun r hr ↦ by
        rw [hc r ⟨hr.1, hr.2.le⟩, ← struweShape_add, add_zero]

/-- **The leaves of the glued family meet the cylinder vertically.** Let `0 ≤ L`, `0 < δ`,
`15 δ / 2 < ℓ₀`, `0 ≤ M` and `2 ℓ₀ ≤ ℓₜ`, and let every `F ℓ`, `ℓ ∈ [ℓ₀, ℓₜ]`, be a constant
plus `struweShape δ 4 0` on `[δ, 9 δ / 2]`. Then the slope of each leaf `ℓ ≤ ℓₜ` of the glued
family tends to `+∞` at `δ`. -/
theorem tendsto_deriv_surroundFamily {ℓₜ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ)
    (hℓ₀ : 15 * δ / 2 < ℓ₀) (hM : 0 ≤ M) (hℓₜ : 2 * ℓ₀ ≤ ℓₜ)
    (hFS : ∀ ℓ ∈ Icc ℓ₀ ℓₜ, ∃ c, ∀ r ∈ Icc δ (9 * δ / 2), F ℓ r = c + struweShape δ 4 0 r)
    (hℓ : ℓ ≤ ℓₜ) : Tendsto (deriv (surroundFamily L δ ℓ₀ M F ℓ)) (𝓝[>] δ) atTop := by
  rcases le_or_gt ℓ 0 with h0 | h0
  · rw [surroundFamily_of_nonpos h0]
    exact tendsto_deriv_sqrtSubLeaf hL hδ ℓ
  rcases le_or_gt ℓ (7 * δ) with h7 | h7
  · rw [surroundFamily_of_pos_of_le h0 h7]
    exact tendsto_deriv_struweSwitchLeaf hL hδ ℓ
  rcases le_or_gt ℓ (2 * ℓ₀) with h2 | h2
  · rw [surroundFamily_of_lt_of_le hδ.le h7 h2]
    exact tendsto_deriv_bridgeFamily hL hδ hℓ₀ hM
      (fun ℓ h ↦ hFS ℓ (Icc_subset_Icc_right hℓₜ h)) ⟨h0.le, h2⟩
  · -- Near the cylinder `F ℓ` is a Struwe shape.
    rw [surroundFamily_of_lt hδ.le h7 h2]
    obtain ⟨c, hc⟩ := hFS ℓ ⟨by linarith, hℓ⟩
    exact tendsto_deriv_of_eqOn_struweShape hδ (K := 4) (by norm_num)
      (by linarith : δ < 9 * δ / 2)
      fun r hr ↦ by rw [hc r ⟨hr.1.le, hr.2.le⟩, ← struweShape_add, add_zero]

/-- **The leaves of the glued family are increasing.** Under the hypotheses of
`SymplecticGeometry.isConvexShapeAt_surroundFamily`, each leaf `ℓ ∈ [-8 δ, ℓₜ]` of the glued
family is strictly increasing on `[δ, ∞)`. -/
theorem strictMonoOn_surroundFamily {ℓₜ : ℝ}
    (hL : IsCutoffScale L) (hδ : 0 < δ) (hℓ₀ : 24 * δ ≤ ℓ₀)
    (hM : 8 ≤ M) (hℓₜ : 2 * ℓ₀ ≤ ℓₜ)
    (hFc : ∀ ℓ ∈ Icc ℓ₀ ℓₜ, ∀ r, δ < r → IsConvexShapeAt (F ℓ) r)
    (hF2 : ∀ ℓ ∈ Icc ℓ₀ ℓₜ, ContDiffOn ℝ 2 (F ℓ) (Ioi δ))
    (hFS : ∀ ℓ ∈ Icc ℓ₀ ℓₜ, ∃ c, ∀ r ∈ Icc δ (9 * δ / 2), F ℓ r = c + struweShape δ 4 0 r)
    (hFℓ : ∀ ℓ ∈ Icc ℓ₀ (2 * ℓ₀), ∀ r, δ < r → ℓ ≤ F ℓ r)
    (hFs : ∀ ℓ ∈ Icc ℓ₀ (2 * ℓ₀), ∀ r, ℓ / 4 ≤ r → F ℓ r = √(64 * r ^ 2 + ℓ ^ 2))
    (hFd : ∀ ℓ ∈ Icc ℓ₀ (2 * ℓ₀), ∀ r ∈ Icc (3 * δ) (ℓ / 4), |deriv (F ℓ) r| ≤ M)
    (hℓ : ℓ ∈ Icc (-8 * δ) ℓₜ) : StrictMonoOn (surroundFamily L δ ℓ₀ M F ℓ) (Ici δ) :=
  strictMonoOn_Ici_of_isConvexShapeAt
    (continuousOn_surroundFamily (by linarith [hL.one_le]) hδ (by linarith) (by linarith) hℓₜ hFS
      (fun ℓ h ↦ (hF2 ℓ h).continuousOn) hℓ.2)
    fun _ hr ↦ isConvexShapeAt_surroundFamily hL hδ hℓ₀ hM hℓₜ hFc hF2 hFS
      hFℓ hFs hFd hℓ hr

/-- **The glued family and its `r`-derivatives are jointly continuous.** Let `0 < L`, `0 < δ`,
`24 δ ≤ ℓ₀`, `0 ≤ M` and `2 ℓ₀ ≤ ℓₜ`, let `(ℓ, r) ↦ F ℓ r` be smooth at every point of
`[ℓ₀, ℓₜ] × (δ, ∞)`, let `F ℓ₀` be an `i`-convex shape at every `r > δ` and the standard leaf
`r ↦ √(64 r² + ℓ₀²)` from `ℓ₀ / 4` on, and let `F (2 ℓ₀)` be at least `2 ℓ₀` on `(δ, ∞)` and the
standard leaf from `2 ℓ₀ / 4` on. Then for every `k` the `k`-th `r`-derivative
`(ℓ, r) ↦ ∂ᵏχ/∂rᵏ (ℓ, r)` of the glued family `χ` is continuous on `[-8 δ, ℓₜ] × (δ, ∞)`. -/
theorem continuousOn_iteratedDeriv_surroundFamily {ℓₜ : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    (hℓ₀ : 24 * δ ≤ ℓ₀) (hM : 0 ≤ M) (hℓₜ : 2 * ℓ₀ ≤ ℓₜ)
    (hF : ∀ q ∈ Icc ℓ₀ ℓₜ ×ˢ Ioi δ, ContDiffAt ℝ ∞ (Function.uncurry F) q)
    (hFc : ∀ r, δ < r → IsConvexShapeAt (F ℓ₀) r)
    (hFs : ∀ r, ℓ₀ / 4 ≤ r → F ℓ₀ r = √(64 * r ^ 2 + ℓ₀ ^ 2))
    (hFℓ : ∀ r, δ < r → 2 * ℓ₀ ≤ F (2 * ℓ₀) r)
    (hFs₂ : ∀ r, 2 * ℓ₀ / 4 ≤ r → F (2 * ℓ₀) r = √(64 * r ^ 2 + (2 * ℓ₀) ^ 2)) (k : ℕ) :
    ContinuousOn (fun q : ℝ × ℝ ↦ iteratedDeriv k (surroundFamily L δ ℓ₀ M F q.1) q.2)
      (Icc (-8 * δ) ℓₜ ×ˢ Ioi δ) := by
  -- On each closed piece of `ℓ`, the leaves agree on `(δ, ∞)` with a formula smooth in `(ℓ, r)`.
  have piece {a b : ℝ} (g : ℝ × ℝ → ℝ)
      (hG : ∀ ℓ ∈ Icc a b, EqOn (surroundFamily L δ ℓ₀ M F ℓ) (fun r ↦ g (ℓ, r)) (Ioi δ))
      (hg : ∀ q ∈ Icc a b ×ˢ Ioi δ, ContDiffAt ℝ ∞ g q) :
      ContinuousOn (fun q : ℝ × ℝ ↦ iteratedDeriv k (surroundFamily L δ ℓ₀ M F q.1) q.2)
        (Icc a b ×ˢ Ioi δ) :=
    continuousOn_iteratedDeriv_prod_right_of_eqOn isOpen_Ioi hG hg (by exact_mod_cast le_top)
  have glue {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
      (h₁ : ContinuousOn (fun q : ℝ × ℝ ↦ iteratedDeriv k (surroundFamily L δ ℓ₀ M F q.1) q.2)
        (Icc a b ×ˢ Ioi δ))
      (h₂ : ContinuousOn (fun q : ℝ × ℝ ↦ iteratedDeriv k (surroundFamily L δ ℓ₀ M F q.1) q.2)
        (Icc b c ×ˢ Ioi δ)) :
      ContinuousOn (fun q : ℝ × ℝ ↦ iteratedDeriv k (surroundFamily L δ ℓ₀ M F q.1) q.2)
        (Icc a c ×ˢ Ioi δ) := by
    rw [← Icc_union_Icc_eq_Icc hab hbc]
    exact h₁.union_prod_of_isClosed h₂ isClosed_Icc isClosed_Icc
  have hbridge {ℓ : ℝ} (hℓ₁ : 7 * δ ≤ ℓ) (hℓ₂ : ℓ ≤ 2 * ℓ₀) :=
    surroundFamily_eqOn_bridgeFamily (L := L) (M := M) (F := F) hδ ⟨hℓ₁, hℓ₂⟩
  -- The leaves `ℓ ≤ 0`.
  have h₁ := piece (a := -8 * δ) (b := 0) (Function.uncurry (sqrtSubLeaf L δ))
    (fun ℓ hℓ r _ ↦ by dsimp only; rw [surroundFamily_of_nonpos hℓ.2, Function.uncurry_apply_pair])
    fun q hq ↦ contDiffAt_uncurry_sqrtSubLeaf L hδ.le
      ⟨hq.2, abs_lt.2 ⟨by linarith [hq.1.1, mem_Ioi.1 hq.2], by linarith [hq.1.2, mem_Ioi.1 hq.2]⟩⟩
  -- The Struwe switch leaves.
  have h₂ := piece (a := 0) (b := 7 * δ) (Function.uncurry (struweSwitchLeaf L δ))
    (fun ℓ hℓ r _ ↦ by
      dsimp only; rw [surroundFamily_eq_struweSwitchLeaf hδ.le hℓ, Function.uncurry_apply_pair])
    fun q hq ↦ contDiffAt_uncurry_struweSwitchLeaf hL.le hδ hq.2
  -- The three stages of the bridge family.
  have h₃ := piece (a := 7 * δ) (b := 15 * δ / 2) _
    (fun ℓ hℓ ↦ (hbridge hℓ.1 (by linarith [hℓ.2])).trans
      (by rw [bridgeFamily_of_le hℓ.2]; exact eqOn_refl _ _))
    fun q hq ↦ contDiffAt_bridgeLeaf_sqrtAddLeaf L hδ ℓ₀ hq.2
  have h₄ := piece (a := 15 * δ / 2) (b := ℓ₀) _
    (fun ℓ hℓ ↦ (hbridge (by linarith [hℓ.1]) (by linarith [hℓ.2])).trans
      (bridgeFamily_eqOn_sqrt hL hδ M F hℓ))
    fun q hq ↦ contDiffAt_bridgeLeaf_sqrt L hδ ℓ₀ hM hq.2
  have h₅ := piece (a := ℓ₀) (b := 2 * ℓ₀) _
    (fun ℓ hℓ ↦ (hbridge (by linarith [hℓ.1]) hℓ.2).trans
      (bridgeFamily_eqOn_of_ge hL.le hδ (by linarith) hM hFc hFs hℓ.1))
    fun q hq ↦ contDiffAt_bridgeLeaf_bridgeWidth L hδ hM
      (hF q ⟨⟨hq.1.1, by linarith [hq.1.2]⟩, hq.2⟩) hq.2
  -- The leaves `F ℓ`.
  have h₆ := piece (a := 2 * ℓ₀) (b := ℓₜ) (Function.uncurry F)
    (fun ℓ hℓ r hr ↦ by
      dsimp only
      rw [surroundFamily_eqOn_of_ge hδ hℓ₀ hM hFℓ hFs₂ hℓ.1 hr, Function.uncurry_apply_pair])
    fun q hq ↦ hF q ⟨⟨by linarith [hq.1.1], hq.1.2⟩, hq.2⟩
  exact glue (by linarith) (by linarith) h₁ <| glue (by linarith) (by linarith) h₂ <|
    glue (by linarith) (by linarith) h₃ <| glue (by linarith) (by linarith) h₄ <|
    glue (by linarith) hℓₜ h₅ h₆

/-- **The low leaves of the glued family are standard far out.** For `L, δ > 0`, from `(2 + L) δ`
on, every leaf `ℓ ≤ 7 δ` of the glued family is the standard leaf `√(64 r² + ℓ |ℓ|)`, whatever
`ℓ₀`, `M` and `F` are. In particular the leaves near the bottom leaf `-8 δ`, on both sides of it,
are standard from `(2 + L) δ` on. -/
theorem surroundFamily_eq_sqrt_of_le (hL : 0 < L) (hδ : 0 < δ) (hℓ : ℓ ≤ 7 * δ) {r : ℝ}
    (hr : (2 + L) * δ ≤ r) : surroundFamily L δ ℓ₀ M F ℓ r = √(64 * r ^ 2 + ℓ * |ℓ|) := by
  rcases le_or_gt ℓ 0 with h0 | h0
  · rw [surroundFamily_of_nonpos h0, sqrtSubLeaf_of_ge hL hδ hr, abs_of_nonpos h0]
    ring_nf
  · rw [surroundFamily_of_pos_of_le h0 hℓ, struweSwitchLeaf_of_ge hL hδ ⟨h0.le, hℓ⟩ hr,
      abs_of_pos h0, ← sq]

/-- **The far part of the glued family is standard.** Let `L, δ > 0`, `15 δ / 2 < ℓ₀`, `M ≥ 0`,
`2 ℓ₀ ≤ ℓₜ` and `t₁ = bridgeHeight L δ ℓ₀`, and let every `F ℓ`, `ℓ ∈ [ℓ₀, ℓₜ]`, be the
standard leaf `r ↦ √(64 r² + ℓ²)` from `R` on. Then for `ℓ ≤ ℓₜ` and
`r ≥ max R ((t₁ + 2 δ) / 6)` the leaf `ℓ` of the glued family is `√(64 r² + ℓ |ℓ|)` at `r`.
(The cutoff region `r < (2 + L) δ` of the leaves `ℓ ≤ 7 δ` ends below `(t₁ + 2 δ) / 6`.) -/
theorem surroundFamily_eq_sqrt {R ℓₜ r : ℝ} (hL : 0 < L) (hδ : 0 < δ) (hℓ₀ : 15 * δ / 2 < ℓ₀)
    (hM : 0 ≤ M) (hℓₜ : 2 * ℓ₀ ≤ ℓₜ)
    (hFs : ∀ ℓ ∈ Icc ℓ₀ ℓₜ, ∀ r, R ≤ r → F ℓ r = √(64 * r ^ 2 + ℓ ^ 2)) (hℓ : ℓ ≤ ℓₜ)
    (hr : max R ((bridgeHeight L δ ℓ₀ + 2 * δ) / 6) ≤ r) :
    surroundFamily L δ ℓ₀ M F ℓ r = √(64 * r ^ 2 + ℓ * |ℓ|) := by
  have ht₁ := add_le_bridgeHeight L hδ ℓ₀
  have hLδ : 0 ≤ L * δ := by positivity
  have hr₁ := (le_max_right _ _).trans hr
  rcases le_or_gt ℓ (7 * δ) with h7 | h7
  · exact surroundFamily_eq_sqrt_of_le hL hδ h7 (by linarith)
  rw [abs_of_pos (by linarith), ← sq]
  rcases le_or_gt ℓ (2 * ℓ₀) with h2 | h2
  · rw [surroundFamily_of_lt_of_le hδ.le h7 h2]
    exact bridgeFamily_eq_sqrt hL hδ hℓ₀ hM (fun ℓ h ↦ hFs ℓ (Icc_subset_Icc_right hℓₜ h)) h2 hr
  · rw [surroundFamily_of_lt hδ.le h7 h2]
    exact hFs ℓ ⟨by linarith, hℓ⟩ r ((le_max_left _ _).trans hr)

/-- **The leaves of the glued family lie below its top leaf.** Let `L, δ > 0`, `15 δ / 2 < ℓ₀`,
`M ≥ 0` and `t₁ = bridgeHeight L δ ℓ₀` with `2 t₁ + 9 (2 ℓ₀) ≤ 1`, and let `γ' ≤ 1 / 16`.
Let `F 1` be at least `1` on `(δ, ∞)` and the standard leaf `r ↦ √(64 r² + 1)` from `γ'` on, and
let `F ℓ ≤ F 1` on `(δ, ∞)` for `ℓ ∈ [ℓ₀, 1]`. Then for `ℓ ∈ [-8 δ, 1]` and `r > δ` the leaf `ℓ`
of the glued family is at most its leaf `1` at `r`.

The leaves `ℓ ≤ 7 δ` lie below the leaf `7 δ`, which is a bridge leaf. Below `(t₁ + 2 δ) / 6`
each bridge leaf is at most `2 t₁ + 9 (2 ℓ₀) ≤ 1` or equal to `F ℓ`; beyond, it is at most the
standard leaf `ℓ` or equal to `F ℓ`; and the standard leaf `ℓ ≤ 2 ℓ₀ ≤ 1 / 9` lies below `F 1`,
which is the standard leaf `1` from `γ'` on and at least `1 > √(1 / 4 + ℓ²)` before. -/
theorem surroundFamily_le_surroundFamily_one {γ' r : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    (hℓ₀ : 15 * δ / 2 < ℓ₀) (hM : 0 ≤ M)
    (hsmall : 2 * bridgeHeight L δ ℓ₀ + 9 * (2 * ℓ₀) ≤ 1) (hγ' : γ' ≤ 1 / 16)
    (hF₁ : ∀ r, δ < r → 1 ≤ F 1 r) (hF₁s : ∀ r, γ' ≤ r → F 1 r = √(64 * r ^ 2 + 1))
    (hFle : ∀ ℓ ∈ Icc ℓ₀ 1, ∀ r, δ < r → F ℓ r ≤ F 1 r) (hℓ : ℓ ∈ Icc (-8 * δ) 1)
    (hr : δ < r) : surroundFamily L δ ℓ₀ M F ℓ r ≤ surroundFamily L δ ℓ₀ M F 1 r := by
  have ht₁ := add_le_bridgeHeight L hδ ℓ₀
  have hLδ : 0 ≤ L * δ := by positivity
  rw [surroundFamily_of_lt (ℓ := 1) hδ.le (by linarith) (by linarith)]
  -- The standard leaf `ℓ ∈ [0, 2 ℓ₀]` lies below `F 1` at `r`.
  have hstd {ℓ : ℝ} (hℓ : ℓ ∈ Icc 0 (2 * ℓ₀)) : √(64 * r ^ 2 + ℓ ^ 2) ≤ F 1 r := by
    have hℓ1 : ℓ ^ 2 ≤ 1 := by nlinarith [hℓ.1, hℓ.2]
    rcases le_or_gt γ' r with hγr | hγr
    · rw [hF₁s r hγr]
      exact sqrt_le_sqrt (by linarith)
    · exact (sqrt_le_one.2 (by nlinarith [hℓ.1, hℓ.2])).trans (hF₁ r hr)
  -- So does each bridge leaf.
  have hbridge {ℓ : ℝ} (hℓ : ℓ ∈ Icc (7 * δ) (2 * ℓ₀)) : bridgeFamily L δ ℓ₀ M F ℓ r ≤ F 1 r := by
    have hFℓ {ℓ : ℝ} (h : ℓ₀ < ℓ ∧ bridgeFamily L δ ℓ₀ M F ℓ r = F ℓ r) (h2 : ℓ ≤ 2 * ℓ₀) :
        bridgeFamily L δ ℓ₀ M F ℓ r ≤ F 1 r :=
      h.2 ▸ hFle ℓ ⟨h.1.le, by linarith⟩ r hr
    rcases lt_or_ge r ((bridgeHeight L δ ℓ₀ + 2 * δ) / 6) with h | h
    · rcases bridgeFamily_le_or_eq hL.le hδ hℓ₀ hM F ⟨by linarith [hℓ.1], hℓ.2⟩ hr.le h with
        h' | h'
      · linarith [hF₁ r hr]
      · exact hFℓ h' hℓ.2
    · rcases bridgeFamily_le_sqrt_or_eq (ℓ := ℓ) hL hδ hℓ₀ hM F h with h' | h'
      · exact h'.trans (hstd ⟨by linarith [hℓ.1], hℓ.2⟩)
      · exact hFℓ h' hℓ.2
  -- The leaves `ℓ ∈ [0, 7 δ]` lie below the leaf `7 δ`, a bridge leaf.
  have hsw {ℓ : ℝ} (hℓ : ℓ ∈ Icc 0 (7 * δ)) : surroundFamily L δ ℓ₀ M F ℓ r ≤ F 1 r := by
    rw [surroundFamily_eq_struweSwitchLeaf hδ.le hℓ]
    calc struweSwitchLeaf L δ ℓ r ≤ struweSwitchLeaf L δ (7 * δ) r :=
          (strictMonoOn_struweSwitchLeaf L hδ.le hr).monotoneOn hℓ.1
            (mem_Ici.2 (by linarith)) hℓ.2
      _ = bridgeFamily L δ ℓ₀ M F (7 * δ) r := (bridgeFamily_seven_mul_eqOn L hδ ℓ₀ M F hr).symm
      _ ≤ F 1 r := hbridge ⟨le_rfl, by linarith⟩
  obtain ⟨hℓ₁, hℓ₂⟩ := hℓ
  rcases le_or_gt ℓ 0 with h0 | h0
  · -- The leaves `ℓ ∈ [-8 δ, 0]` lie below the leaf `0`.
    rw [surroundFamily_of_nonpos h0]
    calc sqrtSubLeaf L δ ℓ r ≤ sqrtSubLeaf L δ 0 r :=
          (strictMonoOn_sqrtSubLeaf L hδ.le hr).monotoneOn ⟨hℓ₁, h0⟩
            ⟨by linarith, le_rfl⟩ h0
      _ = surroundFamily L δ ℓ₀ M F 0 r := by rw [surroundFamily_of_nonpos le_rfl]
      _ ≤ F 1 r := hsw ⟨le_rfl, by linarith⟩
  rcases le_or_gt ℓ (7 * δ) with h7 | h7
  · exact hsw ⟨h0.le, h7⟩
  rcases le_or_gt ℓ (2 * ℓ₀) with h2 | h2
  · rw [surroundFamily_eqOn_bridgeFamily hδ ⟨h7.le, h2⟩ hr]
    exact hbridge ⟨h7.le, h2⟩
  · rw [surroundFamily_of_lt hδ.le h7 h2]
    exact hFle ℓ ⟨by linarith, hℓ₂⟩ r hr

/-! ### Lower bounds on the slopes of the glued family -/

/-- **The slope of the glued family near the cylinder.** Let `L` be a cutoff scale, `δ > 0`,
`15 δ / 2 < ℓ₀`, `M ≥ 0` and `2 ℓ₀ ≤ ℓₜ`, and let every `F ℓ`, `ℓ ∈ [ℓ₀, ℓₜ]`, be a constant
plus `struweShape δ 4 0` on `[δ, 9 δ / 2]`. Then for `ℓ ∈ [-8 δ, ℓₜ]` and `r ∈ (δ, 3 δ]` the
slope of the leaf `ℓ` of the glued family at `r` is at least the Struwe slope
`1 / √(log (r / δ))`. -/
theorem one_div_sqrt_log_le_deriv_surroundFamily {ℓₜ r : ℝ} (hL : IsCutoffScale L)
    (hδ : 0 < δ) (hℓ₀ : 15 * δ / 2 < ℓ₀) (hM : 0 ≤ M) (hℓₜ : 2 * ℓ₀ ≤ ℓₜ)
    (hFS : ∀ ℓ ∈ Icc ℓ₀ ℓₜ, ∃ c, ∀ r ∈ Icc δ (9 * δ / 2), F ℓ r = c + struweShape δ 4 0 r)
    (hℓ : ℓ ∈ Icc (-8 * δ) ℓₜ) (hr : r ∈ Ioc δ (3 * δ)) :
    1 / √(log (r / δ)) ≤ deriv (surroundFamily L δ ℓ₀ M F ℓ) r := by
  obtain ⟨⟨hℓ₁, hℓ₂⟩, hr₁, hr₃⟩ := And.intro hℓ hr
  rcases le_or_gt ℓ 0 with h0 | h0
  · rw [surroundFamily_of_nonpos h0]
    exact one_div_sqrt_log_le_deriv_sqrtSubLeaf hL hδ ⟨hℓ₁, h0⟩ hr₁
  rcases le_or_gt ℓ (7 * δ) with h7 | h7
  · rw [surroundFamily_of_pos_of_le h0 h7]
    exact one_div_sqrt_log_le_deriv_struweSwitchLeaf hL hδ ⟨h0.le, h7⟩ hr₁
  rcases le_or_gt ℓ (2 * ℓ₀) with h2 | h2
  · rw [surroundFamily_of_lt_of_le hδ.le h7 h2]
    exact one_div_sqrt_log_le_deriv_bridgeFamily hL hδ hℓ₀ hM
      (fun ℓ h ↦ (hFS ℓ (Icc_subset_Icc_right hℓₜ h)).imp fun _ hc r hr ↦ hc r ⟨hr.1.le, hr.2⟩)
      ⟨h7.le, h2⟩ hr
  · -- Near the cylinder `F ℓ` is a Struwe shape.
    rw [surroundFamily_of_lt hδ.le h7 h2]
    obtain ⟨c, hc⟩ := hFS ℓ ⟨by linarith, hℓ₂⟩
    refine (deriv_of_eqOn_struweShape hδ (K := 4) (c := c) (u := 9 * δ / 2) (by norm_num)
      (fun x hx ↦ ?_) ⟨hr₁, by linarith⟩).ge
    rw [hc x ⟨hx.1.le, hx.2.le⟩, ← struweShape_add, add_zero]

/-- **The slope of the low leaves of the glued family.** Let `L` be a cutoff scale, `δ > 0` and
`M ≥ 0`. Then for `ℓ ∈ [-8 δ, ℓ₀]` the slope of the leaf `ℓ` of the glued family is at least
`2 / 3` at every `r > δ`. -/
theorem two_div_three_le_deriv_surroundFamily {r : ℝ} (hL : IsCutoffScale L) (hδ : 0 < δ)
    (hM : 0 ≤ M) (hℓ : ℓ ∈ Icc (-8 * δ) ℓ₀) (hr : δ < r) :
    2 / 3 ≤ deriv (surroundFamily L δ ℓ₀ M F ℓ) r := by
  obtain ⟨hℓ₁, hℓ₂⟩ := hℓ
  rcases le_or_gt ℓ 0 with h0 | h0
  · rw [surroundFamily_of_nonpos h0]
    linarith [seven_le_deriv_sqrtSubLeaf hL hδ ⟨hℓ₁, h0⟩ hr]
  rcases le_or_gt ℓ (7 * δ) with h7 | h7
  · rw [surroundFamily_of_pos_of_le h0 h7]
    linarith [one_le_deriv_struweSwitchLeaf hL hδ ⟨h0.le, h7⟩ hr]
  · rw [surroundFamily_of_lt_of_le hδ.le h7 (by linarith)]
    exact two_div_three_le_deriv_bridgeFamily hL hδ hM F ⟨h7.le, hℓ₂⟩ hr

/-- **The corners of the high leaves of the glued family are high.** Let `δ > 0`,
`15 δ / 2 < ℓ₀`, `M ≥ 0` and `2 ℓ₀ ≤ ℓₜ`, and let every `F ℓ`, `ℓ ∈ [ℓ₀, ℓₜ]`, be a constant
plus `struweShape δ 4 0` on `[δ, 9 δ / 2]` and at least `ℓ` on `[δ, ∞)`. Then for
`ℓ ∈ [ℓ₀, ℓₜ]` the leaf `ℓ` of the glued family is above `ℓ₀` at `δ`. -/
theorem lt_surroundFamily_self {ℓₜ : ℝ} (hδ : 0 < δ) (hℓ₀ : 15 * δ / 2 < ℓ₀) (hM : 0 ≤ M)
    (hℓₜ : 2 * ℓ₀ ≤ ℓₜ)
    (hFS : ∀ ℓ ∈ Icc ℓ₀ ℓₜ, ∃ c, ∀ r ∈ Icc δ (9 * δ / 2), F ℓ r = c + struweShape δ 4 0 r)
    (hFℓ : ∀ ℓ ∈ Icc ℓ₀ ℓₜ, ∀ r, δ ≤ r → ℓ ≤ F ℓ r) (hℓ : ℓ ∈ Icc ℓ₀ ℓₜ) :
    ℓ₀ < surroundFamily L δ ℓ₀ M F ℓ δ := by
  have hsub : Icc ℓ₀ (2 * ℓ₀) ⊆ Icc ℓ₀ ℓₜ := Icc_subset_Icc_right hℓₜ
  rcases le_or_gt ℓ (2 * ℓ₀) with h2 | h2
  · rw [surroundFamily_of_lt_of_le hδ.le (by linarith [hℓ.1]) h2]
    exact lt_bridgeFamily_self hδ hℓ₀ hM (fun ℓ h ↦ hFS ℓ (hsub h))
      (fun ℓ h r hr ↦ hFℓ ℓ (hsub h) r hr.le) ⟨hℓ.1, h2⟩
  · rw [surroundFamily_of_lt hδ.le (by linarith) h2]
    linarith [hFℓ ℓ hℓ δ le_rfl]

end surroundFamily

/-- **The surrounding family** (Cieliebak–Eliashberg, Proposition 4.27). For `0 < γ`, every `N`
and every small enough `δ > 0` there is a family `χ ℓ`, `ℓ ∈ [-8 δ, 1]`, of shapes over the
cylinder of radius `δ` such that
* every `r`-derivative `(ℓ, r) ↦ ∂ᵏχ/∂rᵏ (ℓ, r)`, `χ` itself included, is jointly continuous
  on `[-8 δ, 1] × (δ, ∞)`;
* each leaf `χ ℓ` is smooth on `(δ, ∞)`, continuous and strictly increasing on `[δ, ∞)`, an
  `i`-convex shape at every `r > δ`, and its slope tends to `+∞` at `δ`;
* the bottom leaf is `χ (-8 δ) r = √(64 r² - 64 δ²)`;
* every leaf is the standard leaf `√(64 r² + ℓ |ℓ|)` from `γ` on, and, for some `r₀ ∈ (δ, γ)`
  with `3 δ ≤ r₀`, every leaf with `ℓ` close to `-8 δ` from above is standard from `r₀` on, and
  every leaf with `χ ℓ δ ≤ N (r₀ + δ)` has slope at least `2 / 3` at every `r > δ`;
* for some `ℓ₃ ∈ (-8 δ, 0)`, `(ℓ, r) ↦ χ ℓ r` is smooth on a neighbourhood of
  `[-8 δ, ℓ₃] × (δ, ∞)`, and its derivative in `ℓ` is positive on `[-8 δ, ℓ₃] × (δ, ∞)`;
* on `(δ, 3 δ]` the slope of every leaf is at least the Struwe slope `1 / √(log (r / δ))`;
* every leaf lies below the top leaf `χ 1` on `(δ, ∞)`, and `1 < χ 1 δ < 1 + γ`.

The family is `SymplecticGeometry.surroundFamily L δ ℓ₀ M F` for a cutoff parameter `L` large
compared with bounds of the first two derivatives of `smoothTransition`, the family `F`, base
point `ℓ₀ = C δ` and slope bound `M` of
`SymplecticGeometry.exists_convexShapeFamily_struweShape_sqrt` for a constant `C` that is at
least `N (3 + L)`, and `δ` so small that `2 t₁ + 18 ℓ₀ ≤ 1` and `t₁ + 2 δ ≤ 6 γ` for the height
`t₁ = bridgeHeight L δ ℓ₀` of its bridge leaves. The leaves near `-8 δ` are standard from
`r₀ = (2 + L) δ` on, and the clause on the low leaves holds with `ℓ₃ = -4 δ`. A leaf with
`χ ℓ δ ≤ N (r₀ + δ) ≤ ℓ₀` has `ℓ < ℓ₀`, since the leaves `ℓ ≥ ℓ₀` lie above `ℓ₀` at `δ`. -/
theorem exists_convexShapeFamily_surround {γ : ℝ} (hγ : 0 < γ) (N : ℝ) :
    ∀ᶠ δ in 𝓝[>] 0, ∃ χ : ℝ → ℝ → ℝ,
      (∀ k : ℕ, ContinuousOn (fun q : ℝ × ℝ ↦ iteratedDeriv k (χ q.1) q.2)
        (Icc (-8 * δ) 1 ×ˢ Ioi δ)) ∧
      (∀ ℓ ∈ Icc (-8 * δ) 1, ContDiffOn ℝ ∞ (χ ℓ) (Ioi δ)) ∧
      (∀ ℓ ∈ Icc (-8 * δ) 1, ContinuousOn (χ ℓ) (Ici δ)) ∧
      (∀ ℓ ∈ Icc (-8 * δ) 1, StrictMonoOn (χ ℓ) (Ici δ)) ∧
      (∀ ℓ ∈ Icc (-8 * δ) 1, ∀ r, δ < r → IsConvexShapeAt (χ ℓ) r) ∧
      (∀ r, χ (-8 * δ) r = √(64 * r ^ 2 - 64 * δ ^ 2)) ∧
      (∀ ℓ ∈ Icc (-8 * δ) 1, ∀ r, γ ≤ r → χ ℓ r = √(64 * r ^ 2 + ℓ * |ℓ|)) ∧
      (∃ r₀ ∈ Ioo δ γ, 3 * δ ≤ r₀ ∧
        (∀ᶠ ℓ in 𝓝[≥] (-8 * δ), ∀ r, r₀ ≤ r → χ ℓ r = √(64 * r ^ 2 + ℓ * |ℓ|)) ∧
        ∀ ℓ ∈ Icc (-8 * δ) 1, χ ℓ δ ≤ N * (r₀ + δ) → ∀ r, δ < r → 2 / 3 ≤ deriv (χ ℓ) r) ∧
      (∃ ℓ₃ ∈ Ioo (-8 * δ) 0,
        (∃ U ∈ 𝓝ˢ (Icc (-8 * δ) ℓ₃ ×ˢ Ioi δ), ContDiffOn ℝ ∞ (Function.uncurry χ) U) ∧
        ∀ ℓ ∈ Icc (-8 * δ) ℓ₃, ∀ r, δ < r → 0 < deriv (fun ℓ' ↦ χ ℓ' r) ℓ) ∧
      (∀ ℓ ∈ Icc (-8 * δ) 1, Tendsto (deriv (χ ℓ)) (𝓝[>] δ) atTop) ∧
      (∀ ℓ ∈ Icc (-8 * δ) 1, ∀ r ∈ Ioc δ (3 * δ), 1 / √(log (r / δ)) ≤ deriv (χ ℓ) r) ∧
      (∀ ℓ ∈ Icc (-8 * δ) 1, ∀ r, δ < r → χ ℓ r ≤ χ 1 r) ∧
      1 < χ 1 δ ∧ χ 1 δ < 1 + γ := by
  obtain ⟨L, hL⟩ := eventually_isCutoffScale.exists
  have hL₀ : 0 < L := by linarith [hL.one_le]
  obtain ⟨C₀, hC₀, hF⟩ := exists_convexShapeFamily_struweShape_sqrt hγ
  -- The base point `ℓ₀ = C δ` is raised to at least `N (3 + L) δ`, the height `N (r₀ + δ)` of
  -- the slope clause, so that every leaf with a lower corner has `ℓ < ℓ₀`.
  obtain ⟨C, hC₀C, hNC⟩ : ∃ C, C₀ ≤ C ∧ N * (3 + L) ≤ C :=
    ⟨max C₀ (N * (3 + L)), le_max_left _ _, le_max_right _ _⟩
  have hC : 24 ≤ C := hC₀.trans hC₀C
  replace hF := hF C hC₀C
  -- The bounds on `δ`: `(6 C + 32 + 8 L) δ < 6 γ` and `(30 C + 60 + 16 L) δ < 1`.
  have hP : 0 < 6 * C + 32 + 8 * L := by linarith
  have hQ : 0 < 30 * C + 60 + 16 * L := by linarith
  filter_upwards [Ioo_mem_nhdsGT (lt_min (div_pos (mul_pos (by norm_num : (0 : ℝ) < 6) hγ) hP)
    (one_div_pos.2 hQ))] with δ ⟨hδ, hδ'⟩
  have h₁ : (6 * C + 32 + 8 * L) * δ < 6 * γ := by
    rw [mul_comm]; exact (lt_div_iff₀ hP).1 (hδ'.trans_le (min_le_left _ _))
  have h₂ : (30 * C + 60 + 16 * L) * δ < 1 := by
    rw [mul_comm, ← lt_div_iff₀ hQ]; exact hδ'.trans_le (min_le_right _ _)
  set ℓ₀ := C * δ with hℓ₀def
  have hℓ₀ : 24 * δ ≤ ℓ₀ := mul_le_mul_of_nonneg_right hC hδ.le
  have hℓ₀₁ : 2 * ℓ₀ < 1 := by nlinarith
  have ht₁ := bridgeHeight_le L hδ ℓ₀
  have hsmall : 2 * bridgeHeight L δ ℓ₀ + 9 * (2 * ℓ₀) ≤ 1 := by nlinarith
  have hfar : (bridgeHeight L δ ℓ₀ + 2 * δ) / 6 ≤ γ := by
    rw [div_le_iff₀ (by norm_num)]
    nlinarith
  obtain ⟨F, M, hM, hFs, hFsm, hFc, hFm, hFS, -, -, hFℓ, hFγ, hF4, hFd, hF1, hF1γ⟩ :=
    hF δ hδ (by linarith [hℓ₀def])
  have hM₀ : 0 ≤ M := by linarith
  have hℓ₀' : 15 * δ / 2 < ℓ₀ := by linarith
  have hℓₜ : 2 * ℓ₀ ≤ 1 := hℓ₀₁.le
  have hℓ₀1 : ℓ₀ ≤ 1 := by linarith
  have hFc' : ∀ ℓ ∈ Icc ℓ₀ 1, ∀ r, δ < r → IsConvexShapeAt (F ℓ) r := fun ℓ h ↦ hFc ℓ h.1
  have hF2 : ∀ ℓ ∈ Icc ℓ₀ 1, ContDiffOn ℝ 2 (F ℓ) (Ioi δ) := fun ℓ h ↦
    (hFsm ℓ h.1).of_le (by simp)
  have hFS' : ∀ ℓ ∈ Icc ℓ₀ 1, ∃ c, ∀ r ∈ Icc δ (9 * δ / 2), F ℓ r = c + struweShape δ 4 0 r :=
    fun ℓ _ ↦ hFS ℓ
  have hFℓ₂ : ∀ ℓ ∈ Icc ℓ₀ (2 * ℓ₀), ∀ r, δ < r → ℓ ≤ F ℓ r :=
    fun ℓ h r hr ↦ (hFℓ ℓ h.1 r hr.le).le
  have hF4₂ : ∀ ℓ ∈ Icc ℓ₀ (2 * ℓ₀), ∀ r, ℓ / 4 ≤ r → F ℓ r = √(64 * r ^ 2 + ℓ ^ 2) :=
    fun ℓ h ↦ hF4 ℓ h.1
  refine ⟨surroundFamily L δ ℓ₀ M F, fun k ↦ ?_, fun ℓ hℓ ↦ ?_, fun ℓ hℓ ↦ ?_, fun ℓ hℓ ↦ ?_,
    fun ℓ hℓ r hr ↦ ?_, surroundFamily_neg_eight_mul hδ.le, fun ℓ hℓ r hr ↦ ?_,
    ⟨(2 + L) * δ, ⟨by nlinarith, by nlinarith⟩, by nlinarith [hL.one_le], ?_, ?_⟩,
    ⟨-4 * δ, ⟨by linarith, by linarith⟩, ⟨_, ?_, contDiffOn_uncurry_surroundFamily_of_neg hδ.le⟩,
      fun ℓ hℓ r hr ↦ deriv_surroundFamily_param_pos hδ.le hr (by linarith [hℓ.1])
        (by linarith [hℓ.2])⟩,
    fun ℓ hℓ ↦ ?_, fun ℓ hℓ r hr ↦ ?_, fun ℓ hℓ r hr ↦ ?_, ?_⟩
  · exact continuousOn_iteratedDeriv_surroundFamily hL₀ hδ hℓ₀ hM₀ hℓₜ
      (fun q hq ↦ hFs q ⟨hq.1.1, hq.2⟩) (hFc ℓ₀ le_rfl) (hF4 ℓ₀ le_rfl)
      (fun r hr ↦ (hFℓ _ (by linarith) r hr.le).le) (hF4 _ (by linarith)) k
  · exact contDiffOn_surroundFamily (n := ⊤) hL₀.le hδ hℓₜ (fun ℓ h ↦ hFsm ℓ h.1) hℓ
  · exact continuousOn_surroundFamily hL₀.le hδ hℓ₀' hM₀ hℓₜ hFS'
      (fun ℓ h ↦ (hFsm ℓ h.1).continuousOn) hℓ.2
  · exact strictMonoOn_surroundFamily hL hδ hℓ₀ hM hℓₜ hFc' hF2 hFS' hFℓ₂ hF4₂
      hFd hℓ
  · exact isConvexShapeAt_surroundFamily hL hδ hℓ₀ hM hℓₜ hFc' hF2 hFS' hFℓ₂ hF4₂
      hFd hℓ hr
  · -- The leaves `F ℓ`, `ℓ ≤ 1`, are standard from `ℓ γ' ≤ γ` on.
    refine surroundFamily_eq_sqrt (R := γ) hL₀ hδ hℓ₀' hM₀ hℓₜ (fun ℓ h r hr ↦ ?_) hℓ.2
      (max_le hr (hfar.trans hr))
    have : ℓ * min γ (1 / 16) ≤ γ := (mul_le_of_le_one_left
      (lt_min hγ (by norm_num : (0 : ℝ) < 1 / 16)).le h.2).trans (min_le_left _ _)
    exact hFγ ℓ h.1 r (this.trans hr)
  · filter_upwards [Ico_mem_nhdsGE (by linarith : -8 * δ < 7 * δ)] with ℓ hℓ r hr
    exact surroundFamily_eq_sqrt_of_le hL₀ hδ hℓ.2.le hr
  · -- A leaf `ℓ ≥ ℓ₀` has its corner above `ℓ₀ ≥ N (r₀ + δ)`, so a lower corner means `ℓ < ℓ₀`.
    intro ℓ hℓ hχ r hr
    refine two_div_three_le_deriv_surroundFamily hL hδ hM₀ ⟨hℓ.1, ?_⟩ hr
    by_contra! h
    have hN : N * ((2 + L) * δ + δ) ≤ ℓ₀ := by
      rw [hℓ₀def, show (2 + L) * δ + δ = (3 + L) * δ by ring, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hNC hδ.le
    have := lt_surroundFamily_self (L := L) hδ hℓ₀' hM₀ hℓₜ hFS'
      (fun ℓ h r hr ↦ (hFℓ ℓ h.1 r hr).le) ⟨h.le, hℓ.2⟩
    linarith
  · refine ((isOpen_setOf_lt_snd_and_abs_fst_lt δ).inter
      (isOpen_lt continuous_fst continuous_const)).mem_nhdsSet.2 ?_
    rintro ⟨ℓ, r⟩ ⟨hℓ, hr⟩
    rw [mem_Ioi] at hr
    exact ⟨⟨hr, (abs_of_neg (by linarith [hℓ.2])).trans_lt (by linarith [hℓ.1])⟩,
      show ℓ < 0 by linarith [hℓ.2]⟩
  · exact tendsto_deriv_surroundFamily hL₀.le hδ hℓ₀' hM₀ hℓₜ hFS' hℓ.2
  · exact one_div_sqrt_log_le_deriv_surroundFamily hL hδ hℓ₀' hM₀ hℓₜ hFS' hℓ hr
  · exact surroundFamily_le_surroundFamily_one hL₀ hδ hℓ₀' hM₀ hsmall (min_le_right _ _)
      (fun r hr ↦ (hFℓ 1 hℓ₀1 r hr.le).le)
      (fun r hr ↦ by rw [hFγ 1 hℓ₀1 r (by rwa [one_mul]), one_pow])
      (fun ℓ h r hr ↦ (hFm r hr).monotoneOn (mem_Ici.2 h.1) (mem_Ici.2 (by linarith)) h.2) hℓ hr
  · rw [surroundFamily_of_lt hδ.le (by linarith) hℓ₀₁]
    exact ⟨hF1, hF1γ⟩

end SymplecticGeometry

end
