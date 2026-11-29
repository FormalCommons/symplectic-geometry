/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Bend
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Profile

/-!
# The widths, radii and profiles of the cylinder leaves

A step of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle.lean`). Once the family of
leaves, its smoothing and the constants `δ`, `r₀`, `u₀ = -64 δ²`, `u₃`, `u₃'`, `u₂` and `M₀` are
chosen, the cylinder leaves near `u₀` and past `u₀ + η` need a few more constants
and functions of one real variable. This file chooses them all at once, with the inequalities
between them that the leafwise lemmas of `Surround/CylinderLeaves/` take as hypotheses.

* `SymplecticGeometry.exists_cylinderLeafData`: there are `η > 0` with `u₀ + η < u₃`, widths
  `w ≤ min (δ / 16) (√(-u₃') / 16)`, `w_Q ≤ min (w / 1000) (δ / 1000)` and `w_R ≤ δ / 100`, heights
  `u₀ + η < u_V < u_T < u₃`, the profiles `Q` (`exists_cylinderLeafProfile`, with
  `R_q = 8 (r₀ + 2 δ)` and `C_L = 6 R_q`), `P` and `a` (`exists_bendProfile`), `S`
  (`exists_cylinderSlopeStep`, with `s₀ = 7 / 4`) and `R₀` (`exists_cylinderBendRadius`, with
  `R_T = 5 R_q`), and the radius `c` and shift `V` (`exists_cylinderRadius_shift`). The radius `c`
  is at least `√((3 R_q)² - u) / 8 + w` for `u ∈ [u₀, u₀ + η / 3]`, at most `√(-u) / 8 - w` for
  `u ∈ [u₀ + η / 2, u₀ + η]`, at most `δ / 32` from `u₀ + η` on, and at least `w_Q` up to `u₂`.
  The shift `V` is `2 w_Q + δ / 160` up to `u₀ + η` and `0` from `u_V` on. When the height
  `R_a u = ψ u r_a` of the bend is less than `8 r₀` for `u < u₃`, the radius
  `R_p u = smoothedMax w_R (R₀ u) (R_a u - a)` is `R₀ u` up to `u_T`.

The width `w_Q` must lie below `c u₂`, while the level of `V` depends on `w_Q`; so `c` and `V` are
first chosen for a larger level, and `V` is then scaled down, which keeps `|V'| ≤ -c' / 2`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.5 and §4.6.
-/

public section

namespace SymplecticGeometry

open Set
open scoped ContDiff

/-- A step of `exists_cylinderLeafData`: `exists_cylinderRadius_shift` for the level
`2 * w₀ + d`, followed by a width `w_Q ≤ w₀` below `c u₂` and the shift `V` scaled down to the level
`2 * w_Q + d`. -/
private lemma exists_cylinderRadius_shift_scaled {x₁ x₂ x₃ x₄ u₂ w₀ d A B : ℝ} (h₁₂ : x₁ < x₂)
    (h₁₃ : x₁ ≤ x₃) (h₃₄ : x₃ < x₄) (hw₀ : 0 < w₀) (hd : 0 ≤ d) (hB : 2 * (2 * w₀ + d) < B)
    (hBA : B ≤ A) :
    ∃ w_Q : ℝ, ∃ c V : ℝ → ℝ, (0 < w_Q ∧ w_Q ≤ w₀) ∧
      (ContDiff ℝ ∞ c ∧ (∀ u, deriv c u < 0) ∧ (∀ u ≤ x₁, A ≤ c u) ∧
        (∀ u, x₂ ≤ u → c u ≤ B) ∧ ∀ u ≤ u₂, w_Q ≤ c u) ∧
      (ContDiff ℝ ∞ V ∧ Antitone V ∧ (∀ u, V u ∈ Icc 0 (2 * w_Q + d)) ∧
        (∀ u ≤ x₃, V u = 2 * w_Q + d) ∧ (∀ u, x₄ ≤ u → V u = 0) ∧
        ∀ u, |deriv V u| ≤ -deriv c u / 2) := by
  set h₀ := 2 * w₀ + d
  have hh₀ : 0 < h₀ := by positivity
  obtain ⟨c, V₀, hc, hV₀, hc', hcA, hcB, hc₀, hV₀m, hV₀h, hV₀0, hV₀c⟩ :=
    exists_cylinderRadius_shift (x₅ := max u₂ x₂ + 1) (h := h₀) h₁₂ h₁₃ h₃₄
      (by linarith [le_max_right u₂ x₂]) hh₀.le hB hBA
  -- The width `w_Q` lies below `c u₂`, and `V` is `V₀` scaled to the level of `w_Q`.
  set w_Q := min w₀ (c u₂)
  have hw_Q : 0 < w_Q := lt_min hw₀ (hc₀ u₂ (by linarith [le_max_left u₂ x₂]))
  have hw_Q₀ : w_Q ≤ w₀ := min_le_left _ _
  set h := 2 * w_Q + d
  have hh : 0 < h := by positivity
  set k := h / h₀
  have hk₀ : 0 < k := div_pos hh hh₀
  have hk₁ : k ≤ 1 := (div_le_one hh₀).2 (by simp only [h, h₀]; linarith)
  have hkh₀ : k * h₀ = h := div_mul_cancel₀ h hh₀.ne'
  have hV₀nn : ∀ u, 0 ≤ V₀ u := fun u ↦ by
    rw [← hV₀0 (max u x₄) (le_max_right _ _)]; exact hV₀m (le_max_left _ _)
  have hV₀le : ∀ u, V₀ u ≤ h₀ := fun u ↦ by
    rw [← hV₀h (min u x₃) (min_le_right _ _)]; exact hV₀m (min_le_left _ _)
  refine ⟨w_Q, c, fun u ↦ k * V₀ u, ⟨hw_Q, hw_Q₀⟩,
    ⟨hc, hc', hcA, hcB,
      fun u hu ↦ (min_le_right _ _).trans ((strictAnti_of_deriv_neg hc').antitone hu)⟩,
    ⟨contDiff_const.mul hV₀, fun u v huv ↦ mul_le_mul_of_nonneg_left (hV₀m huv) hk₀.le,
      fun u ↦ ⟨mul_nonneg hk₀.le (hV₀nn u), ?_⟩, fun u hu ↦ by beta_reduce; rw [hV₀h u hu, hkh₀],
      fun u hu ↦ by simp [hV₀0 u hu], fun u ↦ ?_⟩⟩
  · calc k * V₀ u ≤ k * h₀ := mul_le_mul_of_nonneg_left (hV₀le u) hk₀.le
      _ = h := hkh₀
  · rw [deriv_const_mul k ((hV₀.differentiable (by simp)) u), abs_mul, abs_of_pos hk₀]
    calc k * |deriv V₀ u| ≤ 1 * |deriv V₀ u| :=
          mul_le_mul_of_nonneg_right hk₁ (abs_nonneg _)
      _ ≤ -deriv c u / 2 := by rw [one_mul]; exact hV₀c u

/-- The constants and profiles of the cylinder leaves of `exists_shapeFoliation_cylinder` near the
bottom leaf `u₀ = -64 δ²` and past `u₀ + η`: given `δ > 0`, `r₀ ≥ 0`, `u₀ < u₃`, `u₃' < 0`, any
`u₂`, `7 / 4 ≤ M₀` (the construction takes `r₀ ≥ 3 δ`, `u₃ < u₃'`, `u₂ > 1` and `M₀ ≥ 2`), the
radii `R_q = 8 (r₀ + 2 δ)`, `C_L = 6 R_q`, `R_T = 5 R_q`, and a height
`R_a` of the bend that is less than `8 r₀` for `u < u₃`, there are

* `η > 0` with `η ≤ 32 δ²` and `u₀ + η < u₃`;
* widths `0 < w ≤ δ / 16` with `w ≤ √(-u₃') / 16`, `0 < w_Q ≤ min (w / 1000) (δ / 1000)` and
  `0 < w_R ≤ δ / 100`;
* heights `u₀ + η < u_V < u_T < u₃`;
* the profile `Q` of `exists_cylinderLeafProfile` for `R_q`, `C_L` and `M₀`;
* the bend profile `P`, with its end `a`, of `exists_bendProfile`, and `7 (R_T + a) / 4 + 3 δ`
  at most `13 C_L / 8`;
* the slope step `S` of `exists_cylinderSlopeStep` from `s₀ = 7 / 4` to `M₀`;
* the bend radius `R₀` of `exists_cylinderBendRadius` from `R_q` (up to `u_V`) to `R_T` (from
  `u_T` on), such that `smoothedMax w_R (R₀ u) (R_a u - a) = R₀ u` for `u ≤ u_T`;
* a smooth radius `c` with `c' < 0`, `√((3 R_q)² - u) / 8 + w ≤ c u` on `[u₀, u₀ + η / 3]`,
  `c u ≤ √(-u) / 8 - w` on `[u₀ + η / 2, u₀ + η]`, `c u ≤ δ / 32` for `u ≥ u₀ + η`, and
  `w_Q ≤ c u` for `u ≤ u₂`;
* a smooth nonincreasing shift `V`, with values in `[0, 2 w_Q + δ / 160]`, equal to
  `2 w_Q + δ / 160` up to `u₀ + η` and to `0` from `u_V` on, with `|V'| ≤ -c' / 2`. -/
theorem exists_cylinderLeafData {δ r₀ u₀ u₃ u₃' u₂ M₀ R_q C_L R_T : ℝ} {R_a : ℝ → ℝ}
    (hδ : 0 < δ) (hr₀ : 0 ≤ r₀) (hu₀ : u₀ = -(64 * δ ^ 2)) (hu₀₃ : u₀ < u₃)
    (hu₃' : u₃' < 0) (hM₀ : 7 / 4 ≤ M₀)
    (hR_q : R_q = 8 * (r₀ + 2 * δ)) (hC_L : C_L = 6 * R_q) (hR_T : R_T = 5 * R_q)
    (hR_a : ∀ u < u₃, R_a u < 8 * r₀) :
    ∃ η w w_Q w_R u_V u_T : ℝ, ∃ Q P S R₀ c V : ℝ → ℝ, ∃ a : ℝ,
      (0 < η ∧ η ≤ 32 * δ ^ 2 ∧ u₀ + η < u₃) ∧
      (0 < w ∧ w ≤ δ / 16 ∧ w ≤ √(-u₃') / 16) ∧
      (0 < w_Q ∧ w_Q ≤ w / 1000 ∧ w_Q ≤ δ / 1000) ∧ (0 < w_R ∧ w_R ≤ δ / 100) ∧
      (u₀ + η < u_V ∧ u_V < u_T ∧ u_T < u₃) ∧
      -- The profile `Q`.
      (ContDiff ℝ ∞ Q ∧ EqOn Q (fun _ ↦ 0) (Iic R_q) ∧ Monotone (deriv Q) ∧
        EqOn (deriv Q) (fun _ ↦ 0) (Iic R_q) ∧
        EqOn (deriv Q) (fun _ ↦ 1 / 2) (Icc (3 * R_q) (C_L + δ)) ∧
        EqOn (deriv Q) (fun _ ↦ M₀) (Ici (C_L + 2 * δ)) ∧
        (∀ x ≤ C_L + δ, deriv (deriv Q) x ≤ 1 / (2 * R_q)) ∧
        (∀ x ≤ C_L + δ, Q x ≤ (x - R_q) ^ 2 / (4 * R_q)) ∧
        (∀ x, (x - 3 * R_q) / 2 ≤ Q x) ∧ ∀ x, 0 ≤ Q x) ∧
      -- The bend profile `P`.
      (ContDiff ℝ ∞ P ∧ EqOn P 0 (Iic 0) ∧ Monotone P ∧
        (∀ x, 0 ≤ P x) ∧ Monotone (deriv P) ∧ EqOn (deriv P) 0 (Iic 0) ∧
        EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a) ∧ 0 < a ∧ a ≤ δ ∧
        3 * δ / 5 ≤ P a ∧ P a ≤ 7 * δ / 8 ∧
        (∀ x, deriv (deriv P) x ≤ 1 / (2 * (δ / 32 + P x))) ∧
        7 * (R_T + a) / 4 + 3 * δ ≤ 13 * C_L / 8) ∧
      -- The slope step `S`.
      (ContDiff ℝ ∞ S ∧ EqOn S (fun _ ↦ 0) (Iic 0) ∧ Monotone (deriv S) ∧
        EqOn (deriv S) (fun _ ↦ 0) (Iic 0) ∧ EqOn (deriv S) (fun _ ↦ M₀ - 7 / 4) (Ici (δ / 5)) ∧
        (∀ x, deriv S x ∈ Icc 0 (M₀ - 7 / 4)) ∧ Monotone S ∧ ∀ x, 0 ≤ S x) ∧
      -- The bend radius `R₀`.
      (ContDiff ℝ ∞ R₀ ∧ Monotone R₀ ∧ EqOn R₀ (fun _ ↦ R_q) (Iic u_V) ∧
        EqOn R₀ (fun _ ↦ R_T) (Ici u_T) ∧ (∀ u, R₀ u ∈ Icc R_q R_T) ∧
        EqOn (fun u ↦ smoothedMax w_R (R₀ u) (R_a u - a)) R₀ (Iic u_T)) ∧
      -- The radius `c`.
      (ContDiff ℝ ∞ c ∧ (∀ u, deriv c u < 0) ∧
        (∀ u ∈ Icc u₀ (u₀ + η / 3), √((3 * R_q) ^ 2 - u) / 8 + w ≤ c u) ∧
        (∀ u ∈ Icc (u₀ + η / 2) (u₀ + η), c u ≤ √(-u) / 8 - w) ∧
        (∀ u, u₀ + η ≤ u → c u ≤ δ / 32) ∧ ∀ u ≤ u₂, w_Q ≤ c u) ∧
      -- The shift `V`.
      (ContDiff ℝ ∞ V ∧ Antitone V ∧ (∀ u, V u ∈ Icc 0 (2 * w_Q + δ / 160)) ∧
        (∀ u ≤ u₀ + η, V u = 2 * w_Q + δ / 160) ∧ (∀ u, u_V ≤ u → V u = 0) ∧
        ∀ u, |deriv V u| ≤ -deriv c u / 2) := by
  -- The constants `η`, `w`, `w_R`, `u_V`, `u_T`.
  set η := min (32 * δ ^ 2) ((u₃ - u₀) / 2)
  have hη : 0 < η := lt_min (by positivity) (by linarith)
  have hη₁ : η ≤ 32 * δ ^ 2 := min_le_left _ _
  have hη₂ : η ≤ (u₃ - u₀) / 2 := min_le_right _ _
  have hu₃'₀ : 0 < √(-u₃') := Real.sqrt_pos.2 (by linarith)
  set w := min (δ / 16) (√(-u₃') / 16)
  have hw : 0 < w := lt_min (by positivity) (by positivity)
  have hwδ : w ≤ δ / 16 := min_le_left _ _
  have hwu : w ≤ √(-u₃') / 16 := min_le_right _ _
  set u_V := (2 * (u₀ + η) + u₃) / 3
  set u_T := ((u₀ + η) + 2 * u₃) / 3
  -- The profiles.
  obtain ⟨Q, hQ⟩ := exists_cylinderLeafProfile (R_q := R_q) (C_L := C_L) (M₀ := M₀) (by linarith)
    (by rw [hC_L]; linarith) hδ (by linarith)
  obtain ⟨P, a, hP, hP0, hPm, hPnn, hdPm, hdP0, hdPa, ha₀, haδ, hPa₁, hPa₂, hddP⟩ :=
    exists_bendProfile hδ
  obtain ⟨S, hS⟩ := exists_cylinderSlopeStep (M₀ := M₀) (s₀ := 7 / 4) hδ (by linarith)
  obtain ⟨R₀, hR₀, hR₀m, hR₀V, hR₀T, hR₀I⟩ :=
    exists_cylinderBendRadius (u_V := u_V) (u_T := u_T) (show R_q ≤ R_T by rw [hR_T]; linarith)
      (by simp only [u_V, u_T]; linarith)
  -- The radius `c`, the width `w_Q` and the shift `V`.
  set w₀ := min (w / 1000) (δ / 1000)
  have hw₀ : 0 < w₀ := lt_min (by positivity) (by positivity)
  have hw₀δ : w₀ ≤ δ / 1000 := min_le_right _ _
  have h8δ : 8 * δ ≤ √((3 * R_q) ^ 2 - u₀) :=
    (Real.le_sqrt (by positivity) (by rw [hu₀]; nlinarith [sq_nonneg (3 * R_q)])).2
      (by rw [hu₀]; nlinarith [sq_nonneg (3 * R_q)])
  obtain ⟨w_Q, c, V, ⟨hw_Q, hw_Q₀⟩, ⟨hc, hc', hcA, hcB, hcw⟩, hV⟩ :=
    exists_cylinderRadius_shift_scaled (x₁ := u₀ + η / 3) (x₂ := u₀ + η / 2) (x₃ := u₀ + η)
      (x₄ := u_V) (u₂ := u₂) (d := δ / 160) (A := √((3 * R_q) ^ 2 - u₀) / 8 + w)
      (B := δ / 32) (by linarith) (by linarith) (by simp only [u_V]; linarith) hw₀
      (by positivity) (by linarith) (by linarith)
  set w_R := min (δ / 100) a
  refine ⟨η, w, w_Q, w_R, u_V, u_T, Q, P, S, R₀, c, V, a,
    ⟨hη, hη₁, by linarith⟩, ⟨hw, hwδ, hwu⟩,
    ⟨hw_Q, hw_Q₀.trans (min_le_left _ _), hw_Q₀.trans hw₀δ⟩,
    ⟨lt_min (by positivity) ha₀, min_le_left _ _⟩,
    ⟨by simp only [u_V]; linarith, by simp only [u_V, u_T]; linarith,
      by simp only [u_T]; linarith⟩, hQ,
    ⟨hP, hP0, hPm, hPnn, hdPm, hdP0, hdPa, ha₀, haδ, hPa₁, hPa₂, hddP, ?_⟩, hS,
    ⟨hR₀, hR₀m, hR₀V, hR₀T, hR₀I, ?_⟩,
    ⟨hc, hc', fun u hu ↦ ?_, fun u hu ↦ ?_, fun u hu ↦ hcB u (by linarith), hcw⟩, hV⟩
  · rw [hC_L, hR_T, hR_q]; linarith
  · -- Below `u₃` the bend height `R_a u` is below `8 r₀ < R_q ≤ R₀ u`.
    refine smoothedMax_sub_eqOn_Iic (lt_min (by positivity) ha₀) (min_le_right _ _)
      (fun u ↦ (hR₀I u).1) fun u hu ↦ ?_
    have hu' : u < u₃ := lt_of_le_of_lt hu (by simp only [u_T]; linarith)
    linarith [hR_a u hu']
  · -- `√((3 R_q)² - u)` decreases in `u`, and `u₀ ≤ u ≤ u₀ + η / 3`.
    have := Real.sqrt_le_sqrt (show (3 * R_q) ^ 2 - u ≤ (3 * R_q) ^ 2 - u₀ by linarith [hu.1])
    linarith [hcA u hu.2]
  · -- For `u ≤ u₀ + η`, `-u ≥ 32 δ² ≥ (5 δ)²`, so `√(-u) / 8 - w ≥ δ / 2 ≥ δ / 32`.
    have h5 : 5 * δ ≤ √(-u) :=
      (Real.le_sqrt (by positivity) (by rw [hu₀] at hu; nlinarith [hu.2])).2
        (by rw [hu₀] at hu; nlinarith [hu.2])
    linarith [hcB u hu.1]

end SymplecticGeometry

end
