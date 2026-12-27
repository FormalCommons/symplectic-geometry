/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
import SymplecticGeometry.Topology.Compactification.OnePoint.Basic

/-!
# Cutting a sphere along a circle on which it is constant

Let `w : C(OnePoint ℂ, X)` be a map from the Riemann sphere that is constant, with value `c`, on
the circle `Metric.sphere z r`. Cutting the sphere along that circle gives two spheres:

* the *outer map* `SymplecticGeometry.sphereCutOuter w z r c h`, which is `w` off the open disc
  `Metric.ball z r` and `c` on it;
* the *disc map* `SymplecticGeometry.sphereCutDisc w z r c hr h`, which reads `w` on the closed
  disc `Metric.closedBall z r` through the affine map `y ↦ z + r * y` from the closed unit disc,
  and is `c` outside the unit disc and at `∞`.

Both are continuous because `w` takes the value `c` on the circle where the pieces meet. The
constancy hypothesis is `∀ y ∈ Metric.sphere z r, w y = c`; the outer map of a disc that is
disjoint from a second circle still satisfies it on that circle, with the same value. So the
maps can be formed again for a second disc after cutting along a first.

## Main definitions

* `SymplecticGeometry.sphereCutOuter`: the outer map.
* `SymplecticGeometry.sphereCutDisc`: the disc map.

## Main results

* The value lemmas: `SymplecticGeometry.sphereCutOuter_apply_coe_of_mem_ball`,
  `SymplecticGeometry.sphereCutOuter_apply_coe_of_notMem_ball`,
  `SymplecticGeometry.sphereCutOuter_apply_infty`,
  `SymplecticGeometry.sphereCutDisc_apply_coe_of_norm_le_one`,
  `SymplecticGeometry.sphereCutDisc_apply_coe_of_one_le_norm`,
  `SymplecticGeometry.sphereCutDisc_apply_infty`.
* `SymplecticGeometry.sphereCutDisc_apply_coe_div`: the disc map read through
  `y ↦ (y - z) / r` is `w` on `Metric.closedBall z r` and `c` elsewhere.
* For two discs with disjoint closures:
  `SymplecticGeometry.sphereCutOuter_apply_coe_of_mem_sphere` (the outer map of one disc is still
  constant on the other circle), `SymplecticGeometry.sphereCutOuter_comm` (the outer maps of the
  two discs commute) and `SymplecticGeometry.sphereCutDisc_sphereCutOuter` (cutting along the
  first disc does not change the disc map of the second).
-/

public section

noncomputable section

open Metric OnePoint Set

namespace SymplecticGeometry

variable {X : Type*} [TopologicalSpace X]

open scoped Classical in
/-- The outer map of `w` along the circle `sphere z r`, on which `w` takes the value `c`: it is
`w` off the open disc `ball z r` (in particular at `∞`) and the constant `c` on that disc. -/
def sphereCutOuter (w : C(OnePoint ℂ, X)) (z : ℂ) (r : ℝ) (c : X)
    (h : ∀ y ∈ sphere z r, w y = c) : C(OnePoint ℂ, X) where
  toFun p := if p ∈ ((↑) : ℂ → OnePoint ℂ) '' ball z r then c else w p
  continuous_toFun := by
    refine continuous_if (fun p hp => ?_) continuousOn_const w.continuous.continuousOn
    obtain ⟨y, hy, rfl⟩ := frontier_image_coe_subset isBounded_ball.isCompact_closure hp
    exact (h y (frontier_ball_subset_sphere hy)).symm

variable (w : C(OnePoint ℂ, X)) {z : ℂ} {r : ℝ} {c : X} (h : ∀ y ∈ sphere z r, w y = c)

open scoped Classical in
theorem sphereCutOuter_apply (p : OnePoint ℂ) :
    sphereCutOuter w z r c h p =
      if p ∈ ((↑) : ℂ → OnePoint ℂ) '' ball z r then c else w p :=
  (rfl)

theorem sphereCutOuter_apply_coe_of_mem_ball {y : ℂ} (hy : y ∈ ball z r) :
    sphereCutOuter w z r c h y = c := by
  rw [sphereCutOuter_apply, ite_eq_left (mem_image_of_mem _ hy)]

theorem sphereCutOuter_apply_coe_of_notMem_ball {y : ℂ} (hy : y ∉ ball z r) :
    sphereCutOuter w z r c h y = w y := by
  rw [sphereCutOuter_apply, ite_eq_right]
  rintro ⟨x, hx, hxy⟩
  exact hy (coe_injective hxy ▸ hx)

@[simp]
theorem sphereCutOuter_apply_infty : sphereCutOuter w z r c h ∞ = w ∞ := by
  rw [sphereCutOuter_apply, ite_eq_right]
  rintro ⟨x, -, hx⟩
  exact coe_ne_infty x hx

open scoped Classical in
/-- The disc map of `w` along the circle `sphere z r`, on which `w` takes the value `c`: it is
`y ↦ w (z + r * y)` on the closed unit disc of `ℂ`, and `c` outside it and at `∞`. -/
def sphereCutDisc (w : C(OnePoint ℂ, X)) (z : ℂ) (r : ℝ) (c : X) (hr : 0 ≤ r)
    (h : ∀ y ∈ sphere z r, w y = c) : C(OnePoint ℂ, X) where
  toFun p := if p ∈ ((↑) : ℂ → OnePoint ℂ) '' ball 0 1
    then p.elim c (fun y => w ↑(z + r * y)) else c
  continuous_toFun := by
    refine continuous_if (fun p hp => ?_) ?_ continuousOn_const
    · obtain ⟨y, hy, rfl⟩ := frontier_image_coe_subset isBounded_ball.isCompact_closure hp
      refine h _ ?_
      have := mem_sphere_zero_iff_norm.1 (frontier_ball_subset_sphere hy)
      simp [Complex.norm_real, this, abs_of_nonneg hr]
    · refine ContinuousOn.mono (s := range ((↑) : ℂ → OnePoint ℂ)) ?_ <|
        (closure_minimal (image_mono ball_subset_closedBall)
          (isClosed_image_coe.2 ⟨isClosed_closedBall, isCompact_closedBall 0 1⟩)).trans
          (image_subset_range _ _)
      rintro _ ⟨y, rfl⟩
      refine (continuousAt_coe.2 ?_).continuousWithinAt
      exact (by fun_prop : Continuous fun y : ℂ => w ↑(z + r * y)).continuousAt

variable {hr : 0 ≤ r}

open scoped Classical in
theorem sphereCutDisc_apply (p : OnePoint ℂ) :
    sphereCutDisc w z r c hr h p =
      if p ∈ ((↑) : ℂ → OnePoint ℂ) '' ball 0 1 then p.elim c (fun y => w ↑(z + r * y))
      else c :=
  (rfl)

theorem sphereCutDisc_apply_coe_of_norm_le_one {y : ℂ} (hy : ‖y‖ ≤ 1) :
    sphereCutDisc w z r c hr h y = w ↑(z + r * y) := by
  rw [sphereCutDisc_apply]
  rcases hy.lt_or_eq with hy | hy
  · rw [ite_eq_left (mem_image_of_mem _ (mem_ball_zero_iff.2 hy))]
    exact elim_some _ _ _
  · rw [ite_eq_right]
    · refine (h _ ?_).symm
      simp [Complex.norm_real, hy, abs_of_nonneg hr]
    · rintro ⟨x, hx, hxy⟩
      rw [coe_injective hxy, mem_ball_zero_iff] at hx
      exact hx.ne hy

theorem sphereCutDisc_apply_coe_of_one_le_norm {y : ℂ} (hy : 1 ≤ ‖y‖) :
    sphereCutDisc w z r c hr h y = c := by
  rcases hy.lt_or_eq with hy | hy
  · rw [sphereCutDisc_apply, ite_eq_right]
    rintro ⟨x, hx, hxy⟩
    rw [coe_injective hxy, mem_ball_zero_iff] at hx
    exact hx.not_gt hy
  · rw [sphereCutDisc_apply_coe_of_norm_le_one _ _ hy.ge]
    refine h _ ?_
    simp [Complex.norm_real, ← hy, abs_of_nonneg hr]

@[simp]
theorem sphereCutDisc_apply_infty : sphereCutDisc w z r c hr h ∞ = c := by
  rw [sphereCutDisc_apply]
  split_ifs <;> simp

open scoped Classical in
/-- The disc map read through the affine map `y ↦ (y - z) / r` is `w` on the closed disc
`closedBall z r` and `c` elsewhere. -/
theorem sphereCutDisc_apply_coe_div (hr' : 0 < r) (y : ℂ) :
    sphereCutDisc w z r c hr h ↑((y - z) / r) = if y ∈ closedBall z r then w y else c := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr'.ne'
  have hnorm : ‖(y - z) / r‖ = dist y z / r := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr, dist_eq_norm]
  split_ifs with hy
  · rw [sphereCutDisc_apply_coe_of_norm_le_one _ _ (by
      rw [hnorm, div_le_one hr']; exact mem_closedBall.1 hy), mul_div_cancel₀ _ hr0,
      add_sub_cancel]
  · refine sphereCutDisc_apply_coe_of_one_le_norm _ _ ?_
    rw [hnorm, le_div_iff₀ hr', one_mul]
    exact (not_le.1 (mt mem_closedBall.2 hy)).le

/-! ### Two discs -/

variable {z' : ℂ} {r' : ℝ} {c' : X}

/-- If the circle `sphere z' r'` does not meet the open disc `ball z r`, the outer map of `w`
along `sphere z r` takes the value `c'` on `sphere z' r'`, as `w` does. -/
theorem sphereCutOuter_apply_coe_of_mem_sphere (h' : ∀ y ∈ sphere z' r', w y = c')
    (hd : Disjoint (ball z r) (sphere z' r')) :
    ∀ y ∈ sphere z' r', sphereCutOuter w z r c h y = c' := fun y hy => by
  rw [sphereCutOuter_apply_coe_of_notMem_ball _ _ (hd.notMem_of_mem_right hy), h' y hy]

/-- For two discs with disjoint closures, the outer maps along their circles commute. -/
theorem sphereCutOuter_comm (h' : ∀ y ∈ sphere z' r', w y = c')
    (hd : Disjoint (closedBall z r) (closedBall z' r')) :
    sphereCutOuter (sphereCutOuter w z r c h) z' r' c'
        (sphereCutOuter_apply_coe_of_mem_sphere w h h'
          (hd.mono ball_subset_closedBall sphere_subset_closedBall)) =
      sphereCutOuter (sphereCutOuter w z' r' c' h') z r c
        (sphereCutOuter_apply_coe_of_mem_sphere w h' h
          (hd.symm.mono ball_subset_closedBall sphere_subset_closedBall)) := by
  have hb := hd.mono (ball_subset_closedBall (x := z)) (ball_subset_closedBall (x := z'))
  ext p
  induction p with
  | infty => simp
  | coe y =>
    by_cases hy : y ∈ ball z r
    · have hy' : y ∉ ball z' r' := hb.notMem_of_mem_left hy
      rw [sphereCutOuter_apply_coe_of_notMem_ball _ _ hy',
        sphereCutOuter_apply_coe_of_mem_ball _ _ hy, sphereCutOuter_apply_coe_of_mem_ball _ _ hy]
    · by_cases hy' : y ∈ ball z' r'
      · rw [sphereCutOuter_apply_coe_of_mem_ball _ _ hy',
          sphereCutOuter_apply_coe_of_notMem_ball _ _ hy,
          sphereCutOuter_apply_coe_of_mem_ball _ _ hy']
      · rw [sphereCutOuter_apply_coe_of_notMem_ball _ _ hy',
          sphereCutOuter_apply_coe_of_notMem_ball _ _ hy,
          sphereCutOuter_apply_coe_of_notMem_ball _ _ hy,
          sphereCutOuter_apply_coe_of_notMem_ball _ _ hy']

/-- If the closed disc `closedBall z' r'` does not meet the open disc `ball z r`, cutting along
`sphere z r` first does not change the disc map along `sphere z' r'`. -/
theorem sphereCutDisc_sphereCutOuter {hr' : 0 ≤ r'} (h' : ∀ y ∈ sphere z' r', w y = c')
    (hd : Disjoint (ball z r) (closedBall z' r')) :
    sphereCutDisc (sphereCutOuter w z r c h) z' r' c' hr'
        (sphereCutOuter_apply_coe_of_mem_sphere w h h' (hd.mono_right sphere_subset_closedBall)) =
      sphereCutDisc w z' r' c' hr' h' := by
  ext p
  induction p with
  | infty => simp
  | coe y =>
    rcases le_total ‖y‖ 1 with hy | hy
    · rw [sphereCutDisc_apply_coe_of_norm_le_one _ _ hy,
        sphereCutDisc_apply_coe_of_norm_le_one _ _ hy,
        sphereCutOuter_apply_coe_of_notMem_ball]
      refine hd.notMem_of_mem_right ?_
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr']
      exact mul_le_of_le_one_right hr' hy
    · rw [sphereCutDisc_apply_coe_of_one_le_norm _ _ hy,
        sphereCutDisc_apply_coe_of_one_le_norm _ _ hy]

end SymplecticGeometry

end
