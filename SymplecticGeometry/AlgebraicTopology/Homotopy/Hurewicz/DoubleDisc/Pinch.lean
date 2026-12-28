/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.DoubleDisc.Basic
public import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.SphereCut.Basic
public import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.SpherePinch

/-!
# The doubled disc of a sphere pinched on an annulus

Let `w : C(OnePoint ℂ, X)` stay `W`-close to a point `c` on the closed annulus
`ρ₁ ≤ ‖y - z‖ ≤ ρ₂`, `ρ₁ < ρ₂`, for an equiconnecting map `l` of `X` on `W`, and let
`P = SymplecticGeometry.spherePinch h w z ρ₁ ρ₂ c hw` be `w` pinched on that annulus. Then `P` is
`c` on the middle circle `sphere z r`, `r = (ρ₁ + ρ₂) / 2`, and `w` on the outer circle
`sphere z ρ₂`. Let `F : ℂ → X` be `c` on the closed disc `closedBall z r` and `P` on the rest of
`closedBall z ρ₂`. This file shows that the doubled disc (`SymplecticGeometry.doubledDisc`) of `F`
and `w` on `closedBall z ρ₂` has minus the spherical class of the disc map
`SymplecticGeometry.sphereCutDisc P z r c` of `P` along `sphere z r`
(`SymplecticGeometry.sphericalClass_doubledDisc_spherePinch`).

The proof has three steps.

* The pinch homotopy (`SymplecticGeometry.spherePinchHomotopy`) from `w` to `P` fixes the circle
  `sphere z ρ₂`, so running it on the second copy of the disc is a homotopy from the doubled disc
  of `F` and `w` to that of `F` and `P` (`SymplecticGeometry.doubledDisc_homotopic`).
* The doubled disc of `P` with itself has spherical class `0`
  (`SymplecticGeometry.sphericalClass_doubledDisc_self`).
* It is `c` on `sphere z r`, and cutting it there
  (`SymplecticGeometry.sphericalClass_eq_sphereCutOuter_add_sphereCutDisc`) gives as outer map the
  doubled disc of `F` and `P`, and as disc map that of `P`.

## Main results

* `SymplecticGeometry.sphericalClass_doubledDisc_self`: the doubled disc of a map with itself has
  spherical class `0`.
* `SymplecticGeometry.sphericalClass_doubledDisc_spherePinch`: the identity above.
* `SymplecticGeometry.sphereCutOuter_spherePinch_apply_coe_of_mem_sphere`: the pinched map, made
  constant inside the middle circle, is still `w` on the outer circle.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 4.2 (the Hurewicz map).
-/

public section

noncomputable section

open Metric OnePoint Set unitInterval

namespace SymplecticGeometry

variable {X : Type} [TopologicalSpace X]

/-- **The doubled disc of a map with itself has spherical class `0`**: for `g` continuous on the
closed disc `closedBall z r`, the doubled disc of `g` and `g` is null-homotopic
(`SymplecticGeometry.doubledDisc_self_homotopic_const`). -/
theorem sphericalClass_doubledDisc_self (z : ℂ) {r : ℝ} (hr : 0 < r) {g : ℂ → X}
    (hg : ContinuousOn g (closedBall z r)) :
    sphericalClass (doubledDisc z hr g g hg hg (eqOn_refl _ _)) = 0 :=
  (sphericalClass_eq_of_homotopic (doubledDisc_self_homotopic_const z hr hg)).trans
    (sphericalClass_const _)

/-- Pinching `w` to `c` on the closed annulus `ρ₁ ≤ ‖y - z‖ ≤ ρ₂`, `ρ₁ < ρ₂`, and then making it
`c` inside the middle circle of radius `(ρ₁ + ρ₂) / 2` leaves `w` unchanged on the outer circle
`sphere z ρ₂`. -/
theorem sphereCutOuter_spherePinch_apply_coe_of_mem_sphere {W : Set (X × X)}
    {l : X × X → I → X} (h : TauCeti.IsEquiconnecting W l) (w : C(OnePoint ℂ, X)) {z : ℂ}
    {ρ₁ ρ₂ : ℝ} {c : X} (hw : ∀ y : ℂ, ρ₁ ≤ ‖y - z‖ → ‖y - z‖ ≤ ρ₂ → (w y, c) ∈ W)
    (hρ : ρ₁ < ρ₂) {y : ℂ} (hy : y ∈ sphere z ρ₂) :
    sphereCutOuter (spherePinch h w z ρ₁ ρ₂ c hw) z ((ρ₁ + ρ₂) / 2) c
      (fun _ hq ↦ spherePinch_apply_coe_of_mem_sphere h w hw hρ hq) y = w y := by
  rw [mem_sphere, dist_eq_norm] at hy
  rw [sphereCutOuter_apply_coe_of_notMem_ball _ _ (by rw [mem_ball, dist_eq_norm]; linarith),
    spherePinch_apply_coe_of_le_or_le h w hw (Or.inr hy.ge)]

/-- **The doubled disc of a sphere pinched on an annulus.** Let `w` stay `W`-close to `c` on the
closed annulus `ρ₁ ≤ ‖y - z‖ ≤ ρ₂`, with `ρ₁ < ρ₂` and `r = (ρ₁ + ρ₂) / 2 ≥ 0`, let `P` be `w`
pinched on that annulus (`SymplecticGeometry.spherePinch`), and let `F` be continuous on
`closedBall z ρ₂`, equal to `c` on `closedBall z r` and to `P` on the rest of `closedBall z ρ₂`.
Then the doubled disc of `F` and `w` on `closedBall z ρ₂` has minus the spherical class of the
disc map of `P` along the circle `sphere z r`, on which `P` is `c`. -/
theorem sphericalClass_doubledDisc_spherePinch {W : Set (X × X)} {l : X × X → I → X}
    (h : TauCeti.IsEquiconnecting W l) (w : C(OnePoint ℂ, X)) {z : ℂ} {ρ₁ ρ₂ : ℝ} {c : X}
    (hw : ∀ y : ℂ, ρ₁ ≤ ‖y - z‖ → ‖y - z‖ ≤ ρ₂ → (w y, c) ∈ W) (hρ : ρ₁ < ρ₂)
    (hρ₂ : 0 < ρ₂) (hr : 0 ≤ (ρ₁ + ρ₂) / 2) {F : ℂ → X} (hF : ContinuousOn F (closedBall z ρ₂))
    (hFw : EqOn F (fun y ↦ w y) (sphere z ρ₂))
    (hFc : ∀ y ∈ closedBall z ((ρ₁ + ρ₂) / 2), F y = c)
    (hFP : ∀ y ∈ closedBall z ρ₂, (ρ₁ + ρ₂) / 2 ≤ dist y z →
      F y = spherePinch h w z ρ₁ ρ₂ c hw y) :
    sphericalClass (doubledDisc z hρ₂ F (fun y ↦ w y) hF
        (w.continuous.comp continuous_coe).continuousOn hFw) =
      -sphericalClass (sphereCutDisc (spherePinch h w z ρ₁ ρ₂ c hw) z ((ρ₁ + ρ₂) / 2) c hr
        fun _ hy ↦ spherePinch_apply_coe_of_mem_sphere h w hw hρ hy) := by
  set r := (ρ₁ + ρ₂) / 2 with hr_def
  set P := spherePinch h w z ρ₁ ρ₂ c hw
  have hrρ : r < ρ₂ := by linarith
  have hball : closedBall z r ⊆ closedBall z ρ₂ := closedBall_subset_closedBall hrρ.le
  have hP : ContinuousOn (fun y : ℂ ↦ P y) (closedBall z ρ₂) :=
    (P.continuous.comp continuous_coe).continuousOn
  have hFP' : EqOn F (fun y ↦ P y) (sphere z ρ₂) := fun y hy ↦
    hFP y (sphere_subset_closedBall hy) (by rw [mem_sphere.1 hy]; exact hrρ.le)
  -- Step 1: the pinch homotopy, run on the second copy of the disc, fixes the boundary circle
  set H := spherePinchHomotopy h w hw
  have hH : ∀ (t : I) (y : ℂ), y ∈ sphere z ρ₂ → H (t, y) = w y := fun t y hy ↦
    spherePinchHomotopy_apply_coe_of_le_or_le h w hw t
      (Or.inr (by rw [← dist_eq_norm, mem_sphere.1 hy]))
  have h₁ : sphericalClass (doubledDisc z hρ₂ F (fun y ↦ w y) hF
        (w.continuous.comp continuous_coe).continuousOn hFw) =
      sphericalClass (doubledDisc z hρ₂ F (fun y ↦ P y) hF hP hFP') := by
    refine sphericalClass_eq_of_homotopic (doubledDisc_homotopic z hρ₂ hF _ hFw hF hP hFP'
      (Φ := fun y ↦ ContinuousMap.const I (F y))
      (Ψ := fun y ↦ (H.toContinuousMap.comp ContinuousMap.prodSwap).curry y)
      ((ContinuousMap.const' : C(X, C(I, X))).continuous.comp_continuousOn hF)
      ((((H.toContinuousMap.comp ContinuousMap.prodSwap).curry).continuous.comp
        continuous_coe).continuousOn) (fun y hy ↦ ?_) (fun _ _ ↦ ContinuousMap.const_apply _ _)
      (fun y _ ↦ ?_)
      (fun _ _ ↦ ContinuousMap.const_apply _ _) (fun y _ ↦ ?_))
    · ext t
      simp [hH t y hy, hFw hy]
    · simp
    · simp [P, H]
  -- Step 2: the doubled disc of `P` with itself has class `0`, and is `c` on `sphere z r`
  set Q := doubledDisc z hρ₂ (fun y ↦ P y) (fun y ↦ P y) hP hP (eqOn_refl _ _)
  have hQ : ∀ y ∈ closedBall z r, Q y = P y := fun y hy ↦
    doubledDisc_coe_of_mem_closedBall z hρ₂ hP hP _ (hball hy)
  have hQc : ∀ y ∈ sphere z r, Q y = c := fun y hy ↦ by
    rw [hQ y (sphere_subset_closedBall hy)]
    exact spherePinch_apply_coe_of_mem_sphere h w hw hρ hy
  -- Step 3: cutting `Q` along `sphere z r`
  have hOut : sphereCutOuter Q z r c hQc =
      doubledDisc z hρ₂ F (fun y ↦ P y) hF hP hFP' := by
    ext p
    induction p using OnePoint.rec with
    | infty => simp [Q]
    | coe y =>
      by_cases hy : y ∈ ball z r
      · rw [sphereCutOuter_apply_coe_of_mem_ball Q hQc hy,
          doubledDisc_coe_of_mem_closedBall z hρ₂ hF hP hFP' (hball (ball_subset_closedBall hy)),
          hFc y (ball_subset_closedBall hy)]
      · rw [sphereCutOuter_apply_coe_of_notMem_ball Q hQc hy, doubledDisc_coe, doubledDisc_coe]
        split_ifs with hy'
        · exact (hFP y (mem_closedBall.2 hy') (not_lt.1 (mt mem_ball.2 hy))).symm
        · rfl
  have hDisc : sphereCutDisc Q z r c hr hQc =
      sphereCutDisc P z r c hr fun _ hy ↦ spherePinch_apply_coe_of_mem_sphere h w hw hρ hy :=
    sphereCutDisc_congr P _ hQc hQ
  have hcut := sphericalClass_eq_sphereCutOuter_add_sphereCutDisc Q hQc hr
  rw [sphericalClass_doubledDisc_self z hρ₂ hP, hOut, hDisc] at hcut
  rw [h₁]
  exact eq_neg_of_add_eq_zero_left hcut.symm

end SymplecticGeometry

end
