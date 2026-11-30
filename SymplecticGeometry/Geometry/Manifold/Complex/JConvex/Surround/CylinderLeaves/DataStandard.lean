/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Curve
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Glued
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.OverR
import SymplecticGeometry.Analysis.Calculus.ContDiff.Prod
import SymplecticGeometry.Analysis.SpecialFunctions.Sqrt
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Crossing
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.DataSigns
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.StandardLeaves
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.UpperLeaves
import SymplecticGeometry.Order.Basic
import SymplecticGeometry.Order.Monotone.Basic

/-!
# The standard clause of the cylinder leaves past `u₀ + η`, from the data

A step of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle.lean`). Write `u₀ = -64 δ²`,
`rₐ = 5 δ / 4`, `ψ̂ u = leafOverR ψ δ rₐ u₃' u` for the leaf over `R`
(`CylinderLeaves/OverR.lean`), and let the bend radii be
`R_p u = smoothedMax w_R (R₀ u) (ψ u rₐ - a)` and
`R_s u = smoothedMax w_R C_L (R_p u + a + 6 δ / 5)`, the profile
`P_u R = P (R - R_p u) + S (R - R_s u)` and the curve `q = cylinderCurve w_Q c V Q P_u`, with
the data of `eventually_exists_cylinderLeafData` (`CylinderLeaves/Data.lean`). For a leaf
`u ∈ [u_T, u₂)`, this file proves the standard clause of
`ρ u R = smoothedMin w (max δ (ψ̂ u R)) (q u R)`: if `γ ≤ ρ u R` or `64 γ ^ 2 + u ≤ R ^ 2`, at a
height `R ≥ 0`, then `ρ u R = √(R ^ 2 - u) / 8`. It asks `104 δ < γ`, which is not a clause of
the data but holds for all small `δ`. Joined with
`smoothedMin_max_leafOverR_eq_sqrt_of_cylinderLeafData_of_mem_Ioc`, which covers the hand-over
leaves `u ∈ (u₀ + η, u_T]`, this gives the standard clause for every leaf `u ∈ (u₀ + η, u₂)`.

The route is `smoothedMin_max_leafOverR_eq_sqrt_of_or` (`CylinderLeaves/UpperLeaves.lean`),
whose remaining hypothesis is that the leaf `smoothedMin w (ψ̂ u R) (q u R)` is `ψ̂ u R` at the
standard heights. For `u ≥ u_T`, `R₀ u = R_T = 40 (r₀ + 2 δ)`, and that hypothesis comes from
the two crossing cases of `CylinderLeaves/StandardLeaves.lean`, applied to the clamped leaf
`g = max δ (ψ̂ u)`, which is `ψ̂ u` at those heights; the case is chosen by
`ψ u rₐ - a ≤ R_T + w_R`, as in
`isConvexShapeOverRAt_smoothedMin_max_leafOverR_cylinderCurve_of_eq_smoothedMax`
(`CylinderLeaves/ConvexCrossing.lean`), whose case analysis the proof follows.

The slope bound `14 / 15` of `ψ u` on `(rₐ, 3 δ]` comes from the clause `15 / 14` of the data by
`inv_le_deriv_of_deriv_leafOverR_le` (`CylinderLeaves/OverR.lean`), and the bound
`R / 8 + r₀ + δ` on the leaf over `R` by `leafOverR_le_of_cylinderLeafData`
(`CylinderLeaves/DataSigns.lean`).

* `SymplecticGeometry.smoothedMin_max_leafOverR_eq_sqrt_of_mem_Icc` and
  `SymplecticGeometry.smoothedMin_max_leafOverR_eq_sqrt_of_eq`: the standard clause for one leaf
  in the two crossing cases, from facts about `ψ u` alone.
* `SymplecticGeometry.smoothedMin_max_leafOverR_eq_sqrt_of_eq_smoothedMax`: the standard clause
  for one leaf, by the case split on `ψ u rₐ - a ≤ R_T + w_R`.
* `SymplecticGeometry.smoothedMin_max_leafOverR_eq_sqrt_of_cylinderLeafData`: the standard clause
  for `u ∈ [u_T, u₂)`, from the data.
* `SymplecticGeometry.smoothedMin_max_leafOverR_eq_sqrt_of_cylinderLeafData_of_mem_Ioo`: the
  standard clause for every `u ∈ (u₀ + η, u₂)`, from the data, by joining the previous result
  with the one for the hand-over leaves `u ∈ (u₀ + η, u_T]`,
  `SymplecticGeometry.smoothedMin_max_leafOverR_eq_sqrt_of_cylinderLeafData_of_mem_Ioc`
  (`CylinderLeaves/UpperLeaves.lean`).

The construction follows the surrounding foliation of Cieliebak and Eliashberg, §4.5–4.6, but
the book has no counterpart of this step.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.5 and §4.6.
-/

public section

open Real Set Filter Topology
open scoped ContDiff

namespace SymplecticGeometry

/-! ### The standard clause for one leaf -/

section OneLeaf

variable {ψ : ℝ → ℝ → ℝ} {δ rₐ u₃' u r₀ a w_R w_Q w γ R : ℝ} {c V Q P S R_p R_s : ℝ → ℝ}

/-- **The standard clause for one leaf, first case.** Let the widths, `r₀`, `a`, `P`, `S`, `Q`,
`V u`, `c u` and the radii `R_p u ∈ [40 (r₀ + 2 δ), 40 (r₀ + 2 δ) + 2 w_R]` and
`R_s u ≥ 48 (r₀ + 2 δ)` be as in `smoothedMin_cylinderCurve_eq_of_le_apply_of_mem_Icc`, with `P`
nondecreasing, `P a ≤ 7 δ / 8`, `w_Q ≤ w / 1000`, `w ≤ δ / 16` and `c u ≤ δ / 32`. Let the leaf
`ψ u` be as in `exists_lt_apply_eq_leafOverR_of_apply_lt`, `C¹` above `rₐ`, with `δ ≤ rₐ < γ`
and `ψ u rₐ ≤ R_p u + a`, and standard from `γ` on, where `8 r₀ < γ` and `104 δ < γ`. Past
`ψ u rₐ`, let the leaf over `R`, `ψ̂ u = leafOverR ψ δ rₐ u₃' u`, be at most `R / 8 + r₀ + δ` and
of slope below `1.55`. If `γ ≤ ρ u R` or `64 γ ^ 2 + u ≤ R ^ 2`, at a height `R ≥ 0`, then the
leaf `ρ u R = smoothedMin w (max δ (ψ̂ u R)) (q u R)` is `√(R ^ 2 - u) / 8`. -/
theorem smoothedMin_max_leafOverR_eq_sqrt_of_mem_Icc
    (hw_Q : 0 < w_Q) (hw_Qw : w_Q ≤ w / 1000) (hwδ : w ≤ δ / 16) (hr₀ : 0 ≤ r₀) (ha₀ : 0 ≤ a)
    (ha : a ≤ δ) (hw_R : w_R ≤ δ / 100)
    (hR_p : R_p u ∈ Icc (40 * (r₀ + 2 * δ)) (40 * (r₀ + 2 * δ) + 2 * w_R))
    (hP : Differentiable ℝ P) (hPm : Monotone P) (hP0 : EqOn P 0 (Iic 0))
    (hdP : Monotone (deriv P)) (hdPa : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a))
    (hPa : P a ≤ 7 * δ / 8)
    (hS : EqOn S 0 (Iic 0)) (hSd : Differentiable ℝ S) (hS0 : ∀ x, 0 ≤ deriv S x)
    (hQ : ∀ x, (x - 3 * (8 * (r₀ + 2 * δ))) / 2 ≤ Q x) (hQ0 : ∀ x, 0 ≤ Q x)
    (hRs : 48 * (r₀ + 2 * δ) ≤ R_s u) (hV : V u = 0) (hc : 0 ≤ c u) (hcδ : c u ≤ δ / 32)
    (hδ : δ ≤ rₐ) (hconv : ∀ r', (if u ≤ u₃' then δ else rₐ) < r' → IsConvexShapeAt (ψ u) r')
    (hψc : ContinuousWithinAt (ψ u) (Ici rₐ) rₐ) (htop : Tendsto (ψ u) atTop atTop)
    (hs : ∀ r, rₐ < r → ContDiffAt ℝ 1 (ψ u) r)
    (hstd : ∀ r, γ ≤ r → ψ u r = √(64 * r ^ 2 + u)) (hγr₀ : 8 * r₀ < γ) (hγδ : 104 * δ < γ)
    (hrγ : rₐ < γ) (hR_a : ψ u rₐ ≤ R_p u + a)
    (hle : ∀ R, ψ u rₐ < R → leafOverR ψ δ rₐ u₃' u R ≤ R / 8 + r₀ + δ)
    (hd : ∀ R, ψ u rₐ < R → deriv (leafOverR ψ δ rₐ u₃' u) R < 1.55) (hR : 0 ≤ R)
    (h : γ ≤ smoothedMin w (max δ (leafOverR ψ δ rₐ u₃' u R))
        (cylinderCurve w_Q c V Q (cylinderProfile P S R_p R_s) u R) ∨
      64 * γ ^ 2 + u ≤ R ^ 2) :
    smoothedMin w (max δ (leafOverR ψ δ rₐ u₃' u R))
      (cylinderCurve w_Q c V Q (cylinderProfile P S R_p R_s) u R) =
        √(R ^ 2 - u) / 8 := by
  rw [cylinderProfile_def] at h ⊢
  have hw : 0 < w := by linarith
  have hκ : (if u ≤ u₃' then δ else rₐ) ≤ rₐ := ite_le_of_le hδ
  have hconv' := forall_isConvexShapeAt_of_ite hδ hconv
  have hcont := IsConvexShapeAt.continuousOn_Ici hconv' hψc
  have hdiff : ∀ R', ψ u rₐ < R' →
      DifferentiableAt ℝ (fun R' ↦ max δ (leafOverR ψ δ rₐ u₃' u R')) R' := fun R' h ↦
    (contDiffAt_max_leafOverR_right_of_apply_lt one_ne_zero hδ hconv hψc htop hs
      h).differentiableAt one_ne_zero
  have hgR : ∀ R', ψ u rₐ < R' → 0 ≤ R' → max δ (leafOverR ψ δ rₐ u₃' u R') ≤ R' / 8 + r₀ + δ :=
    fun R' h h' ↦ max_le (by linarith) (hle R' h)
  refine smoothedMin_max_leafOverR_eq_sqrt_of_or hw_Q hw_Qw hwδ hPm hS hPa hcδ (by linarith) hR_a
    (by linarith [hR_p.2]) hδ hcont hconv hrγ hstd hR (fun hsq ↦ ?_) h
  -- At the standard heights, the clamped leaf over `R` is the leaf over `R`, past `ψ u rₐ`.
  have hRa := apply_lt_of_sq_le hcont hconv' hrγ (hstd γ le_rfl) hR hsq
  have hγR := le_leafOverR_of_sq_le hconv (hκ.trans_lt hrγ) hstd hR hsq
  rw [← max_eq_right (show δ ≤ leafOverR ψ δ rₐ u₃' u R by linarith)]
  have hX : R_p u + a < (7 / 4 * (R_p u + a) + r₀ + 2 * δ) / (7 / 4 - 1 / 8) := by
    rw [lt_div_iff₀ (by norm_num)]
    linarith [hR_p.1]
  exact smoothedMin_cylinderCurve_eq_of_le_apply_of_mem_Icc hw_Q hr₀ ha₀ ha hw_R hR_p hP hP0
    hdP hdPa hS hSd hS0 hQ hQ0 hRs hV hc hw (by linarith) (by linarith)
    (fun R' h ↦ (hdiff R' (by linarith [mem_Ici.1 h])).continuousAt.continuousWithinAt)
    (fun R' h ↦ (hdiff R' (by linarith [mem_Ioi.1 h])).differentiableWithinAt)
    (fun R' h ↦ by
      rw [deriv_max_leafOverR_of_apply_lt hδ hconv hψc htop hs (by linarith)]
      linarith [hd R' (by linarith)])
    (fun R' h ↦ hgR R' (by linarith) (by linarith [hR_p.1])) (hgR R hRa hR) hγr₀ hγδ
    (hγR.trans (le_max_right _ _))

/-- **The standard clause for one leaf, second case.** Let the widths, `r₀`, `a`, `P`, `S`, `Q`,
`V u`, `c u` and the radii `R_p u ≥ 40 (r₀ + 2 δ)` and `R_s u ≥ R_p u + a + 6 δ / 5` be as in
`smoothedMin_cylinderCurve_eq_of_le_apply_of_le`, with `P` nondecreasing, `P a ≤ 7 δ / 8`,
`w_Q ≤ w / 1000` and `c u ≤ δ / 32`. Let the leaf `ψ u` be as in
`exists_lt_apply_eq_leafOverR_of_apply_lt`, `C¹` above `rₐ`, with `δ ≤ rₐ ≤ 5 δ / 4` and
`R_p u + a = ψ u rₐ`, and standard from `γ` on, where `3 δ < γ`. Past `ψ u rₐ`, let the leaf over
`R`, `ψ̂ u = leafOverR ψ δ rₐ u₃' u`, be at most `R / 8 + r₀ + δ`, of slope at most `15 / 14` up
to `ψ u (3 δ)` and at most `M₀` from there on; and let either its slope be below `1.55` past
`ψ u rₐ`, or `R_s u ≤ R_p u + a + 6 δ / 5`. If `γ ≤ ρ u R` or `64 γ ^ 2 + u ≤ R ^ 2`, at a height
`R ≥ 0`, then the leaf `ρ u R = smoothedMin w (max δ (ψ̂ u R)) (q u R)` is `√(R ^ 2 - u) / 8`. -/
theorem smoothedMin_max_leafOverR_eq_sqrt_of_eq {M₀ : ℝ}
    (hw_Q : 0 < w_Q) (hw_Qw : w_Q ≤ w / 1000) (hwδ : w ≤ δ / 16) (hr₀ : 0 ≤ r₀) (ha₀ : 0 ≤ a)
    (ha : a ≤ δ) (hR_p : 40 * (r₀ + 2 * δ) ≤ R_p u)
    (hP : Differentiable ℝ P) (hPm : Monotone P) (hP0 : EqOn P 0 (Iic 0))
    (hdP : Monotone (deriv P)) (hdPa : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a))
    (hPa : P a ≤ 7 * δ / 8) (hPa' : 3 * δ / 5 ≤ P a)
    (hS : EqOn S 0 (Iic 0)) (hSd : Differentiable ℝ S) (hS0 : ∀ x, 0 ≤ deriv S x)
    (hS' : ∀ x, δ / 5 ≤ x → M₀ - 7 / 4 ≤ deriv S x)
    (hQ : ∀ x, (x - 3 * (8 * (r₀ + 2 * δ))) / 2 ≤ Q x) (hQ0 : ∀ x, 0 ≤ Q x)
    (hRs : R_p u + a + 6 * δ / 5 ≤ R_s u) (hV : V u = 0) (hc : 0 ≤ c u) (hcδ : c u ≤ δ / 32)
    (hδ : δ ≤ rₐ) (hrₐ : rₐ ≤ 5 * δ / 4)
    (hconv : ∀ r', (if u ≤ u₃' then δ else rₐ) < r' → IsConvexShapeAt (ψ u) r')
    (hψc : ContinuousWithinAt (ψ u) (Ici rₐ) rₐ) (htop : Tendsto (ψ u) atTop atTop)
    (hs : ∀ r, rₐ < r → ContDiffAt ℝ 1 (ψ u) r)
    (hstd : ∀ r, γ ≤ r → ψ u r = √(64 * r ^ 2 + u)) (hγδ : 3 * δ < γ)
    (hR_a : R_p u + a = ψ u rₐ)
    (hle : ∀ R, ψ u rₐ < R → leafOverR ψ δ rₐ u₃' u R ≤ R / 8 + r₀ + δ)
    (hd : ∀ R, ψ u rₐ < R → R ≤ ψ u (3 * δ) → deriv (leafOverR ψ δ rₐ u₃' u) R ≤ 15 / 14)
    (hM₀ : ∀ R, ψ u (3 * δ) ≤ R → deriv (leafOverR ψ δ rₐ u₃' u) R ≤ M₀)
    (hlow : (∀ R, ψ u rₐ < R → deriv (leafOverR ψ δ rₐ u₃' u) R < 1.55) ∨
      R_s u ≤ R_p u + a + 6 * δ / 5) (hR : 0 ≤ R)
    (h : γ ≤ smoothedMin w (max δ (leafOverR ψ δ rₐ u₃' u R))
        (cylinderCurve w_Q c V Q (cylinderProfile P S R_p R_s) u R) ∨
      64 * γ ^ 2 + u ≤ R ^ 2) :
    smoothedMin w (max δ (leafOverR ψ δ rₐ u₃' u R))
      (cylinderCurve w_Q c V Q (cylinderProfile P S R_p R_s) u R) =
        √(R ^ 2 - u) / 8 := by
  rw [cylinderProfile_def] at h ⊢
  have hw : 0 < w := by linarith
  have hr₃ : rₐ < 3 * δ := by linarith
  have hrγ : rₐ < γ := by linarith
  have hκ : (if u ≤ u₃' then δ else rₐ) ≤ rₐ := ite_le_of_le hδ
  have hconv' := forall_isConvexShapeAt_of_ite hδ hconv
  have hcont := IsConvexShapeAt.continuousOn_Ici hconv' hψc
  -- The slope of `ψ u` is at least `14 / 15` on `(rₐ, 3 δ]`.
  have hd₁ : ∀ r ∈ Ioo rₐ (3 * δ), 14 / 15 ≤ deriv (ψ u) r := fun r hr ↦ by
    have := inv_le_deriv_of_deriv_leafOverR_le hδ hconv hψc htop hs hd ⟨hr.1, hr.2.le⟩
    norm_num at this
    exact this
  -- So `ψ u (3 δ) ≥ ψ u rₐ + 49 δ / 30`.
  have h₃ := add_mul_sub_le_apply_of_le hr₃ hconv' (hcont.mono Icc_subset_Ici_self) hd₁ le_rfl
  -- Past `ψ u rₐ`, the clamped leaf over `R` has the slope of `ψ̂ u`, and is differentiable.
  have hderiv : ∀ R', ψ u rₐ < R' → deriv (fun R' ↦ max δ (leafOverR ψ δ rₐ u₃' u R')) R' =
      deriv (leafOverR ψ δ rₐ u₃' u) R' := fun R' h ↦
    deriv_max_leafOverR_of_apply_lt hδ hconv hψc htop hs h
  have hdiff : ∀ R', ψ u rₐ < R' →
      DifferentiableAt ℝ (fun R' ↦ max δ (leafOverR ψ δ rₐ u₃' u R')) R' := fun R' h ↦
    (contDiffAt_max_leafOverR_right_of_apply_lt one_ne_zero hδ hconv hψc htop hs
      h).differentiableAt one_ne_zero
  have hgR : ∀ R', ψ u rₐ < R' → max δ (leafOverR ψ δ rₐ u₃' u R') ≤ R' / 8 + r₀ + δ :=
    fun R' h ↦ max_le (by linarith) (hle R' h)
  -- Up to `ψ u rₐ + 23 δ / 20`, the clamped leaf over `R` is at most `rₐ + 15 / 14 (R - ψ u rₐ)`.
  have hlin : ∀ R', ψ u rₐ < R' → R' ≤ ψ u rₐ + 23 * δ / 20 →
      max δ (leafOverR ψ δ rₐ u₃' u R') ≤ rₐ + (R' - ψ u rₐ) / (14 / 15) := fun R' h h' ↦ by
    obtain ⟨hr, -, hle⟩ := leafOverR_mem_Ioc_and_le_add_div hδ (by norm_num) hconv
      (hcont.mono Icc_subset_Ici_self) hd₁
      ⟨h, (by linarith : R' ≤ ψ u rₐ + 14 / 15 * (3 * δ - rₐ))⟩
    rwa [max_eq_right (hδ.trans hr.1.le)]
  refine smoothedMin_max_leafOverR_eq_sqrt_of_or hw_Q hw_Qw hwδ hPm hS hPa hcδ (by linarith)
    hR_a.ge (by linarith) hδ hcont hconv hrγ hstd hR (fun hsq ↦ ?_) h
  -- At the standard heights, the clamped leaf over `R` is the leaf over `R`, past `ψ u rₐ`.
  have hRa := apply_lt_of_sq_le hcont hconv' hrγ (hstd γ le_rfl) hR hsq
  have hγR := le_leafOverR_of_sq_le hconv (hκ.trans_lt hrγ) hstd hR hsq
  rw [← max_eq_right (show δ ≤ leafOverR ψ δ rₐ u₃' u R by linarith)]
  refine smoothedMin_cylinderCurve_eq_of_le_apply_of_le (R₃ := max (ψ u (3 * δ))
    (R_s u + δ / 5)) hw_Q hr₀ ha₀ ha hR_p hP hP0 hdP hdPa hS hSd hS0 hS' hQ hQ0 hRs hV hc hPa' hw
    (by linarith) hwδ (le_max_right _ _)
    (fun R' h ↦ (hdiff R' (by linarith [mem_Ici.1 h])).continuousAt.continuousWithinAt)
    (fun R' h ↦ (hdiff R' (by linarith [mem_Ioi.1 h])).differentiableWithinAt)
    (fun R' h ↦ ?_) (fun R' h h' ↦ ?_) ?_
    (fun R' h ↦ hgR R' (by linarith))
    (fun R' h ↦ ?_) (by linarith) (by linarith) (hγR.trans (le_max_right _ _))
  · -- Up to `R₃`, the slope is at most `7 / 4`.
    rw [hderiv R' (by linarith [h.1])]
    rcases hlow with hlow | hlow
    · linarith [hlow R' (by linarith [h.1])]
    · have : R' ≤ ψ u (3 * δ) := h.2.le.trans (max_le le_rfl (by linarith))
      linarith [hd R' (by linarith [h.1]) this]
  · -- From `R₃ ≥ ψ u (3 δ)` on, the slope is at most `M₀`.
    rw [hderiv R' (by linarith)]
    exact hM₀ R' ((le_max_left _ _).trans h')
  · -- At `ψ u rₐ + 23 δ / 20`, the clamped leaf over `R` is at most `rₐ + 15 / 14 (23 δ / 20)`.
    have := hlin (R_p u + a + 23 * δ / 20) (by linarith) (by linarith)
    rw [hR_a] at this ⊢
    linarith
  · -- Up to `ψ u rₐ + 23 δ / 20`, the clamped leaf over `R` is at most `3 δ`.
    have := hlin R' (by linarith [h.1]) (by linarith [h.2])
    linarith [h.2]

/-- **The standard clause for one leaf `u ≥ u_T`.** Let `0 < w_R ≤ δ / 100`, `100 ≤ N`, and let
the radii of the profile be `R_p u = smoothedMax w_R (40 (r₀ + 2 δ)) (ψ u rₐ - a)` and
`R_s u = smoothedMax w_R (48 (r₀ + 2 δ)) (R_p u + a + 6 δ / 5)`. Let the widths, `r₀`, `a`, `P`,
`S`, `Q`, `V u` and `c u` be as in `smoothedMin_cylinderCurve_eq_of_le_apply_of_le`, with
`P` nondecreasing, `w_Q ≤ w / 1000` and `c u ≤ δ / 32`. Let the leaf `ψ u` be as in
`exists_lt_apply_eq_leafOverR_of_apply_lt`, `C¹` above `rₐ`, with `δ ≤ rₐ ≤ 5 δ / 4`, and
standard from `γ` on, where `8 r₀ < γ` and `104 δ < γ`. Past `ψ u rₐ`, let the leaf over `R`,
`ψ̂ u = leafOverR ψ δ rₐ u₃' u`, be at most `R / 8 + r₀ + δ`, of slope at most `15 / 14` up to
`ψ u (3 δ)` and at most `M₀` from there on; and let either its slope be below `1.55` past
`ψ u rₐ`, or `N (r₀ + δ) - 2 δ ≤ ψ u rₐ`. If `γ ≤ ρ u R` or `64 γ ^ 2 + u ≤ R ^ 2`, at a height
`R ≥ 0`, then the leaf `ρ u R = smoothedMin w (max δ (ψ̂ u R)) (q u R)` is `√(R ^ 2 - u) / 8`.

If `ψ u rₐ - a ≤ 40 (r₀ + 2 δ) + w_R`, this is the first case,
`smoothedMin_max_leafOverR_eq_sqrt_of_mem_Icc`, where the second alternative fails
(`lt_mul_add_sub_of_sub_le_add`); otherwise `R_p u + a = ψ u rₐ`, in the second alternative
`R_s u = R_p u + a + 6 δ / 5` (`smoothedMax_eq_add_add_div`), and this is the second case,
`smoothedMin_max_leafOverR_eq_sqrt_of_eq`. -/
theorem smoothedMin_max_leafOverR_eq_sqrt_of_eq_smoothedMax {M₀ N : ℝ}
    (hw_Q : 0 < w_Q) (hw_Qw : w_Q ≤ w / 1000) (hwδ : w ≤ δ / 16) (hr₀ : 0 ≤ r₀) (ha₀ : 0 ≤ a)
    (ha : a ≤ δ) (hw_R₀ : 0 < w_R) (hw_R : w_R ≤ δ / 100) (hN : 100 ≤ N)
    (hR_p : R_p u = smoothedMax w_R (40 * (r₀ + 2 * δ)) (ψ u rₐ - a))
    (hRs : R_s u = smoothedMax w_R (48 * (r₀ + 2 * δ)) (R_p u + a + 6 * δ / 5))
    (hP : Differentiable ℝ P) (hPm : Monotone P) (hP0 : EqOn P 0 (Iic 0))
    (hdP : Monotone (deriv P)) (hdPa : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a))
    (hPa : P a ≤ 7 * δ / 8) (hPa' : 3 * δ / 5 ≤ P a)
    (hS : EqOn S 0 (Iic 0)) (hSd : Differentiable ℝ S) (hS0 : ∀ x, 0 ≤ deriv S x)
    (hS' : ∀ x, δ / 5 ≤ x → M₀ - 7 / 4 ≤ deriv S x)
    (hQ : ∀ x, (x - 3 * (8 * (r₀ + 2 * δ))) / 2 ≤ Q x) (hQ0 : ∀ x, 0 ≤ Q x)
    (hV : V u = 0) (hc : 0 ≤ c u) (hcδ : c u ≤ δ / 32)
    (hδ : δ ≤ rₐ) (hrₐ : rₐ ≤ 5 * δ / 4)
    (hconv : ∀ r', (if u ≤ u₃' then δ else rₐ) < r' → IsConvexShapeAt (ψ u) r')
    (hψc : ContinuousWithinAt (ψ u) (Ici rₐ) rₐ) (htop : Tendsto (ψ u) atTop atTop)
    (hs : ∀ r, rₐ < r → ContDiffAt ℝ 1 (ψ u) r)
    (hstd : ∀ r, γ ≤ r → ψ u r = √(64 * r ^ 2 + u)) (hγr₀ : 8 * r₀ < γ) (hγδ : 104 * δ < γ)
    (hle : ∀ R, ψ u rₐ < R → leafOverR ψ δ rₐ u₃' u R ≤ R / 8 + r₀ + δ)
    (hd : ∀ R, ψ u rₐ < R → R ≤ ψ u (3 * δ) → deriv (leafOverR ψ δ rₐ u₃' u) R ≤ 15 / 14)
    (hM₀ : ∀ R, ψ u (3 * δ) ≤ R → deriv (leafOverR ψ δ rₐ u₃' u) R ≤ M₀)
    (hB : (∀ R, ψ u rₐ < R → deriv (leafOverR ψ δ rₐ u₃' u) R < 1.55) ∨
      N * (r₀ + δ) - 2 * δ ≤ ψ u rₐ) (hR : 0 ≤ R)
    (h : γ ≤ smoothedMin w (max δ (leafOverR ψ δ rₐ u₃' u R))
        (cylinderCurve w_Q c V Q (cylinderProfile P S R_p R_s) u R) ∨
      64 * γ ^ 2 + u ≤ R ^ 2) :
    smoothedMin w (max δ (leafOverR ψ δ rₐ u₃' u R))
      (cylinderCurve w_Q c V Q (cylinderProfile P S R_p R_s) u R) =
        √(R ^ 2 - u) / 8 := by
  have hδ₀ : 0 < δ := by linarith
  have hR_a : ψ u rₐ ≤ R_p u + a := by
    rw [hR_p]
    linarith [le_smoothedMax_right hw_R₀ (40 * (r₀ + 2 * δ)) (ψ u rₐ - a)]
  rcases le_or_gt (ψ u rₐ - a) (40 * (r₀ + 2 * δ) + w_R) with hc₁ | hc₂
  · have hIcc := smoothedMax_mem_Icc_of_sub_le_add hw_R₀ hc₁
    rw [← hR_p] at hIcc
    exact smoothedMin_max_leafOverR_eq_sqrt_of_mem_Icc hw_Q hw_Qw hwδ hr₀ ha₀ ha hw_R hIcc hP hPm
      hP0 hdP hdPa hPa hS hSd hS0 hQ hQ0 (hRs ▸ le_smoothedMax_left hw_R₀ _ _) hV hc hcδ hδ hconv
      hψc htop hs hstd hγr₀ hγδ (by linarith) hR_a hle
      (hB.resolve_right (lt_mul_add_sub_of_sub_le_add hr₀ hδ₀ ha hw_R hN hc₁).not_ge) hR h
  · have hX : R_p u + a = ψ u rₐ := by
      rw [hR_p, smoothedMax_eq_right hw_R₀ hc₂.le]
      ring
    exact smoothedMin_max_leafOverR_eq_sqrt_of_eq hw_Q hw_Qw hwδ hr₀ ha₀ ha
      (hR_p ▸ le_smoothedMax_left hw_R₀ _ _) hP hPm hP0 hdP hdPa hPa hPa' hS hSd hS0 hS' hQ hQ0
      (hRs ▸ le_smoothedMax_right hw_R₀ _ _) hV hc hcδ hδ hrₐ hconv hψc htop hs hstd
      (by linarith) hX hle hd hM₀
      (hB.imp_right fun h' ↦ le_of_eq (by
        rw [hRs, smoothedMax_eq_add_add_div hr₀ hw_R₀ hw_R hN (by rw [hX]; exact h')])) hR h

end OneLeaf

/-! ### The standard clause from the data -/

variable {χ ψ : ℝ → ℝ → ℝ} {δ γ r₀ u₃' u₂ v : ℝ}
variable {u₃ uB ε M₀ η w w_Q w_R u_V u_T a R_q C_L R_T u R : ℝ} {Q P S R₀ c V : ℝ → ℝ}

/-- **The standard clause of the cylinder leaves `u ≥ u_T`, from the data.** Let `u₀ = -64 δ²`
and `rₐ = 5 δ / 4`, let the data satisfy the clauses of `eventually_exists_cylinderLeafData`
that are hypotheses here, with `u₀ ≤ u₃' ≤ v`, `u₃' ≤ 1`, and let `104 δ < γ`. For
`u_T ≤ u < u₂` and every height `R ≥ 0`, write `ρ u R` for
`smoothedMin w (max δ (leafOverR ψ δ rₐ u₃' u R)) (q u R)`, with
`q = cylinderCurve w_Q c V Q P_u`, `P_u R = P (R - R_p u) + S (R - R_s u)`,
`R_p u = smoothedMax w_R (R₀ u) (ψ u rₐ - a)` and
`R_s u = smoothedMax w_R C_L (R_p u + a + 6 δ / 5)`. If `γ ≤ ρ u R` or
`64 γ ^ 2 + u ≤ R ^ 2`, then `ρ u R = √(R ^ 2 - u) / 8`. -/
theorem smoothedMin_max_leafOverR_eq_sqrt_of_cylinderLeafData (hδ : 0 < δ)
    (hγδ : 104 * δ < γ)
    (hχ : ∀ ℓ ∈ Icc (-8 * δ) 1, ∀ r, δ < r → IsConvexShapeAt (χ ℓ) r)
    (hχ₀ : ∀ r, χ (-8 * δ) r = √(64 * r ^ 2 - 64 * δ ^ 2)) (hr₀ : r₀ < γ / 8)
    (hr₀δ : 3 * δ ≤ r₀) (hu₀₃' : -64 * δ ^ 2 ≤ u₃') (hu₃' : u₃' ≤ 1) (hu₃'v : u₃' ≤ v)
    (hvstd : ∀ u ∈ Icc (-64 * δ ^ 2) v, ∀ r, r₀ ≤ r → gluedLeafFamily χ u r = √(64 * r ^ 2 + u))
    (hψ₂ : ContDiffOn ℝ ∞ (Function.uncurry ψ) (Icc (-64 * δ ^ 2) u₂ ×ˢ Ici (5 * δ / 4)))
    (hψ₃ : ∀ x ∈ Icc (-64 * δ ^ 2) u₂ ×ˢ Ici (5 * δ / 4), 0 < deriv (fun u' ↦ ψ u' x.2) x.1)
    (hψ₅ : ∀ x ∈ Icc (-64 * δ ^ 2) u₂ ×ˢ Ioi (5 * δ / 4), IsConvexShapeAt (ψ x.1) x.2)
    (hψ₆ : ∀ u, -64 * δ ^ 2 ≤ u → ∀ r, γ ≤ r → ψ u r = √(64 * r ^ 2 + u))
    (hkeep : ∀ u ≤ u₃', ψ u = gluedLeafFamily χ u)
    (hht : ∀ u, uB - ε < u → 100 * (r₀ + δ) - 2 * δ ≤ ψ u (5 * δ / 4))
    (hM₁ : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, ψ u (3 * δ) ≤ R →
      deriv (leafOverR ψ δ (5 * δ / 4) u₃' u) R ≤ M₀)
    (hM₂ : ∀ u ∈ Ioo (-64 * δ ^ 2) u₂, ∀ R, ψ u (5 * δ / 4) < R → R ≤ ψ u (3 * δ) →
      deriv (leafOverR ψ δ (5 * δ / 4) u₃' u) R ≤ 15 / 14)
    (hM₃ : ∀ u ∈ Ioc (-64 * δ ^ 2) (uB - ε), ∀ R, ψ u (5 * δ / 4) < R →
      deriv (leafOverR ψ δ (5 * δ / 4) u₃' u) R < 1.55)
    (hR_q : R_q = 8 * (r₀ + 2 * δ)) (hC_L : C_L = 6 * R_q) (hR_T : R_T = 5 * R_q)
    (hη : 0 < η) (hwδ : w ≤ δ / 16) (hw_Q : 0 < w_Q) (hw_Qw : w_Q ≤ w / 1000) (hw_R : 0 < w_R)
    (hw_Rδ : w_R ≤ δ / 100) (hu_V : -64 * δ ^ 2 + η < u_V) (hu_VT : u_V < u_T)
    (hQ : ∀ x, (x - 3 * R_q) / 2 ≤ Q x) (hQ0 : ∀ x, 0 ≤ Q x)
    (hP : ContDiff ℝ ∞ P) (hP0 : EqOn P 0 (Iic 0)) (hPm : Monotone P) (hdP : Monotone (deriv P))
    (hdPa : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a)) (ha : 0 < a) (haδ : a ≤ δ)
    (hPa' : 3 * δ / 5 ≤ P a) (hPa : P a ≤ 7 * δ / 8)
    (hS : ContDiff ℝ ∞ S) (hS0 : EqOn S (fun _ ↦ 0) (Iic 0))
    (hdS : EqOn (deriv S) (fun _ ↦ M₀ - 7 / 4) (Ici (δ / 5)))
    (hdSI : ∀ x, deriv S x ∈ Icc 0 (M₀ - 7 / 4))
    (hR₀T : EqOn R₀ (fun _ ↦ R_T) (Ici u_T))
    (hcδ : ∀ u, -64 * δ ^ 2 + η ≤ u → c u ≤ δ / 32) (hcw : ∀ u ≤ u₂, w_Q ≤ c u)
    (hV0 : ∀ u, u_V ≤ u → V u = 0) (hu : u ∈ Ico u_T u₂) (hR : 0 ≤ R)
    (h : γ ≤ smoothedMin w (max δ (leafOverR ψ δ (5 * δ / 4) u₃' u R))
        (cylinderCurve w_Q c V Q (cylinderProfile P S
          (fun u ↦ smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a))
          (fun u ↦ smoothedMax w_R C_L
            (smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a) + a + 6 * δ / 5))) u R) ∨
      64 * γ ^ 2 + u ≤ R ^ 2) :
    smoothedMin w (max δ (leafOverR ψ δ (5 * δ / 4) u₃' u R))
      (cylinderCurve w_Q c V Q (cylinderProfile P S
        (fun u ↦ smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a))
        (fun u ↦ smoothedMax w_R C_L
          (smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a) + a + 6 * δ / 5))) u R) =
      √(R ^ 2 - u) / 8 := by
  subst hR_q hC_L hR_T
  have hu₀ : -64 * δ ^ 2 < u := by linarith [hu.1]
  have huc : u ∈ Icc (-64 * δ ^ 2) u₂ := ⟨hu₀.le, hu.2.le⟩
  have hRT : R₀ u = 40 * (r₀ + 2 * δ) := by
    rw [hR₀T (mem_Ici.2 hu.1)]
    ring
  have hconvU := isConvexShapeAt_of_cylinderLeafData hδ.le hχ hu₃' hψ₅ hkeep
  have hψu := hψ₂.uncurry_left u huc
  refine smoothedMin_max_leafOverR_eq_sqrt_of_eq_smoothedMax (M₀ := M₀) (N := 100)
    (R_p := fun u ↦ smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a))
    (R_s := fun u ↦ smoothedMax w_R (6 * (8 * (r₀ + 2 * δ)))
      (smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a) + a + 6 * δ / 5))
    hw_Q hw_Qw hwδ (by linarith) ha.le haδ hw_R hw_Rδ le_rfl (by simp only [hRT])
    (by ring_nf) (hP.differentiable (by simp)) hPm hP0 hdP hdPa hPa hPa' (fun x hx ↦ hS0 hx)
    (hS.differentiable (by simp)) (fun x ↦ (hdSI x).1) (fun x hx ↦ (hdS (mem_Ici.2 hx)).ge) hQ
    hQ0 (hV0 u (hu_VT.le.trans hu.1)) (hw_Q.le.trans (hcw u hu.2.le)) (hcδ u (by linarith [hu.1]))
    (by linarith) le_rfl (fun r' hr' ↦ hconvU (u, r') ?_)
    ((hψu.continuousOn).continuousWithinAt self_mem_Ici)
    (Real.tendsto_atTop_of_eq_sqrt_mul_sq_add (by norm_num) (hψ₆ u hu₀.le))
    (fun r hr ↦ (hψu.contDiffAt (Ici_mem_nhds hr)).of_le (by simp)) (hψ₆ u hu₀.le)
    (by linarith) hγδ
    (fun R' hR' ↦ leafOverR_le_of_cylinderLeafData hδ hχ hχ₀ hr₀δ hu₀₃' hu₃' hu₃'v hvstd hψ₂ hψ₃
      hψ₅ hkeep ⟨hu₀, hu.2⟩ hR')
    (hM₂ u ⟨hu₀, hu.2⟩) (hM₁ u huc) ?_ hR h
  · split_ifs at hr' with h'
    exacts [Or.inl ⟨⟨hu₀, h'⟩, hr'⟩, Or.inr ⟨⟨hu₀, hu.2⟩, hr'⟩]
  · rcases le_or_gt u (uB - ε) with h' | h'
    exacts [Or.inl (hM₃ u ⟨hu₀, h'⟩), Or.inr (hht u h')]

/-- **The standard clause of the cylinder leaves past `u₀ + η`, from the data.** Let
`u₀ = -64 δ²` and `rₐ = 5 δ / 4`, let the data satisfy the clauses of
`eventually_exists_cylinderLeafData` that are hypotheses here, with `u_T ≤ u₃' ≤ v` and
`u₃' ≤ 1`, and let `104 δ < γ`. For `u₀ + η < u < u₂` and every height `R ≥ 0`, write `ρ u R`
for `smoothedMin w (max δ (leafOverR ψ δ rₐ u₃' u R)) (q u R)`, with
`q = cylinderCurve w_Q c V Q P_u`, `P_u R = P (R - R_p u) + S (R - R_s u)`,
`R_p u = smoothedMax w_R (R₀ u) (ψ u rₐ - a)` and
`R_s u = smoothedMax w_R C_L (R_p u + a + 6 δ / 5)`. If `γ ≤ ρ u R` or
`64 γ ^ 2 + u ≤ R ^ 2`, then `ρ u R = √(R ^ 2 - u) / 8`.

The leaves `u ≤ u_T` are those of
`smoothedMin_max_leafOverR_eq_sqrt_of_cylinderLeafData_of_mem_Ioc`, the others those of
`smoothedMin_max_leafOverR_eq_sqrt_of_cylinderLeafData`. -/
theorem smoothedMin_max_leafOverR_eq_sqrt_of_cylinderLeafData_of_mem_Ioo (hδ : 0 < δ)
    (hγδ : 104 * δ < γ)
    (hχ₃ : ∀ ℓ ∈ Icc (-8 * δ) 1, ContinuousOn (χ ℓ) (Ici δ))
    (hχ : ∀ ℓ ∈ Icc (-8 * δ) 1, ∀ r, δ < r → IsConvexShapeAt (χ ℓ) r)
    (hχ₀ : ∀ r, χ (-8 * δ) r = √(64 * r ^ 2 - 64 * δ ^ 2)) (hr₀ : r₀ ∈ Ioo δ (γ / 8))
    (hr₀δ : 3 * δ ≤ r₀) (hu₃' : u₃' ≤ 1) (hu₃'v : u₃' ≤ v)
    (hvstd : ∀ u ∈ Icc (-64 * δ ^ 2) v, ∀ r, r₀ ≤ r → gluedLeafFamily χ u r = √(64 * r ^ 2 + u))
    (hψ₂ : ContDiffOn ℝ ∞ (Function.uncurry ψ) (Icc (-64 * δ ^ 2) u₂ ×ˢ Ici (5 * δ / 4)))
    (hψ₃ : ∀ x ∈ Icc (-64 * δ ^ 2) u₂ ×ˢ Ici (5 * δ / 4), 0 < deriv (fun u' ↦ ψ u' x.2) x.1)
    (hψ₅ : ∀ x ∈ Icc (-64 * δ ^ 2) u₂ ×ˢ Ioi (5 * δ / 4), IsConvexShapeAt (ψ x.1) x.2)
    (hψ₆ : ∀ u, -64 * δ ^ 2 ≤ u → ∀ r, γ ≤ r → ψ u r = √(64 * r ^ 2 + u))
    (hkeep : ∀ u ≤ u₃', ψ u = gluedLeafFamily χ u)
    (hht : ∀ u, uB - ε < u → 100 * (r₀ + δ) - 2 * δ ≤ ψ u (5 * δ / 4))
    (hM₁ : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, ψ u (3 * δ) ≤ R →
      deriv (leafOverR ψ δ (5 * δ / 4) u₃' u) R ≤ M₀)
    (hM₂ : ∀ u ∈ Ioo (-64 * δ ^ 2) u₂, ∀ R, ψ u (5 * δ / 4) < R → R ≤ ψ u (3 * δ) →
      deriv (leafOverR ψ δ (5 * δ / 4) u₃' u) R ≤ 15 / 14)
    (hM₃ : ∀ u ∈ Ioc (-64 * δ ^ 2) (uB - ε), ∀ R, ψ u (5 * δ / 4) < R →
      deriv (leafOverR ψ δ (5 * δ / 4) u₃' u) R < 1.55)
    (hR_q : R_q = 8 * (r₀ + 2 * δ)) (hC_L : C_L = 6 * R_q) (hR_T : R_T = 5 * R_q)
    (hη : 0 < η) (hwδ : w ≤ δ / 16) (hw_Q : 0 < w_Q) (hw_Qw : w_Q ≤ w / 1000)
    (hw_Qδ : w_Q ≤ δ / 1000) (hw_R : 0 < w_R) (hw_Rδ : w_R ≤ δ / 100)
    (hu_V : -64 * δ ^ 2 + η < u_V) (hu_VT : u_V < u_T) (hu_T : u_T ≤ u₃')
    (hQ : ∀ x, (x - 3 * R_q) / 2 ≤ Q x) (hQ0 : ∀ x, 0 ≤ Q x)
    (hP : ContDiff ℝ ∞ P) (hP0 : EqOn P 0 (Iic 0)) (hPm : Monotone P)
    (hdP : Monotone (deriv P)) (hdPa : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a)) (ha : 0 < a)
    (haδ : a ≤ δ) (hPa' : 3 * δ / 5 ≤ P a) (hPa : P a ≤ 7 * δ / 8)
    (hS : ContDiff ℝ ∞ S) (hS0 : EqOn S (fun _ ↦ 0) (Iic 0))
    (hdS : EqOn (deriv S) (fun _ ↦ M₀ - 7 / 4) (Ici (δ / 5)))
    (hdSI : ∀ x, deriv S x ∈ Icc 0 (M₀ - 7 / 4)) (hS₀ : ∀ x, 0 ≤ S x)
    (hR₀T : EqOn R₀ (fun _ ↦ R_T) (Ici u_T)) (hR₀I : ∀ u, R₀ u ∈ Icc R_q R_T)
    (hR₀eq : EqOn (fun u ↦ smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) R₀
      (Icc (-64 * δ ^ 2) u_T))
    (hcδ : ∀ u, -64 * δ ^ 2 + η ≤ u → c u ≤ δ / 32) (hcw : ∀ u ≤ u₂, w_Q ≤ c u)
    (hVI : ∀ u, V u ∈ Icc 0 (2 * w_Q + δ / 160)) (hV0 : ∀ u, u_V ≤ u → V u = 0)
    (hu : u ∈ Ioo (-64 * δ ^ 2 + η) u₂) (hR : 0 ≤ R)
    (h : γ ≤ smoothedMin w (max δ (leafOverR ψ δ (5 * δ / 4) u₃' u R))
        (cylinderCurve w_Q c V Q (cylinderProfile P S
          (fun u ↦ smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a))
          (fun u ↦ smoothedMax w_R C_L
            (smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a) + a + 6 * δ / 5))) u R) ∨
      64 * γ ^ 2 + u ≤ R ^ 2) :
    smoothedMin w (max δ (leafOverR ψ δ (5 * δ / 4) u₃' u R))
      (cylinderCurve w_Q c V Q (cylinderProfile P S
        (fun u ↦ smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a))
        (fun u ↦ smoothedMax w_R C_L
          (smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a) + a + 6 * δ / 5))) u R) =
      √(R ^ 2 - u) / 8 := by
  have hP₀ : ∀ x, 0 ≤ P x := hPm.le_of_eqOn_Iic hP0
  rcases le_or_gt u u_T with hT | hT
  · rw [cylinderProfile_def] at h ⊢
    exact smoothedMin_max_leafOverR_eq_sqrt_of_cylinderLeafData_of_mem_Ioc
      hδ hχ₃ hχ hr₀ hu₃' hψ₆ hkeep hR_q hR_T hη hwδ hw_Q hw_Qw
      hw_Qδ hw_R hu_T hQ hP hPm hP₀ hdPa ha haδ hPa hS0 hS₀ hR₀I hR₀eq hcδ hcw hVI hγδ
      ⟨hu.1, hT⟩ hu.2.le hR h
  · exact smoothedMin_max_leafOverR_eq_sqrt_of_cylinderLeafData hδ hγδ hχ hχ₀ hr₀.2 hr₀δ
      (by linarith) hu₃' hu₃'v hvstd hψ₂ hψ₃ hψ₅ hψ₆ hkeep hht hM₁ hM₂ hM₃ hR_q hC_L hR_T hη hwδ
      hw_Q hw_Qw hw_R hw_Rδ hu_V hu_VT hQ hQ0 hP hP0 hPm hdP hdPa ha haδ hPa' hPa hS hS0 hdS hdSI
      hR₀T hcδ hcw hV0 ⟨hT.le, hu.2⟩ hR h

end SymplecticGeometry

end
