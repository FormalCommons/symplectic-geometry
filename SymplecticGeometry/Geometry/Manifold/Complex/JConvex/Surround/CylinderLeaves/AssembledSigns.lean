/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.OverR
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Curve
public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.DataSigns
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.LowerLeaves
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Profile
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.StandardLeaves
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Switch

/-!
# The signs of the derivatives of the assembled cylinder leaves

A step of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle.lean`). Write `u₀ = -64 δ²`,
`rₐ = 5 δ / 4` and `m = u₀ + η / 2`, and take the data of `eventually_exists_cylinderLeafData`
(`CylinderLeaves/Data.lean`). The bend radius is `R_p u = R₀ u` for `u ≤ m` and
`R_p u = smoothedMax w_R (R₀ u) (ψ u rₐ - a)` beyond, the radius of the slope step is
`R_s u = smoothedMax w_R C_L (R_p u + a + 6 δ / 5)`, and with the curve
`q = cylinderCurve w_Q c V Q P_u` of the profile `P_u R = P (R - R_p u) + S (R - R_s u)`, the
assembled leaf is

`ρ u R = smoothedMin w (ρ̂ u R) (q u R)`,

where `ρ̂ u R` is the standard leaf `√(R ^ 2 - u) / 8` for `u ≤ u₀ + η` and the clamped leaf over
`R`, `max δ (leafOverR ψ δ rₐ u₃' u R)`, beyond. These radii are smooth and monotone on the
whole line (`contDiff_ite_bendRadius`, `monotone_ite_bendRadius`), and past `m` they are the
radii of the data.

* `SymplecticGeometry.deriv_smoothedMin_ite_cylinderCurve_nonneg_of_cylinderLeafData`:
  `0 ≤ ∂ρ/∂R` for `u ∈ [u₀, u₂)` and `R ≥ 0`;
* `SymplecticGeometry.deriv_smoothedMin_ite_cylinderCurve_left_neg_of_cylinderLeafData`:
  `∂ρ/∂u < 0` for `u ∈ [u₀, u₂)`, the height `R` being fixed.

Up to `u₀ + η` the `R`-derivative is that of the lower form
(`deriv_smoothedMin_sqrt_sq_sub_div_eight_cylinderCurve_nonneg`, `CylinderLeaves/LowerLeaves.lean`),
and past it that of `deriv_smoothedMin_max_leafOverR_nonneg_of_cylinderLeafData`
(`CylinderLeaves/DataSigns.lean`), whose radii agree with these at `u > m`
(`cylinderCurve_congr`). The same holds for the `u`-derivative away from `u₀ + η`, where `ρ · R`
agrees near `u` with one of the two forms. At `u₀ + η` itself, `ρ · R` agrees near `u₀ + η` with
the curve `q · R` below a height `R_q + ε` (`exists_forall_smoothedMin_ite_cylinderCurve_eq`,
`CylinderLeaves/Switch.lean`), which decreases in `u` (`deriv_cylinderCurve_neg`), and with the
lower form above `8 r₀ < R_q` (`max_leafOverR_eq_sqrt_of_le_of_lt`,
`CylinderLeaves/StandardLeaves.lean`).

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

variable {χ ψ : ℝ → ℝ → ℝ} {δ γ u₃ u₃' u₄ u₂ η w w_Q w_R u_T a C_L R_q : ℝ}
  {Q P S R₀ c V : ℝ → ℝ}

/-- **The assembled cylinder leaves increase in `R`.** Let `u₀ = -64 δ²`, `rₐ = 5 δ / 4` and
`m = u₀ + η / 2`, and let the data satisfy the clauses of `eventually_exists_cylinderLeafData`
that are hypotheses here. For `u ∈ [u₀, u₂)` and `R ≥ 0`, the leaf
`R ↦ smoothedMin w (ρ̂ u R) (q u R)` has nonnegative derivative at `R`, where
`ρ̂ u R = √(R ^ 2 - u) / 8` for `u ≤ u₀ + η` and `max δ (leafOverR ψ δ rₐ u₃' u R)` beyond,
`q = cylinderCurve w_Q c V Q P_u`, `P_u R = P (R - R_p u) + S (R - R_s u)`, `R_p u = R₀ u` for
`u ≤ m` and `smoothedMax w_R (R₀ u) (ψ u rₐ - a)` beyond, and
`R_s u = smoothedMax w_R C_L (R_p u + a + 6 δ / 5)`. -/
theorem deriv_smoothedMin_ite_cylinderCurve_nonneg_of_cylinderLeafData (hδ : 0 < δ)
    (hχ : ∀ ℓ ∈ Icc (-8 * δ) 1, ∀ r, δ < r → IsConvexShapeAt (χ ℓ) r) (hu₃' : u₃' ≤ 1)
    (hu₄ : 1 < u₄) (hu₄₂ : u₄ < u₂)
    (hψ₁ : ∀ x ∉ Icc u₃ u₄ ×ˢ Icc (5 * δ / 4) γ, ψ x.1 x.2 = gluedLeafFamily χ x.1 x.2)
    (hψ₂ : ContDiffOn ℝ ∞ (Function.uncurry ψ) (Icc (-64 * δ ^ 2) u₂ ×ˢ Ici (5 * δ / 4)))
    (hψ₅ : ∀ x ∈ Icc (-64 * δ ^ 2) u₂ ×ˢ Ioi (5 * δ / 4), IsConvexShapeAt (ψ x.1) x.2)
    (hψ₆ : ∀ u, -64 * δ ^ 2 ≤ u → ∀ r, γ ≤ r → ψ u r = √(64 * r ^ 2 + u))
    (hkeep : ∀ u ≤ u₃', ψ u = gluedLeafFamily χ u)
    (hη : 0 < η) (hη₃₂ : η ≤ 32 * δ ^ 2) (hwδ : w ≤ δ / 16) (hw_Q : 0 < w_Q)
    (hw_Qw : w_Q ≤ w / 1000) (hw_R : 0 < w_R) (hu_T : -64 * δ ^ 2 + η < u_T)
    (hQ : ContDiff ℝ ∞ Q) (hQ' : Monotone (deriv Q)) (hQ0 : EqOn (deriv Q) (fun _ ↦ 0) (Iic R_q))
    (hP : ContDiff ℝ ∞ P) (hPm : Monotone P) (hPa : P a ≤ 7 * δ / 8)
    (hS : ContDiff ℝ ∞ S) (hS0 : EqOn S (fun _ ↦ 0) (Iic 0)) (hSm : Monotone S)
    (hR₀ : ContDiff ℝ ∞ R₀)
    (hR₀eq : EqOn (fun u ↦ smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) R₀
      (Icc (-64 * δ ^ 2) u_T))
    (hc : ContDiff ℝ ∞ c) (hcδ : ∀ u, -64 * δ ^ 2 + η ≤ u → c u ≤ δ / 32)
    (hV : ContDiff ℝ ∞ V) (hVI : ∀ u, V u ∈ Icc 0 (2 * w_Q + δ / 160))
    {u : ℝ} (hu : u ∈ Ico (-64 * δ ^ 2) u₂) {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ deriv (fun R ↦ smoothedMin w
      (if u ≤ -64 * δ ^ 2 + η then √(R ^ 2 - u) / 8
        else max δ (leafOverR ψ δ (5 * δ / 4) u₃' u R))
      (cylinderCurve w_Q c V Q (fun u R ↦
        P (R - if u ≤ -64 * δ ^ 2 + η / 2 then R₀ u
          else smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) +
        S (R - smoothedMax w_R C_L ((if u ≤ -64 * δ ^ 2 + η / 2 then R₀ u
          else smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) + a + 6 * δ / 5))) u R)) R := by
  rcases le_or_gt u (-64 * δ ^ 2 + η) with hu' | hu'
  · -- Up to `u₀ + η`, the lower form.
    simp only [hu', ↓reduceIte]
    exact deriv_smoothedMin_sqrt_sq_sub_div_eight_cylinderCurve_nonneg (by nlinarith [hη₃₂]) hR
      (hQ.differentiable (by simp)) (hP.differentiable (by simp)) (hS.differentiable (by simp))
      (monotone_of_deriv_nonneg (hQ.differentiable (by simp)) fun x ↦
        (hQ0 (mem_Iic.2 (min_le_right x R_q))).symm.le.trans (hQ' (min_le_left x R_q)))
      hPm hSm
  · -- Past it, the leaves of the data.
    have hmu : ¬u ≤ -64 * δ ^ 2 + η / 2 := by linarith
    simp only [hu'.not_ge, ↓reduceIte]
    refine (deriv_smoothedMin_max_leafOverR_nonneg_of_cylinderLeafData (C_L := C_L) hδ hχ hu₃'
      hu₄ hu₄₂ hψ₁ hψ₂ hψ₅ hψ₆ hkeep hη hwδ hw_Q hw_Qw hw_R hu_T hQ hQ' hQ0 hP hPm hPa hS hS0 hSm
      hR₀ hR₀eq hc hcδ hV hVI ⟨hu', hu.2⟩ R).trans_eq ?_
    exact congrArg (deriv · R) (funext fun R' ↦ congrArg (smoothedMin w _)
      (congrFun (cylinderCurve_congr (by simp only [hmu, ↓reduceIte])) R'))

/-- **The assembled cylinder leaves decrease in `u`.** Let `u₀ = -64 δ²`, `rₐ = 5 δ / 4` and
`m = u₀ + η / 2`, and let the data satisfy the clauses of `eventually_exists_cylinderLeafData`
that are hypotheses here. For `u ∈ [u₀, u₂)` and every height `R`, the map
`u' ↦ smoothedMin w (ρ̂ u' R) (q u' R)` has negative derivative at `u`, where
`ρ̂ u R = √(R ^ 2 - u) / 8` for `u ≤ u₀ + η` and `max δ (leafOverR ψ δ rₐ u₃' u R)` beyond,
`q = cylinderCurve w_Q c V Q P_u`, `P_u R = P (R - R_p u) + S (R - R_s u)`, `R_p u = R₀ u` for
`u ≤ m` and `smoothedMax w_R (R₀ u) (ψ u rₐ - a)` beyond, and
`R_s u = smoothedMax w_R C_L (R_p u + a + 6 δ / 5)`. -/
theorem deriv_smoothedMin_ite_cylinderCurve_left_neg_of_cylinderLeafData {r₀ v : ℝ}
    (hδ : 0 < δ)
    (hχ : ∀ ℓ ∈ Icc (-8 * δ) 1, ∀ r, δ < r → IsConvexShapeAt (χ ℓ) r) (hr₀ : δ < r₀)
    (hu₃'v : u₃' < v) (hv : v < 0)
    (hvstd : ∀ u ∈ Icc (-64 * δ ^ 2) v, ∀ r, r₀ ≤ r → gluedLeafFamily χ u r = √(64 * r ^ 2 + u))
    (hu₄ : 1 < u₄) (hu₄₂ : u₄ < u₂)
    (hψ₁ : ∀ x ∉ Icc u₃ u₄ ×ˢ Icc (5 * δ / 4) γ, ψ x.1 x.2 = gluedLeafFamily χ x.1 x.2)
    (hψ₂ : ContDiffOn ℝ ∞ (Function.uncurry ψ) (Icc (-64 * δ ^ 2) u₂ ×ˢ Ici (5 * δ / 4)))
    (hψ₃ : ∀ x ∈ Icc (-64 * δ ^ 2) u₂ ×ˢ Ici (5 * δ / 4), 0 < deriv (fun u' ↦ ψ u' x.2) x.1)
    (hψ₄ : ∀ r, 5 * δ / 4 ≤ r → StrictMonoOn (fun u ↦ ψ u r) (Icc (-64 * δ ^ 2) u₂))
    (hψ₅ : ∀ x ∈ Icc (-64 * δ ^ 2) u₂ ×ˢ Ioi (5 * δ / 4), IsConvexShapeAt (ψ x.1) x.2)
    (hψ₆ : ∀ u, -64 * δ ^ 2 ≤ u → ∀ r, γ ≤ r → ψ u r = √(64 * r ^ 2 + u))
    (hkeep : ∀ u ≤ u₃', ψ u = gluedLeafFamily χ u)
    (hR_q : R_q = 8 * (r₀ + 2 * δ))
    (hη : 0 < η) (hη₃₂ : η ≤ 32 * δ ^ 2) (hηu₃ : -64 * δ ^ 2 + η < u₃) (hu₃₃' : u₃ < u₃')
    (hwδ : w ≤ δ / 16) (hw_Q : 0 < w_Q) (hw_Qw : w_Q ≤ w / 1000) (hw_R : 0 < w_R)
    (hu_T : -64 * δ ^ 2 + η < u_T)
    (hQ : ContDiff ℝ ∞ Q) (hQ0 : EqOn Q (fun _ ↦ 0) (Iic R_q))
    (hP : ContDiff ℝ ∞ P) (hPm : Monotone P) (hP0 : ∀ x, 0 ≤ P x) (ha : 0 < a)
    (hPa : P a ≤ 7 * δ / 8)
    (hS : ContDiff ℝ ∞ S) (hS0 : EqOn S (fun _ ↦ 0) (Iic 0)) (hSm : Monotone S)
    (hS₀ : ∀ x, 0 ≤ S x)
    (hR₀ : ContDiff ℝ ∞ R₀) (hR₀m : Monotone R₀) {R_T : ℝ} (hR₀I : ∀ u, R₀ u ∈ Icc R_q R_T)
    (hR₀eq : EqOn (fun u ↦ smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) R₀
      (Icc (-64 * δ ^ 2) u_T))
    (hc : ContDiff ℝ ∞ c) (hc' : ∀ u, deriv c u < 0)
    (hcη : ∀ u ∈ Icc (-64 * δ ^ 2 + η / 2) (-64 * δ ^ 2 + η), c u ≤ √(-u) / 8 - w)
    (hcδ : ∀ u, -64 * δ ^ 2 + η ≤ u → c u ≤ δ / 32)
    (hV : ContDiff ℝ ∞ V) (hVI : ∀ u, V u ∈ Icc 0 (2 * w_Q + δ / 160))
    (hVη : ∀ u ≤ -64 * δ ^ 2 + η, V u = 2 * w_Q + δ / 160)
    (hV' : ∀ u, |deriv V u| ≤ -deriv c u / 2)
    {u : ℝ} (hu : u ∈ Ico (-64 * δ ^ 2) u₂) (R : ℝ) :
    deriv (fun u' ↦ smoothedMin w
      (if u' ≤ -64 * δ ^ 2 + η then √(R ^ 2 - u') / 8
        else max δ (leafOverR ψ δ (5 * δ / 4) u₃' u' R))
      (cylinderCurve w_Q c V Q (fun u R ↦
        P (R - if u ≤ -64 * δ ^ 2 + η / 2 then R₀ u
          else smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) +
        S (R - smoothedMax w_R C_L ((if u ≤ -64 * δ ^ 2 + η / 2 then R₀ u
          else smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) + a + 6 * δ / 5))) u' R)) u < 0 := by
  have hu₃'1 : u₃' ≤ 1 := by linarith
  have hm : -64 * δ ^ 2 + η / 2 ∈ Ioo (-64 * δ ^ 2) u_T := ⟨by linarith, by linarith⟩
  -- The radii are smooth and monotone.
  obtain ⟨hRp, hRs⟩ := contDiff_ite_bendRadius (C_L := C_L) hψ₁ hψ₂ hu₄.le hu₄₂ hR₀ hR₀eq hm
  obtain ⟨hRpm, hRsm⟩ := monotone_ite_bendRadius (C_L := C_L) (δ := δ) hR₀m
    (monotoneOn_apply_of_cylinderLeafData hψ₁ (hψ₄ _ le_rfl) hu₄.le hu₄₂) hm.1.le
    (hR₀eq (Ioo_subset_Icc_self hm))
  have hPd : ∀ u, DifferentiableAt ℝ (fun u ↦
      P (R - if u ≤ -64 * δ ^ 2 + η / 2 then R₀ u
        else smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) +
      S (R - smoothedMax w_R C_L ((if u ≤ -64 * δ ^ 2 + η / 2 then R₀ u
        else smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) + a + 6 * δ / 5))) u := fun u ↦
    ((hP.differentiable (by simp)).differentiableAt.comp u
      ((differentiableAt_const R).sub ((hRp.differentiable (by simp)) u))).add
      ((hS.differentiable (by simp)).differentiableAt.comp u
        ((differentiableAt_const R).sub ((hRs.differentiable (by simp)) u)))
  -- The lower form decreases in `u` up to `u₀ + η`.
  have hlow : u ≤ -64 * δ ^ 2 + η → deriv (fun u' ↦ smoothedMin w (√(R ^ 2 - u') / 8)
      (cylinderCurve w_Q c V Q (fun u R ↦
        P (R - if u ≤ -64 * δ ^ 2 + η / 2 then R₀ u
          else smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) +
        S (R - smoothedMax w_R C_L ((if u ≤ -64 * δ ^ 2 + η / 2 then R₀ u
          else smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) + a + 6 * δ / 5))) u' R)) u < 0 :=
    fun hu' ↦ deriv_smoothedMin_sqrt_sq_sub_div_eight_cylinderCurve_neg (by nlinarith [hη₃₂]) R
      (hP.differentiable (by simp)) (hS.differentiable (by simp)) hPm hSm
      ((hRp.differentiable (by simp)) u) ((hRs.differentiable (by simp)) u) hRpm hRsm
      ((hV.differentiable (by simp)) u) (hc' u) (hV' u)
  rcases lt_trichotomy u (-64 * δ ^ 2 + η) with hlt | heq | hgt
  · -- Before the switch, the lower form.
    refine lt_of_eq_of_lt (EventuallyEq.deriv_eq ?_) (hlow hlt.le)
    filter_upwards [eventually_lt_nhds hlt] with u' hu'
    simp only [hu'.le, ↓reduceIte]
  · -- At the switch: the curve below `R_q + ε`, the lower form above `8 r₀`.
    obtain ⟨ε, hε, hbot⟩ := exists_forall_smoothedMin_ite_cylinderCurve_eq (ψ := ψ)
      (u₀ := -64 * δ ^ 2) (rₐ := 5 * δ / 4) (u₃' := u₃') hδ (by rw [hR_q]; nlinarith)
      (by linarith)
      (by linarith) (by linarith) hw_Q hw_Qw hwδ (hQ.continuous.continuousAt) hQ0 hPm hP0 ha
      hPa (fun x hx ↦ hS0 hx) hS₀ hcη hVη (fun u hu ↦ hcδ u hu.le) (fun u _ ↦ (hVI u).2)
      (fun u hu ↦ by
        rw [ite_eq_right (show ¬u ≤ -64 * δ ^ 2 + η / 2 by linarith)]
        exact (hR₀I u).1.trans (le_smoothedMax_left hw_R _ _))
      (fun u _ ↦ ite_bendRadius_add_le hδ.le hw_R _ u)
    rcases lt_or_ge R (R_q + ε) with hR | hR
    · refine lt_of_eq_of_lt (EventuallyEq.deriv_eq ?_)
        (deriv_cylinderCurve_neg w_Q (Q := Q) (P := fun u R ↦
            P (R - if u ≤ -64 * δ ^ 2 + η / 2 then R₀ u
              else smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) +
            S (R - smoothedMax w_R C_L ((if u ≤ -64 * δ ^ 2 + η / 2 then R₀ u
              else smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) + a + 6 * δ / 5)))
          ((hV.differentiable (by simp)) u) (hPd u)
          (antitone_cylinderProfile hPm hSm hRpm hRsm R).deriv_nonpos (hc' u) (hV' u))
      filter_upwards [eventually_gt_nhds (show -64 * δ ^ 2 + η / 2 < u by linarith)] with u' hu'
      exact hbot u' R hu' hR
    · refine lt_of_eq_of_lt (EventuallyEq.deriv_eq ?_) (hlow heq.le)
      filter_upwards [eventually_lt_nhds (show u < u₃' by linarith)] with u' hu'
      split_ifs with hx
      · rfl
      have hu₀' : -64 * δ ^ 2 < u' := by linarith [not_le.1 hx]
      rw [max_leafOverR_eq_sqrt_of_le_of_lt hδ.le hr₀ hu'.le (by linarith)
        (show 8 * r₀ < R by rw [hR_q] at hR; linarith)
        (fun r' hr' ↦ isConvexShapeAt_of_cylinderLeafData hδ.le hχ hu₃'1 hψ₅ hkeep ⟨u', r'⟩
          (Or.inl ⟨⟨hu₀', hu'.le⟩, hr'⟩))
        (fun r hr ↦ by rw [hkeep u' hu'.le]; exact hvstd u' ⟨hu₀'.le, by linarith⟩ r hr)]
  · -- Past the switch, the leaves of the data.
    refine lt_of_eq_of_lt (EventuallyEq.deriv_eq ?_)
      (deriv_smoothedMin_max_leafOverR_left_neg_of_cylinderLeafData (C_L := C_L) hδ hχ hu₃'1
        hu₄ hu₄₂ hψ₁ hψ₂ hψ₃ hψ₄ hψ₅ hψ₆ hkeep hη hwδ hw_Q hw_Qw hw_R hu_T hQ hP hPm hPa hS hS0
        hSm hR₀ hR₀m hR₀eq hc hc' hcδ hV hVI hV' ⟨hgt, hu.2⟩ R)
    filter_upwards [eventually_gt_nhds hgt] with u' hu'
    have hmu : ¬u' ≤ -64 * δ ^ 2 + η / 2 := by linarith
    simp only [hu'.not_ge, ↓reduceIte]
    exact congrArg (smoothedMin w _)
      (congrFun (cylinderCurve_congr (by simp only [hmu, ↓reduceIte])) R)

end SymplecticGeometry

end
