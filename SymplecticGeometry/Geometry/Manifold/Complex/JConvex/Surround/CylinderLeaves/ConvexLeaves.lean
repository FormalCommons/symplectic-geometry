/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Curve
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.OverR
public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.ConvexCrossingData
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.DataHandOver
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.LowerLeaves

/-!
# The assembled cylinder leaves are convex shapes over `R`

A step of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle.lean`). Write `u₀ = -64 δ²`,
`rₐ = 5 δ / 4` and `m = u₀ + η / 2`, and let the data satisfy the clauses of
`eventually_exists_cylinderLeafData` (`CylinderLeaves/Data.lean`). The leaves of the cylinder
are `ρ u R = smoothedMin w ρ̂ (q u R)`, where `ρ̂ = √(R ^ 2 - u) / 8` for `u ≤ u₀ + η` and
`ρ̂ = max δ (leafOverR ψ δ rₐ u₃' u R)` beyond, and `q = cylinderCurve w_Q c V Q P_u` with
`P_u R = P (R - R_p u) + S (R - R_s u)`. The bend radius `R_p u` is `R₀ u` up to `m` and
`smoothedMax w_R (R₀ u) (ψ u rₐ - a)` beyond, and
`R_s u = smoothedMax w_R C_L (R_p u + a + 6 δ / 5)`: the radii of `contDiff_ite_bendRadius` and
`monotone_ite_bendRadius` (`CylinderLeaves/DataSigns.lean`).

This file proves that every leaf `u ∈ [u₀, u₂)` satisfies the criterion over `R` at every
height `R > 0`, by cases on `u`:

* for `u ≤ u₀ + η`, both radii are those of the bottom leaf, `R_p u = R_q` and `R_s u = C_L`
  (`smoothedMax_bendRadius_eq`, `smoothedMax_slopeStepRadius_eq`), and the leaf is that of
  `isConvexShapeOverRAt_smoothedMin_sqrt_sq_sub_div_eight_cylinderCurve_cylinderProfile`
  (`CylinderLeaves/LowerLeaves.lean`);
* for `u > u₀ + η`, the radius `R_p u` is the data's, so the curve `q u` is that of the data
  (`cylinderCurve_congr`), and the leaf is that of
  `isConvexShapeOverRAt_smoothedMin_max_leafOverR_of_cylinderLeafData_of_mem_Ioc`
  (`CylinderLeaves/DataHandOver.lean`) up to `u_T` and of
  `isConvexShapeOverRAt_smoothedMin_max_leafOverR_of_cylinderLeafData_of_mem_Ico`
  (`CylinderLeaves/ConvexCrossingData.lean`) from `u_T` on.

The construction follows the surrounding foliation of Cieliebak and Eliashberg, §4.5–4.6, but
the book has no counterpart of this step.

## Main results

* `isConvexShapeOverRAt_smoothedMin_ite_cylinderCurve_of_cylinderLeafData`: the leaves
  `u ∈ [u₀, u₂)` satisfy the criterion over `R` at every `R > 0`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.5 and §4.6.
-/

public section

open Real Set
open scoped ContDiff

namespace SymplecticGeometry

/-- **The cylinder leaves are convex shapes over `R`, from the data.** Let `u₀ = -64 δ²`,
`rₐ = 5 δ / 4` and `m = u₀ + η / 2`, and let the data satisfy the clauses of
`eventually_exists_cylinderLeafData` that are hypotheses here. For `u₀ ≤ u < u₂` and every
height `R > 0`, the leaf `R ↦ smoothedMin w ρ̂ (q u R)` satisfies the criterion over `R` at `R`,
where `ρ̂ = √(R ^ 2 - u) / 8` if `u ≤ u₀ + η` and `ρ̂ = max δ (leafOverR ψ δ rₐ u₃' u R)`
otherwise, `q = cylinderCurve w_Q c V Q P_u`, `P_u R = P (R - R_p u) + S (R - R_s u)`, the
radius `R_p u` is `R₀ u` for `u ≤ m` and `smoothedMax w_R (R₀ u) (ψ u rₐ - a)` otherwise, and
`R_s u = smoothedMax w_R C_L (R_p u + a + 6 δ / 5)`. -/
theorem isConvexShapeOverRAt_smoothedMin_ite_cylinderCurve_of_cylinderLeafData
    {χ ψ : ℝ → ℝ → ℝ} {δ γ r₀ u₃ u₃' v uB ε u₄ u₂ M₀ R_q C_L R_T : ℝ}
    {η w w_Q w_R u_V u_T a : ℝ} {Q P S R₀ c V : ℝ → ℝ} (hδ : 0 < δ)
    (hχ₂ : ∀ ℓ ∈ Icc (-8 * δ) 1, ContDiffOn ℝ ∞ (χ ℓ) (Ioi δ))
    (hχ₅ : ∀ ℓ ∈ Icc (-8 * δ) 1, ∀ r, δ < r → IsConvexShapeAt (χ ℓ) r)
    (hχ₆ : ∀ r, χ (-8 * δ) r = √(64 * r ^ 2 - 64 * δ ^ 2))
    (hχ₉ : ∀ ℓ ∈ Icc (-8 * δ) 1, ∀ r ∈ Ioc δ (3 * δ), 1 / √(log (r / δ)) ≤ deriv (χ ℓ) r)
    (hr₀ : r₀ ∈ Ioo δ (γ / 8)) (hr₀δ : 3 * δ ≤ r₀)
    (hu₃₀ : -64 * δ ^ 2 < u₃) (hu₃₃' : u₃ < u₃') (hu₃'v : u₃' < v) (hv : v < 0)
    (hvstd : ∀ u ∈ Icc (-64 * δ ^ 2) v, ∀ r, r₀ ≤ r → gluedLeafFamily χ u r = √(64 * r ^ 2 + u))
    (hε : ε ≤ min (1 / 100) δ) (hu₄ : 1 < u₄) (hu₄₂ : u₄ < u₂) (hu₂δ : u₂ ≤ 1 + δ ^ 2 / 64)
    (hψ₁ : ∀ x ∉ Icc u₃ u₄ ×ˢ Icc (5 * δ / 4) γ, ψ x.1 x.2 = gluedLeafFamily χ x.1 x.2)
    (hψ₂ : ContDiffOn ℝ ∞ (Function.uncurry ψ) (Icc (-64 * δ ^ 2) u₂ ×ˢ Ici (5 * δ / 4)))
    (hψ₃ : ∀ x ∈ Icc (-64 * δ ^ 2) u₂ ×ˢ Ici (5 * δ / 4), 0 < deriv (fun u' ↦ ψ u' x.2) x.1)
    (hψ₅ : ∀ x ∈ Icc (-64 * δ ^ 2) u₂ ×ˢ Ioi (5 * δ / 4), IsConvexShapeAt (ψ x.1) x.2)
    (hψ₆ : ∀ u, -64 * δ ^ 2 ≤ u → ∀ r, γ ≤ r → ψ u r = √(64 * r ^ 2 + u))
    (hkeep : ∀ u ≤ u₃', ψ u = gluedLeafFamily χ u)
    (hψ₁₀ : ∀ u ∈ Icc u₃ u₄, ∀ r ∈ Ioc (5 * δ / 4) γ, ∀ μ : ℝ,
      (∀ u' ∈ Icc u₃ (min u₄ (u + ε)), μ ≤ deriv (gluedLeafFamily χ u') r) →
        μ - ε ≤ deriv (ψ u) r)
    (hht₁ : ∀ u, uB - ε < u → 100 * (r₀ + δ) - 2 * δ ≤ ψ u (5 * δ / 4))
    (hM₁ : ∀ u ∈ Icc (-64 * δ ^ 2) u₂, ∀ R, ψ u (3 * δ) ≤ R →
      deriv (leafOverR ψ δ (5 * δ / 4) u₃' u) R ≤ M₀)
    (hM₃ : ∀ u ∈ Ioc (-64 * δ ^ 2) (uB - ε), ∀ R, ψ u (5 * δ / 4) < R →
      deriv (leafOverR ψ δ (5 * δ / 4) u₃' u) R < 1.55)
    (hR_q : R_q = 8 * (r₀ + 2 * δ)) (hC_L : C_L = 6 * R_q) (hR_T : R_T = 5 * R_q)
    (hη : 0 < η)
    (hw : 0 < w) (hwδ : w ≤ δ / 16) (hwu₃' : w ≤ √(-u₃') / 16)
    (hw_Q : 0 < w_Q) (hw_Qw : w_Q ≤ w / 1000) (hw_R₀ : 0 < w_R) (hw_R : w_R ≤ δ / 100)
    (hu_V : -64 * δ ^ 2 + η < u_V) (hu_VT : u_V < u_T) (hu_T : u_T < u₃)
    (hQ : ContDiff ℝ ∞ Q) (hQ0 : EqOn Q (fun _ ↦ 0) (Iic R_q)) (hdQ : Monotone (deriv Q))
    (hdQ₀ : EqOn (deriv Q) (fun _ ↦ 0) (Iic R_q))
    (hdQ₁ : EqOn (deriv Q) (fun _ ↦ 1 / 2) (Icc (3 * R_q) (C_L + δ)))
    (hdQ₂ : EqOn (deriv Q) (fun _ ↦ M₀) (Ici (C_L + 2 * δ)))
    (hddQ : ∀ x ≤ C_L + δ, deriv (deriv Q) x ≤ 1 / (2 * R_q))
    (hQq : ∀ x ≤ C_L + δ, Q x ≤ (x - R_q) ^ 2 / (4 * R_q))
    (hQ₃ : ∀ x, (x - 3 * R_q) / 2 ≤ Q x) (hQ₀ : ∀ x, 0 ≤ Q x)
    (hP : ContDiff ℝ ∞ P) (hP0 : EqOn P 0 (Iic 0)) (hPm : Monotone P) (hP₀ : ∀ x, 0 ≤ P x)
    (hdP : Monotone (deriv P)) (hdPa : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a)) (ha₀ : 0 < a)
    (ha : a ≤ δ) (hPa' : 3 * δ / 5 ≤ P a) (hPa : P a ≤ 7 * δ / 8)
    (hddP : ∀ x, deriv (deriv P) x ≤ 1 / (2 * (δ / 32 + P x)))
    (hC_L' : 7 * (R_T + a) / 4 + 3 * δ ≤ 13 * C_L / 8)
    (hS : ContDiff ℝ ∞ S) (hS0 : EqOn S (fun _ ↦ 0) (Iic 0))
    (hdS : EqOn (deriv S) (fun _ ↦ M₀ - 7 / 4) (Ici (δ / 5)))
    (hdSI : ∀ x, deriv S x ∈ Icc 0 (M₀ - 7 / 4)) (hS₀ : ∀ x, 0 ≤ S x)
    (hR₀V : EqOn R₀ (fun _ ↦ R_q) (Iic u_V)) (hR₀T : EqOn R₀ (fun _ ↦ R_T) (Ici u_T))
    (hR₀I : ∀ u, R₀ u ∈ Icc R_q R_T)
    (hR₀eq : EqOn (fun u ↦ smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) R₀
      (Icc (-64 * δ ^ 2) u_T))
    (hc : ContDiff ℝ ∞ c) (hcδ : ∀ u, -64 * δ ^ 2 + η ≤ u → c u ≤ δ / 32)
    (hcw : ∀ u ≤ u₂, w_Q ≤ c u)
    (hV : ContDiff ℝ ∞ V) (hVI : ∀ u, V u ∈ Icc 0 (2 * w_Q + δ / 160))
    (hVη : ∀ u ≤ -64 * δ ^ 2 + η, V u = 2 * w_Q + δ / 160) (hV0 : ∀ u, u_V ≤ u → V u = 0)
    {u : ℝ} (hu : u ∈ Ico (-64 * δ ^ 2) u₂) {R : ℝ} (hR : 0 < R) :
    IsConvexShapeOverRAt (fun R ↦ smoothedMin w
      (if u ≤ -64 * δ ^ 2 + η then √(R ^ 2 - u) / 8
        else max δ (leafOverR ψ δ (5 * δ / 4) u₃' u R))
      (cylinderCurve w_Q c V Q (fun u R ↦
        P (R - (if u ≤ -64 * δ ^ 2 + η / 2 then R₀ u
          else smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a))) +
        S (R - smoothedMax w_R C_L ((if u ≤ -64 * δ ^ 2 + η / 2 then R₀ u
          else smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) + a + 6 * δ / 5))) u R)) R := by
  obtain ⟨hu₀, hu₂⟩ := hu
  rcases le_or_gt u (-64 * δ ^ 2 + η) with hη₁ | hη₁
  · -- The leaves up to `u₀ + η`: both radii are those of the bottom leaf.
    simp only [ite_eq_left hη₁]
    have hRp : (if u ≤ -64 * δ ^ 2 + η / 2 then R₀ u
        else smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) = R_q := by
      split_ifs
      · exact hR₀V (mem_Iic.2 (by linarith))
      · exact smoothedMax_bendRadius_eq hR₀eq hR₀V hu_V hu_VT ⟨hu₀, hη₁⟩
    have hRs : smoothedMax w_R C_L ((if u ≤ -64 * δ ^ 2 + η / 2 then R₀ u
        else smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) + a + 6 * δ / 5) = 6 * R_q := by
      rw [hRp, hC_L]
      exact smoothedMax_slopeStepRadius_eq hw_R₀ hw_R ha (by linarith) hR_q
    subst hC_L
    exact isConvexShapeOverRAt_smoothedMin_sqrt_sq_sub_div_eight_cylinderCurve_cylinderProfile
      (R_p := fun u ↦ if u ≤ -64 * δ ^ 2 + η / 2 then R₀ u
        else smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a))
      (R_s := fun u ↦ smoothedMax w_R (6 * R_q) ((if u ≤ -64 * δ ^ 2 + η / 2 then R₀ u
        else smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) + a + 6 * δ / 5))
      hw_Q hδ ha₀.le ha (by rw [hR_q]; linarith) (hP.differentiable (by simp)) hdPa hP₀
      (hS.differentiable (by simp)) hdSI hdS hS₀ hQ0 hdQ hdQ₁ hdQ₂ hQq hRp hRs.le (hVη u hη₁)
      hw hwδ (by linarith) (by linarith : u ≤ u₃') hwu₃'
      (hw_Q.trans_le (hcw u hu₂.le)) (hQ.of_le (by simp)) hddQ hQ₃ hQ₀ hR
  · -- The leaves past `u₀ + η`: past `m` the radii are those of the data.
    simp only [ite_eq_right hη₁.not_ge]
    have hm : ¬ u ≤ -64 * δ ^ 2 + η / 2 := fun h ↦ by linarith
    rw [cylinderCurve_congr (P' := fun u R ↦
      P (R - smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) +
      S (R - smoothedMax w_R C_L (smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a) + a +
        6 * δ / 5))) (by simp only [ite_eq_right hm])]
    rcases le_or_gt u_T u with hT | hT
    · exact isConvexShapeOverRAt_smoothedMin_max_leafOverR_of_cylinderLeafData_of_mem_Ico hδ
        hχ₂ hχ₅ hχ₆ hχ₉ hr₀ hr₀δ hu₃₀ hu₃₃' hu₃'v hv hvstd hε hu₄ hu₄₂ hu₂δ hψ₁ hψ₂ hψ₃ hψ₅
        hψ₆ hkeep hψ₁₀ hht₁ hM₁ hM₃ hR_q hC_L hR_T hwδ hw_Q hw_Qw hw_R₀ hw_R hη hu_V hu_VT hQ
        hQ₃ hQ₀ hP hP0 hPm hdP hdPa ha₀ ha hPa' hPa hddP hS hS0 hdS hdSI hR₀T hc hcδ hcw hV hV0
        ⟨hT, hu₂⟩ hR
    · exact isConvexShapeOverRAt_smoothedMin_max_leafOverR_of_cylinderLeafData_of_mem_Ioc hδ
        hχ₅ hr₀δ hu₃₃' hu₃'v hv hvstd hu₄ hu₄₂ hkeep hR_q hC_L hη hwδ hwu₃' hw_Q hw_Qw hw_R₀
        hu_T hQ hQ0 hdQ hdQ₀ hdQ₁ hddQ hQ₃ hQ₀ hP hP0 hPm hP₀ hdP hdPa ha₀ hPa hddP hC_L' hS hS0
        hS₀ hR₀I hR₀eq hcδ hcw hVI ⟨hη₁, hT.le⟩ hR

end SymplecticGeometry

end
