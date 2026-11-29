/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Curve
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Glued
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.OverR
public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.DataStandard
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.LowerLeaves

/-!
# The standard clauses of the assembled cylinder leaves

A step of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle.lean`). Write `u₀ = -64 δ²`,
`rₐ = 5 δ / 4` and `m = u₀ + η / 2`, and take the data of `eventually_exists_cylinderLeafData`
(`CylinderLeaves/Data.lean`). The assembled cylinder leaf is

`ρ u R = smoothedMin w ρ̂ (q u R)`, `ρ̂ = √(R ^ 2 - u) / 8` for `u ≤ u₀ + η` and
`ρ̂ = max δ (leafOverR ψ δ rₐ u₃' u R)` beyond,

with the curve `q = cylinderCurve w_Q c V Q P_u` of the profile
`P_u R = P (R - R_p u) + S (R - R_s u)`, for the radii `R_p u = R₀ u` up to `m` and
`R_p u = smoothedMax w_R (R₀ u) (ψ u rₐ - a)` beyond, and
`R_s u = smoothedMax w_R C_L (R_p u + a + 6 δ / 5)`: those of `contDiff_ite_bendRadius` and
`monotone_ite_bendRadius` (`CylinderLeaves/DataSigns.lean`), which are smooth and monotone on the
whole line.

This file proves the two clauses of the standard leaf for `ρ`:

* `SymplecticGeometry.smoothedMin_ite_cylinderCurve_eq_sqrt_of_cylinderLeafData_of_mem_Icc`:
  the leaves `u ∈ [u₀, u₀ + η / 3]` are standard at every height `R ≥ 0`;
* `SymplecticGeometry.smoothedMin_ite_cylinderCurve_eq_sqrt_of_cylinderLeafData`: for
  `u ∈ [u₀, u₂)`, `ρ u R = √(R ^ 2 - u) / 8` at every height `R ≥ 0` where `γ ≤ ρ u R` or
  `64 γ ^ 2 + u ≤ R ^ 2`, provided `104 δ < γ`, which holds for every small `δ`.

Up to `u₀ + η`, both radii are those of the bottom leaf, `R_p u = R_q` and `R_s u = C_L`
(`ite_bendRadius_eq_of_mem_Icc`, with `smoothedMax_slopeStepRadius_eq`), and the clauses are
those of `CylinderLeaves/LowerLeaves.lean`. Past `u₀ + η > m`, the radii are those of the data,
so the curve is the one of `CylinderLeaves/DataStandard.lean` (`cylinderCurve_congr`), and the
second clause is `smoothedMin_max_leafOverR_eq_sqrt_of_cylinderLeafData_of_mem_Ioo`.

The construction follows the surrounding foliation of Cieliebak and Eliashberg, §4.5–4.6, but
the book has no counterpart of this step.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.5 and §4.6.
-/

public section

open Real Set
open scoped ContDiff

namespace SymplecticGeometry

variable {χ ψ : ℝ → ℝ → ℝ} {δ γ r₀ u₃ u₃' u₂ v uB ε M₀ η w w_Q w_R u_V u_T a R_q C_L R_T : ℝ}
  {Q P S R₀ c V : ℝ → ℝ}

/-- **The bend radius of the assembled leaves up to `u₀ + η`.** Let
`smoothedMax w_R (R₀ u) (ψ u (5 δ / 4) - a)` agree with `R₀ u` on `[u₀, u_T]`, `u₀ = -64 δ²`,
and `R₀ = R_q` on `(-∞, u_V]`, with `u₀ + η < u_V < u_T`, as in
`eventually_exists_cylinderLeafData`. Then for `u ∈ [u₀, u₀ + η]` and every `m`, the radius that
is `R₀` up to `m` and `smoothedMax w_R (R₀ u) (ψ u (5 δ / 4) - a)` beyond is `R_q` at `u`. -/
theorem ite_bendRadius_eq_of_mem_Icc
    (hR₀eq : EqOn (fun u ↦ smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) R₀
      (Icc (-64 * δ ^ 2) u_T))
    (hR₀V : EqOn R₀ (fun _ ↦ R_q) (Iic u_V)) (hu_V : -64 * δ ^ 2 + η < u_V) (hu_VT : u_V < u_T)
    (m : ℝ) {u : ℝ} (hu : u ∈ Icc (-64 * δ ^ 2) (-64 * δ ^ 2 + η)) :
    (if u ≤ m then R₀ u else smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) = R_q := by
  split_ifs
  · exact hR₀V (mem_Iic.2 (by linarith [hu.2]))
  · exact smoothedMax_bendRadius_eq hR₀eq hR₀V hu_V hu_VT hu

/-- **The leaves just above the bottom one are standard, for the assembled leaves.** Let
`u₀ = -64 δ²`, `rₐ = 5 δ / 4`, and let the data satisfy the clauses of
`eventually_exists_cylinderLeafData` that are hypotheses here. For `u ∈ [u₀, u₀ + η / 3]` and
every height `R ≥ 0`, the assembled leaf
`ρ u R = smoothedMin w ρ̂ (q u R)`, with `ρ̂ = √(R ^ 2 - u) / 8` for `u ≤ u₀ + η` and
`max δ (leafOverR ψ δ rₐ u₃' u R)` beyond, `q = cylinderCurve w_Q c V Q P_u`,
`P_u R = P (R - R_p u) + S (R - R_s u)`, `R_p u = R₀ u` for `u ≤ u₀ + η / 2` and
`smoothedMax w_R (R₀ u) (ψ u rₐ - a)` beyond, and
`R_s u = smoothedMax w_R C_L (R_p u + a + 6 δ / 5)`,
is `√(R ^ 2 - u) / 8`. -/
theorem smoothedMin_ite_cylinderCurve_eq_sqrt_of_cylinderLeafData_of_mem_Icc (hδ : 0 < δ)
    (hr₀δ : 3 * δ ≤ r₀)
    (hR_q : R_q = 8 * (r₀ + 2 * δ)) (hC_L : C_L = 6 * R_q)
    (hη : 0 < η ∧ η ≤ 32 * δ ^ 2 ∧ -64 * δ ^ 2 + η < u₃)
    (hw : 0 < w ∧ w ≤ δ / 16 ∧ w ≤ √(-u₃') / 16)
    (hw_Q : 0 < w_Q ∧ w_Q ≤ w / 1000 ∧ w_Q ≤ δ / 1000) (hw_R : 0 < w_R ∧ w_R ≤ δ / 100)
    (hu : -64 * δ ^ 2 + η < u_V ∧ u_V < u_T ∧ u_T < u₃)
    (hQ : ContDiff ℝ ∞ Q) (hQ₀ : EqOn Q (fun _ ↦ 0) (Iic R_q)) (hQm : Monotone (deriv Q))
    (hQ'₁ : EqOn (deriv Q) (fun _ ↦ 1 / 2) (Icc (3 * R_q) (C_L + δ)))
    (hQ'₂ : EqOn (deriv Q) (fun _ ↦ M₀) (Ici (C_L + 2 * δ)))
    (hQq : ∀ x ≤ C_L + δ, Q x ≤ (x - R_q) ^ 2 / (4 * R_q))
    (hQge : ∀ x, (x - 3 * R_q) / 2 ≤ Q x) (hQnn : ∀ x, 0 ≤ Q x)
    (hP : ContDiff ℝ ∞ P) (hP₀ : ∀ x, 0 ≤ P x) (hP' : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a))
    (ha : 0 < a) (haδ : a ≤ δ)
    (hS : ContDiff ℝ ∞ S) (hS'' : EqOn (deriv S) (fun _ ↦ M₀ - 7 / 4) (Ici (δ / 5)))
    (hS' : ∀ x, deriv S x ∈ Icc 0 (M₀ - 7 / 4)) (hS₀ : ∀ x, 0 ≤ S x)
    (hR₀V : EqOn R₀ (fun _ ↦ R_q) (Iic u_V))
    (hR₀eq : EqOn (fun u ↦ smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) R₀
      (Icc (-64 * δ ^ 2) u_T))
    (hc : ∀ u ∈ Icc (-64 * δ ^ 2) (-64 * δ ^ 2 + η / 3), √((3 * R_q) ^ 2 - u) / 8 + w ≤ c u)
    (hV : ∀ u ≤ -64 * δ ^ 2 + η, V u = 2 * w_Q + δ / 160)
    {u R : ℝ} (hu' : u ∈ Icc (-64 * δ ^ 2) (-64 * δ ^ 2 + η / 3)) (hR : 0 ≤ R) :
    smoothedMin w
      (if u ≤ -64 * δ ^ 2 + η then √(R ^ 2 - u) / 8
        else max δ (leafOverR ψ δ (5 * δ / 4) u₃' u R))
      (cylinderCurve w_Q c V Q (fun u R ↦
        P (R - if u ≤ -64 * δ ^ 2 + η / 2 then R₀ u
          else smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) +
        S (R - smoothedMax w_R C_L
          ((if u ≤ -64 * δ ^ 2 + η / 2 then R₀ u
            else smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) + a + 6 * δ / 5))) u R) =
      √(R ^ 2 - u) / 8 := by
  subst hC_L
  have huη : u ≤ -64 * δ ^ 2 + η := by linarith [hu'.2, hη.1]
  have hRp := ite_bendRadius_eq_of_mem_Icc hR₀eq hR₀V hu.1 hu.2.1 (-64 * δ ^ 2 + η / 2)
    ⟨hu'.1, huη⟩
  rw [ite_eq_left huη]
  refine smoothedMin_sqrt_sq_sub_div_eight_cylinderCurve_eq_of_le (M₀ := M₀)
    (R_p := fun u ↦ if u ≤ -64 * δ ^ 2 + η / 2 then R₀ u
      else smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a))
    hw_Q.1 hδ ha.le haδ (by rw [hR_q]; linarith) (hP.differentiable (by simp)) hP' hP₀
    (hS.differentiable (by simp)) hS' hS'' hS₀ (hQ.differentiable (by simp)) hQ₀ hQm hQ'₁ hQ'₂
    hQq hRp ?_ (hV u huη) hw.1 (by nlinarith [hu'.2, hη.2.1]) (hc u hu') hQge hQnn hR
  rw [hRp, smoothedMax_slopeStepRadius_eq hw_R.1 hw_R.2 haδ (by linarith) hR_q]

/-- **The standard clause of the assembled cylinder leaves.** Let `u₀ = -64 δ²`,
`rₐ = 5 δ / 4`, let the data satisfy the clauses of `eventually_exists_cylinderLeafData` that are
hypotheses here, and let `104 δ < γ`. For `u ∈ [u₀, u₂)` and a height `R ≥ 0`, let the assembled
leaf be `ρ u R = smoothedMin w ρ̂ (q u R)`, with `ρ̂ = √(R ^ 2 - u) / 8` for `u ≤ u₀ + η` and
`max δ (leafOverR ψ δ rₐ u₃' u R)` beyond, `q = cylinderCurve w_Q c V Q P_u`,
`P_u R = P (R - R_p u) + S (R - R_s u)`, `R_p u = R₀ u` for `u ≤ u₀ + η / 2` and
`smoothedMax w_R (R₀ u) (ψ u rₐ - a)` beyond, and
`R_s u = smoothedMax w_R C_L (R_p u + a + 6 δ / 5)`.
If `γ ≤ ρ u R` or `64 γ ^ 2 + u ≤ R ^ 2`, then `ρ u R = √(R ^ 2 - u) / 8`.

The leaves `u ≤ u₀ + η` are those of
`smoothedMin_sqrt_sq_sub_div_eight_cylinderCurve_eq_of_le_or_le`, the others those of
`smoothedMin_max_leafOverR_eq_sqrt_of_cylinderLeafData_of_mem_Ioo`. -/
theorem smoothedMin_ite_cylinderCurve_eq_sqrt_of_cylinderLeafData (hδ : 0 < δ) (hγδ : 104 * δ < γ)
    (hχ₃ : ∀ ℓ ∈ Icc (-8 * δ) 1, ContinuousOn (χ ℓ) (Ici δ))
    (hχ₅ : ∀ ℓ ∈ Icc (-8 * δ) 1, ∀ r, δ < r → IsConvexShapeAt (χ ℓ) r)
    (hχ₆ : ∀ r, χ (-8 * δ) r = √(64 * r ^ 2 - 64 * δ ^ 2))
    (hr₀ : r₀ ∈ Ioo δ (γ / 8)) (hr₀δ : 3 * δ ≤ r₀)
    (hu₃₃' : u₃ < u₃') (hu₃'0 : u₃' < 0) (hu₃'v : u₃' < v)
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
    (hη : 0 < η ∧ η ≤ 32 * δ ^ 2 ∧ -64 * δ ^ 2 + η < u₃)
    (hw : 0 < w ∧ w ≤ δ / 16 ∧ w ≤ √(-u₃') / 16)
    (hw_Q : 0 < w_Q ∧ w_Q ≤ w / 1000 ∧ w_Q ≤ δ / 1000) (hw_R : 0 < w_R ∧ w_R ≤ δ / 100)
    (hu : -64 * δ ^ 2 + η < u_V ∧ u_V < u_T ∧ u_T < u₃)
    (hQ : ContDiff ℝ ∞ Q) (hQ₀ : EqOn Q (fun _ ↦ 0) (Iic R_q)) (hQm : Monotone (deriv Q))
    (hQ'₁ : EqOn (deriv Q) (fun _ ↦ 1 / 2) (Icc (3 * R_q) (C_L + δ)))
    (hQ'₂ : EqOn (deriv Q) (fun _ ↦ M₀) (Ici (C_L + 2 * δ)))
    (hQq : ∀ x ≤ C_L + δ, Q x ≤ (x - R_q) ^ 2 / (4 * R_q))
    (hQge : ∀ x, (x - 3 * R_q) / 2 ≤ Q x) (hQnn : ∀ x, 0 ≤ Q x)
    (hP : ContDiff ℝ ∞ P) (hP0 : EqOn P 0 (Iic 0)) (hPm : Monotone P) (hP₀ : ∀ x, 0 ≤ P x)
    (hdP : Monotone (deriv P)) (hP' : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a)) (ha : 0 < a)
    (haδ : a ≤ δ) (hPa' : 3 * δ / 5 ≤ P a) (hPa : P a ≤ 7 * δ / 8)
    (hS : ContDiff ℝ ∞ S) (hS0 : EqOn S (fun _ ↦ 0) (Iic 0))
    (hS'' : EqOn (deriv S) (fun _ ↦ M₀ - 7 / 4) (Ici (δ / 5)))
    (hS' : ∀ x, deriv S x ∈ Icc 0 (M₀ - 7 / 4)) (hS₀ : ∀ x, 0 ≤ S x)
    (hR₀V : EqOn R₀ (fun _ ↦ R_q) (Iic u_V)) (hR₀T : EqOn R₀ (fun _ ↦ R_T) (Ici u_T))
    (hR₀I : ∀ u, R₀ u ∈ Icc R_q R_T)
    (hR₀eq : EqOn (fun u ↦ smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) R₀
      (Icc (-64 * δ ^ 2) u_T))
    (hcδ : ∀ u, -64 * δ ^ 2 + η ≤ u → c u ≤ δ / 32) (hcw : ∀ u ≤ u₂, w_Q ≤ c u)
    (hVI : ∀ u, V u ∈ Icc 0 (2 * w_Q + δ / 160))
    (hV : ∀ u ≤ -64 * δ ^ 2 + η, V u = 2 * w_Q + δ / 160) (hV0 : ∀ u, u_V ≤ u → V u = 0)
    {u R : ℝ} (hu' : u ∈ Ico (-64 * δ ^ 2) u₂) (hR : 0 ≤ R)
    (h : γ ≤ smoothedMin w
        (if u ≤ -64 * δ ^ 2 + η then √(R ^ 2 - u) / 8
          else max δ (leafOverR ψ δ (5 * δ / 4) u₃' u R))
        (cylinderCurve w_Q c V Q (fun u R ↦
          P (R - if u ≤ -64 * δ ^ 2 + η / 2 then R₀ u
            else smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) +
          S (R - smoothedMax w_R C_L
            ((if u ≤ -64 * δ ^ 2 + η / 2 then R₀ u
              else smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) + a + 6 * δ / 5))) u R) ∨
      64 * γ ^ 2 + u ≤ R ^ 2) :
    smoothedMin w
      (if u ≤ -64 * δ ^ 2 + η then √(R ^ 2 - u) / 8
        else max δ (leafOverR ψ δ (5 * δ / 4) u₃' u R))
      (cylinderCurve w_Q c V Q (fun u R ↦
        P (R - if u ≤ -64 * δ ^ 2 + η / 2 then R₀ u
          else smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) +
        S (R - smoothedMax w_R C_L
          ((if u ≤ -64 * δ ^ 2 + η / 2 then R₀ u
            else smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) + a + 6 * δ / 5))) u R) =
      √(R ^ 2 - u) / 8 := by
  rcases le_or_gt u (-64 * δ ^ 2 + η) with huη | huη
  · -- Up to `u₀ + η`, the leaves of `CylinderLeaves/LowerLeaves.lean`.
    subst hC_L
    have hRp := ite_bendRadius_eq_of_mem_Icc hR₀eq hR₀V hu.1 hu.2.1 (-64 * δ ^ 2 + η / 2)
      ⟨hu'.1, huη⟩
    rw [ite_eq_left huη] at h ⊢
    refine smoothedMin_sqrt_sq_sub_div_eight_cylinderCurve_eq_of_le_or_le (M₀ := M₀)
      (R_p := fun u ↦ if u ≤ -64 * δ ^ 2 + η / 2 then R₀ u
        else smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a))
      hw_Q.1 hδ ha.le haδ (by rw [hR_q]; linarith) (hP.differentiable (by simp)) hP' hP₀
      (hS.differentiable (by simp)) hS' hS'' hS₀ (hQ.differentiable (by simp)) hQ₀ hQm hQ'₁
      hQ'₂ hQq hRp ?_ (hV u huη) (by linarith [hr₀.1]) hR_q hr₀.2 (by linarith) hw.1
      (by linarith [hw.2.1]) (by linarith [hu'.1]) (hw_Q.1.trans_le (hcw u hu'.2.le)) hQge hR h
    rw [hRp, smoothedMax_slopeStepRadius_eq hw_R.1 hw_R.2 haδ (by linarith [hr₀.1]) hR_q]
  · -- Past `u₀ + η > u₀ + η / 2`, the radii are those of the data.
    have hm : ¬u ≤ -64 * δ ^ 2 + η / 2 := by linarith [hη.1]
    have hq : cylinderCurve w_Q c V Q (fun u R ↦
          P (R - if u ≤ -64 * δ ^ 2 + η / 2 then R₀ u
            else smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) +
          S (R - smoothedMax w_R C_L
            ((if u ≤ -64 * δ ^ 2 + η / 2 then R₀ u
              else smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) + a + 6 * δ / 5))) u =
        cylinderCurve w_Q c V Q (fun u R ↦
          P (R - smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) +
          S (R - smoothedMax w_R C_L (smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a) + a +
            6 * δ / 5))) u :=
      cylinderCurve_congr (by simp only [ite_eq_right hm])
    rw [ite_eq_right huη.not_ge, hq] at h ⊢
    exact smoothedMin_max_leafOverR_eq_sqrt_of_cylinderLeafData_of_mem_Ioo hδ hγδ hχ₃ hχ₅ hχ₆
      hr₀ hr₀δ (by linarith) hu₃'v.le hvstd hψ₂ hψ₃ hψ₅ hψ₆ hkeep hht hM₁ hM₂ hM₃ hR_q hC_L
      hR_T hη.1 hw.2.1 hw_Q.1 hw_Q.2.1 hw_Q.2.2 hw_R.1 hw_R.2 hu.1 hu.2.1 (by linarith) hQge
      hQnn hP hP0 hPm hP₀ hdP hP' ha haδ hPa' hPa hS hS0 hS'' hS' hS₀ hR₀T hR₀I hR₀eq hcδ hcw
      hVI hV0 ⟨huη, hu'.2⟩ hR h

end SymplecticGeometry

end
