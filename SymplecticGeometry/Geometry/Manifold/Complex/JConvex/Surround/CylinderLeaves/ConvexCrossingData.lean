/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.OverR
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Curve
public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax
import SymplecticGeometry.Analysis.Calculus.ContDiff.Prod
import SymplecticGeometry.Analysis.SpecialFunctions.Sqrt
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.ConvexCrossing
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.DataSigns
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.RadiusBound
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.StruweSlope

/-!
# The cylinder leaves `u ≥ u_T` are convex shapes over `R`, from the data

A step of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle.lean`). Write `u₀ = -64 δ²`,
`rₐ = 5 δ / 4`, and let the data satisfy the clauses of `eventually_exists_cylinderLeafData`
(`CylinderLeaves/Data.lean`). With the bend radii `R_p u = smoothedMax w_R (R₀ u) (ψ u rₐ - a)`
and `R_s u = smoothedMax w_R C_L (R_p u + a + 6 δ / 5)`, the profile
`P_u R = P (R - R_p u) + S (R - R_s u)` and the curve `q = cylinderCurve w_Q c V Q P_u`, the leaf
`u` is `ρ u R = smoothedMin w (max δ (leafOverR ψ δ rₐ u₃' u R)) (q u R)`. This file shows that
for `u ∈ [u_T, u₂)` each leaf satisfies the criterion over `R` at every height `R > 0`.

From `u_T` on, `R₀ u = R_T = 40 (r₀ + 2 δ)`, so the radii are those of
`isConvexShapeOverRAt_smoothedMin_max_leafOverR_cylinderCurve_of_eq_smoothedMax`
(`CylinderLeaves/ConvexCrossing.lean`), which chooses between the two cases of the crossing.
Its hypotheses on the leaf come from the data:

* the leaf `ψ u` is a convex shape above its corner (`isConvexShapeAt_of_cylinderLeafData` and
  `forall_isConvexShapeAt_and_lt_of_mem_union`), smooth on `[rₐ, ∞)`, and tends to `∞`
  (`Real.tendsto_atTop_of_eq_sqrt_mul_sq_add`);
* its slope is at least `14 / 15` on `(rₐ, 3 δ)`
  (`fourteen_div_fifteen_le_deriv_of_eq_gluedLeafFamily`, `CylinderLeaves/StruweSlope.lean`);
* the leaf over `R` lies below `R / 8 + r₀ + δ` past `ψ u rₐ` (`leafOverR_le`,
  `CylinderLeaves/RadiusBound.lean`), for which the lowest leaf `ψ u₀`, the leaf
  `χ (-8 δ) = √(64 r² - 64 δ²)`, is nonnegative;
* its slope is at most `M₀` from `ψ u (3 δ)` on, and either below `1.55` past `ψ u rₐ` (the
  leaves `u ≤ u_B - ε`) or `100 (r₀ + δ) - 2 δ ≤ ψ u rₐ` (the leaves `u > u_B - ε`), by the
  clauses of the data.

The curve `q u` is smooth in `R` by `contDiff_cylinderCurve`, applied to the profile of the leaf
`u` alone, as `R_p` need not be smooth below `u₀`.

The construction follows the surrounding foliation of Cieliebak and Eliashberg, §4.5–4.6, but
the book has no counterpart of this step.

## Main results

* `SymplecticGeometry.isConvexShapeOverRAt_smoothedMin_max_leafOverR_of_cylinderLeafData`: the
  leaves `u ∈ [u_T, u₂)` satisfy the criterion over `R` at every `R > 0`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.5 and §4.6.
-/

public section

open Real Set Filter Topology
open scoped ContDiff

namespace SymplecticGeometry

variable {χ ψ : ℝ → ℝ → ℝ} {δ γ r₀ u₃ u₃' v uB ε u₄ u₂ M₀ R_q C_L R_T : ℝ}
  {η w w_Q w_R u_V u_T a : ℝ} {Q P S R₀ c V : ℝ → ℝ}

/-- **The cylinder leaves `u ≥ u_T` are convex shapes over `R`, from the data.** Let
`u₀ = -64 δ²` and `rₐ = 5 δ / 4`, and let the data satisfy the clauses of
`eventually_exists_cylinderLeafData` that are hypotheses here. For `u_T ≤ u < u₂` and every
height `R > 0`, the leaf `R ↦ smoothedMin w (max δ (leafOverR ψ δ rₐ u₃' u R)) (q u R)`, with
`q = cylinderCurve w_Q c V Q P_u`, `P_u R = P (R - R_p u) + S (R - R_s u)`,
`R_p u = smoothedMax w_R (R₀ u) (ψ u rₐ - a)` and
`R_s u = smoothedMax w_R C_L (R_p u + a + 6 δ / 5)`, satisfies the criterion over `R` at `R`. -/
theorem isConvexShapeOverRAt_smoothedMin_max_leafOverR_of_cylinderLeafData (hδ : 0 < δ)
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
    (hwδ : w ≤ δ / 16) (hw_Q₀ : 0 < w_Q) (hw_Qw : w_Q ≤ w / 1000) (hw_R₀ : 0 < w_R)
    (hw_R : w_R ≤ δ / 100)
    (hη : 0 < η) (hu_V : -64 * δ ^ 2 + η < u_V) (hu_T : u_V < u_T)
    (hQ : ContDiff ℝ ∞ Q) (hQl : ∀ x, (x - 3 * R_q) / 2 ≤ Q x) (hQ0 : ∀ x, 0 ≤ Q x)
    (hP : ContDiff ℝ ∞ P) (hP0 : EqOn P 0 (Iic 0)) (hPm : Monotone P) (hdP : Monotone (deriv P))
    (hdPa : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a)) (ha₀ : 0 < a) (ha : a ≤ δ)
    (hPa' : 3 * δ / 5 ≤ P a) (hPa : P a ≤ 7 * δ / 8)
    (hddP : ∀ x, deriv (deriv P) x ≤ 1 / (2 * (δ / 32 + P x)))
    (hS : ContDiff ℝ ∞ S) (hS0 : EqOn S (fun _ ↦ 0) (Iic 0))
    (hdS : EqOn (deriv S) (fun _ ↦ M₀ - 7 / 4) (Ici (δ / 5)))
    (hdSI : ∀ x, deriv S x ∈ Icc 0 (M₀ - 7 / 4))
    (hR₀T : EqOn R₀ (fun _ ↦ R_T) (Ici u_T))
    (hc : ContDiff ℝ ∞ c) (hcδ : ∀ u, -64 * δ ^ 2 + η ≤ u → c u ≤ δ / 32)
    (hcw : ∀ u ≤ u₂, w_Q ≤ c u)
    (hV : ContDiff ℝ ∞ V) (hV0 : ∀ u, u_V ≤ u → V u = 0)
    {u : ℝ} (hu : u ∈ Ico u_T u₂) {R : ℝ} (hR : 0 < R) :
    IsConvexShapeOverRAt (fun R ↦ smoothedMin w (max δ (leafOverR ψ δ (5 * δ / 4) u₃' u R))
      (cylinderCurve w_Q c V Q (fun u R ↦
        P (R - smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) +
        S (R - smoothedMax w_R C_L (smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a) + a +
          6 * δ / 5))) u R)) R := by
  subst hC_L hR_T hR_q
  have hηu : -64 * δ ^ 2 + η < u := by linarith [hu.1]
  have hu₀ : -64 * δ ^ 2 < u := by linarith
  have huc : u ∈ Icc (-64 * δ ^ 2) u₂ := ⟨hu₀.le, hu.2.le⟩
  have hδrₐ : δ < 5 * δ / 4 := by linarith
  have hu₃'u₂ : u₃' ≤ u₂ := by linarith
  -- The leaves are convex shapes on the set of `CylinderLeaves/OverR.lean`.
  have hconv := isConvexShapeAt_of_cylinderLeafData (u₂ := u₂) hδ.le hχ₅ (by linarith) hψ₅ hkeep
  have hconvu := (forall_isConvexShapeAt_and_lt_of_mem_union (u := u) (r := 5 * δ / 4 + 1)
    hδrₐ.le hconv (Or.inr ⟨⟨hu₀, hu.2⟩, by simp⟩) (fun _ h ↦ h.2) fun _ h ↦ ⟨h.1.1, h.2⟩).1
  have hψu := hψ₂.uncurry_left u huc
  -- The lowest leaf is `χ (-8 δ)`, which is nonnegative.
  have h₀ : ∀ r, 5 * δ / 4 ≤ r → 0 ≤ ψ (-64 * δ ^ 2) r := fun r _ ↦ by
    have hs : signedSqrt (-64 * δ ^ 2) = -8 * δ := by
      rw [← signedSqrt_mul_abs (-8 * δ), abs_of_neg (by linarith)]
      ring_nf
    rw [hkeep _ (by linarith), gluedLeafFamily_of_le_one (by nlinarith), hs, hχ₆]
    exact Real.sqrt_nonneg _
  have hstd : ∀ u' ∈ Icc (-64 * δ ^ 2) u₃, ∀ r, r₀ ≤ r → ψ u' r = √(64 * r ^ 2 + u') :=
    fun u' hu' r hr ↦ by
      rw [hkeep u' (by linarith [hu'.2]), hvstd u' ⟨hu'.1, by linarith [hu'.2]⟩ r hr]
  -- The radius `R₀ u` is `R_T` from `u_T` on.
  have hRu : R₀ u = 5 * (8 * (r₀ + 2 * δ)) := hR₀T (mem_Ici.2 hu.1)
  -- The curve `q u` is smooth in `R`: it is the curve of the profile of the leaf `u` alone.
  set p : ℝ := smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)
  set s : ℝ := smoothedMax w_R (6 * (8 * (r₀ + 2 * δ))) (p + a + 6 * δ / 5)
  have hq : ContDiff ℝ 2 (cylinderCurve w_Q c V Q (fun u R ↦
      P (R - smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) +
      S (R - smoothedMax w_R (6 * (8 * (r₀ + 2 * δ)))
        (smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a) + a + 6 * δ / 5))) u) := by
    rw [cylinderCurve_congr (P' := fun _ R ↦ P (R - p) + S (R - s)) rfl]
    have h := contDiff_cylinderCurve (n := 2) w_Q (P := fun _ R ↦ P (R - p) + S (R - s))
      (hc.of_le (by simp)) (hV.of_le (by simp)) (hQ.of_le (by simp))
      (((hP.of_le (by simp)).comp (contDiff_snd.sub contDiff_const)).add
        ((hS.of_le (by simp)).comp (contDiff_snd.sub contDiff_const)))
    exact h.comp (contDiff_const.prodMk contDiff_id)
  refine isConvexShapeOverRAt_smoothedMin_max_leafOverR_cylinderCurve_of_eq_smoothedMax
    (R_p := fun u ↦ smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a))
    (R_s := fun u ↦ smoothedMax w_R (6 * (8 * (r₀ + 2 * δ)))
      (smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a) + a + 6 * δ / 5))
    (N := 100) (M₀ := M₀) hw_Q₀ hw_Qw hwδ (by linarith [hr₀.1]) ha₀.le ha hw_R₀ hw_R le_rfl
    (by rw [hRu]; ring_nf) (by ring_nf)
    (hP.differentiable (by simp)) hPm hP0 hdP hdPa hPa hPa' hddP (fun x hx ↦ hS0 hx)
    (hS.differentiable (by simp)) (fun x ↦ (hdSI x).1) (fun x hx ↦ (hdS (mem_Ici.2 hx)).ge)
    (fun x ↦ by linarith [hQl x]) hQ0 (hV0 u (by linarith [hu.1]))
    (hw_Q₀.trans_le (hcw u hu.2.le)) (hcδ u hηu.le) hq hδrₐ.le le_rfl hconvu
    (hψu.continuousOn.continuousWithinAt self_mem_Ici)
    (Real.tendsto_atTop_of_eq_sqrt_mul_sq_add (by norm_num) (hψ₆ u hu₀.le))
    (fun r hr ↦ (hψu.contDiffAt (Ici_mem_nhds hr)).of_le (by simp))
    (fun r hr ↦ fourteen_div_fifteen_le_deriv_of_eq_gluedLeafFamily (r₁ := 5 * δ / 4) (r₂ := γ) hδ
      ((hχ₂ 1 ⟨by linarith, le_rfl⟩).differentiableOn (by simp)) hχ₉ hu₃₀.le hδrₐ.le
      (by linarith [hr₀.2]) hu₃'u₂ hu₄₂.le hu₂δ (hε.trans (min_le_left _ _)) hψ₁ hψ₁₀ hkeep
      (Or.inr ⟨huc, hr.1, hr.2.le⟩))
    (fun R' hR' ↦ leafOverR_le hδ.le hδrₐ hψ₂ hψ₃ hconv hstd h₀ le_rfl hu₃₀.le
      (by linarith) ⟨hu₀, hu.2⟩ hR'.le fun _ ↦ hR')
    (hM₁ u huc) ?_ hR
  rcases le_or_gt u (uB - ε) with h | h
  · exact Or.inl (hM₃ u ⟨hu₀, h⟩)
  · exact Or.inr (hht₁ u h)

end SymplecticGeometry

end
