/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax.Basic
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Curve

/-!
# The bend radii of the assembled cylinder leaves

A step of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle/Basic.lean`). The profile of the
assembled cylinder leaves bends at two radii, which depend on the parameter `u` of the leaf:

* the bend radius `cylinderBendRadius R₀ ψ rₐ a w_R m u`, which is `R₀ u` for `u ≤ m` and
  `smoothedMax w_R (R₀ u) (ψ u rₐ - a)` for `m < u`;
* the radius of the slope step
  `cylinderSlopeStepRadius R₀ ψ rₐ a w_R m C_L δ u = smoothedMax w_R C_L (R_p u + a + 6 δ / 5)`,
  `R_p` being the bend radius.

Past `m`, the bend radius is that of the data of `eventually_exists_cylinderLeafData`
(`CylinderLeaves/Data.lean`); below `m`, it is `R₀`, which makes it smooth and monotone on the
whole line (`contDiff_cylinderBendRadius`, `monotone_cylinderBendRadius`,
`CylinderLeaves/DataSigns.lean`).

## Main results

* `SymplecticGeometry.cylinderBendRadius_of_le`, `SymplecticGeometry.cylinderBendRadius_of_lt`:
  the two cases of the bend radius;
* `SymplecticGeometry.cylinderCurve_cylinderBendRadius_of_lt`: past `m`, the curve
  `cylinderCurve` on the two radii is the one on their `smoothedMax` forms;
* `SymplecticGeometry.cylinderBendRadius_eq_of_mem_Icc`,
  `SymplecticGeometry.cylinderSlopeStepRadius_eq_of_mem_Icc`: up to `u₀ + η`, with the data,
  the radii are those of the bottom leaf, `R_q` and `C_L = 6 R_q`;
* `SymplecticGeometry.apply_le_cylinderBendRadius_add`,
  `SymplecticGeometry.cylinderBendRadius_add_le_cylinderSlopeStepRadius`: the two bounds
  `ψ u rₐ ≤ R_p u + a` past `m` and `R_p u + a ≤ R_s u`;
* `SymplecticGeometry.le_cylinderBendRadius`: a lower bound on `R₀ u` is one on the bend radius.

The construction follows the surrounding foliation of Cieliebak and Eliashberg, §4.5–4.6, but
the book has no counterpart of this step.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.5 and §4.6.
-/

public section

open Set

namespace SymplecticGeometry

/-- The bend radius of the assembled cylinder leaves: `R₀ u` for `u ≤ m`, and
`smoothedMax w_R (R₀ u) (ψ u rₐ - a)` for `m < u`. -/
noncomputable def cylinderBendRadius (R₀ : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) (rₐ a w_R m : ℝ) (u : ℝ) : ℝ :=
  if u ≤ m then R₀ u else smoothedMax w_R (R₀ u) (ψ u rₐ - a)

/-- The radius of the slope step of the assembled cylinder leaves:
`smoothedMax w_R C_L (R_p u + a + 6 δ / 5)`, for `R_p = cylinderBendRadius R₀ ψ rₐ a w_R m`. -/
noncomputable def cylinderSlopeStepRadius (R₀ : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) (rₐ a w_R m C_L δ : ℝ)
    (u : ℝ) : ℝ :=
  smoothedMax w_R C_L (cylinderBendRadius R₀ ψ rₐ a w_R m u + a + 6 * δ / 5)

variable {R₀ : ℝ → ℝ} {ψ : ℝ → ℝ → ℝ} {rₐ a w_R m C_L δ u : ℝ}

theorem cylinderBendRadius_def (R₀ : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) (rₐ a w_R m u : ℝ) :
    cylinderBendRadius R₀ ψ rₐ a w_R m u =
      if u ≤ m then R₀ u else smoothedMax w_R (R₀ u) (ψ u rₐ - a) := (rfl)

theorem cylinderSlopeStepRadius_def (R₀ : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) (rₐ a w_R m C_L δ u : ℝ) :
    cylinderSlopeStepRadius R₀ ψ rₐ a w_R m C_L δ u =
      smoothedMax w_R C_L (cylinderBendRadius R₀ ψ rₐ a w_R m u + a + 6 * δ / 5) := (rfl)

/-- Up to `m`, the bend radius is `R₀`. -/
theorem cylinderBendRadius_of_le (hu : u ≤ m) : cylinderBendRadius R₀ ψ rₐ a w_R m u = R₀ u := by
  rw [cylinderBendRadius_def, ite_eq_left hu]

/-- Past `m`, the bend radius is `smoothedMax w_R (R₀ u) (ψ u rₐ - a)`. -/
theorem cylinderBendRadius_of_lt (hu : m < u) :
    cylinderBendRadius R₀ ψ rₐ a w_R m u = smoothedMax w_R (R₀ u) (ψ u rₐ - a) := by
  rw [cylinderBendRadius_def, ite_eq_right hu.not_ge]

/-- Past `m`, the curve `cylinderCurve w_Q c V Q` on the profile `cylinderProfile P S R_p R_s`,
for the bend radius `R_p` and the radius of the slope step `R_s`, is the curve on the profile with
`R_p u = smoothedMax w_R (R₀ u) (ψ u rₐ - a)` and
`R_s u = smoothedMax w_R C_L (R_p u + a + 6 δ / 5)`. -/
theorem cylinderCurve_cylinderBendRadius_of_lt (w_Q : ℝ) (c V Q P S : ℝ → ℝ) (hu : m < u) :
    cylinderCurve w_Q c V Q (cylinderProfile P S (cylinderBendRadius R₀ ψ rₐ a w_R m)
      (cylinderSlopeStepRadius R₀ ψ rₐ a w_R m C_L δ)) u =
    cylinderCurve w_Q c V Q (cylinderProfile P S (fun u ↦ smoothedMax w_R (R₀ u) (ψ u rₐ - a))
      (fun u ↦ smoothedMax w_R C_L (smoothedMax w_R (R₀ u) (ψ u rₐ - a) + a + 6 * δ / 5))) u :=
  cylinderCurve_congr (by
    simp only [cylinderProfile_def, cylinderSlopeStepRadius_def, cylinderBendRadius_of_lt hu])

/-- For `w_R > 0`, past `m`, the bend radius is at least `ψ u rₐ - a`. -/
theorem apply_le_cylinderBendRadius_add (hw_R : 0 < w_R) (hu : m < u) :
    ψ u rₐ ≤ cylinderBendRadius R₀ ψ rₐ a w_R m u + a := by
  rw [cylinderBendRadius_of_lt hu]
  linarith [le_smoothedMax_right hw_R (R₀ u) (ψ u rₐ - a)]

/-- For `w_R > 0`, a lower bound `R_q ≤ R₀ u` is one of the bend radius at `u` too. -/
theorem le_cylinderBendRadius {R_q : ℝ} (hw_R : 0 < w_R) (h : R_q ≤ R₀ u) :
    R_q ≤ cylinderBendRadius R₀ ψ rₐ a w_R m u := by
  rw [cylinderBendRadius_def]
  split_ifs
  exacts [h, h.trans (le_smoothedMax_left hw_R _ _)]

/-- For `δ ≥ 0` and `w_R > 0`, the radius of the slope step is at least the bend radius plus
`a`. -/
theorem cylinderBendRadius_add_le_cylinderSlopeStepRadius (hδ : 0 ≤ δ) (hw_R : 0 < w_R) :
    cylinderBendRadius R₀ ψ rₐ a w_R m u + a ≤ cylinderSlopeStepRadius R₀ ψ rₐ a w_R m C_L δ u := by
  rw [cylinderSlopeStepRadius_def]
  linarith [le_smoothedMax_right hw_R C_L (cylinderBendRadius R₀ ψ rₐ a w_R m u + a + 6 * δ / 5)]

/-- If the bend radius is `Cⁿ`, so is the radius of the slope step. -/
theorem contDiff_cylinderSlopeStepRadius {n : ℕ∞}
    (h : ContDiff ℝ n (cylinderBendRadius R₀ ψ rₐ a w_R m)) :
    ContDiff ℝ n (cylinderSlopeStepRadius R₀ ψ rₐ a w_R m C_L δ) :=
  ContDiff.smoothedMax contDiff_const ((h.add contDiff_const).add contDiff_const) w_R

/-- If the bend radius is monotone, so is the radius of the slope step. -/
theorem monotone_cylinderSlopeStepRadius (h : Monotone (cylinderBendRadius R₀ ψ rₐ a w_R m)) :
    Monotone (cylinderSlopeStepRadius R₀ ψ rₐ a w_R m C_L δ) := fun x y hxy ↦
  smoothedMax_le_smoothedMax le_rfl (by linarith [h hxy])

variable {η u_V u_T R_q r₀ : ℝ}

/-- **The bend radius up to `u₀ + η`.** Let `smoothedMax w_R (R₀ u) (ψ u (5 δ / 4) - a)` agree
with `R₀ u` on `[u₀, u_T]`, `u₀ = -64 δ²`, and `R₀ = R_q` on `(-∞, u_V]`, with
`u₀ + η < u_V < u_T`, as in `eventually_exists_cylinderLeafData`. Then for `u ∈ [u₀, u₀ + η]`
and every `m`, the bend radius is `R_q` at `u`. -/
theorem cylinderBendRadius_eq_of_mem_Icc
    (hR₀eq : EqOn (fun u ↦ smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) R₀
      (Icc (-64 * δ ^ 2) u_T))
    (hR₀V : EqOn R₀ (fun _ ↦ R_q) (Iic u_V)) (hu_V : -64 * δ ^ 2 + η < u_V) (hu_VT : u_V < u_T)
    (m : ℝ) (hu : u ∈ Icc (-64 * δ ^ 2) (-64 * δ ^ 2 + η)) :
    cylinderBendRadius R₀ ψ (5 * δ / 4) a w_R m u = R_q := by
  rcases le_or_gt u m with h | h
  · rw [cylinderBendRadius_of_le h]
    exact hR₀V (mem_Iic.2 (by linarith [hu.2]))
  · rw [cylinderBendRadius_of_lt h]
    exact (hR₀eq ⟨hu.1, by linarith [hu.2]⟩).trans (hR₀V (mem_Iic.2 (by linarith [hu.2])))

/-- **The radius of the slope step up to `u₀ + η`.** With the hypotheses of
`cylinderBendRadius_eq_of_mem_Icc`, and `0 < w_R ≤ δ / 100`, `a ≤ δ`, `R_q = 8 (r₀ + 2 δ)` with
`0 ≤ r₀` and `C_L = 6 R_q`, as in `eventually_exists_cylinderLeafData`, the radius of the slope
step is `C_L` at every `u ∈ [u₀, u₀ + η]`, `u₀ = -64 δ²`, for every `m`. -/
theorem cylinderSlopeStepRadius_eq_of_mem_Icc
    (hR₀eq : EqOn (fun u ↦ smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) R₀
      (Icc (-64 * δ ^ 2) u_T))
    (hR₀V : EqOn R₀ (fun _ ↦ R_q) (Iic u_V)) (hu_V : -64 * δ ^ 2 + η < u_V) (hu_VT : u_V < u_T)
    (hw_R : 0 < w_R) (hw_Rδ : w_R ≤ δ / 100) (haδ : a ≤ δ) (hr₀ : 0 ≤ r₀)
    (hR_q : R_q = 8 * (r₀ + 2 * δ)) (hC_L : C_L = 6 * R_q)
    (m : ℝ) (hu : u ∈ Icc (-64 * δ ^ 2) (-64 * δ ^ 2 + η)) :
    cylinderSlopeStepRadius R₀ ψ (5 * δ / 4) a w_R m C_L δ u = C_L := by
  rw [cylinderSlopeStepRadius_def, cylinderBendRadius_eq_of_mem_Icc hR₀eq hR₀V hu_V hu_VT m hu,
    hC_L]
  exact smoothedMax_eq_left hw_R (by rw [hR_q]; linarith)

end SymplecticGeometry

end
