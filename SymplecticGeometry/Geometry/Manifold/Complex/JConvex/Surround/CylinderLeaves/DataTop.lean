/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.OverR
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Curve
public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.BelowCrossing

/-!
# The top cylinder leaves on `[0, 1]`, from the data

A step of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle.lean`). Write `u₀ = -64 δ²`,
`rₐ = 5 δ / 4`, and let `χ`, `ψ`, `u₃'`, `u₁`, `η`, `w`, `w_Q`, `w_R`, `u_V`, `Q`, `P`, `S`,
`R₀`, `c`, `V` and `a` be data with the clauses of `eventually_exists_cylinderLeafData`
(`CylinderLeaves/Data.lean`) that the theorems take. In place of the chain
`u_V < u_T < u₃ < u_B < u₁ < 1` and `u₀ + η < u₃` of the data, they take only its consequences
`u_V ≤ u₁` and `u₀ + η ≤ u₁` (and `u₁ ≤ 1` for the leaf `1`). For the bend radii
`R_p u = smoothedMax w_R (R₀ u) (ψ u rₐ - a)` and
`R_s u = smoothedMax w_R C_L (R_p u + a + 6 δ / 5)`, the profile
`P_u R = P (R - R_p u) + S (R - R_s u)` and the curve `q = cylinderCurve w_Q c V Q P_u`, the
leaf `u` is `ρ u R = smoothedMin w (max δ (leafOverR ψ δ rₐ u₃' u R)) (q u R)`.

From the leaf `u₁` on, the height `ψ u rₐ` is above `χ 1 δ + δ > 1`, the shift `V u` vanishes
(as `u_V ≤ u₁`) and the radius `c u` is at most `δ / 32` (as `u₀ + η ≤ u₁`). So
`smoothedMin_cylinderCurve_eq_of_mem_Icc` (`CylinderLeaves/BelowCrossing.lean`), with
`b = χ 1 δ`, shows that the leaf `u` is the cylinder of radius `c u` over `R ∈ [0, 1]`. Its
remaining hypothesis `1 ≤ R_s u` holds as `R_s u ≥ R_p u + a + 6 δ / 5 ≥ ψ u rₐ + 6 δ / 5`.

## Main results

* `SymplecticGeometry.smoothedMin_max_leafOverR_eq_of_cylinderLeafData`: `ρ u R = c u` for
  `u ≥ u₁` and `R ∈ [0, 1]`;
* `SymplecticGeometry.smoothedMin_max_leafOverR_eq_apply_zero_of_cylinderLeafData`: hence
  `ρ u R = ρ u 0` there;
* `SymplecticGeometry.smoothedMin_max_leafOverR_one_zero_lt_of_cylinderLeafData`: the leaf `1`
  has radius `ρ 1 0 < δ` at `R = 0`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.5 and §4.6.
-/

public section

open Real Set

namespace SymplecticGeometry

variable {χ ψ : ℝ → ℝ → ℝ} {Q P S R₀ c V : ℝ → ℝ} {δ u₃' u₁ η w w_Q w_R u_V a C_L : ℝ}

/-- **The top cylinder leaves are cylinders on `[0, 1]`, from the data.** Let the data satisfy
the clauses of `eventually_exists_cylinderLeafData` that are hypotheses here, and let
`u₀ + η ≤ u₁` and `u_V ≤ u₁`, where `u₀ = -64 δ²`. Write `rₐ = 5 δ / 4`,
`R_p u = smoothedMax w_R (R₀ u) (ψ u rₐ - a)`, `R_s u = smoothedMax w_R C_L (R_p u + a + 6 δ / 5)`,
`P_u R = P (R - R_p u) + S (R - R_s u)` and `q = cylinderCurve w_Q c V Q P_u`. Then at every leaf
`u ≥ u₁` and height `R ∈ [0, 1]`, the cylinder leaf
`smoothedMin w (max δ (leafOverR ψ δ rₐ u₃' u R)) (q u R)` is the radius `c u`. -/
theorem smoothedMin_max_leafOverR_eq_of_cylinderLeafData (hb : 1 < χ 1 δ)
    (hη : -64 * δ ^ 2 + η ≤ u₁) (hu_V : u_V ≤ u₁)
    (hht : ∀ u, u₁ ≤ u → χ 1 δ + δ < ψ u (5 * δ / 4))
    (hw : 0 < w) (hwδ : w ≤ δ / 16) (hw_Q : 0 < w_Q) (hw_R : 0 < w_R)
    (hQ : ∀ x, 0 ≤ Q x) (hP : EqOn P 0 (Iic 0)) (ha : a ≤ δ)
    (hS : EqOn S (fun _ ↦ 0) (Iic 0)) (hcδ : ∀ u, -64 * δ ^ 2 + η ≤ u → c u ≤ δ / 32)
    (hV : ∀ u, u_V ≤ u → V u = 0) {u : ℝ} (hu : u₁ ≤ u) {R : ℝ} (hR : R ∈ Icc (0 : ℝ) 1) :
    smoothedMin w (max δ (leafOverR ψ δ (5 * δ / 4) u₃' u R))
      (cylinderCurve w_Q c V Q (cylinderProfile P S
        (fun u ↦ smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a))
        (fun u ↦ smoothedMax w_R C_L
          (smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a) + a + 6 * δ / 5))) u R) = c u := by
  have hht' := hht u hu
  have hRs : 1 ≤ smoothedMax w_R C_L (smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a) + a +
      6 * δ / 5) := by
    linarith [le_smoothedMax_right hw_R (R₀ u) (ψ u (5 * δ / 4) - a),
      le_smoothedMax_right hw_R C_L
        (smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a) + a + 6 * δ / 5)]
  simp only [cylinderProfile_def]
  exact smoothedMin_cylinderCurve_eq_of_mem_Icc (R_a := fun u ↦ ψ u (5 * δ / 4))
    (R_s := fun u ↦ smoothedMax w_R C_L (smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a) + a +
      6 * δ / 5))
    (g := fun R ↦ max δ (leafOverR ψ δ (5 * δ / 4) u₃' u R)) hw_Q hw hwδ hw_R ha hb hP hS
    (hV u (hu_V.trans hu)) (hcδ u (hη.trans hu)) hht' hRs
    (fun R _ ↦ hQ R) (fun _ _ ↦ le_max_left _ _) R hR

/-- **The `u₁` clause, from the data.** Let the data satisfy the clauses of
`eventually_exists_cylinderLeafData` that are hypotheses here, and let `u₀ + η ≤ u₁` and
`u_V ≤ u₁`, where `u₀ = -64 δ²`. Write `rₐ = 5 δ / 4`,
`R_p u = smoothedMax w_R (R₀ u) (ψ u rₐ - a)`, `R_s u = smoothedMax w_R C_L (R_p u + a + 6 δ / 5)`,
`P_u R = P (R - R_p u) + S (R - R_s u)` and `q = cylinderCurve w_Q c V Q P_u`. Then at every leaf
`u ≥ u₁` the cylinder leaf `R ↦ smoothedMin w (max δ (leafOverR ψ δ rₐ u₃' u R)) (q u R)` is
constant on `[0, 1]`. -/
theorem smoothedMin_max_leafOverR_eq_apply_zero_of_cylinderLeafData (hb : 1 < χ 1 δ)
    (hη : -64 * δ ^ 2 + η ≤ u₁) (hu_V : u_V ≤ u₁)
    (hht : ∀ u, u₁ ≤ u → χ 1 δ + δ < ψ u (5 * δ / 4))
    (hw : 0 < w) (hwδ : w ≤ δ / 16) (hw_Q : 0 < w_Q) (hw_R : 0 < w_R)
    (hQ : ∀ x, 0 ≤ Q x) (hP : EqOn P 0 (Iic 0)) (ha : a ≤ δ)
    (hS : EqOn S (fun _ ↦ 0) (Iic 0)) (hcδ : ∀ u, -64 * δ ^ 2 + η ≤ u → c u ≤ δ / 32)
    (hV : ∀ u, u_V ≤ u → V u = 0) {u : ℝ} (hu : u₁ ≤ u) {R : ℝ} (hR : R ∈ Icc (0 : ℝ) 1) :
    smoothedMin w (max δ (leafOverR ψ δ (5 * δ / 4) u₃' u R))
      (cylinderCurve w_Q c V Q (cylinderProfile P S
        (fun u ↦ smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a))
        (fun u ↦ smoothedMax w_R C_L
          (smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a) + a + 6 * δ / 5))) u R) =
    smoothedMin w (max δ (leafOverR ψ δ (5 * δ / 4) u₃' u 0))
      (cylinderCurve w_Q c V Q (cylinderProfile P S
        (fun u ↦ smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a))
        (fun u ↦ smoothedMax w_R C_L
          (smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a) + a + 6 * δ / 5))) u 0) := by
  rw [smoothedMin_max_leafOverR_eq_of_cylinderLeafData hb hη hu_V hht hw hwδ hw_Q hw_R
      hQ hP ha hS hcδ hV hu hR,
    smoothedMin_max_leafOverR_eq_of_cylinderLeafData hb hη hu_V hht hw hwδ hw_Q hw_R
      hQ hP ha hS hcδ hV hu ⟨le_rfl, zero_le_one⟩]

/-- **The radius of the leaf `1`, from the data.** Let the data satisfy the clauses of
`eventually_exists_cylinderLeafData` that are hypotheses here, and let `u₀ + η ≤ u₁`,
`u_V ≤ u₁` and `u₁ ≤ 1`, where `u₀ = -64 δ²`. Write `rₐ = 5 δ / 4`,
`R_p u = smoothedMax w_R (R₀ u) (ψ u rₐ - a)`, `R_s u = smoothedMax w_R C_L (R_p u + a + 6 δ / 5)`,
`P_u R = P (R - R_p u) + S (R - R_s u)` and `q = cylinderCurve w_Q c V Q P_u`. Then the cylinder
leaf `1` at the height `R = 0`, `smoothedMin w (max δ (leafOverR ψ δ rₐ u₃' 1 0)) (q 1 0)`, is
less than `δ`. -/
theorem smoothedMin_max_leafOverR_one_zero_lt_of_cylinderLeafData (hb : 1 < χ 1 δ)
    (hη : -64 * δ ^ 2 + η ≤ u₁) (hu_V : u_V ≤ u₁) (hu₁ : u₁ ≤ 1)
    (hht : ∀ u, u₁ ≤ u → χ 1 δ + δ < ψ u (5 * δ / 4))
    (hw : 0 < w) (hwδ : w ≤ δ / 16) (hw_Q : 0 < w_Q) (hw_R : 0 < w_R)
    (hQ : ∀ x, 0 ≤ Q x) (hP : EqOn P 0 (Iic 0)) (ha : a ≤ δ)
    (hS : EqOn S (fun _ ↦ 0) (Iic 0)) (hcδ : ∀ u, -64 * δ ^ 2 + η ≤ u → c u ≤ δ / 32)
    (hV : ∀ u, u_V ≤ u → V u = 0) :
    smoothedMin w (max δ (leafOverR ψ δ (5 * δ / 4) u₃' 1 0))
      (cylinderCurve w_Q c V Q (cylinderProfile P S
        (fun u ↦ smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a))
        (fun u ↦ smoothedMax w_R C_L
          (smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a) + a + 6 * δ / 5))) 1 0) < δ := by
  rw [smoothedMin_max_leafOverR_eq_of_cylinderLeafData hb hη hu_V hht hw hwδ hw_Q hw_R
      hQ hP ha hS hcδ hV hu₁ ⟨le_rfl, zero_le_one⟩]
  linarith [hcδ 1 (hη.trans hu₁)]

end SymplecticGeometry

end
