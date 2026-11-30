/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Curve
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.OverR

/-!
# The assembled cylinder leaf

A step of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle.lean`). The leaf `u` of the
cylinder foliation is the smoothed minimum of width `w`

`assembledCylinderLeaf w ψ δ rₐ u₃' s w_Q c V Q P S R_p R_s u R = smoothedMin w (ρ̂ u R) (q u R)`

of the curve `q = cylinderCurve w_Q c V Q P_u` (`CylinderLeaves/Curve.lean`), for the profile
`P_u R = P (R - R_p u) + S (R - R_s u)`, and of `ρ̂ u R`, which switches at `s`: it is the
standard leaf `√(R ^ 2 - u) / 8` for `u ≤ s` and the clamped leaf over `R`,
`max δ (leafOverR ψ δ rₐ u₃' u R)` (`CylinderLeaves/OverR.lean`), for `s < u`.

The radii `R_p` and `R_s` are arbitrary here; the leaves of the construction take for them
`cylinderBendRadius` and `cylinderSlopeStepRadius` (`CylinderLeaves/Radii.lean`), with the
switch at `s = u₀ + η`.

## Main definitions

* `SymplecticGeometry.assembledCylinderLeaf`: the assembled cylinder leaf.

## Main results

* `SymplecticGeometry.assembledCylinderLeaf_of_le`,
  `SymplecticGeometry.assembledCylinderLeaf_of_lt`: its two branches, and
  `SymplecticGeometry.assembledCylinderLeaf_eq_of_le`,
  `SymplecticGeometry.assembledCylinderLeaf_eq_of_lt`: the same as functions of `R`.

The construction follows the surrounding foliation of Cieliebak and Eliashberg, §4.5–4.6, but
the book has no counterpart of this step.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.5 and §4.6.
-/

public section

namespace SymplecticGeometry

/-- The assembled cylinder leaf: the smoothed minimum of width `w` of the curve
`cylinderCurve w_Q c V Q P_u u R`, with `P_u R = P (R - R_p u) + S (R - R_s u)`, and of the
standard leaf `√(R ^ 2 - u) / 8` for `u ≤ s`, or of the clamped leaf over `R`,
`max δ (leafOverR ψ δ rₐ u₃' u R)`, for `s < u`. -/
noncomputable def assembledCylinderLeaf (w : ℝ) (ψ : ℝ → ℝ → ℝ) (δ rₐ u₃' s w_Q : ℝ)
    (c V Q P S R_p R_s : ℝ → ℝ) (u R : ℝ) : ℝ :=
  smoothedMin w (if u ≤ s then √(R ^ 2 - u) / 8 else max δ (leafOverR ψ δ rₐ u₃' u R))
    (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R)

variable {w δ rₐ u₃' s w_Q u R : ℝ} {ψ : ℝ → ℝ → ℝ} {c V Q P S R_p R_s : ℝ → ℝ}

theorem assembledCylinderLeaf_def (w : ℝ) (ψ : ℝ → ℝ → ℝ) (δ rₐ u₃' s w_Q : ℝ)
    (c V Q P S R_p R_s : ℝ → ℝ) (u R : ℝ) :
    assembledCylinderLeaf w ψ δ rₐ u₃' s w_Q c V Q P S R_p R_s u R =
      smoothedMin w (if u ≤ s then √(R ^ 2 - u) / 8 else max δ (leafOverR ψ δ rₐ u₃' u R))
        (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R) := (rfl)

/-- Up to the switch `s`, the assembled cylinder leaf is the smoothed minimum of the standard
leaf `√(R ^ 2 - u) / 8` and the curve. -/
theorem assembledCylinderLeaf_of_le (hu : u ≤ s) :
    assembledCylinderLeaf w ψ δ rₐ u₃' s w_Q c V Q P S R_p R_s u R =
      smoothedMin w (√(R ^ 2 - u) / 8)
        (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R) := by
  rw [assembledCylinderLeaf_def, ite_eq_left hu]

/-- Past the switch `s`, the assembled cylinder leaf is the smoothed minimum of the clamped
leaf over `R`, `max δ (leafOverR ψ δ rₐ u₃' u R)`, and the curve. -/
theorem assembledCylinderLeaf_of_lt (hu : s < u) :
    assembledCylinderLeaf w ψ δ rₐ u₃' s w_Q c V Q P S R_p R_s u R =
      smoothedMin w (max δ (leafOverR ψ δ rₐ u₃' u R))
        (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R) := by
  rw [assembledCylinderLeaf_def, ite_eq_right hu.not_ge]

/-- Up to the switch `s`, the assembled cylinder leaf `u`, as a function of `R`, is the smoothed
minimum of the standard leaf `√(R ^ 2 - u) / 8` and the curve. -/
theorem assembledCylinderLeaf_eq_of_le (hu : u ≤ s) :
    assembledCylinderLeaf w ψ δ rₐ u₃' s w_Q c V Q P S R_p R_s u = fun R ↦
      smoothedMin w (√(R ^ 2 - u) / 8)
        (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R) :=
  funext fun _ ↦ assembledCylinderLeaf_of_le hu

/-- Past the switch `s`, the assembled cylinder leaf `u`, as a function of `R`, is the smoothed
minimum of the clamped leaf over `R`, `max δ (leafOverR ψ δ rₐ u₃' u R)`, and the curve. -/
theorem assembledCylinderLeaf_eq_of_lt (hu : s < u) :
    assembledCylinderLeaf w ψ δ rₐ u₃' s w_Q c V Q P S R_p R_s u = fun R ↦
      smoothedMin w (max δ (leafOverR ψ δ rₐ u₃' u R))
        (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R) :=
  funext fun _ ↦ assembledCylinderLeaf_of_lt hu

end SymplecticGeometry

end
