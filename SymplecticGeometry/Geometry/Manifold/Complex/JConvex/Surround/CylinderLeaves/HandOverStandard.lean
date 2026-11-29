/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.OverR
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Curve
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Glued
public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Relabel
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.UpperLeaves

/-!
# The standard clause of the hand-over cylinder leaves, from the data

A step of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle.lean`). Write `u₀ = -64 δ²`,
`rₐ = 5 δ / 4`, and let `χ`, `ψ`, `r₀`, `u₃'`, `η`, `w`, `w_Q`, `w_R`, `u_T`, `Q`, `P`, `S`,
`R₀`, `c`, `V` and `a` be data with the clauses of `eventually_exists_cylinderLeafData`
(`CylinderLeaves/Data.lean`). With the bend radii `R_p u = smoothedMax w_R (R₀ u) (ψ u rₐ - a)`
and `R_s u = smoothedMax w_R C_L (R_p u + a + 6 δ / 5)`, the profile
`P_u R = P (R - R_p u) + S (R - R_s u)` and the curve `q = cylinderCurve w_Q c V Q P_u`, the leaf
`u` past `u₀ + η` is `ρ u R = smoothedMin w (max δ (leafOverR ψ δ rₐ u₃' u R)) (q u R)`.

This file proves the standard clause of the hand-over leaves `u ∈ (u₀ + η, u_T]`:
`ρ u R = √(R ^ 2 - u) / 8` at every height `R ≥ 0` where `γ ≤ ρ u R` or
`64 γ ^ 2 + u ≤ R ^ 2`, provided `104 δ < γ`. That bound is not a clause of the data, but it
holds for every small `δ`. The proof derives the hypotheses of
`smoothedMin_max_leafOverR_cylinderCurve_eq_sqrt_of_le` (`CylinderLeaves/UpperLeaves.lean`) from
the data:

* on `[u₀, u_T]` the bend radius `R_p u` is `R₀ u`, which is at most `R_T = 40 (r₀ + 2 δ)`;
* `ψ u rₐ ≤ R_p u + a ≤ R_s u`, since a smoothed maximum is at least each of its arguments
  (`le_smoothedMax_right`), as in `apply_le_ite_bendRadius_add` and `ite_bendRadius_add_le`
  (`CylinderLeaves/DataSigns.lean`);
* the leaves `u ≤ u_T < u₃'` are leaves of the glued family, which by the clauses of `χ` are
  continuous on `[δ, ∞)` and `i`-convex shapes on `(δ, ∞)`.

The construction follows the surrounding foliation of Cieliebak and Eliashberg, §4.5–4.6, but
the book has no counterpart of this step.

## Main results

* `SymplecticGeometry.smoothedMin_max_leafOverR_eq_sqrt_of_cylinderLeafData`: the standard clause
  of the leaves `u ∈ (u₀ + η, u_T]`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.5 and §4.6.
-/

public section

open Set
open scoped ContDiff

namespace SymplecticGeometry

/-- **The standard clause of the hand-over cylinder leaves, from the data.** Let
`u₀ = -64 δ²` and `rₐ = 5 δ / 4`, let the data satisfy the clauses of
`eventually_exists_cylinderLeafData` that are hypotheses here, and let `104 δ < γ`. For
`u₀ + η < u ≤ u_T` and a height `R ≥ 0`, write
`ρ u R = smoothedMin w (max δ (leafOverR ψ δ rₐ u₃' u R)) (q u R)`, with
`q = cylinderCurve w_Q c V Q P_u`, `P_u R = P (R - R_p u) + S (R - R_s u)`,
`R_p u = smoothedMax w_R (R₀ u) (ψ u rₐ - a)` and
`R_s u = smoothedMax w_R C_L (R_p u + a + 6 δ / 5)`. If `γ ≤ ρ u R` or
`64 γ ^ 2 + u ≤ R ^ 2`, then `ρ u R = √(R ^ 2 - u) / 8`. -/
theorem smoothedMin_max_leafOverR_eq_sqrt_of_cylinderLeafData {χ ψ : ℝ → ℝ → ℝ}
    {δ γ r₀ u₃' u₄ u₂ η w w_Q w_R u_T a R_q R_T C_L : ℝ} {Q P S R₀ c V : ℝ → ℝ} (hδ : 0 < δ)
    (hχ₃ : ∀ ℓ ∈ Icc (-8 * δ) 1, ContinuousOn (χ ℓ) (Ici δ))
    (hχ₅ : ∀ ℓ ∈ Icc (-8 * δ) 1, ∀ r, δ < r → IsConvexShapeAt (χ ℓ) r)
    (hr₀ : r₀ ∈ Ioo δ (γ / 8)) (hu₃' : u₃' ≤ 1) (hu₄ : 1 < u₄) (hu₄₂ : u₄ < u₂)
    (hψ₆ : ∀ u, -64 * δ ^ 2 ≤ u → ∀ r, γ ≤ r → ψ u r = √(64 * r ^ 2 + u))
    (hkeep : ∀ u ≤ u₃', ψ u = gluedLeafFamily χ u)
    (hR_q : R_q = 8 * (r₀ + 2 * δ)) (hR_T : R_T = 5 * R_q) (hη : 0 < η)
    (hwδ : w ≤ δ / 16) (hw_Q : 0 < w_Q) (hw_Qw : w_Q ≤ w / 1000) (hw_Qδ : w_Q ≤ δ / 1000)
    (hw_R : 0 < w_R) (hu_T : u_T ≤ u₃') (hQ : ∀ x, (x - 3 * R_q) / 2 ≤ Q x)
    (hP : ContDiff ℝ ∞ P) (hPm : Monotone P) (hP₀ : ∀ x, 0 ≤ P x)
    (hP' : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a)) (ha : 0 < a) (haδ : a ≤ δ)
    (hPa : P a ≤ 7 * δ / 8) (hS0 : EqOn S (fun _ ↦ 0) (Iic 0)) (hS₀ : ∀ x, 0 ≤ S x)
    (hR₀I : ∀ u, R₀ u ∈ Icc R_q R_T)
    (hR₀eq : EqOn (fun u ↦ smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) R₀
      (Icc (-64 * δ ^ 2) u_T))
    (hcδ : ∀ u, -64 * δ ^ 2 + η ≤ u → c u ≤ δ / 32) (hc₀ : ∀ u ≤ u₂, w_Q ≤ c u)
    (hVI : ∀ u, V u ∈ Icc 0 (2 * w_Q + δ / 160)) (hγδ : 104 * δ < γ)
    {u R : ℝ} (hu : u ∈ Ioc (-64 * δ ^ 2 + η) u_T) (hR : 0 ≤ R)
    (h : γ ≤ smoothedMin w (max δ (leafOverR ψ δ (5 * δ / 4) u₃' u R))
        (cylinderCurve w_Q c V Q (fun u R ↦
          P (R - smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) +
          S (R - smoothedMax w_R C_L (smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a) + a +
            6 * δ / 5))) u R) ∨
      64 * γ ^ 2 + u ≤ R ^ 2) :
    smoothedMin w (max δ (leafOverR ψ δ (5 * δ / 4) u₃' u R))
      (cylinderCurve w_Q c V Q (fun u R ↦
        P (R - smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) +
        S (R - smoothedMax w_R C_L (smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a) + a +
          6 * δ / 5))) u R) =
      √(R ^ 2 - u) / 8 := by
  subst hR_T hR_q
  obtain ⟨hu₁, hu₂⟩ := hu
  have hu₀ : -64 * δ ^ 2 < u := by linarith
  have huu₃' : u ≤ u₃' := hu₂.trans hu_T
  -- The leaf `ψ u` is the leaf `signedSqrt u` of `χ`.
  have hℓ := signedSqrt_mem_Icc_neg_eight_mul hδ.le ⟨hu₀.le, huu₃'.trans hu₃'⟩
  have hψu : ψ u = χ (signedSqrt u) := by
    rw [hkeep u huu₃', gluedLeafFamily_of_le_one (huu₃'.trans hu₃')]
  have hRp : smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a) = R₀ u := hR₀eq ⟨hu₀.le, hu₂⟩
  refine smoothedMin_max_leafOverR_cylinderCurve_eq_sqrt_of_le (r₀ := r₀) hw_Q hw_Qw hw_Qδ hwδ
    ha.le haδ (by linarith [hr₀.1]) (by linarith) hPm (hP.differentiable (by simp)) hP' hP₀
    hPa hS0 hS₀ ?_ hQ ((hc₀ u (by linarith)).trans' hw_Q.le) (hcδ u hu₁.le) (hVI u).1
    (hVI u).2 ?_ ?_ (by linarith) ?_ ?_ (by linarith [hr₀.1]) (hψ₆ u (by linarith))
    (by linarith [hr₀.2]) hγδ hR h
  · -- On `[u₀, u_T]` the bend radius is `R₀ u ≤ R_T`.
    rw [hRp]
    linarith [(hR₀I u).2]
  · linarith [le_smoothedMax_right hw_R (R₀ u) (ψ u (5 * δ / 4) - a)]
  · linarith [le_smoothedMax_right hw_R C_L
      (smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a) + a + 6 * δ / 5)]
  · rw [hψu]
    exact (hχ₃ _ hℓ).mono (Ici_subset_Ici.2 (by linarith))
  · intro r' hr'
    simp only [huu₃', ↓reduceIte] at hr'
    rw [hψu]
    exact hχ₅ _ hℓ r' hr'

end SymplecticGeometry

end
