/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Curve
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.OverR
public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.ConvexHandOver
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Relabel

/-!
# The leaves of the hand-over are convex shapes over `R`, from the data

A step of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle.lean`). Write `u₀ = -64 δ²`,
`rₐ = 5 δ / 4`, and let `χ`, `r₀`, `u₃ < u₃' < v`, `u₄`, `u₂`, `ψ`, `η`, `w`, `w_Q`, `w_R`,
`u_T`, `Q`, `P`, `S`, `R₀`, `c`, `V` and `a` be data with the clauses of
`eventually_exists_cylinderLeafData` (`CylinderLeaves/Data.lean`). For the bend radii
`R_p u = smoothedMax w_R (R₀ u) (ψ u rₐ - a)` and
`R_s u = smoothedMax w_R C_L (R_p u + a + 6 δ / 5)`, the profile
`P_u R = P (R - R_p u) + S (R - R_s u)` and the curve `q = cylinderCurve w_Q c V Q P_u`, the leaf
`u` is `ρ u R = smoothedMin w (max δ (leafOverR ψ δ rₐ u₃' u R)) (q u R)`.

This file shows that the leaves of the hand-over, `u₀ + η < u ≤ u_T`, satisfy the criterion over
`R` at every height `R > 0`, by `isConvexShapeOverRAt_smoothedMin_max_leafOverR_cylinderCurve`
(`CylinderLeaves/ConvexHandOver.lean`). Its hypotheses come from the data as follows.

* On `[u₀, u_T]` the bend radius `R_p u` is `R₀ u`, which lies in `[R_q, R_T]`; and
  `C_L ≤ R_s u` as a smoothed maximum with `C_L`.
* Since `u ≤ u_T < u₃ < u₃'`, the width bound `w ≤ √(-u₃') / 16` gives `16 w ≤ √(-u)`.
* Since `u ≤ u₃' < v`, the leaf `ψ u` is the glued leaf, an `i`-convex shape on `(δ, ∞)` and
  standard from `r₀` on; so it is the standard leaf over `R` above the height `R₁ = 8 r₀`, and
  `R₁ < R_q = 8 (r₀ + 2 δ)`.

## Main results

* `SymplecticGeometry.isConvexShapeOverRAt_smoothedMin_max_leafOverR_of_cylinderLeafData`: the
  leaves `u ∈ (u₀ + η, u_T]` satisfy the criterion over `R` at every `R > 0`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.5 and §4.6.
-/

public section

open Real Set
open scoped ContDiff

namespace SymplecticGeometry

/-- **The leaves of the hand-over are convex shapes over `R`, from the data.** Let
`u₀ = -64 δ²` and `rₐ = 5 δ / 4`, and let the data satisfy the clauses of
`eventually_exists_cylinderLeafData` that are hypotheses here, with `R_q = 8 (r₀ + 2 δ)` and
`C_L = 6 R_q`. For `u₀ + η < u ≤ u_T` and every height `R > 0`, the leaf
`R ↦ smoothedMin w (max δ (leafOverR ψ δ rₐ u₃' u R)) (q u R)`, with
`q = cylinderCurve w_Q c V Q P_u`, `P_u R = P (R - R_p u) + S (R - R_s u)`,
`R_p u = smoothedMax w_R (R₀ u) (ψ u rₐ - a)` and
`R_s u = smoothedMax w_R C_L (R_p u + a + 6 δ / 5)`, satisfies the criterion over `R` at `R`. -/
theorem isConvexShapeOverRAt_smoothedMin_max_leafOverR_of_cylinderLeafData
    {χ ψ : ℝ → ℝ → ℝ} {δ r₀ u₃ u₃' v u₄ u₂ R_q C_L R_T η w w_Q w_R u_T a : ℝ}
    {Q P S R₀ c V : ℝ → ℝ} (hδ : 0 < δ)
    (hχ : ∀ ℓ ∈ Icc (-8 * δ) 1, ∀ r, δ < r → IsConvexShapeAt (χ ℓ) r) (hr₀δ : 3 * δ ≤ r₀)
    (hu₃₃' : u₃ < u₃') (hu₃'v : u₃' < v) (hv : v < 0)
    (hvstd : ∀ u ∈ Icc (-64 * δ ^ 2) v, ∀ r, r₀ ≤ r → gluedLeafFamily χ u r = √(64 * r ^ 2 + u))
    (hu₄ : 1 < u₄) (hu₄₂ : u₄ < u₂) (hkeep : ∀ u ≤ u₃', ψ u = gluedLeafFamily χ u)
    (hR_q : R_q = 8 * (r₀ + 2 * δ)) (hC_L : C_L = 6 * R_q)
    (hη : 0 < η) (hwδ : w ≤ δ / 16) (hwu₃' : w ≤ √(-u₃') / 16) (hw_Q : 0 < w_Q)
    (hw_Qw : w_Q ≤ w / 1000) (hw_R : 0 < w_R) (hu_T : u_T < u₃)
    (hQ : ContDiff ℝ ∞ Q) (hQ0 : EqOn Q (fun _ ↦ 0) (Iic R_q)) (hdQ : Monotone (deriv Q))
    (hdQ₀ : EqOn (deriv Q) (fun _ ↦ 0) (Iic R_q))
    (hdQ₁ : EqOn (deriv Q) (fun _ ↦ 1 / 2) (Icc (3 * R_q) (C_L + δ)))
    (hddQ : ∀ x ≤ C_L + δ, deriv (deriv Q) x ≤ 1 / (2 * R_q))
    (hQ₃ : ∀ x, (x - 3 * R_q) / 2 ≤ Q x) (hQ₀ : ∀ x, 0 ≤ Q x)
    (hP : ContDiff ℝ ∞ P) (hP0 : EqOn P 0 (Iic 0)) (hPm : Monotone P) (hP₀ : ∀ x, 0 ≤ P x)
    (hdP : Monotone (deriv P)) (hdPa : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a)) (ha : 0 < a)
    (hPa : P a ≤ 7 * δ / 8) (hddP : ∀ x, deriv (deriv P) x ≤ 1 / (2 * (δ / 32 + P x)))
    (hC_L' : 7 * (R_T + a) / 4 + 3 * δ ≤ 13 * C_L / 8)
    (hS : ContDiff ℝ ∞ S) (hS0 : EqOn S (fun _ ↦ 0) (Iic 0)) (hS₀ : ∀ x, 0 ≤ S x)
    (hR₀I : ∀ u, R₀ u ∈ Icc R_q R_T)
    (hR₀eq : EqOn (fun u ↦ smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) R₀
      (Icc (-64 * δ ^ 2) u_T))
    (hcδ : ∀ u, -64 * δ ^ 2 + η ≤ u → c u ≤ δ / 32) (hcQ : ∀ u ≤ u₂, w_Q ≤ c u)
    (hVI : ∀ u, V u ∈ Icc 0 (2 * w_Q + δ / 160))
    {u : ℝ} (hu : u ∈ Ioc (-64 * δ ^ 2 + η) u_T) {R : ℝ} (hR : 0 < R) :
    IsConvexShapeOverRAt (fun R ↦ smoothedMin w (max δ (leafOverR ψ δ (5 * δ / 4) u₃' u R))
      (cylinderCurve w_Q c V Q (fun u R ↦
        P (R - smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) +
        S (R - smoothedMax w_R C_L (smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a) + a +
          6 * δ / 5))) u R)) R := by
  obtain ⟨hu₁, hu₂⟩ := hu
  have hu₀ : -64 * δ ^ 2 ≤ u := by linarith
  have hu₃' : u ≤ u₃' := by linarith
  -- On `[u₀, u_T]` the bend radius is `R₀ u ∈ [R_q, R_T]`.
  have hRp : smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a) = R₀ u := hR₀eq ⟨hu₀, hu₂⟩
  -- Below `u₃'` the leaf `ψ u` is the glued leaf, a convex shape that is standard from `r₀` on.
  have hconv : ∀ r', (if u ≤ u₃' then δ else 5 * δ / 4) < r' → IsConvexShapeAt (ψ u) r' := by
    intro r' hr'
    rw [ite_eq_left hu₃'] at hr'
    have hu1 : u ≤ 1 := by linarith
    rw [hkeep u hu₃', gluedLeafFamily_of_le_one hu1]
    exact hχ _ (signedSqrt_mem_Icc_neg_eight_mul hδ.le ⟨hu₀, hu1⟩) r' hr'
  have hstd : ∀ r, r₀ ≤ r → ψ u r = √(64 * r ^ 2 + u) := fun r hr ↦ by
    rw [hkeep u hu₃']
    exact hvstd u ⟨hu₀, by linarith⟩ r hr
  -- The width bound at `u`, from that at `u₃'`.
  have hwu : 16 * w ≤ √(-u) := by
    have : √(-u₃') ≤ √(-u) := Real.sqrt_le_sqrt (by linarith)
    linarith
  refine isConvexShapeOverRAt_smoothedMin_max_leafOverR_cylinderCurve (R_q := R_q) (R_T := R_T)
    (C_L := C_L) (γ := r₀) (R₁ := 8 * r₀) hwδ hw_Q hw_Qw (by linarith) hwu
    (hQ.of_le (by simp)) hQ0 hdQ hdQ₀ hdQ₁ hddQ hQ₃ hQ₀ (hP.of_le (by simp)) hP0 hPm hP₀ hdP
    hdPa hPa hddP (hS.of_le (by simp)) hS0 hS₀ (hcQ u (by linarith)) (hcδ u hu₁.le) (hVI u).1
    (hVI u).2 ha.le ((hR₀I u).1.trans_eq hRp.symm) (hRp.trans_le (hR₀I u).2)
    (le_smoothedMax_left hw_R _ _)
    (by rw [hR_q]; linarith) hC_L.ge hC_L' hconv (by rw [ite_eq_left hu₃']; linarith) hstd
    (by linarith) (by linarith) (by nlinarith) (by rw [hR_q]; linarith) hR

end SymplecticGeometry

end
