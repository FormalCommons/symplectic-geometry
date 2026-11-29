/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.OverR
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Curve
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.LocalForm
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Profile
import SymplecticGeometry.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.ContDiff.Prod

/-!
# The signs of the partial derivatives of the cylinder leaves past `u₀ + η`

A step of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle.lean`), for the leaves
`u₀ + η < u < u₂`. There the leaf is `ρ u R = smoothedMin w (max δ (ψ̂ u R)) (q u R)`, with
`ψ̂ u = leafOverR ψ δ rₐ u₃' u` (`CylinderLeaves/OverR.lean`) and the curve
`q = cylinderCurve w_Q c V Q P_u` (`CylinderLeaves/Curve.lean`) of the profile
`P_u R = P (R - R_p u) + S (R - R_s u)`. This file proves that the leaves increase in `R` and
decrease in `u`:

* `SymplecticGeometry.deriv_smoothedMin_max_leafOverR_nonneg`: `0 ≤ ∂ρ/∂R`;
* `SymplecticGeometry.deriv_smoothedMin_max_leafOverR_left_neg`: `∂ρ/∂u < 0`, the height `R`
  being fixed.

Both read the leaf off the two local forms of `exists_isOpen_smoothedMin_max_leafOverR_cover`
(`CylinderLeaves/LocalForm.lean`). Where `ρ = q` near `(u, R)`, the signs are those of the curve
(`monotone_cylinderCurve`, `deriv_cylinderCurve_neg`), the profile being nondecreasing in `R` and
nonincreasing in `u` (`monotone_cylinderProfile`, `antitone_cylinderProfile`). Elsewhere
`R > ψ u rₐ`, where the clamped leaf over `R` is smooth, increases in `R` and decreases in `u`
(`deriv_max_leafOverR_pos`, `deriv_max_leafOverR_left_neg`), and the smoothed minimum keeps
these signs (`deriv_smoothedMin_cylinderCurve_nonneg`, `deriv_smoothedMin_cylinderCurve_neg`).

As in `CylinderLeaves/LocalForm.lean`, the leaf `u₂` itself is left out.

The construction follows the surrounding foliation of Cieliebak and Eliashberg, §4.5–4.6.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.5 and §4.6.
-/

public section

open Set Filter Topology

namespace SymplecticGeometry

variable {ψ : ℝ → ℝ → ℝ} {w_Q w δ a rₐ u₀ u₂ u₃' η : ℝ} {c V Q P S R_p R_s : ℝ → ℝ}

/-- **The cylinder leaves past `u₀ + η` increase in `R`.** Let the constants and the leaves `ψ`
be as in `exists_isOpen_smoothedMin_max_leafOverR_cover`, with `ψ` of class `C¹` on
`(u₀, u₂) × [rₐ, ∞)`, and let `c`, `V`, `Q`, `P`, `S`, `R_p`, `R_s` be `C¹`, with `Q`, `P` and `S`
nondecreasing. Then for `u₀ + η < u < u₂` and every height `R`, the leaf
`R ↦ smoothedMin w (max δ (leafOverR ψ δ rₐ u₃' u R)) (q u R)`, with
`q = cylinderCurve w_Q c V Q P_u` and `P_u R = P (R - R_p u) + S (R - R_s u)`, has nonnegative
derivative at `R`. -/
theorem deriv_smoothedMin_max_leafOverR_nonneg (hδ : δ ≤ rₐ) (hη : 0 ≤ η)
    (hw_Q : 0 < w_Q) (hw_Qw : w_Q ≤ w / 1000) (hwδ : w ≤ δ / 16)
    (hcd : ContDiff ℝ 1 c) (hVd : ContDiff ℝ 1 V) (hQd : ContDiff ℝ 1 Q) (hPd : ContDiff ℝ 1 P)
    (hSd : ContDiff ℝ 1 S) (hRpd : ContDiff ℝ 1 R_p) (hRsd : ContDiff ℝ 1 R_s)
    (hQ : Monotone Q) (hP : Monotone P) (hSm : Monotone S) (hS : EqOn S 0 (Iic 0))
    (hPa : P a ≤ 7 * δ / 8) (hc : ∀ u, u₀ + η < u → c u ≤ δ / 32)
    (hV : ∀ u, u₀ + η < u → V u ≤ 2 * w_Q + δ / 160)
    (hRs : ∀ u, u₀ + η < u → R_p u + a ≤ R_s u)
    (hconv : ∀ x ∈ Ioc u₀ u₃' ×ˢ Ioi δ ∪ Ioo u₀ u₂ ×ˢ Ioi rₐ, IsConvexShapeAt (ψ x.1) x.2)
    (htop : ∀ u ∈ Ioo u₀ u₂, Tendsto (ψ u) atTop atTop)
    (hs : ContDiffOn ℝ 1 (Function.uncurry ψ) (Ioo u₀ u₂ ×ˢ Ici rₐ))
    (hRa : ∀ u ∈ Ioo (u₀ + η) u₂, ψ u rₐ ≤ R_p u + a) {u : ℝ} (hu : u ∈ Ioo (u₀ + η) u₂)
    (R : ℝ) :
    0 ≤ deriv (fun R ↦ smoothedMin w (max δ (leafOverR ψ δ rₐ u₃' u R))
      (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R)) R := by
  have hq := contDiff_cylinderCurve (n := 1) (P := fun u R ↦ P (R - R_p u) + S (R - R_s u)) w_Q
    hcd hVd hQd (contDiff_cylinderProfile hPd hSd hRpd hRsd)
  obtain ⟨U₁, U₂, hU₁, -, hU₁q, hU₂, hcover⟩ := exists_isOpen_smoothedMin_max_leafOverR_cover
    one_ne_zero hδ hη hw_Q hw_Qw hwδ hP hS hPa hc hV hRs hq.continuous hconv htop hs hRa
  have hmono := monotone_cylinderCurve (P := fun u R ↦ P (R - R_p u) + S (R - R_s u)) w_Q c V u
    hQ (monotone_cylinderProfile hP hSm _ _)
  -- The embedding `R' ↦ (u, R')` of the leaf `u`.
  have hemb : Tendsto (fun R' : ℝ ↦ (u, R')) (𝓝 R) (𝓝 (u, R)) :=
    (continuous_const.prodMk continuous_id).tendsto' R (u, R) rfl
  rcases @hcover (u, R) ⟨hu, mem_univ R⟩ with h | h
  · -- Near `(u, R)` the leaf is the curve.
    rw [EventuallyEq.deriv_eq ((hemb.eventually (hU₁.mem_nhds h)).mono fun R' hR' ↦ hU₁q _ hR')]
    exact hmono.deriv_nonneg
  · obtain ⟨hu', hR, -⟩ := hU₂ _ h
    dsimp only at hu' hR
    obtain ⟨r, hr, rfl, hconv', hr', -⟩ :=
      exists_lt_apply_eq_and_leafOverR_eq hδ hconv hu'
        ((hs.uncurry_left u hu').continuousOn _ self_mem_Ici) (htop u hu') hR
    have hsr : ContDiffAt ℝ 1 (ψ u) r :=
      (hs.contDiffAt (prod_mem_nhds (isOpen_Ioo.mem_nhds hu') (Ici_mem_nhds hr))).uncurry_left
    have hqR : DifferentiableAt ℝ
        (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u) (ψ u r) :=
      (hq.differentiable one_ne_zero).differentiableAt.comp (ψ u r)
        ((differentiableAt_const u).prodMk differentiableAt_id)
    have hg := deriv_max_leafOverR_pos hδ hconv' hr' hsr
    exact deriv_smoothedMin_cylinderCurve_nonneg hQ (monotone_cylinderProfile hP hSm _ _) hqR
      (differentiableAt_of_deriv_ne_zero hg.ne') hg.le

/-- **The cylinder leaves past `u₀ + η` decrease in `u`.** Let the constants and the leaves `ψ`
be as in `exists_isOpen_smoothedMin_max_leafOverR_cover`, with `ψ` of class `C¹` on
`(u₀, u₂) × [rₐ, ∞)` and `∂ψ/∂u > 0` on `(u₀, u₂) × (rₐ, ∞)`. Let `c`, `V`, `Q`, `P`, `S`, `R_p`,
`R_s` be `C¹`, with `P`, `S`, `R_p` and `R_s` nondecreasing, and let `c' < 0` and
`|V'| ≤ -c' / 2` on `(u₀ + η, u₂)`. Then for `u₀ + η < u < u₂` and every height `R`, the map
`u' ↦ smoothedMin w (max δ (leafOverR ψ δ rₐ u₃' u' R)) (q u' R)`, with
`q = cylinderCurve w_Q c V Q P_u` and `P_u R = P (R - R_p u) + S (R - R_s u)`, has negative
derivative at `u`. -/
theorem deriv_smoothedMin_max_leafOverR_left_neg (hδ : δ ≤ rₐ) (hη : 0 ≤ η)
    (hw_Q : 0 < w_Q) (hw_Qw : w_Q ≤ w / 1000) (hwδ : w ≤ δ / 16)
    (hcd : ContDiff ℝ 1 c) (hVd : ContDiff ℝ 1 V) (hQd : ContDiff ℝ 1 Q) (hPd : ContDiff ℝ 1 P)
    (hSd : ContDiff ℝ 1 S) (hRpd : ContDiff ℝ 1 R_p) (hRsd : ContDiff ℝ 1 R_s)
    (hP : Monotone P) (hSm : Monotone S) (hRpm : Monotone R_p) (hRsm : Monotone R_s)
    (hS : EqOn S 0 (Iic 0))
    (hPa : P a ≤ 7 * δ / 8) (hc : ∀ u, u₀ + η < u → c u ≤ δ / 32)
    (hV : ∀ u, u₀ + η < u → V u ≤ 2 * w_Q + δ / 160)
    (hRs : ∀ u, u₀ + η < u → R_p u + a ≤ R_s u)
    (hc' : ∀ u ∈ Ioo (u₀ + η) u₂, deriv c u < 0)
    (hV' : ∀ u ∈ Ioo (u₀ + η) u₂, |deriv V u| ≤ -deriv c u / 2)
    (hconv : ∀ x ∈ Ioc u₀ u₃' ×ˢ Ioi δ ∪ Ioo u₀ u₂ ×ˢ Ioi rₐ, IsConvexShapeAt (ψ x.1) x.2)
    (htop : ∀ u ∈ Ioo u₀ u₂, Tendsto (ψ u) atTop atTop)
    (hs : ContDiffOn ℝ 1 (Function.uncurry ψ) (Ioo u₀ u₂ ×ˢ Ici rₐ))
    (hpos : ∀ x ∈ Ioo u₀ u₂ ×ˢ Ioi rₐ, 0 < deriv (fun u' ↦ ψ u' x.2) x.1)
    (hRa : ∀ u ∈ Ioo (u₀ + η) u₂, ψ u rₐ ≤ R_p u + a) {u : ℝ} (hu : u ∈ Ioo (u₀ + η) u₂)
    (R : ℝ) :
    deriv (fun u' ↦ smoothedMin w (max δ (leafOverR ψ δ rₐ u₃' u' R))
      (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u' R)) u < 0 := by
  have hq := contDiff_cylinderCurve (n := 1) (P := fun u R ↦ P (R - R_p u) + S (R - R_s u)) w_Q
    hcd hVd hQd (contDiff_cylinderProfile hPd hSd hRpd hRsd)
  obtain ⟨U₁, U₂, hU₁, -, hU₁q, hU₂, hcover⟩ := exists_isOpen_smoothedMin_max_leafOverR_cover
    one_ne_zero hδ hη hw_Q hw_Qw hwδ hP hS hPa hc hV hRs hq.continuous hconv htop hs hRa
  have hcu := (hcd.differentiable one_ne_zero).differentiableAt (x := u)
  have hVu := (hVd.differentiable one_ne_zero).differentiableAt (x := u)
  -- The profile at the height `R` is differentiable and nonincreasing in `u`.
  have hPu : DifferentiableAt ℝ (fun u ↦ P (R - R_p u) + S (R - R_s u)) u :=
    ((contDiff_cylinderProfile hPd hSd hRpd hRsd).differentiable one_ne_zero).differentiableAt.comp
      u (differentiableAt_id.prodMk (differentiableAt_const R))
  have hP' := (antitone_cylinderProfile hP hSm hRpm hRsm R).deriv_nonpos (x := u)
  -- The embedding `u' ↦ (u', R)` of the height `R`.
  have hemb : Tendsto (fun u' : ℝ ↦ (u', R)) (𝓝 u) (𝓝 (u, R)) :=
    (continuous_id.prodMk continuous_const).tendsto' u (u, R) rfl
  rcases @hcover (u, R) ⟨hu, mem_univ R⟩ with h | h
  · -- Near `(u, R)` the leaf is the curve.
    rw [EventuallyEq.deriv_eq ((hemb.eventually (hU₁.mem_nhds h)).mono fun u' hu' ↦ hU₁q _ hu')]
    exact deriv_cylinderCurve_neg w_Q hcu hVu hPu hP' (hc' u hu) (hV' u hu)
  · obtain ⟨hu', hR, hσ⟩ := hU₂ _ h
    dsimp only at hu' hR
    obtain ⟨r, hr, rfl, -, hr', he⟩ :=
      exists_lt_apply_eq_and_leafOverR_eq hδ hconv hu'
        ((hs.uncurry_left u hu').continuousOn _ self_mem_Ici) (htop u hu') hR
    have hsr : ContDiffAt ℝ 1 (Function.uncurry ψ) (u, r) :=
      hs.contDiffAt (prod_mem_nhds (isOpen_Ioo.mem_nhds hu') (Ici_mem_nhds hr))
    have hg := deriv_max_leafOverR_left_neg one_ne_zero hδ hconv (mem_image_of_mem _ hr')
      (by rw [he]; exact Or.inr ⟨hu', hr⟩) (by rw [he]; exact hsr)
      (by rw [he]; exact hpos (u, r) ⟨hu', hr⟩)
    have hgd : DifferentiableAt ℝ (fun u' ↦ max δ (leafOverR ψ δ rₐ u₃' u' (ψ u r))) u :=
      (hσ.differentiableAt one_ne_zero).comp (f := fun u' : ℝ ↦ (u', ψ u r)) u
        (differentiableAt_id.prodMk (differentiableAt_const _))
    exact deriv_smoothedMin_cylinderCurve_neg (P := fun u R ↦ P (R - R_p u) + S (R - R_s u))
      (g := fun u' R' ↦ max δ (leafOverR ψ δ rₐ u₃' u' R')) hcu hVu (hc' u hu) (hV' u hu) hPu hP'
      hgd hg

end SymplecticGeometry

end
