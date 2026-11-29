/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.BelowCrossing

/-!
# The local forms of the cylinder leaves past `u₀ + η`

A step of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle.lean`), for the leaves `u`
past `u₀ + η`. There the leaf is `ρ u = smoothedMin w (max δ (ψ̂ u)) (q u)`, with
`ψ̂ u = leafOverR ψ δ rₐ u₃' u` (`CylinderLeaves/OverR.lean`) and the curve
`q = cylinderCurve w_Q c V Q P_u` (`CylinderLeaves/Curve.lean`) with the profile
`P_u R = P (R - R_p u) + S (R - R_s u)`. The clamped leaf `max δ (ψ̂ u)` is not smooth in
`(u, R)` everywhere: it has the corner of the leaf, the radius `rₐ`, and the junk values of
`leafOverR` below the image of `ψ u`. This file covers the points `(u, R)`, `u₀ + η < u < u₂`,
by two open sets on which `ρ` has a form whose smoothness the assembly can read off:

* `SymplecticGeometry.exists_isOpen_smoothedMin_max_leafOverR_cover`: an open set `U₁` on which
  `ρ = q`, from `exists_isOpen_smoothedMin_eq_cylinderCurve` (`CylinderLeaves/BelowCrossing.lean`),
  which takes in every height `R ≤ R_p u + a`; and the open set `U₂` of the `(u, R)` with
  `u₀ < u < u₂` and `R > R_a u = ψ u rₐ`, on which `max δ ψ̂` is smooth in `(u, R)` by
  `contDiffAt_max_leafOverR_of_apply_lt` (`CylinderLeaves/OverR.lean`), so that `ρ` is the
  smoothed minimum of two curves smooth there (`q` is smooth by `contDiff_cylinderCurve`).
  As `R_a u ≤ R_p u + a`, the two cover every height.

The leaf `u₂` itself is left out, since the smoothness of `ψ̂` in `u` at `u₂` needs the family
past `u₂`; a family defined past the last leaf gives it.

The construction follows the surrounding foliation of Cieliebak and Eliashberg, §4.5–4.6, but
the book has no counterpart of this step.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.5 and §4.6.
-/

public section

open Set Filter Topology

namespace SymplecticGeometry

/-- **The local forms of the leaves past `u₀ + η`.** Let `q = cylinderCurve w_Q c V Q P_u`, with
`P_u R = P (R - R_p u) + S (R - R_s u)`, be continuous in `(u, R)`, with the bounds of
`exists_isOpen_smoothedMin_eq_cylinderCurve` for `u > u₀ + η`. Let `δ ≤ rₐ`, `0 ≤ η`, let the
leaves `ψ u` be `i`-convex shapes at the points of `(u₀, u₃'] × (δ, ∞) ∪ (u₀, u₂) × (rₐ, ∞)`,
with `ψ u r → ∞` as `r → ∞` and `ψ` of class `C^n`, `n ≠ 0`, on the set `(u₀, u₂) × [rₐ, ∞)`
(as `ContDiffOn`, so only one-sided at `r = rₐ`), and let `ψ u rₐ ≤ R_p u + a` for
`u₀ + η < u < u₂`. Then the points `(u, R)` with `u₀ + η < u < u₂`
lie in the union of two open sets: `U₁`, on which the leaf
`smoothedMin w (max δ (leafOverR ψ δ rₐ u₃' u R)) (q u R)` equals `q u R`, and `U₂`, whose points
have `u₀ < u < u₂` and `R > ψ u rₐ`, and at which `max δ (leafOverR ψ δ rₐ u₃' u R)` is `C^n`
in `(u, R)`. -/
theorem exists_isOpen_smoothedMin_max_leafOverR_cover {n : WithTop ℕ∞} (hn : n ≠ 0)
    {ψ : ℝ → ℝ → ℝ} {w_Q w δ a rₐ u₀ u₂ u₃' η : ℝ} (hδ : δ ≤ rₐ) (hη : 0 ≤ η)
    (hw_Q : 0 < w_Q) (hw_Qw : w_Q ≤ w / 1000) (hwδ : w ≤ δ / 16)
    {c V Q P S R_p R_s : ℝ → ℝ} (hP : Monotone P) (hS : EqOn S 0 (Iic 0))
    (hPa : P a ≤ 7 * δ / 8) (hc : ∀ u, u₀ + η < u → c u ≤ δ / 32)
    (hV : ∀ u, u₀ + η < u → V u ≤ 2 * w_Q + δ / 160)
    (hRs : ∀ u, u₀ + η < u → R_p u + a ≤ R_s u)
    (hq : Continuous fun p : ℝ × ℝ ↦
      cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) p.1 p.2)
    (hconv : ∀ x ∈ Ioc u₀ u₃' ×ˢ Ioi δ ∪ Ioo u₀ u₂ ×ˢ Ioi rₐ, IsConvexShapeAt (ψ x.1) x.2)
    (htop : ∀ u ∈ Ioo u₀ u₂, Tendsto (ψ u) atTop atTop)
    (hs : ContDiffOn ℝ n (Function.uncurry ψ) (Ioo u₀ u₂ ×ˢ Ici rₐ))
    (hRa : ∀ u ∈ Ioo (u₀ + η) u₂, ψ u rₐ ≤ R_p u + a) :
    ∃ U₁ U₂ : Set (ℝ × ℝ), IsOpen U₁ ∧ IsOpen U₂ ∧
      (∀ p ∈ U₁, smoothedMin w (max δ (leafOverR ψ δ rₐ u₃' p.1 p.2))
        (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) p.1 p.2) =
          cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) p.1 p.2) ∧
      (∀ p ∈ U₂, p.1 ∈ Ioo u₀ u₂ ∧ ψ p.1 rₐ < p.2 ∧
        ContDiffAt ℝ n (fun p : ℝ × ℝ ↦ max δ (leafOverR ψ δ rₐ u₃' p.1 p.2)) p) ∧
      Ioo (u₀ + η) u₂ ×ˢ univ ⊆ U₁ ∪ U₂ := by
  obtain ⟨U₁, hU₁, hsub, hU₁q⟩ := exists_isOpen_smoothedMin_eq_cylinderCurve
    (σ := fun u R ↦ max δ (leafOverR ψ δ rₐ u₃' u R)) hw_Q hw_Qw hwδ hP hS hPa hc hV hRs hq
    isOpen_univ fun _ _ ↦ le_max_left _ _
  -- The height `u ↦ ψ u rₐ` is continuous on `(u₀, u₂)`.
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ (ψ p.1 rₐ, p.2)) (Prod.fst ⁻¹' Ioo u₀ u₂) :=
    (hs.continuousOn.comp (continuous_fst.prodMk continuous_const).continuousOn
      fun _ hp ↦ ⟨hp, self_mem_Ici⟩).prodMk continuous_snd.continuousOn
  refine ⟨U₁, {p | p.1 ∈ Ioo u₀ u₂ ∧ ψ p.1 rₐ < p.2}, hU₁,
    hcont.isOpen_inter_preimage (isOpen_Ioo.preimage continuous_fst)
      (isOpen_lt continuous_fst continuous_snd), hU₁q, fun p ⟨hp, hR⟩ ↦ ⟨hp, hR, ?_⟩, ?_⟩
  · exact contDiffAt_max_leafOverR_of_apply_lt hn hδ hconv hp
      ((hs.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ hr ↦ ⟨hp, hr⟩) _ self_mem_Ici)
      (htop _ hp) (fun r hr ↦ hs.contDiffAt
        (prod_mem_nhds (isOpen_Ioo.mem_nhds hp) (Ici_mem_nhds hr))) hR
  · rintro ⟨u, R⟩ ⟨hu, -⟩
    have hu₀ : u ∈ Ioo u₀ u₂ := ⟨by linarith [hu.1], hu.2⟩
    rcases le_or_gt R (R_p u + a) with hR | hR
    · exact Or.inl (hsub ⟨mem_univ _, hu.1, hR⟩)
    · exact Or.inr ⟨hu₀, (hRa u hu).trans_lt hR⟩

end SymplecticGeometry

end
