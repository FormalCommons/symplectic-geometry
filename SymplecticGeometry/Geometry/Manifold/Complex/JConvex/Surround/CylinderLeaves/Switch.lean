/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.LocalForm
import Mathlib.Analysis.SpecialFunctions.Sqrt
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.NearBottom
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.StandardLeaves

/-!
# The cylinder leaves are smooth in `(u, R)` across `u₀ + η`

A step of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle.lean`). The leaf `u` is the
smoothed minimum `ρ u R = smoothedMin w (ρ̂ u R) (q u R)` of the curve
`q = cylinderCurve w_Q c V Q P_u` (`CylinderLeaves/Curve.lean`), with
`P_u R = P (R - R_p u) + S (R - R_s u)`, and of `ρ̂ u`, which switches at `u₀ + η`: it is the
standard leaf `√(R ^ 2 - u) / 8` for `u ≤ u₀ + η` and the clamped leaf over `R`,
`max δ (leafOverR ψ δ rₐ u₃' u)` (`CylinderLeaves/OverR.lean`), beyond.

* `SymplecticGeometry.contDiffOn_smoothedMin_ite_cylinderCurve`: `ρ` is `C^∞` in `(u, R)` at
  every point with `u < u₂`.

Before `u₀ + η` both curves are smooth, as `u < 0`; past it the two open sets of
`exists_isOpen_smoothedMin_max_leafOverR_cover` (`CylinderLeaves/LocalForm.lean`) give the local
forms. At `u₀ + η` the switch does not show. Below a height `R_q + ε` the leaf is `q` on both
sides: before, `q u = c u + Q` (`cylinderCurve_eq_add_left`) and the leaf is that curve by
`exists_forall_smoothedMin_sqrt_sq_sub_div_eight_add_eq` (`CylinderLeaves/NearBottom.lean`);
past, `q u < δ - w` by `cylinderCurve_lt_sub_of_le_add` (`CylinderLeaves/BelowCrossing.lean`).
Above `8 r₀ < R_q` the two choices of `ρ̂ u` agree for `u ≤ u₃'`, as `ψ u` is standard from `r₀`
on (`max_leafOverR_eq_sqrt_of_sq_le`, `CylinderLeaves/StandardLeaves.lean`).

The construction follows the surrounding foliation of Cieliebak and Eliashberg, §4.5–4.6, but
the book has no counterpart of this step.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.5 and §4.6.
-/

public section

open Real Set Filter Topology
open scoped ContDiff

namespace SymplecticGeometry

/-- **The cylinder leaves are smooth across `u₀ + η`.** Let
`q = cylinderCurve w_Q c V Q P_u`, with `P_u R = P (R - R_p u) + S (R - R_s u)`, be continuous,
and `C^∞` on `(-∞, u₂) × ℝ`. Let `0 < δ ≤ rₐ`, `δ < r₀`, `R_q = 8 (r₀ + 2 δ)`, `0 < η`,
`-64 δ² ≤ u₀`, `u₀ + η < u₃' < 0`, `0 < w_Q ≤ w / 1000` and `w ≤ δ / 16`. Let `Q` be
continuous at `R_q` and zero on `(-∞, R_q]`; `P ≥ 0` nondecreasing, `0 < a` and `P a ≤ 7 δ / 8`;
`S ≥ 0` zero on `(-∞, 0]`. Let `c u ≤ √(-u) / 8 - w` on `[u₀ + η / 2, u₀ + η]` and
`V u = 2 w_Q + δ / 160` for `u ≤ u₀ + η`; and for `u > u₀ + η`, let `c u ≤ δ / 32`,
`V u ≤ 2 w_Q + δ / 160`, `R_q ≤ R_p u` and `R_p u + a ≤ R_s u`. Let the leaves `ψ u` be as in
`exists_isOpen_smoothedMin_max_leafOverR_cover`, with `ψ u rₐ ≤ R_p u + a` on
`(u₀ + η, u₂)`, and standard from `r₀` on for `u ∈ (u₀, u₃']`. Then the leaf
`smoothedMin w (ρ̂ u R) (q u R)`, where `ρ̂ u R = √(R ^ 2 - u) / 8` for `u ≤ u₀ + η` and
`ρ̂ u R = max δ (leafOverR ψ δ rₐ u₃' u R)` beyond, is `C^∞` in `(u, R)` on `(-∞, u₂) × ℝ`. -/
theorem contDiffOn_smoothedMin_ite_cylinderCurve {ψ : ℝ → ℝ → ℝ}
    {w_Q w δ a rₐ r₀ R_q u₀ u₂ u₃' η : ℝ} {c V Q P S R_p R_s : ℝ → ℝ}
    (hδ : 0 < δ) (hδrₐ : δ ≤ rₐ) (hr₀ : δ < r₀) (hR_q : R_q = 8 * (r₀ + 2 * δ))
    (hη : 0 < η) (hu₀ : -(64 * δ ^ 2) ≤ u₀) (hu₃' : u₀ + η < u₃') (hu₃'0 : u₃' < 0)
    (hw_Q : 0 < w_Q) (hw_Qw : w_Q ≤ w / 1000) (hwδ : w ≤ δ / 16)
    (hQ : ContinuousAt Q R_q) (hQ₀ : EqOn Q (fun _ ↦ 0) (Iic R_q))
    (hP : Monotone P) (hP₀ : ∀ x, 0 ≤ P x) (ha : 0 < a) (hPa : P a ≤ 7 * δ / 8)
    (hS : EqOn S 0 (Iic 0)) (hS₀ : ∀ x, 0 ≤ S x)
    (hcη : ∀ u ∈ Icc (u₀ + η / 2) (u₀ + η), c u ≤ √(-u) / 8 - w)
    (hVη : ∀ u ≤ u₀ + η, V u = 2 * w_Q + δ / 160)
    (hc : ∀ u, u₀ + η < u → c u ≤ δ / 32) (hV : ∀ u, u₀ + η < u → V u ≤ 2 * w_Q + δ / 160)
    (hRp : ∀ u, u₀ + η < u → R_q ≤ R_p u) (hRs : ∀ u, u₀ + η < u → R_p u + a ≤ R_s u)
    (hq : Continuous fun p : ℝ × ℝ ↦
      cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) p.1 p.2)
    (hqs : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦
      cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) p.1 p.2)
      (Iio u₂ ×ˢ univ))
    (hconv : ∀ x ∈ Ioc u₀ u₃' ×ˢ Ioi δ ∪ Ioo u₀ u₂ ×ˢ Ioi rₐ, IsConvexShapeAt (ψ x.1) x.2)
    (htop : ∀ u ∈ Ioo u₀ u₂, Tendsto (ψ u) atTop atTop)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry ψ) (Ioo u₀ u₂ ×ˢ Ici rₐ))
    (hRa : ∀ u ∈ Ioo (u₀ + η) u₂, ψ u rₐ ≤ R_p u + a)
    (hstd : ∀ u ∈ Ioc u₀ u₃', ∀ r, r₀ ≤ r → ψ u r = √(64 * r ^ 2 + u)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ smoothedMin w
      (if p.1 ≤ u₀ + η then √(p.2 ^ 2 - p.1) / 8 else max δ (leafOverR ψ δ rₐ u₃' p.1 p.2))
      (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) p.1 p.2))
      (Iio u₂ ×ˢ univ) := by
  set q := cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u))
  have hw : 0 < w := by linarith
  have hR_q16 : 16 * δ ≤ R_q := by rw [hR_q]; linarith
  have : 8 * r₀ < R_q := by rw [hR_q]; linarith
  rintro p ⟨hp, -⟩
  replace hp : p.1 < u₂ := hp
  refine ContDiffAt.contDiffWithinAt ?_
  -- The curve `q` is smooth at `p`, and so is the leaf before the switch where `u < 0`.
  have hqp : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ ↦ q x.1 x.2) p :=
    hqs.contDiffAt (prod_mem_nhds (Iio_mem_nhds hp) univ_mem)
  have hbefore : p.1 < 0 → ContDiffAt ℝ ∞
      (fun x : ℝ × ℝ ↦ smoothedMin w (√(x.2 ^ 2 - x.1) / 8) (q x.1 x.2)) p := fun h ↦
    ((ContDiffAt.sqrt (by fun_prop) (by nlinarith [sq_nonneg p.2])).div_const 8).smoothedMin
      hqp w
  rcases lt_trichotomy p.1 (u₀ + η) with hlt | heq | hgt
  · -- Before the switch.
    refine (hbefore (by linarith)).congr_of_eventuallyEq ?_
    filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds hlt)] with x hx
    simp only [hx.le, ↓reduceIte]
  · -- At the switch. First, below a height `R_q + ε`, the leaf is `q` on both sides.
    obtain ⟨ε₁, hε₁, hNB⟩ :=
      exists_forall_smoothedMin_sqrt_sq_sub_div_eight_add_eq hδ hw hR_q16 hQ hQ₀
    obtain ⟨ε₂, hε₂, hQε⟩ := Metric.eventually_nhds_iff.1
      (hQ.eventually (gt_mem_nhds (show Q R_q < δ / 160 by rw [hQ₀ (le_refl R_q)]; positivity)))
    have hQlt : ∀ R, R < R_q + ε₂ → Q R < δ / 160 := fun R hR ↦ by
      rcases le_or_gt R R_q with h | h
      · rw [hQ₀ h]; positivity
      · exact hQε (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
    set ε := min (min ε₁ ε₂) a
    have hε : 0 < ε := lt_min (lt_min hε₁ hε₂) ha
    have hεa : ε ≤ a := min_le_right _ _
    have hε₁' : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hε₂' : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
    rcases lt_or_ge p.2 (R_q + ε) with hR | hR
    · refine hqp.congr_of_eventuallyEq ?_
      filter_upwards [prod_mem_nhds (Ioi_mem_nhds (show u₀ + η / 2 < p.1 by linarith))
        (Iio_mem_nhds hR)] with x ⟨hx₁, hx₂⟩
      replace hx₁ : u₀ + η / 2 < x.1 := hx₁
      replace hx₂ : x.2 < R_q + ε := hx₂
      split_ifs with hx
      · -- Before the switch, `q = c u + Q`, which lies below the standard leaf.
        have hPu : 0 ≤ P (x.2 - R_p x.1) + S (x.2 - R_s x.1) := add_nonneg (hP₀ _) (hS₀ _)
        have hqx : q x.1 x.2 = c x.1 + Q x.2 := by
          refine cylinderCurve_eq_add_left hw_Q c ?_ ?_ <;>
            rw [hVη _ hx] <;> linarith [hQlt x.2 (by linarith)]
        rw [hqx]
        exact hNB _ _ _ (by linarith) (by linarith) (hcη _ ⟨hx₁.le, hx⟩) (by linarith)
      · -- Past it, `q < δ - w`.
        replace hx := not_le.1 hx
        refine smoothedMin_eq_right hw ?_
        have := cylinderCurve_lt_sub_of_le_add (Q := Q) hw_Q hw_Qw hwδ hP hS hPa (hc _ hx)
          (hV _ hx) (show x.2 ≤ R_p x.1 + a by linarith [hRp _ hx])
          (show x.2 ≤ R_s x.1 by linarith [hRp _ hx, hRs _ hx])
        linarith [le_max_left δ (leafOverR ψ δ rₐ u₃' x.1 x.2)]
    · -- Above `8 r₀`, both choices of `ρ̂ u` are the standard leaf.
      refine (hbefore (by linarith)).congr_of_eventuallyEq ?_
      filter_upwards [prod_mem_nhds (Iio_mem_nhds (show p.1 < u₃' by linarith))
        (Ioi_mem_nhds (show 8 * r₀ < p.2 by linarith))] with x ⟨hx₁, hx₂⟩
      replace hx₁ : x.1 < u₃' := hx₁
      replace hx₂ : 8 * r₀ < x.2 := hx₂
      split_ifs with hx
      · rfl
      replace hx := not_le.1 hx
      have hx₃ : x.1 ≤ u₃' := hx₁.le
      have hcor : (if x.1 ≤ u₃' then δ else rₐ) = δ := by simp only [hx₃, ↓reduceIte]
      rw [max_leafOverR_eq_sqrt_of_sq_le (γ := r₀)
        (fun r' hr' ↦ hconv ⟨x.1, r'⟩ (Or.inl ⟨⟨by linarith, hx₃⟩, by rwa [hcor] at hr'⟩))
        (by rwa [hcor]) (hstd _ ⟨by linarith, hx₃⟩) hr₀.le (by linarith) (by nlinarith)]
  · -- Past the switch, the local forms.
    obtain ⟨U₁, U₂, hU₁, -, hU₁q, hU₂s, hcover⟩ :=
      exists_isOpen_smoothedMin_max_leafOverR_cover (n := ∞) (by simp) hδrₐ hη.le hw_Q hw_Qw
        hwδ hP hS hPa hc hV hRs hq hconv htop hs hRa
    have hpast : ∀ᶠ x : ℝ × ℝ in 𝓝 p, u₀ + η < x.1 :=
      continuous_fst.continuousAt.eventually (lt_mem_nhds hgt)
    rcases hcover ⟨⟨hgt, hp⟩, mem_univ _⟩ with h₁ | h₂
    · refine hqp.congr_of_eventuallyEq ?_
      filter_upwards [hpast, hU₁.mem_nhds h₁] with x hx hxU
      simp only [hx.not_ge, ↓reduceIte]
      exact hU₁q x hxU
    · refine ((hU₂s p h₂).2.2.smoothedMin hqp w).congr_of_eventuallyEq ?_
      filter_upwards [hpast] with x hx
      simp only [hx.not_ge, ↓reduceIte]

end SymplecticGeometry

end
