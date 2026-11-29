/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.OverR
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Curve
public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Continuation
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.DerivSign
import SymplecticGeometry.Analysis.Calculus.ContDiff.Prod
import Mathlib.Order.Monotone.Union
import TauCeti.Order.Interval.Set.Piecewise

/-!
# The signs of the derivatives of the cylinder leaves past `u₀ + η`, from the data

A step of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle.lean`). Write `u₀ = -64 δ²`,
`rₐ = 5 δ / 4`, and let `χ`, `ψ`, `u₃'`, `u₄`, `u₂`, `η`, `w`, `w_Q`, `w_R`, `u_T`, `Q`, `P`,
`S`, `R₀`, `c`, `V` and `a` be data with the clauses of `eventually_exists_cylinderLeafData`
(`CylinderLeaves/Data.lean`). For the bend radii
`R_p u = smoothedMax w_R (R₀ u) (ψ u rₐ - a)` and
`R_s u = smoothedMax w_R C_L (R_p u + a + 6 δ / 5)`, the profile
`P_u R = P (R - R_p u) + S (R - R_s u)` and the curve `q = cylinderCurve w_Q c V Q P_u`, the
leaf `u ∈ (u₀ + η, u₂)` is `ρ u R = smoothedMin w (max δ (leafOverR ψ δ rₐ u₃' u R)) (q u R)`.
This file derives from those clauses the hypotheses of the lemmas of
`CylinderLeaves/DerivSign.lean`, and so proves that `ρ` increases in `R` and decreases in `u`.

The hypotheses on `ψ` alone are `isConvexShapeAt_of_cylinderLeafData` (the leaves are convex
shapes on the set of `CylinderLeaves/OverR.lean`), `contDiffAt_apply_of_cylinderLeafData` and
`monotoneOn_apply_of_cylinderLeafData` (the height `u ↦ ψ u rₐ` is smooth and nondecreasing
past `u₀`: inside `[u₀, u₂]` by the clauses of the smoothing, and past `u₄`, where `ψ` is the
continuation of the top leaf).

The lemmas of `DerivSign.lean` ask `R_p` and `R_s` to be `C¹` and monotone on the whole line,
while nothing in the data controls `ψ u` below `u₀`. But `R_p = R₀` on `[u₀, u_T]`, which
contains `u₀ + η`. So the lemmas are applied to the radius `R₀` below a point `m` of
`(u₀, u₀ + η)` and `R_p` past it, which is smooth (`contDiff_ite_le_of_eqOn`,
`contDiff_ite_bendRadius`) and monotone (`monotone_ite_le`), and the leaves past `m` are the
same (`cylinderCurve_ite_bendRadius_eq`). The height `u ↦ ψ u rₐ` past `u₄` is given by
`apply_eq_leafContinuation_of_lt`.

## Main results

* `SymplecticGeometry.deriv_smoothedMin_max_leafOverR_nonneg_of_cylinderLeafData`:
  `0 ≤ ∂ρ/∂R` for `u ∈ (u₀ + η, u₂)`;
* `SymplecticGeometry.deriv_smoothedMin_max_leafOverR_left_neg_of_cylinderLeafData`:
  `∂ρ/∂u < 0` for `u ∈ (u₀ + η, u₂)`, the height `R` being fixed.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.5 and §4.6.
-/

public section

open Real Set Filter Topology
open scoped ContDiff

namespace SymplecticGeometry

/-! ### Gluing two functions that agree on an interval -/

/-- If `g` is `Cⁿ`, `f` is `Cⁿ` at every point past `a`, and `f = g` on `(a, b)`, then for
`m ∈ (a, b)` the function that is `g` up to `m` and `f` beyond is `Cⁿ`. -/
theorem contDiff_ite_le_of_eqOn {n : WithTop ℕ∞} {f g : ℝ → ℝ} {a m b : ℝ}
    (hg : ContDiff ℝ n g) (hf : ∀ u, a < u → ContDiffAt ℝ n f u) (hfg : EqOn f g (Ioo a b))
    (hm : m ∈ Ioo a b) : ContDiff ℝ n fun u ↦ if u ≤ m then g u else f u := by
  refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
  rcases lt_or_ge x b with hx | hx
  · refine hg.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds hx] with y hy
    split_ifs with h
    · rfl
    · exact hfg ⟨hm.1.trans (not_le.1 h), hy⟩
  · refine (hf x (hm.1.trans (hm.2.trans_le hx))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds (hm.2.trans_le hx)] with y hy
    exact ite_eq_right hy.not_ge

/-- If `g` is monotone, `f` is monotone on `[a, ∞)`, and `g m = f m` for some `m ≥ a`, then the
function that is `g` up to `m` and `f` beyond is monotone. -/
theorem monotone_ite_le {f g : ℝ → ℝ} {a m : ℝ} (hg : Monotone g)
    (hf : MonotoneOn f (Ici a)) (ham : a ≤ m) (hgf : g m = f m) :
    Monotone fun u ↦ if u ≤ m then g u else f u :=
  MonotoneOn.Iic_union_Ici (a := m) ((hg.monotoneOn _).congr fun _ hu ↦ (ite_eq_left hu).symm)
    ((hf.mono (Ici_subset_Ici.2 ham)).congr (eqOn_ite_le_Ici hgf).symm)

variable {χ ψ : ℝ → ℝ → ℝ} {δ γ u₃ u₃' u₄ u₂ rₐ : ℝ}

/-! ### The hypotheses on `ψ` -/

/-- **The leaves are convex shapes.** If the leaves `ℓ ∈ [-8 δ, 1]` of `χ` are `i`-convex shapes
on `(δ, ∞)`, `ψ` keeps the glued family on the leaves `u ≤ u₃' ≤ 1`, and the leaves of `ψ` are
`i`-convex shapes on `[-64 δ², u₂] × (rₐ, ∞)`, then they are `i`-convex shapes at the points of
`(-64 δ², u₃'] × (δ, ∞) ∪ (-64 δ², u₂) × (rₐ, ∞)`, the set of `CylinderLeaves/OverR.lean`. -/
theorem isConvexShapeAt_of_cylinderLeafData (hδ : 0 ≤ δ)
    (hχ : ∀ ℓ ∈ Icc (-8 * δ) 1, ∀ r, δ < r → IsConvexShapeAt (χ ℓ) r) (hu₃' : u₃' ≤ 1)
    (hψ : ∀ x ∈ Icc (-64 * δ ^ 2) u₂ ×ˢ Ioi rₐ, IsConvexShapeAt (ψ x.1) x.2)
    (hkeep : ∀ u ≤ u₃', ψ u = gluedLeafFamily χ u) :
    ∀ x ∈ Ioc (-64 * δ ^ 2) u₃' ×ˢ Ioi δ ∪ Ioo (-64 * δ ^ 2) u₂ ×ˢ Ioi rₐ,
      IsConvexShapeAt (ψ x.1) x.2 := by
  rintro ⟨u, r⟩ (⟨⟨hu₀, hu⟩, hr⟩ | ⟨hu, hr⟩)
  · have hu1 : u ≤ 1 := hu.trans hu₃'
    rw [hkeep u hu, gluedLeafFamily_of_le_one hu1]
    exact hχ _ (signedSqrt_mem_Icc_neg_eight_mul hδ ⟨hu₀.le, hu1⟩) r hr
  · exact hψ _ ⟨Ioo_subset_Icc_self hu, hr⟩

/-- **The height of the leaves at `rₐ` past `u₄`.** If `ψ` is the glued family outside
`[u₃, u₄] × [rₐ, γ]`, with `1 < u₄`, then for `u > u₄` the height `ψ u rₐ` is that of the
continuation of the top leaf `χ 1`. -/
theorem apply_eq_leafContinuation_of_lt (hψ : ∀ x ∉ Icc u₃ u₄ ×ˢ Icc rₐ γ,
      ψ x.1 x.2 = gluedLeafFamily χ x.1 x.2)
    (hu₄ : 1 < u₄) {u : ℝ} (hu : u₄ < u) :
    ψ u rₐ = χ 1 rₐ + √(64 * rₐ ^ 2 + u) - √(64 * rₐ ^ 2 + 1) := by
  rw [hψ (u, rₐ) fun h ↦ hu.not_ge h.1.2, gluedLeafFamily_of_one_le (hu₄.trans hu).le,
    leafContinuation_def]

/-- **The height of the leaves at `rₐ` is smooth past `u₀`.** If `ψ` is smooth on
`[-64 δ², u₂] × [rₐ, ∞)` and is the glued family outside `[u₃, u₄] × [rₐ, γ]`, with
`1 < u₄ < u₂`, then `u ↦ ψ u rₐ` is smooth at every `u > -64 δ²`. -/
theorem contDiffAt_apply_of_cylinderLeafData
    (hψ₁ : ∀ x ∉ Icc u₃ u₄ ×ˢ Icc rₐ γ, ψ x.1 x.2 = gluedLeafFamily χ x.1 x.2)
    (hψ₂ : ContDiffOn ℝ ∞ (Function.uncurry ψ) (Icc (-64 * δ ^ 2) u₂ ×ˢ Ici rₐ))
    (hu₄ : 1 < u₄) (hu₄₂ : u₄ < u₂) {u : ℝ} (hu : -64 * δ ^ 2 < u) :
    ContDiffAt ℝ ∞ (fun u ↦ ψ u rₐ) u := by
  rcases lt_or_ge u u₂ with h | h
  · exact (hψ₂.uncurry_right rₐ self_mem_Ici).contDiffAt (Icc_mem_nhds hu h)
  · have hlt : u₄ < u := hu₄₂.trans_le h
    have hev : (fun u ↦ ψ u rₐ) =ᶠ[𝓝 u]
        fun u ↦ χ 1 rₐ + √(64 * rₐ ^ 2 + u) - √(64 * rₐ ^ 2 + 1) := by
      filter_upwards [eventually_gt_nhds hlt] with u' hu'
      exact apply_eq_leafContinuation_of_lt hψ₁ hu₄ hu'
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    refine (contDiffAt_const.add (ContDiffAt.sqrt (by fun_prop) ?_)).sub contDiffAt_const
    have : 0 ≤ 64 * rₐ ^ 2 := by positivity
    linarith

/-- **The height of the leaves at `rₐ` is nondecreasing past `u₀`.** If `u ↦ ψ u rₐ` is strictly
increasing on `[-64 δ², u₂]` and `ψ` is the glued family outside `[u₃, u₄] × [rₐ, γ]`, with
`1 < u₄ < u₂`, then `u ↦ ψ u rₐ` is nondecreasing on `[-64 δ², ∞)`. -/
theorem monotoneOn_apply_of_cylinderLeafData
    (hψ₁ : ∀ x ∉ Icc u₃ u₄ ×ˢ Icc rₐ γ, ψ x.1 x.2 = gluedLeafFamily χ x.1 x.2)
    (hψ₄ : StrictMonoOn (fun u ↦ ψ u rₐ) (Icc (-64 * δ ^ 2) u₂))
    (hu₄ : 1 < u₄) (hu₄₂ : u₄ < u₂) :
    MonotoneOn (fun u ↦ ψ u rₐ) (Ici (-64 * δ ^ 2)) := by
  -- Past `u₄`, the height is that of the continuation, which increases.
  have hcont : ∀ x y, u₄ < x → x ≤ y → ψ x rₐ ≤ ψ y rₐ := fun x y hx hxy ↦ by
    rw [apply_eq_leafContinuation_of_lt hψ₁ hu₄ hx,
      apply_eq_leafContinuation_of_lt hψ₁ hu₄ (hx.trans_le hxy)]
    gcongr
  intro x hx y hy hxy
  rcases le_or_gt y u₂ with h | h
  · exact hψ₄.monotoneOn ⟨hx, hxy.trans h⟩ ⟨hy, h⟩ hxy
  rcases le_or_gt x u₂ with h' | h'
  · -- Pass through a point of `(u₄, u₂]` above `x`.
    set z := max x ((u₄ + u₂) / 2)
    have hz : (u₄ + u₂) / 2 ≤ z := le_max_right _ _
    have hz₂ : z ≤ u₂ := max_le h' (by linarith)
    calc ψ x rₐ ≤ ψ z rₐ :=
          hψ₄.monotoneOn ⟨hx, h'⟩ ⟨mem_Ici.1 hx |>.trans (le_max_left _ _), hz₂⟩
            (le_max_left _ _)
      _ ≤ ψ y rₐ := hcont z y (by linarith) (hz₂.trans h.le)
  · exact hcont x y (hu₄₂.trans h') hxy

/-! ### The signs of the derivatives -/

variable {η w w_Q w_R u_T a C_L R_q : ℝ} {Q P S R₀ c V : ℝ → ℝ}

/-- **The bend radii, made smooth below `u₀`.** Under the clauses of the data that are
hypotheses here, for `m ∈ (-64 δ², u_T)` the radius that is `R₀` up to `m` and
`R_p u = smoothedMax w_R (R₀ u) (ψ u rₐ - a)` beyond, and the matching
`R_s u = smoothedMax w_R C_L (R_p u + a + 6 δ / 5)`, are smooth. -/
theorem contDiff_ite_bendRadius
    (hψ₁ : ∀ x ∉ Icc u₃ u₄ ×ˢ Icc (5 * δ / 4) γ, ψ x.1 x.2 = gluedLeafFamily χ x.1 x.2)
    (hψ₂ : ContDiffOn ℝ ∞ (Function.uncurry ψ) (Icc (-64 * δ ^ 2) u₂ ×ˢ Ici (5 * δ / 4)))
    (hu₄ : 1 < u₄) (hu₄₂ : u₄ < u₂) (hR₀ : ContDiff ℝ ∞ R₀)
    (hR₀eq : EqOn (fun u ↦ smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) R₀
      (Icc (-64 * δ ^ 2) u_T)) {m : ℝ} (hm : m ∈ Ioo (-64 * δ ^ 2) u_T) :
    ContDiff ℝ ∞ (fun u ↦ if u ≤ m then R₀ u else smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a))
    ∧ ContDiff ℝ ∞ (fun u ↦ smoothedMax w_R C_L
      ((if u ≤ m then R₀ u else smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) + a + 6 * δ / 5))
    := by
  have hp : ContDiff ℝ ∞
      (fun u ↦ if u ≤ m then R₀ u else smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) :=
    contDiff_ite_le_of_eqOn hR₀
      (fun u hu ↦ ContDiffAt.smoothedMax (δ := w_R) hR₀.contDiffAt
        ((contDiffAt_apply_of_cylinderLeafData hψ₁ hψ₂ hu₄ hu₄₂ hu).sub contDiffAt_const))
      (fun u hu ↦ hR₀eq (Ioo_subset_Icc_self hu)) hm
  exact ⟨hp, ContDiff.smoothedMax (δ := w_R) contDiff_const
    ((hp.add contDiff_const).add contDiff_const)⟩

/-- Past `m`, the curve `q` of the bend radius that is `R₀` up to `m` and `R_p` beyond is
that of `R_p`. -/
theorem cylinderCurve_ite_bendRadius_eq {m u : ℝ} (hu : m < u) (R : ℝ) :
    cylinderCurve w_Q c V Q (fun u R ↦
      P (R - if u ≤ m then R₀ u else smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) +
      S (R - smoothedMax w_R C_L
        ((if u ≤ m then R₀ u else smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) + a +
          6 * δ / 5))) u R =
    cylinderCurve w_Q c V Q (fun u R ↦
      P (R - smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) +
      S (R - smoothedMax w_R C_L (smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a) + a +
          6 * δ / 5))) u R := by
  simp only [cylinderCurve_def, ite_eq_right hu.not_ge]

/-- **The cylinder leaves past `u₀ + η` increase in `R`, from the data.** Let `u₀ = -64 δ²` and
`rₐ = 5 δ / 4`, and let the data satisfy the clauses of `eventually_exists_cylinderLeafData` that
are hypotheses here. For `u₀ + η < u < u₂` and every height `R`, the leaf
`R ↦ smoothedMin w (max δ (leafOverR ψ δ rₐ u₃' u R)) (q u R)`, with
`q = cylinderCurve w_Q c V Q P_u`, `P_u R = P (R - R_p u) + S (R - R_s u)`,
`R_p u = smoothedMax w_R (R₀ u) (ψ u rₐ - a)` and
`R_s u = smoothedMax w_R C_L (R_p u + a + 6 δ / 5)`, has nonnegative derivative at `R`. -/
theorem deriv_smoothedMin_max_leafOverR_nonneg_of_cylinderLeafData (hδ : 0 < δ)
    (hχ : ∀ ℓ ∈ Icc (-8 * δ) 1, ∀ r, δ < r → IsConvexShapeAt (χ ℓ) r) (hu₃' : u₃' ≤ 1)
    (hu₄ : 1 < u₄) (hu₄₂ : u₄ < u₂)
    (hψ₁ : ∀ x ∉ Icc u₃ u₄ ×ˢ Icc (5 * δ / 4) γ, ψ x.1 x.2 = gluedLeafFamily χ x.1 x.2)
    (hψ₂ : ContDiffOn ℝ ∞ (Function.uncurry ψ) (Icc (-64 * δ ^ 2) u₂ ×ˢ Ici (5 * δ / 4)))
    (hψ₅ : ∀ x ∈ Icc (-64 * δ ^ 2) u₂ ×ˢ Ioi (5 * δ / 4), IsConvexShapeAt (ψ x.1) x.2)
    (hψ₆ : ∀ u, -64 * δ ^ 2 ≤ u → ∀ r, γ ≤ r → ψ u r = √(64 * r ^ 2 + u))
    (hkeep : ∀ u ≤ u₃', ψ u = gluedLeafFamily χ u)
    (hη : 0 < η) (hwδ : w ≤ δ / 16) (hw_Q : 0 < w_Q) (hw_Qw : w_Q ≤ w / 1000) (hw_R : 0 < w_R)
    (hu_T : -64 * δ ^ 2 + η < u_T)
    (hQ : ContDiff ℝ ∞ Q) (hQ' : Monotone (deriv Q)) (hQ0 : EqOn (deriv Q) (fun _ ↦ 0) (Iic R_q))
    (hP : ContDiff ℝ ∞ P) (hPm : Monotone P) (hPa : P a ≤ 7 * δ / 8)
    (hS : ContDiff ℝ ∞ S) (hS0 : EqOn S (fun _ ↦ 0) (Iic 0)) (hSm : Monotone S)
    (hR₀ : ContDiff ℝ ∞ R₀)
    (hR₀eq : EqOn (fun u ↦ smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) R₀
      (Icc (-64 * δ ^ 2) u_T))
    (hc : ContDiff ℝ ∞ c) (hcδ : ∀ u, -64 * δ ^ 2 + η ≤ u → c u ≤ δ / 32)
    (hV : ContDiff ℝ ∞ V) (hVI : ∀ u, V u ∈ Icc 0 (2 * w_Q + δ / 160))
    {u : ℝ} (hu : u ∈ Ioo (-64 * δ ^ 2 + η) u₂) (R : ℝ) :
    0 ≤ deriv (fun R ↦ smoothedMin w (max δ (leafOverR ψ δ (5 * δ / 4) u₃' u R))
      (cylinderCurve w_Q c V Q (fun u R ↦
        P (R - smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) +
        S (R - smoothedMax w_R C_L (smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a) + a +
          6 * δ / 5))) u R)) R := by
  obtain ⟨m, hm₁, hm₂⟩ : ∃ m, -64 * δ ^ 2 < m ∧ m < -64 * δ ^ 2 + η :=
    ⟨-64 * δ ^ 2 + η / 2, by linarith, by linarith⟩
  have hm : m ∈ Ioo (-64 * δ ^ 2) u_T := ⟨by linarith, by linarith⟩
  have hmu : m < u := by linarith [hu.1]
  obtain ⟨hRp, hRs⟩ := contDiff_ite_bendRadius (C_L := C_L) hψ₁ hψ₂ hu₄ hu₄₂ hR₀ hR₀eq hm
  have h := deriv_smoothedMin_max_leafOverR_nonneg (u₂ := u₂) (u₃' := u₃') (ψ := ψ)
    (by linarith : δ ≤ 5 * δ / 4) hη.le hw_Q hw_Qw hwδ (hc.of_le (by simp))
    (hV.of_le (by simp)) (hQ.of_le (by simp)) (hP.of_le (by simp)) (hS.of_le (by simp))
    (hRp.of_le (by simp)) (hRs.of_le (by simp))
    (monotone_of_deriv_nonneg (hQ.differentiable (by simp)) fun x ↦
      (hQ0 (mem_Iic.2 (min_le_right x R_q))).symm.le.trans (hQ' (min_le_left x R_q)))
    hPm hSm (fun x hx ↦ hS0 hx) hPa (fun u hu ↦ hcδ u hu.le) (fun u _ ↦ (hVI u).2)
    (fun v hv ↦ ?_)
    (isConvexShapeAt_of_cylinderLeafData hδ.le hχ hu₃' hψ₅ hkeep)
    (fun u hu ↦ (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ u
      ((tendsto_pow_atTop two_ne_zero).const_mul_atTop (by norm_num)))).congr'
      ((eventually_ge_atTop γ).mono fun r hr ↦ (hψ₆ u hu.1.le r hr).symm))
    ((hψ₂.mono (prod_mono Ioo_subset_Icc_self subset_rfl)).of_le (by simp))
    (fun v hv ↦ ?_) hu R
  · simpa only [cylinderCurve_ite_bendRadius_eq hmu] using h
  · have hvm : ¬ v ≤ m := not_le.2 (by linarith [hv])
    simp only [hvm, ↓reduceIte]
    linarith [le_smoothedMax_right hw_R C_L
      (smoothedMax w_R (R₀ v) (ψ v (5 * δ / 4) - a) + a + 6 * δ / 5)]
  · have hvm : ¬ v ≤ m := not_le.2 (by linarith [hv.1])
    simp only [hvm, ↓reduceIte]
    linarith [le_smoothedMax_right hw_R (R₀ v) (ψ v (5 * δ / 4) - a)]

/-- **The cylinder leaves past `u₀ + η` decrease in `u`, from the data.** Let `u₀ = -64 δ²` and
`rₐ = 5 δ / 4`, and let the data satisfy the clauses of `eventually_exists_cylinderLeafData` that
are hypotheses here. For `u₀ + η < u < u₂` and every height `R`, the map
`u' ↦ smoothedMin w (max δ (leafOverR ψ δ rₐ u₃' u' R)) (q u' R)`, with
`q = cylinderCurve w_Q c V Q P_u`, `P_u R = P (R - R_p u) + S (R - R_s u)`,
`R_p u = smoothedMax w_R (R₀ u) (ψ u rₐ - a)` and
`R_s u = smoothedMax w_R C_L (R_p u + a + 6 δ / 5)`, has negative derivative at `u`. -/
theorem deriv_smoothedMin_max_leafOverR_left_neg_of_cylinderLeafData (hδ : 0 < δ)
    (hχ : ∀ ℓ ∈ Icc (-8 * δ) 1, ∀ r, δ < r → IsConvexShapeAt (χ ℓ) r) (hu₃' : u₃' ≤ 1)
    (hu₄ : 1 < u₄) (hu₄₂ : u₄ < u₂)
    (hψ₁ : ∀ x ∉ Icc u₃ u₄ ×ˢ Icc (5 * δ / 4) γ, ψ x.1 x.2 = gluedLeafFamily χ x.1 x.2)
    (hψ₂ : ContDiffOn ℝ ∞ (Function.uncurry ψ) (Icc (-64 * δ ^ 2) u₂ ×ˢ Ici (5 * δ / 4)))
    (hψ₃ : ∀ x ∈ Icc (-64 * δ ^ 2) u₂ ×ˢ Ici (5 * δ / 4), 0 < deriv (fun u' ↦ ψ u' x.2) x.1)
    (hψ₄ : ∀ r, 5 * δ / 4 ≤ r → StrictMonoOn (fun u ↦ ψ u r) (Icc (-64 * δ ^ 2) u₂))
    (hψ₅ : ∀ x ∈ Icc (-64 * δ ^ 2) u₂ ×ˢ Ioi (5 * δ / 4), IsConvexShapeAt (ψ x.1) x.2)
    (hψ₆ : ∀ u, -64 * δ ^ 2 ≤ u → ∀ r, γ ≤ r → ψ u r = √(64 * r ^ 2 + u))
    (hkeep : ∀ u ≤ u₃', ψ u = gluedLeafFamily χ u)
    (hη : 0 < η) (hwδ : w ≤ δ / 16) (hw_Q : 0 < w_Q) (hw_Qw : w_Q ≤ w / 1000) (hw_R : 0 < w_R)
    (hu_T : -64 * δ ^ 2 + η < u_T) (hQ : ContDiff ℝ ∞ Q)
    (hP : ContDiff ℝ ∞ P) (hPm : Monotone P) (hPa : P a ≤ 7 * δ / 8)
    (hS : ContDiff ℝ ∞ S) (hS0 : EqOn S (fun _ ↦ 0) (Iic 0)) (hSm : Monotone S)
    (hR₀ : ContDiff ℝ ∞ R₀) (hR₀m : Monotone R₀)
    (hR₀eq : EqOn (fun u ↦ smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) R₀
      (Icc (-64 * δ ^ 2) u_T))
    (hc : ContDiff ℝ ∞ c) (hc' : ∀ u, deriv c u < 0)
    (hcδ : ∀ u, -64 * δ ^ 2 + η ≤ u → c u ≤ δ / 32)
    (hV : ContDiff ℝ ∞ V) (hVI : ∀ u, V u ∈ Icc 0 (2 * w_Q + δ / 160))
    (hV' : ∀ u, |deriv V u| ≤ -deriv c u / 2)
    {u : ℝ} (hu : u ∈ Ioo (-64 * δ ^ 2 + η) u₂) (R : ℝ) :
    deriv (fun u' ↦ smoothedMin w (max δ (leafOverR ψ δ (5 * δ / 4) u₃' u' R))
      (cylinderCurve w_Q c V Q (fun u R ↦
        P (R - smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) +
        S (R - smoothedMax w_R C_L (smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a) + a +
          6 * δ / 5))) u' R)) u < 0 := by
  obtain ⟨m, hm₁, hm₂⟩ : ∃ m, -64 * δ ^ 2 < m ∧ m < -64 * δ ^ 2 + η :=
    ⟨-64 * δ ^ 2 + η / 2, by linarith, by linarith⟩
  have hm : m ∈ Ioo (-64 * δ ^ 2) u_T := ⟨hm₁, by linarith⟩
  obtain ⟨hRp, hRs⟩ := contDiff_ite_bendRadius (C_L := C_L) hψ₁ hψ₂ hu₄ hu₄₂ hR₀ hR₀eq hm
  -- The modified bend radii are monotone.
  have hht := monotoneOn_apply_of_cylinderLeafData hψ₁ (hψ₄ _ le_rfl) hu₄ hu₄₂
  have hRpm : Monotone fun u ↦
      if u ≤ m then R₀ u else smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a) :=
    monotone_ite_le hR₀m (fun x hx y hy hxy ↦ smoothedMax_le_smoothedMax (hR₀m hxy)
      (sub_le_sub_right (hht hx hy hxy) a)) hm₁.le (hR₀eq (Ioo_subset_Icc_self hm)).symm
  have hRsm : Monotone fun u ↦ smoothedMax w_R C_L
      ((if u ≤ m then R₀ u else smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) + a +
        6 * δ / 5) := fun x y hxy ↦
    smoothedMax_le_smoothedMax le_rfl (by linarith [hRpm hxy])
  have h := deriv_smoothedMin_max_leafOverR_left_neg (u₂ := u₂) (u₃' := u₃') (ψ := ψ)
    (by linarith : δ ≤ 5 * δ / 4) hη.le hw_Q hw_Qw hwδ (hc.of_le (by simp))
    (hV.of_le (by simp)) (hQ.of_le (by simp)) (hP.of_le (by simp)) (hS.of_le (by simp))
    (hRp.of_le (by simp)) (hRs.of_le (by simp))
    hPm hSm hRpm hRsm (fun x hx ↦ hS0 hx) hPa (fun u hu ↦ hcδ u hu.le) (fun u _ ↦ (hVI u).2)
    (fun v hv ↦ ?_) (fun u _ ↦ hc' u) (fun u _ ↦ hV' u)
    (isConvexShapeAt_of_cylinderLeafData hδ.le hχ hu₃' hψ₅ hkeep)
    (fun u hu ↦ (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ u
      ((tendsto_pow_atTop two_ne_zero).const_mul_atTop (by norm_num)))).congr'
      ((eventually_ge_atTop γ).mono fun r hr ↦ (hψ₆ u hu.1.le r hr).symm))
    ((hψ₂.mono (prod_mono Ioo_subset_Icc_self subset_rfl)).of_le (by simp))
    (fun x hx ↦ hψ₃ x ⟨Ioo_subset_Icc_self hx.1, mem_Ici.2 (mem_Ioi.1 hx.2).le⟩)
    (fun v hv ↦ ?_) hu R
  · -- Past `m` the leaves are those of the data.
    refine lt_of_eq_of_lt (EventuallyEq.deriv_eq ?_) h
    filter_upwards [eventually_gt_nhds (hm₂.trans hu.1)] with u' hu'
    rw [cylinderCurve_ite_bendRadius_eq hu']
  · have hvm : ¬ v ≤ m := not_le.2 (by linarith [hv])
    simp only [hvm, ↓reduceIte]
    linarith [le_smoothedMax_right hw_R C_L
      (smoothedMax w_R (R₀ v) (ψ v (5 * δ / 4) - a) + a + 6 * δ / 5)]
  · have hvm : ¬ v ≤ m := not_le.2 (by linarith [hv.1])
    simp only [hvm, ↓reduceIte]
    linarith [le_smoothedMax_right hw_R (R₀ v) (ψ v (5 * δ / 4) - a)]

end SymplecticGeometry

end
