/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Curve
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.NearAxis
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.NearBottom
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Profile

/-!
# The cylinder leaves up to `u₀ + η`

A step of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle.lean`), for the leaves
`u ∈ [u₀, u₀ + η]`, `u₀ = -64 δ²`, with the data of `eventually_exists_cylinderLeafData`
(`CylinderLeaves/Data.lean`). With the curve `q = cylinderCurve w_Q c V Q P_u`
(`CylinderLeaves/Curve.lean`) of the profile `P_u R = P (R - R_p u) + S (R - R_s u)`, such a leaf
is the smoothed minimum

`ρ u R = smoothedMin w (√(R ^ 2 - u) / 8) (q u R)`

of the standard leaf and the curve. The lemmas of `CylinderLeaves/NearBottom.lean` are about the
smoothed minimum of the standard leaf and `c u + Q R`; this file shows that the curve is
`c u + Q R` for these leaves, and derives from them each clause that the assembly needs.

* `SymplecticGeometry.cylinderCurve_cylinderProfile_eq_add`: where `V u = 2 w_Q + δ / 160`,
  `R_p u = R_q` and `R_s u ≤ C_L = 6 R_q`, the curve is `q u R = c u + Q R` for every `R`. The
  profile is at least `Q - δ / 160` (`sub_le_cylinderProfile`, `CylinderLeaves/Profile.lean`):
  on `[R_q, R_q + a]`, `Q` is at most `a ^ 2 / (4 R_q) ≤ δ / 160`, and beyond, the slope of the
  profile is at least that of `Q` (`deriv_le_deriv_cylinderProfile`). So the second argument of
  the first smoothed minimum of the curve exceeds the first by `w_Q`
  (`cylinderCurve_eq_add_left`).
* `SymplecticGeometry.deriv_smoothedMin_sqrt_sq_sub_div_eight_cylinderCurve_nonneg` and
  `SymplecticGeometry.deriv_smoothedMin_sqrt_sq_sub_div_eight_cylinderCurve_neg`: for every
  `u < 0`, `0 ≤ ∂ρ/∂R` at every `R ≥ 0` and `∂ρ/∂u < 0`, from the signs of the derivatives of
  the curve (`monotone_cylinderCurve`, `deriv_cylinderCurve_neg`) and of the standard leaf. These
  do not need the curve to be `c u + Q`, so they hold at the ends of `[u₀, u₀ + η]` too, where
  the `u`-derivative sees the leaves on both sides.
* `isConvexShapeOverRAt_smoothedMin_sqrt_sq_sub_div_eight_cylinderCurve_cylinderProfile`:
  the criterion over `R` at every `R > 0`
  (`isConvexShapeOverRAt_smoothedMin_sqrt_sq_sub_div_eight_add_of_monotone_deriv`).
* `SymplecticGeometry.smoothedMin_sqrt_sq_sub_div_eight_cylinderCurve_eq_of_le`: the leaves with
  `√((3 R_q) ^ 2 - u) / 8 + w ≤ c u`, which the data gives for `u ≤ u₀ + η / 3`, are standard
  at every `R ≥ 0` (`smoothedMin_sqrt_sq_sub_div_eight_add_eq_of_le`).
* `SymplecticGeometry.exists_forall_smoothedMin_sqrt_sq_sub_div_eight_cylinderCurve_eq`: one
  `ε > 0` such that every leaf with `c u ≤ √(-u) / 8 - w`, which the data gives for
  `u ∈ [u₀ + η / 2, u₀ + η]`, is the curve `c u + Q R` for `R < R_q + ε`, and so the cylinder
  `c u` for `R ≤ R_q` (`exists_forall_smoothedMin_sqrt_sq_sub_div_eight_add_eq`).
* `SymplecticGeometry.smoothedMin_sqrt_sq_sub_div_eight_cylinderCurve_eq_of_le_or_le`: the
  standard clause, `ρ u R = √(R ^ 2 - u) / 8` at every `R ≥ 0` where `γ ≤ ρ u R` or
  `64 γ ^ 2 + u ≤ R ^ 2` (`smoothedMin_sqrt_sq_sub_div_eight_add_eq_of_le_or_le`). It needs
  `δ < γ / 20`, which the data does not state but which holds for every small `δ`.
* `SymplecticGeometry.smoothedMin_sqrt_sq_sub_div_eight_cylinderCurve_pos`: `0 < ρ u R` for
  `u ≤ -32 δ²`, which `η ≤ 32 δ²` gives for `u ≤ u₀ + η`: the standard leaf is at least
  `5 δ / 8`, and the smoothed minimum is the minimum when its arguments are `w` apart.

The hypotheses are the conjuncts of `eventually_exists_cylinderLeafData` that the proofs use,
with `C_L = 6 R_q` substituted, and the values of the radii
`R_p u = smoothedMax w_R (R₀ u) (ψ u rₐ - a)` and
`R_s u = smoothedMax w_R C_L (R_p u + a + 6 δ / 5)`, which two lemmas derive from the data:

* `SymplecticGeometry.smoothedMax_bendRadius_eq`: for `u₀ ≤ u ≤ u₀ + η`, `R_p u = R₀ u = R_q`, as
  `u₀ + η < u_V < u_T`.
* `SymplecticGeometry.smoothedMax_slopeStepRadius_eq`: then `R_s u = C_L` by
  `smoothedMax_eq_left`, as `R_q + a + 6 δ / 5 + w_R ≤ C_L`.

The construction follows the surrounding foliation of Cieliebak and Eliashberg, §4.5–4.6, but
the book has no counterpart of this step.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.5 and §4.6.
-/

public section

open Real Set

namespace SymplecticGeometry

variable {w w_Q δ a R_q M₀ u : ℝ} {c V Q P S R_p R_s : ℝ → ℝ}

/-! ### The signs of the derivatives -/

/-- **The leaves increase in `R`.** Let `Q`, `P` and `S` be differentiable and nondecreasing. For
`u < 0` and `R ≥ 0`, the leaf `R ↦ smoothedMin w (√(R ^ 2 - u) / 8) (q u R)`, with
`q = cylinderCurve w_Q c V Q P_u` and `P_u R = P (R - R_p u) + S (R - R_s u)`, has nonnegative
derivative at `R`. -/
theorem deriv_smoothedMin_sqrt_sq_sub_div_eight_cylinderCurve_nonneg (hu : u < 0) {R : ℝ}
    (hR : 0 ≤ R) (hQd : Differentiable ℝ Q) (hPd : Differentiable ℝ P)
    (hSd : Differentiable ℝ S) (hQ : Monotone Q) (hP : Monotone P) (hS : Monotone S) :
    0 ≤ deriv (fun R ↦ smoothedMin w (√(R ^ 2 - u) / 8)
      (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R)) R := by
  have hq := differentiableAt_cylinderCurve_right w_Q (c := c) (V := V) (u := u) (hQd R)
    (P := fun u R ↦ P (R - R_p u) + S (R - R_s u))
    (((hPd.comp (differentiable_id.sub_const _)).add (hSd.comp (differentiable_id.sub_const _))) R)
  exact deriv_smoothedMin_sqrt_sq_sub_div_eight_nonneg hu hR hq
    (monotone_cylinderCurve w_Q c V u hQ (monotone_cylinderProfile hP hS _ _)).deriv_nonneg

/-- **The leaves decrease in `u`.** Let `P` and `S` be differentiable and nondecreasing, let
`R_p` and `R_s` be nondecreasing and differentiable at `u < 0`, and let `c' u < 0`, with `V`
differentiable at `u` and `|V' u| ≤ -c' u / 2`. Then for every height `R`, the map
`u' ↦ smoothedMin w (√(R ^ 2 - u') / 8) (q u' R)`, with `q = cylinderCurve w_Q c V Q P_u` and
`P_u R = P (R - R_p u) + S (R - R_s u)`, has negative derivative at `u`. -/
theorem deriv_smoothedMin_sqrt_sq_sub_div_eight_cylinderCurve_neg (hu : u < 0) (R : ℝ)
    (hPd : Differentiable ℝ P) (hSd : Differentiable ℝ S) (hP : Monotone P) (hS : Monotone S)
    (hRpd : DifferentiableAt ℝ R_p u) (hRsd : DifferentiableAt ℝ R_s u) (hRp : Monotone R_p)
    (hRs : Monotone R_s) (hV : DifferentiableAt ℝ V u) (hc' : deriv c u < 0)
    (hV' : |deriv V u| ≤ -deriv c u / 2) :
    deriv (fun u ↦ smoothedMin w (√(R ^ 2 - u) / 8)
      (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R)) u < 0 := by
  have hPu : DifferentiableAt ℝ (fun u ↦ P (R - R_p u) + S (R - R_s u)) u :=
    (hPd.differentiableAt.comp u ((differentiableAt_const R).sub hRpd)).add
      (hSd.differentiableAt.comp u ((differentiableAt_const R).sub hRsd))
  exact deriv_smoothedMin_sqrt_sub_div_eight_neg (by nlinarith)
    (deriv_cylinderCurve_neg w_Q hV hPu (antitone_cylinderProfile hP hS hRp hRs R).deriv_nonpos
      hc' hV')

/-! ### The radii of the bend and of the slope step -/

/-- **The bend radius up to `u₀ + η`.** Let `smoothedMax w_R (R₀ u) (ψ u (5 δ / 4) - a)` agree
with `R₀ u` on `[u₀, u_T]`, and `R₀ = R_q` on `(-∞, u_V]`, with `u₀ + η < u_V < u_T`, as in
`eventually_exists_cylinderLeafData`. Then for `u ∈ [u₀, u₀ + η]`, `u₀ = -64 δ²`, the bend
radius `R_p u = smoothedMax w_R (R₀ u) (ψ u (5 δ / 4) - a)` is `R_q`. -/
theorem smoothedMax_bendRadius_eq {w_R η u_V u_T : ℝ} {R₀ : ℝ → ℝ} {ψ : ℝ → ℝ → ℝ}
    (hmax : EqOn (fun u ↦ smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a)) R₀
      (Icc (-64 * δ ^ 2) u_T))
    (hR₀ : EqOn R₀ (fun _ ↦ R_q) (Iic u_V)) (hηV : -64 * δ ^ 2 + η < u_V) (hVT : u_V < u_T)
    (hu : u ∈ Icc (-64 * δ ^ 2) (-64 * δ ^ 2 + η)) :
    smoothedMax w_R (R₀ u) (ψ u (5 * δ / 4) - a) = R_q :=
  (hmax ⟨hu.1, by linarith [hu.2]⟩).trans (hR₀ (mem_Iic.2 (by linarith [hu.2])))

/-- **The radius of the slope step up to `u₀ + η`.** Let `0 < w_R ≤ δ / 100`, `a ≤ δ`
and `R_q = 8 (r₀ + 2 δ)` with `0 ≤ r₀`, as in `eventually_exists_cylinderLeafData`. Then where
`R_p u = R_q`, the radius `R_s u = smoothedMax w_R C_L (R_p u + a + 6 δ / 5)` of the slope step,
with `C_L = 6 R_q`, is `C_L`. -/
theorem smoothedMax_slopeStepRadius_eq {w_R r₀ : ℝ} (hw_R : 0 < w_R)
    (hw_Rδ : w_R ≤ δ / 100) (haδ : a ≤ δ) (hr₀ : 0 ≤ r₀) (hR_q : R_q = 8 * (r₀ + 2 * δ)) :
    smoothedMax w_R (6 * R_q) (R_q + a + 6 * δ / 5) = 6 * R_q :=
  smoothedMax_eq_left hw_R (by rw [hR_q]; linarith)

/-! ### The curve is `c u + Q` -/

section Profiles

variable (hw_Q : 0 < w_Q) (hδ : 0 < δ) (ha : 0 ≤ a) (haδ : a ≤ δ) (hR_q : 40 * δ ≤ R_q)
  (hPd : Differentiable ℝ P) (hP' : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a)) (hP₀ : ∀ x, 0 ≤ P x)
  (hSd : Differentiable ℝ S) (hS' : ∀ x, deriv S x ∈ Icc 0 (M₀ - 7 / 4))
  (hS'' : EqOn (deriv S) (fun _ ↦ M₀ - 7 / 4) (Ici (δ / 5))) (hS₀ : ∀ x, 0 ≤ S x)
  (hQd : Differentiable ℝ Q) (hQ₀ : EqOn Q (fun _ ↦ 0) (Iic R_q)) (hQm : Monotone (deriv Q))
  (hQ'₁ : EqOn (deriv Q) (fun _ ↦ 1 / 2) (Icc (3 * R_q) (6 * R_q + δ)))
  (hQ'₂ : EqOn (deriv Q) (fun _ ↦ M₀) (Ici (6 * R_q + 2 * δ)))
  (hQq : ∀ x ≤ 6 * R_q + δ, Q x ≤ (x - R_q) ^ 2 / (4 * R_q))

include hw_Q hδ ha haδ hR_q hPd hP' hP₀ hSd hS' hS'' hS₀ hQd hQ₀ hQm hQ'₁ hQ'₂ hQq

/-- **The curve of the leaves up to `u₀ + η`.** Let `0 < w_Q`, `0 ≤ a ≤ δ`, `40 δ ≤ R_q`, and let
the profiles be as in `eventually_exists_cylinderLeafData`, with `C_L = 6 R_q`: `P ≥ 0` of slope
`7 / 4` on `[a, ∞)`; `S ≥ 0` of slope in `[0, M₀ - 7 / 4]`, equal to `M₀ - 7 / 4` on
`[δ / 5, ∞)`; `Q` zero on `(-∞, R_q]`, of monotone slope, `1 / 2` on `[3 R_q, 6 R_q + δ]` and
`M₀` on `[6 R_q + 2 δ, ∞)`, with `Q x ≤ (x - R_q) ^ 2 / (4 R_q)` up to `6 R_q + δ`. If
`R_p u = R_q`, `R_s u ≤ 6 R_q` and `V u = 2 w_Q + δ / 160`, the curve
`q = cylinderCurve w_Q c V Q P_u`, with `P_u R = P (R - R_p u) + S (R - R_s u)`, is
`q u R = c u + Q R`. -/
theorem cylinderCurve_cylinderProfile_eq_add (hR_p : R_p u = R_q) (hR_s : R_s u ≤ 6 * R_q)
    (hV : V u = 2 * w_Q + δ / 160) (R : ℝ) :
    cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R = c u + Q R := by
  have hR_q₀ : 0 < R_q := by linarith
  have hQ' (x : ℝ) (hx : R_q + a ≤ x) :
      deriv Q x ≤ deriv (fun R ↦ P (R - R_q) + S (R - R_s u)) x :=
    deriv_le_deriv_cylinderProfile (C_L := 6 * R_q) hPd hSd hP' (fun y ↦ (hS' y).1) hS'' hQm
      (by rw [hQ'₁ ⟨by linarith, le_rfl⟩]; norm_num) hQ'₂ (by linarith) hx
  -- `a ^ 2 / (4 R_q) ≤ δ / 160`, as `a ≤ δ` and `40 δ ≤ R_q`.
  have haε : a ^ 2 / (4 * R_q) ≤ δ / 160 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul haδ haδ ha hδ.le]
  have hle := sub_le_cylinderProfile (R_s := R_s u) hPd hSd hQd hP₀ hS₀ hR_q₀ haε hQ₀
    (fun x hx ↦ hQq x (by linarith [hx.2])) hQ' R
  refine cylinderCurve_eq_add_left hw_Q c (by rw [hV]; linarith) ?_
  rw [hR_p, hV]
  linarith

/-! ### The clauses of the leaves -/

omit hQd in
/-- **The leaves up to `u₀ + η` are shapes over `R`.** Let the profiles, `R_p u`, `R_s u` and
`V u` be as in `cylinderCurve_cylinderProfile_eq_add`, with `Q` of class `C²`, `Q ≥ 0`,
`(x - 3 R_q) / 2 ≤ Q x` and `Q'' ≤ 1 / (2 R_q)` up to `6 R_q + δ`. Let `0 < w ≤ δ / 16`,
`-64 δ² ≤ u ≤ u₃'` with `16 w ≤ √(-u₃')`, and `0 < c u`. Then at every `R > 0` the leaf
`R ↦ smoothedMin w (√(R ^ 2 - u) / 8) (q u R)` satisfies the criterion over `R`. -/
theorem isConvexShapeOverRAt_smoothedMin_sqrt_sq_sub_div_eight_cylinderCurve_cylinderProfile
    {u₃' R : ℝ}
    (hR_p : R_p u = R_q) (hR_s : R_s u ≤ 6 * R_q) (hV : V u = 2 * w_Q + δ / 160)
    (hw : 0 < w) (hwδ : w ≤ δ / 16) (hu₀ : -(64 * δ ^ 2) ≤ u) (hu : u ≤ u₃')
    (hwu : w ≤ √(-u₃') / 16) (hc : 0 < c u) (hQ : ContDiff ℝ 2 Q)
    (hQ'' : ∀ x ≤ 6 * R_q + δ, deriv (deriv Q) x ≤ 1 / (2 * R_q))
    (hQge : ∀ x, (x - 3 * R_q) / 2 ≤ Q x) (hQnn : ∀ x, 0 ≤ Q x) (hR : 0 < R) :
    IsConvexShapeOverRAt (fun R ↦ smoothedMin w (√(R ^ 2 - u) / 8)
      (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R)) R := by
  simp only [cylinderCurve_cylinderProfile_eq_add hw_Q hδ ha haδ hR_q hPd hP' hP₀ hSd hS' hS''
    hS₀ (hQ.differentiable (by norm_num)) hQ₀ hQm hQ'₁ hQ'₂ hQq hR_p hR_s hV]
  exact isConvexShapeOverRAt_smoothedMin_sqrt_sq_sub_div_eight_add_of_monotone_deriv hδ hw hwδ
    (by linarith) hu₀ hu hwu hc hQ hQ₀ hQm hQ'₁ hQ'' hQge hQnn hR

/-- **The leaves just above the bottom one are standard.** Let the profiles, `R_p u`, `R_s u`
and `V u` be as in `cylinderCurve_cylinderProfile_eq_add`, with `Q ≥ 0` and
`(x - 3 R_q) / 2 ≤ Q x`. If `0 < w`, `u ≤ 0` and `√((3 R_q) ^ 2 - u) / 8 + w ≤ c u`, then the
leaf `smoothedMin w (√(R ^ 2 - u) / 8) (q u R)` is `√(R ^ 2 - u) / 8` at every `R ≥ 0`. -/
theorem smoothedMin_sqrt_sq_sub_div_eight_cylinderCurve_eq_of_le {R : ℝ}
    (hR_p : R_p u = R_q) (hR_s : R_s u ≤ 6 * R_q) (hV : V u = 2 * w_Q + δ / 160)
    (hw : 0 < w) (hu : u ≤ 0) (hc : √((3 * R_q) ^ 2 - u) / 8 + w ≤ c u)
    (hQge : ∀ x, (x - 3 * R_q) / 2 ≤ Q x) (hQnn : ∀ x, 0 ≤ Q x) (hR : 0 ≤ R) :
    smoothedMin w (√(R ^ 2 - u) / 8)
      (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R) =
        √(R ^ 2 - u) / 8 := by
  rw [cylinderCurve_cylinderProfile_eq_add hw_Q hδ ha haδ hR_q hPd hP' hP₀ hSd hS' hS'' hS₀ hQd
    hQ₀ hQm hQ'₁ hQ'₂ hQq hR_p hR_s hV]
  exact smoothedMin_sqrt_sq_sub_div_eight_add_eq_of_le hw hu (by linarith) hQge hQnn hc hR

/-- **The leaves near the bottom are the cylinder near the axis.** Let the profiles be as in
`cylinderCurve_cylinderProfile_eq_add`, and `0 < w`. There is `ε > 0` such that for every `u`
with `-64 δ² ≤ u ≤ 0`, `c u ≤ √(-u) / 8 - w`, `R_p u = R_q`, `R_s u ≤ 6 R_q` and
`V u = 2 w_Q + δ / 160`, the leaf `smoothedMin w (√(R ^ 2 - u) / 8) (q u R)` is `c u + Q R` for
every `R < R_q + ε`; it is `c u` for `R ≤ R_q`, where `Q R = 0`. The same `ε` serves every such
leaf. -/
theorem exists_forall_smoothedMin_sqrt_sq_sub_div_eight_cylinderCurve_eq (hw : 0 < w) :
    ∃ ε > 0, ∀ u R, -(64 * δ ^ 2) ≤ u → u ≤ 0 → c u ≤ √(-u) / 8 - w → R_p u = R_q →
      R_s u ≤ 6 * R_q → V u = 2 * w_Q + δ / 160 → R < R_q + ε →
      smoothedMin w (√(R ^ 2 - u) / 8)
        (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R) = c u + Q R := by
  obtain ⟨ε, hε, h⟩ := exists_forall_smoothedMin_sqrt_sq_sub_div_eight_add_eq hδ hw
    (by linarith) (hQd R_q).continuousAt hQ₀
  refine ⟨ε, hε, fun u R hu₀ hu hc hR_p hR_s hV hR ↦ ?_⟩
  rw [cylinderCurve_cylinderProfile_eq_add hw_Q hδ ha haδ hR_q hPd hP' hP₀ hSd hS' hS'' hS₀ hQd
    hQ₀ hQm hQ'₁ hQ'₂ hQq hR_p hR_s hV]
  exact h u (c u) R hu₀ hu hc hR

/-- **The standard clause for the leaves up to `u₀ + η`.** Let the profiles, `R_p u`, `R_s u`
and `V u` be as in `cylinderCurve_cylinderProfile_eq_add`, with `R_q = 8 (r₀ + 2 δ)` and
`(x - 3 R_q) / 2 ≤ Q x`. Let `0 ≤ r₀ < γ / 8`, `δ < γ / 20`, `0 < w ≤ 5 δ / 4`, `-64 δ² ≤ u`
and `0 < c u`. If `γ ≤ ρ u R` or `64 γ ^ 2 + u ≤ R ^ 2`, at a height `R ≥ 0`, then the leaf
`ρ u R = smoothedMin w (√(R ^ 2 - u) / 8) (q u R)` is `√(R ^ 2 - u) / 8`. -/
theorem smoothedMin_sqrt_sq_sub_div_eight_cylinderCurve_eq_of_le_or_le {r₀ γ R : ℝ}
    (hR_p : R_p u = R_q) (hR_s : R_s u ≤ 6 * R_q) (hV : V u = 2 * w_Q + δ / 160)
    (hr₀ : 0 ≤ r₀) (hR_q' : R_q = 8 * (r₀ + 2 * δ)) (hr₀γ : r₀ < γ / 8) (hδγ : δ < γ / 20)
    (hw : 0 < w) (hwδ : w ≤ 5 * δ / 4) (hu : -(64 * δ ^ 2) ≤ u) (hc : 0 < c u)
    (hQge : ∀ x, (x - 3 * R_q) / 2 ≤ Q x) (hR : 0 ≤ R)
    (h : γ ≤ smoothedMin w (√(R ^ 2 - u) / 8)
        (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R) ∨
      64 * γ ^ 2 + u ≤ R ^ 2) :
    smoothedMin w (√(R ^ 2 - u) / 8)
      (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R) =
        √(R ^ 2 - u) / 8 := by
  rw [cylinderCurve_cylinderProfile_eq_add hw_Q hδ ha haδ hR_q hPd hP' hP₀ hSd hS' hS'' hS₀ hQd
    hQ₀ hQm hQ'₁ hQ'₂ hQq hR_p hR_s hV] at h ⊢
  exact smoothedMin_sqrt_sq_sub_div_eight_add_eq_of_le_or_le hr₀ hδ.le hR_q' hr₀γ hδγ hw hwδ hu hc
    hQge hR h

/-- **The leaves up to `u₀ + η` are positive.** Let the profiles, `R_p u`, `R_s u` and `V u` be
as in `cylinderCurve_cylinderProfile_eq_add`, with `Q ≥ 0`. If `0 < w ≤ δ / 16`,
`u ≤ -32 δ²` (as `u ≤ u₀ + η` with `η ≤ 32 δ²`) and `0 < c u`, then the leaf
`smoothedMin w (√(R ^ 2 - u) / 8) (q u R)` is positive at every `R`. -/
theorem smoothedMin_sqrt_sq_sub_div_eight_cylinderCurve_pos {R : ℝ}
    (hR_p : R_p u = R_q) (hR_s : R_s u ≤ 6 * R_q) (hV : V u = 2 * w_Q + δ / 160)
    (hw : 0 < w) (hwδ : w ≤ δ / 16) (hu : u ≤ -(32 * δ ^ 2)) (hc : 0 < c u)
    (hQnn : ∀ x, 0 ≤ Q x) :
    0 < smoothedMin w (√(R ^ 2 - u) / 8)
      (cylinderCurve w_Q c V Q (fun u R ↦ P (R - R_p u) + S (R - R_s u)) u R) := by
  rw [cylinderCurve_cylinderProfile_eq_add hw_Q hδ ha haδ hR_q hPd hP' hP₀ hSd hS' hS'' hS₀ hQd
    hQ₀ hQm hQ'₁ hQ'₂ hQq hR_p hR_s hV]
  -- The standard leaf is at least `5 δ / 8`, as `-u ≥ 32 δ²`.
  have hst : 5 * δ / 8 ≤ √(R ^ 2 - u) / 8 := by
    have : 5 * δ ≤ √(R ^ 2 - u) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg R])
    linarith
  have hq : 0 < c u + Q R := by linarith [hQnn R]
  by_cases h : c u + Q R < √(R ^ 2 - u) / 8 - w
  · rw [smoothedMin_eq_min hw (by rw [abs_of_pos (by linarith)]; linarith)]
    exact lt_min (by linarith) hq
  · have := min_sub_le_smoothedMin hw (√(R ^ 2 - u) / 8) (c u + Q R)
    have := le_min (show 5 * δ / 8 - w ≤ √(R ^ 2 - u) / 8 by linarith)
      (show 5 * δ / 8 - w ≤ c u + Q R by linarith)
    linarith

end Profiles

end SymplecticGeometry

end
