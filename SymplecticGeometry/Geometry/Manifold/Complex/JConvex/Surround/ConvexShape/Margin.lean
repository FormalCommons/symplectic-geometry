/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Complex.LeviForm.ComplexTangent
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ConvexShape.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import SymplecticGeometry.Analysis.Calculus.Deriv.EventuallyConst
import SymplecticGeometry.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import SymplecticGeometry.Analysis.Calculus.FDeriv.Comp
import SymplecticGeometry.Analysis.Normed.Operator.Bilinear
import SymplecticGeometry.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Normed.Group.Prod
import TauCeti.Analysis.Normed.Operator.Prod

/-!
# The margin of a level function of the shape coordinates

On `V = ℂᵏ × ℂᵐ`, with the shape coordinates `(s, t) = shape p`
(`SymplecticGeometry.shape`), the level sets of a function `H ∘ shape` are the hypersurfaces of
Cieliebak and Eliashberg's model handle. This file states, in terms of the 2-jet of `H` at a
point `q` of the quadrant, a quantitative form of the `i`-convexity of the level of `H ∘ shape`
over `q`, and shows that it bounds the Levi form of `H ∘ shape` on the complex tangencies from
below.

Write `Hₛ`, `Hₜ` for the first and `Hₛₛ`, `Hₛₜ`, `Hₜₜ` for the second partial derivatives of
`H` at `q = (s, t)`, and, where `Hₜ ≠ 0`, `c = -Hₛ / Hₜ` for the slope of the leaf of `H`
through `q` and `κ = (Hₛₛ + 2 c Hₛₜ + c² Hₜₜ) / Hₜ`.

* `SymplecticGeometry.IsShapeLevelMarginAt ε H q`: `0 < Hₜ`, and for all `a, b, S ≥ 0` with
  `S ≤ s a` and `(t + c² s) S ≤ s t (a + b)`, `ε (a + b) ≤ (1 - c) a / 2 + b + κ S`. By
  `SymplecticGeometry.re_leviForm_comp_shape_apply_self_of_fderiv_eq_zero`, the right side, with
  `a = |v₁|²`, `b = |v₂|²` and `S = |σ|²`, is the real part of the Levi form of `H ∘ shape` on a
  complex tangency `v`, divided by `Hₜ`, and the two constraints on `S` are the Cauchy–Schwarz
  bounds of that lemma. So the predicate says that this Levi form is at least `ε Hₜ (a + b)`
  under these bounds alone.
* `SymplecticGeometry.isShapeLevelMarginAt_congr`: the predicate depends on `H` only through
  the sign of `Hₜ`, `c` and `κ`. Hence
  `SymplecticGeometry.IsShapeLevelMarginAt.congr_of_eventuallyEq` (only the germ of `H` at `q`
  matters; for the graphs `shapeGraph χ` and `shapeGraphOverR ρ`, only the germ of `χ` or `ρ`
  does, by `SymplecticGeometry.IsShapeLevelMarginAt.congr_of_eventuallyEq_shapeGraph` and
  `SymplecticGeometry.IsShapeLevelMarginAt.congr_of_eventuallyEq_shapeGraphOverR`) and
  `SymplecticGeometry.isShapeLevelMarginAt_comp_iff`: for `g` of one variable
  `C²` at `H q` with `0 < g'(H q)`, `g ∘ H` has the same `c` and `κ`, since `g''` enters
  through `(Hₛ + c Hₜ)² = 0`. So the predicate is a property of the leaf through `q`, not of
  the function whose level it is.
* `SymplecticGeometry.IsShapeLevelMarginAt.mono`: a margin `ε` gives every smaller one.
* `SymplecticGeometry.IsShapeLevelMarginAt.mul_norm_sq_le_re_leviForm`: for `H` `C²` at
  `shape p` and `0 ≤ ε`, the margin gives `ε Hₜ ‖v‖² ≤ Re L_{H ∘ shape}(p)(v, v)` on every
  complex tangency `v` of `H ∘ shape` at `p`.
* `SymplecticGeometry.IsShapeLevelMarginAt.isLeviPosLevelMarginAt_comp_shape`: if moreover
  `1 ≤ B`, `|c| ≤ B`, `s |κ| ≤ B`, `s ≤ B²` and `t ≤ B²`, the level of `H ∘ shape` through `p`
  has the margin `ε / (10 B²)` of `SymplecticGeometry.IsLeviPosLevelMarginAt`, with no lower
  bound on `s` or `t`.
* `SymplecticGeometry.isShapeLevelMarginAt_comp_const_smul_iff`: for `0 < l`, the margins of
  `q' ↦ H (l • q')` at `q` are those of `H` at `l • q`, with no regularity of `H`.
  `SymplecticGeometry.isShapeLevelMarginAt_const_mul_comp_const_smul_iff` adds a factor `a > 0`,
  for `H` `C²` at `l • q`, through `SymplecticGeometry.isShapeLevelMarginAt_comp_iff`.
* `SymplecticGeometry.slope_eq_of_curve`: along a differentiable curve `γ` with `γ₁' ≠ 0` on
  which `H` is constant to the right of `x`, the slope at `γ x` is `c = γ₂' / γ₁'`.
* `SymplecticGeometry.slope_curvature_eq_of_curve`: along a `C²` curve `γ` with `γ' ≠ 0` on
  which `H` is constant to the right of `x`, `c` and `κ` at `γ x` are given by `γ'` and `γ''`
  alone. Hence `SymplecticGeometry.isShapeLevelMarginAt_iff_of_curve`: two `C²` functions with
  `0 < Hₜ` that are both constant along such a curve have the same margins at `γ x`. This holds
  for every kind of leaf at once, graphs over `r`, over `R` or over `s`.
* `SymplecticGeometry.isShapeLevelMarginAt_shapeGraphOverR_iff_shapeGraph`: when `ρ` inverts
  `χ` near `r`, the leaf of `shapeGraph χ` over `r` is that of `shapeGraphOverR ρ` over `R`, so
  the two have the same margins at `(χ r ^ 2, r ^ 2)`.
* Leaves written as graphs `t = T s'` near `s`. Along the curve `x ↦ (x, T x)`,
  `SymplecticGeometry.slope_curvature_eq_of_curve` gives `c = T'(s)` and `κ = -T''(s)`
  (`SymplecticGeometry.slope_curvature_eq_of_graph`), so the
  margin depends only on `s`, `t`, `T'` and `T''`
  (`SymplecticGeometry.isShapeLevelMarginAt_iff_forall_of_graph`).
  `SymplecticGeometry.forall_shapeLevelMargin_iff` writes the condition of the predicate with
  slope `d` and `κ = -e`, for `0 ≤ s` and `0 < t`, as four inequalities in `s`, `t`, `d` and
  `e`: the condition is affine in `(a, b)` on each of the two cones where one of the bounds on
  `S` is the smaller, so it is enough to check it on their edges `a = 0`, `b = 0` and
  `t b = s d² a`. With `d = T'` and `e = T''` this is
  `SymplecticGeometry.isShapeLevelMarginAt_iff_of_graph`, the criterion
  `isConvexShapeOverRAt_sqrt_comp_sq_iff` with a margin.
  `SymplecticGeometry.isShapeLevelMarginAt_of_graph` is the sufficient
  condition `ε ≤ 1`, `T' + 2 s max T'' 0 ≤ 1 - 2 ε`, which uses only the bound `S ≤ s a`.
* Leaves over `r`, the zero level of `SymplecticGeometry.shapeGraph χ` near
  `(χ r ^ 2, r ^ 2)`. `SymplecticGeometry.slope_curvature_shapeGraph_sq_sq` computes `Hₜ`, `c`
  and `κ` there from `χ'` and `χ''` at `r`, and
  `SymplecticGeometry.isShapeLevelMarginAt_shapeGraph_iff` writes the margin, for `0 < r`,
  `0 < χ r` and `0 < χ'`, as the two inequalities of `isConvexShapeAt_iff` with margins, by
  `SymplecticGeometry.forall_shapeLevelMargin_iff` with these `c` and `κ`.
* Leaves over `R`. The leaf of `SymplecticGeometry.shapeGraphOverR ρ` through
  `(R ², ρ R ²)` is the graph of `T = (ρ ∘ √·)²`, with `T' = ρ ρ' / R` there, so
  `SymplecticGeometry.isShapeLevelMarginAt_shapeGraphOverR_iff` is
  `isShapeLevelMarginAt_iff_of_graph` written in `R`, `ρ R`, `ρ'` and `ρ''`: the inequalities
  of `isConvexShapeOverRAt_iff` with a margin, and `ε ≤ 1`.
* The quantity `√s |c| + √t` on a leaf over `r` or over `R`. Reading the slope `c` along the
  leaf with `SymplecticGeometry.slope_eq_of_curve` gives
  `SymplecticGeometry.sqrt_mul_abs_div_add_sqrt_eq_mul_one_add_one_div_deriv`,
  `√s |c| + √t = r (1 + 1 / χ')` on the graph `R = χ (r)`, and
  `SymplecticGeometry.sqrt_mul_abs_div_add_sqrt_eq_mul_one_add_abs_deriv`,
  `√s |c| + √t = ρ (1 + |ρ'|)` on the graph `r = ρ (R)`.

The conditions are those of Cieliebak and Eliashberg's Proposition 4.30, (4.15)–(4.20), written
in the shape coordinates.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.7
-/

public section

namespace SymplecticGeometry

open TauCeti Complex Filter Topology

/-- **A margin for the `i`-convexity of the leaf of `H` through `q`.** With `Hₛ`, `Hₜ` the first
and `Hₛₛ`, `Hₛₜ`, `Hₜₜ` the second partial derivatives of `H` at `q = (s, t)`,
`c = -Hₛ / Hₜ` and `κ = (Hₛₛ + 2 c Hₛₜ + c² Hₜₜ) / Hₜ`: `Hₜ` is positive, and
`ε (a + b) ≤ (1 - c) a / 2 + b + κ S` for all `a, b, S ≥ 0` with `S ≤ s a` and
`(t + c² s) S ≤ s t (a + b)`. -/
structure IsShapeLevelMarginAt (ε : ℝ) (H : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : Prop where
  /-- The partial derivative `Hₜ` is positive. -/
  pos : 0 < fderiv ℝ H q (0, 1)
  /-- The Levi form of `H ∘ shape` on a complex tangency, divided by `Hₜ`, is at least `ε` times
  `a + b`, under the two Cauchy–Schwarz bounds on `S`. -/
  levi : ∀ a b S : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ S → S ≤ q.1 * a →
    (q.2 + (-fderiv ℝ H q (1, 0) / fderiv ℝ H q (0, 1)) ^ 2 * q.1) * S ≤
      q.1 * q.2 * (a + b) →
    ε * (a + b) ≤ (1 - -fderiv ℝ H q (1, 0) / fderiv ℝ H q (0, 1)) * a / 2 + b +
      (fderiv ℝ (fderiv ℝ H) q (1, 0) (1, 0) +
        2 * (-fderiv ℝ H q (1, 0) / fderiv ℝ H q (0, 1)) *
          fderiv ℝ (fderiv ℝ H) q (1, 0) (0, 1) +
        (-fderiv ℝ H q (1, 0) / fderiv ℝ H q (0, 1)) ^ 2 *
          fderiv ℝ (fderiv ℝ H) q (0, 1) (0, 1)) / fderiv ℝ H q (0, 1) * S

/-- The margin depends on `H` only through the sign of `Hₜ`, the slope `c = -Hₛ / Hₜ` and
`κ = (Hₛₛ + 2 c Hₛₜ + c² Hₜₜ) / Hₜ`: if `H'` and `H` have `0 < Hₜ` together, and the same `c`
and `κ` where `0 < Hₜ`, they have the same margins at `q`. -/
theorem isShapeLevelMarginAt_congr {ε : ℝ} {H H' : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hpos : 0 < fderiv ℝ H' q (0, 1) ↔ 0 < fderiv ℝ H q (0, 1))
    (hc : 0 < fderiv ℝ H q (0, 1) →
      -fderiv ℝ H' q (1, 0) / fderiv ℝ H' q (0, 1) = -fderiv ℝ H q (1, 0) / fderiv ℝ H q (0, 1))
    (hκ : 0 < fderiv ℝ H q (0, 1) →
      (fderiv ℝ (fderiv ℝ H') q (1, 0) (1, 0) +
        2 * (-fderiv ℝ H' q (1, 0) / fderiv ℝ H' q (0, 1)) *
          fderiv ℝ (fderiv ℝ H') q (1, 0) (0, 1) +
        (-fderiv ℝ H' q (1, 0) / fderiv ℝ H' q (0, 1)) ^ 2 *
          fderiv ℝ (fderiv ℝ H') q (0, 1) (0, 1)) / fderiv ℝ H' q (0, 1) =
      (fderiv ℝ (fderiv ℝ H) q (1, 0) (1, 0) +
        2 * (-fderiv ℝ H q (1, 0) / fderiv ℝ H q (0, 1)) *
          fderiv ℝ (fderiv ℝ H) q (1, 0) (0, 1) +
        (-fderiv ℝ H q (1, 0) / fderiv ℝ H q (0, 1)) ^ 2 *
          fderiv ℝ (fderiv ℝ H) q (0, 1) (0, 1)) / fderiv ℝ H q (0, 1)) :
    IsShapeLevelMarginAt ε H' q ↔ IsShapeLevelMarginAt ε H q := by
  constructor
  · intro h
    have h0 := hpos.1 h.pos
    refine ⟨h0, ?_⟩
    rw [← hκ h0, ← hc h0]
    exact h.levi
  · intro h
    refine ⟨hpos.2 h.pos, ?_⟩
    rw [hκ h.pos, hc h.pos]
    exact h.levi

/-- A margin `ε` gives every smaller margin. -/
theorem IsShapeLevelMarginAt.mono {ε ε' : ℝ} {H : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (h : IsShapeLevelMarginAt ε H q) (hε : ε' ≤ ε) : IsShapeLevelMarginAt ε' H q :=
  ⟨h.pos, fun a b S ha hb hS h₁ h₂ ↦
    (mul_le_mul_of_nonneg_right hε (add_nonneg ha hb)).trans (h.levi a b S ha hb hS h₁ h₂)⟩

/-- The margin at `q` depends only on the germ of `H` at `q`. -/
theorem IsShapeLevelMarginAt.congr_of_eventuallyEq {ε : ℝ} {H H' : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (h : IsShapeLevelMarginAt ε H q) (hH : H' =ᶠ[𝓝 q] H) : IsShapeLevelMarginAt ε H' q := by
  have h₁ : fderiv ℝ H' q = fderiv ℝ H q := hH.fderiv_eq
  have h₂ : fderiv ℝ (fderiv ℝ H') q = fderiv ℝ (fderiv ℝ H) q := hH.fderiv.fderiv_eq
  exact (isShapeLevelMarginAt_congr (by rw [h₁]) (fun _ ↦ by rw [h₁])
    (fun _ ↦ by rw [h₁, h₂])).2 h

/-- The margin of the graph `R = χ (r)` at its point over `r ≥ 0` depends only on the germ of
`χ` at `r`. -/
theorem IsShapeLevelMarginAt.congr_of_eventuallyEq_shapeGraph {ε r : ℝ} {χ χ' : ℝ → ℝ}
    (h : IsShapeLevelMarginAt ε (shapeGraph χ') (χ' r ^ 2, r ^ 2)) (he : χ =ᶠ[𝓝 r] χ')
    (hr : 0 ≤ r) : IsShapeLevelMarginAt ε (shapeGraph χ) (χ r ^ 2, r ^ 2) := by
  rw [he.eq_of_nhds]
  exact h.congr_of_eventuallyEq (he.shapeGraph hr _)

/-- The margin of the graph `r = ρ (R)` at its point over `R ≥ 0` depends only on the germ of
`ρ` at `R`. -/
theorem IsShapeLevelMarginAt.congr_of_eventuallyEq_shapeGraphOverR {ε R : ℝ} {ρ ρ' : ℝ → ℝ}
    (h : IsShapeLevelMarginAt ε (shapeGraphOverR ρ') (R ^ 2, ρ' R ^ 2)) (he : ρ =ᶠ[𝓝 R] ρ')
    (hR : 0 ≤ R) : IsShapeLevelMarginAt ε (shapeGraphOverR ρ) (R ^ 2, ρ R ^ 2) := by
  rw [he.eq_of_nhds]
  exact h.congr_of_eventuallyEq (he.shapeGraphOverR hR _)

/-- **The margin is a property of the leaf.** For `H` `C²` at `q` and `g` of one variable `C²`
at `H q` with `0 < g'(H q)`, `g ∘ H` has the same margins at `q` as `H`: its slope `c` is that
of `H`, and `g''(H q)` enters `κ` through `(Hₛ + c Hₜ)² = 0`. -/
theorem isShapeLevelMarginAt_comp_iff {ε : ℝ} {H : ℝ × ℝ → ℝ} {g : ℝ → ℝ} {q : ℝ × ℝ}
    (hg : ContDiffAt ℝ 2 g (H q)) (hH : ContDiffAt ℝ 2 H q) (hg' : 0 < deriv g (H q)) :
    IsShapeLevelMarginAt ε (g ∘ H) q ↔ IsShapeLevelMarginAt ε H q := by
  have hD (u : ℝ × ℝ) : fderiv ℝ (g ∘ H) q u = fderiv ℝ H q u * deriv g (H q) := by
    rw [fderiv_scalar_comp (hg.differentiableAt (by norm_num)) (hH.differentiableAt
      (by norm_num)), ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  have hD2 (u w : ℝ × ℝ) : fderiv ℝ (fderiv ℝ (g ∘ H)) q u w =
      fderiv ℝ H q u * fderiv ℝ H q w * iteratedDeriv 2 g (H q) +
        fderiv ℝ (fderiv ℝ H) q u w * deriv g (H q) := by
    rw [fderiv_fderiv_scalar_comp_apply hg hH, smul_eq_mul, smul_eq_mul]
  refine isShapeLevelMarginAt_congr ?_ (fun h ↦ ?_) (fun h ↦ ?_)
  · rw [hD]
    exact ⟨fun h ↦ pos_of_mul_pos_left h hg'.le, fun h ↦ mul_pos h hg'⟩
  · rw [hD, hD]
    field_simp
  · simp only [hD, hD2]
    field_simp
    ring

/-- **The margin bounds the Levi form on the complex tangencies.** Let `H` be `C²` at
`shape p`, `0 ≤ ε`, and let `H` have the margin `ε` at `shape p`. Then
`ε Hₜ ‖v‖² ≤ Re L_{H ∘ shape}(p)(v, v)` for every complex tangency `v` of `H ∘ shape` at `p`,
that is every `v` with `d(H ∘ shape)_p v = 0` and `d(H ∘ shape)_p (i v) = 0`. -/
theorem IsShapeLevelMarginAt.mul_norm_sq_le_re_leviForm {k m : ℕ} {ε : ℝ} {H : ℝ × ℝ → ℝ}
    {p v : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)}
    (h : IsShapeLevelMarginAt ε H (shape p)) (hH : ContDiffAt ℝ 2 H (shape p)) (hε : 0 ≤ ε)
    (hv₁ : fderiv ℝ (H ∘ shape) p v = 0) (hv₂ : fderiv ℝ (H ∘ shape) p (I • v) = 0) :
    ε * fderiv ℝ H (shape p) (0, 1) * ‖v‖ ^ 2 ≤ (leviForm (H ∘ shape) p v v).re := by
  set β := fderiv ℝ H (shape p) (0, 1) with hβ
  set c := -fderiv ℝ H (shape p) (1, 0) / β with hc
  have hβ0 : 0 < β := h.pos
  have hcβ : fderiv ℝ H (shape p) (1, 0) + c * β = 0 := by
    rw [hc]
    field_simp
    ring
  obtain ⟨-, hL, h₁, h₂⟩ :=
    re_leviForm_comp_shape_apply_self_of_fderiv_eq_zero hH hβ0.ne' hcβ hv₁ hv₂
  set S := ‖∑ j, ((p.1 j).re : ℂ) * v.1 j‖ ^ 2
  have hlevi := h.levi _ _ S (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) h₁ h₂
  rw [← hβ, ← hc] at hlevi
  have hv : ‖v‖ ^ 2 ≤ ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 := by
    simpa using Prod.min_mul_norm_pow_le_add v 2 (a := 1) (b := 1) (by norm_num)
  have hεβ : 0 ≤ ε * β := mul_nonneg hε hβ0.le
  have key := mul_le_mul_of_nonneg_left hlevi hβ0.le
  rw [hL]
  have e : fderiv ℝ H (shape p) (1, 0) = -(c * β) := by linarith
  rw [e]
  calc ε * β * ‖v‖ ^ 2 ≤ ε * β * (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2) := mul_le_mul_of_nonneg_left hv hεβ
    _ = β * (ε * (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2)) := by ring
    _ ≤ _ := key
    _ = _ := by field_simp; ring

/-- **The margin of the level of `H ∘ shape`.** Let `H` be `C²` at `q = shape p = (s, t)`, with
first partial derivatives `Hₛ`, `Hₜ` and second partial derivatives `Hₛₛ`, `Hₛₜ`, `Hₜₜ` there,
let `0 ≤ ε`, and let `H` have the margin `ε` at `q`. Write `c = -Hₛ / Hₜ` and
`κ = (Hₛₛ + 2 c Hₛₜ + c² Hₜₜ) / Hₜ`. If `1 ≤ B`, `|c| ≤ B`, `s |κ| ≤ B`, `s ≤ B²` and `t ≤ B²`,
then the level of `H ∘ shape` through `p` has the margin `ε / (10 B²)`. No lower bound on `s`
or `t` is needed. -/
theorem IsShapeLevelMarginAt.isLeviPosLevelMarginAt_comp_shape {k m : ℕ} {ε B c κ : ℝ}
    {H : ℝ × ℝ → ℝ} {p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)}
    (h : IsShapeLevelMarginAt ε H (shape p)) (hH : ContDiffAt ℝ 2 H (shape p)) (hε : 0 ≤ ε)
    (hc : c = -fderiv ℝ H (shape p) (1, 0) / fderiv ℝ H (shape p) (0, 1))
    (hκ : κ = (fderiv ℝ (fderiv ℝ H) (shape p) (1, 0) (1, 0) +
      2 * c * fderiv ℝ (fderiv ℝ H) (shape p) (1, 0) (0, 1) +
      c ^ 2 * fderiv ℝ (fderiv ℝ H) (shape p) (0, 1) (0, 1)) / fderiv ℝ H (shape p) (0, 1))
    (hB : 1 ≤ B) (hcB : |c| ≤ B) (hκB : (shape p).1 * |κ| ≤ B) (hsB : (shape p).1 ≤ B ^ 2)
    (htB : (shape p).2 ≤ B ^ 2) :
    IsLeviPosLevelMarginAt (ε / (10 * B ^ 2)) (H ∘ shape) p := by
  set β := fderiv ℝ H (shape p) (0, 1)
  have hβ0 : 0 < β := h.pos
  have hcβ : fderiv ℝ H (shape p) (1, 0) + c * β = 0 := by
    rw [hc]
    field_simp
    ring
  have hα : |fderiv ℝ H (shape p) (1, 0)| = |c| * β := by
    rw [eq_neg_of_add_eq_zero_left hcβ, abs_neg, abs_mul, abs_of_pos hβ0]
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hs : √(shape p).1 ≤ B := Real.sqrt_le_iff.2 ⟨hB0, hsB⟩
  have ht : √(shape p).2 ≤ B := Real.sqrt_le_iff.2 ⟨hB0, htB⟩
  have hB2 : B ≤ B ^ 2 := by nlinarith
  have hcβB : |c| * β ≤ B * β := mul_le_mul_of_nonneg_right hcB hβ0.le
  refine isLeviPosLevelMarginAt_iff.2
    ⟨10 * B ^ 2 * β, by positivity, ?_, fun y z hy hz ↦ ?_, fun v hv₁ hv₂ ↦ ?_⟩
  · -- `‖Du p‖ ≤ 3 (√s |Hₛ| + √t Hₜ) ≤ 6 B² Hₜ`.
    refine (norm_fderiv_comp_shape_le (hH.differentiableAt (by norm_num))).trans ?_
    rw [hα, abs_of_pos hβ0]
    have h1 := mul_le_mul hs hcβB (by positivity) hB0
    have h2 := mul_le_mul_of_nonneg_right ht hβ0.le
    nlinarith
  · -- On the kernel, `|D²u p y z| ≤ Hₜ (4 + 2 |c| + 4 s |κ|) ‖y‖ ‖z‖ ≤ 10 B² Hₜ ‖y‖ ‖z‖`.
    refine (abs_fderiv_fderiv_comp_shape_apply_le_of_fderiv_eq_zero hH hβ0.ne' hcβ hy hz).trans ?_
    have hκ' : |fderiv ℝ (fderiv ℝ H) (shape p) (1, 0) (1, 0) +
        2 * c * fderiv ℝ (fderiv ℝ H) (shape p) (1, 0) (0, 1) +
        c ^ 2 * fderiv ℝ (fderiv ℝ H) (shape p) (0, 1) (0, 1)| = |κ| * β := by
      rw [hκ, abs_div, abs_of_pos hβ0, div_mul_cancel₀ _ hβ0.ne']
    rw [hκ', hα, abs_of_pos hβ0]
    have hsκ : (shape p).1 * (|κ| * β) ≤ B * β := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hκB hβ0.le
    have hyz := mul_nonneg (norm_nonneg y) (norm_nonneg z)
    have key : 4 * β + 2 * (|c| * β) + 4 * (shape p).1 * (|κ| * β) ≤ 10 * B ^ 2 * β := by
      nlinarith
    rw [mul_assoc, mul_assoc (10 * B ^ 2 * β)]
    exact mul_le_mul_of_nonneg_right key hyz
  · -- `IsShapeLevelMarginAt.mul_norm_sq_le_re_leviForm`, with `ε / (10 B²) A = ε Hₜ`.
    have e : ε / (10 * B ^ 2) * (10 * B ^ 2 * β) = ε * β := by
      field_simp
    rw [e]
    exact h.mul_norm_sq_le_re_leviForm hH hε hv₁ hv₂

/-- **The margin under a dilation.** For `0 < l`, the margins of `q' ↦ H (l • q')` at `q` are
those of `H` at `l • q`. No regularity of `H` is needed: the dilation multiplies `Hₜ` by `l`, keeps
`c` and multiplies `κ` by `l`, and the constraints at `l • q` are those at `q` after `S ↦ l S`. -/
theorem isShapeLevelMarginAt_comp_const_smul_iff {ε l : ℝ} {H : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hl : 0 < l) :
    IsShapeLevelMarginAt ε (fun q' ↦ H (l • q')) q ↔ IsShapeLevelMarginAt ε H (l • q) := by
  -- One implication, for every `H`, `l` and `q`; the other is this one for `l⁻¹`.
  suffices key : ∀ (H : ℝ × ℝ → ℝ) (l : ℝ) (q : ℝ × ℝ), 0 < l →
      IsShapeLevelMarginAt ε H (l • q) → IsShapeLevelMarginAt ε (fun q' ↦ H (l • q')) q by
    refine ⟨fun h ↦ ?_, key H l q hl⟩
    have h' := key (fun q' ↦ H (l • q')) l⁻¹ (l • q) (inv_pos.2 hl)
    simp only [smul_smul, mul_inv_cancel₀ hl.ne', inv_mul_cancel₀ hl.ne', one_smul] at h'
    exact h' h
  intro H l q hl ⟨hpos, hlevi⟩
  have hD (u : ℝ × ℝ) : fderiv ℝ (fun q' ↦ H (l • q')) q u = l * fderiv ℝ H (l • q) u := by
    rw [fderiv_comp_smul, _root_.smul_apply, smul_eq_mul]
  have hD2 (u w : ℝ × ℝ) : fderiv ℝ (fderiv ℝ (fun q' ↦ H (l • q'))) q u w =
      l ^ 2 * fderiv ℝ (fderiv ℝ H) (l • q) u w := by
    simpa [iteratedFDeriv_two_apply] using
      congr($(TauCeti.iteratedFDeriv_comp_const_smul_apply H l q 2) ![u, w])
  refine ⟨by rw [hD]; exact mul_pos hl hpos, fun a b S ha hb hS hS₁ hS₂ ↦ ?_⟩
  simp only [hD, hD2] at hS₂ ⊢
  generalize fderiv ℝ H (l • q) (1, 0) = α at *
  generalize fderiv ℝ H (l • q) (0, 1) = β at *
  generalize fderiv ℝ (fderiv ℝ H) (l • q) (1, 0) (1, 0) = A at *
  generalize fderiv ℝ (fderiv ℝ H) (l • q) (1, 0) (0, 1) = B at *
  generalize fderiv ℝ (fderiv ℝ H) (l • q) (0, 1) (0, 1) = C at *
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hlevi
  have hc : -(l * α) / (l * β) = -α / β := by rw [← mul_neg, mul_div_mul_left _ _ hl.ne']
  have hκ : (l ^ 2 * A + 2 * (-α / β) * (l ^ 2 * B) + (-α / β) ^ 2 * (l ^ 2 * C)) / (l * β) =
      l * ((A + 2 * (-α / β) * B + (-α / β) ^ 2 * C) / β) := by
    rw [show l ^ 2 * A + 2 * (-α / β) * (l ^ 2 * B) + (-α / β) ^ 2 * (l ^ 2 * C) =
      l * (l * (A + 2 * (-α / β) * B + (-α / β) ^ 2 * C)) by ring,
      mul_div_mul_left _ _ hl.ne', mul_div_assoc]
  rw [hc] at hS₂ ⊢
  rw [hκ]
  have := hlevi a b (l * S) ha hb (by positivity) (by nlinarith) (by
    linarith [show (l * q.2 + (-α / β) ^ 2 * (l * q.1)) * (l * S) =
      l ^ 2 * ((q.2 + (-α / β) ^ 2 * q.1) * S) by ring,
      show l * q.1 * (l * q.2) * (a + b) = l ^ 2 * (q.1 * q.2 * (a + b)) by ring,
      mul_le_mul_of_nonneg_left hS₂ (sq_nonneg l)])
  convert this using 2
  ring

/-- **The margin under a dilation and a positive factor.** For `0 < a`, `0 < l` and `H` `C²`
at `l • q`, the margins of `q' ↦ a H (l • q')` at `q` are those of `H` at `l • q`. -/
theorem isShapeLevelMarginAt_const_mul_comp_const_smul_iff {ε a l : ℝ} {H : ℝ × ℝ → ℝ}
    {q : ℝ × ℝ} (ha : 0 < a) (hl : 0 < l) (hH : ContDiffAt ℝ 2 H (l • q)) :
    IsShapeLevelMarginAt ε (fun q' ↦ a * H (l • q')) q ↔ IsShapeLevelMarginAt ε H (l • q) := by
  have hHl : ContDiffAt ℝ 2 (fun q' ↦ H (l • q')) q :=
    hH.comp q (contDiff_const_smul l).contDiffAt
  have hg : ContDiffAt ℝ 2 (fun x : ℝ ↦ a * x) (H (l • q)) := by fun_prop
  have hg' : 0 < deriv (fun x : ℝ ↦ a * x) (H (l • q)) := by simpa using ha
  exact (isShapeLevelMarginAt_comp_iff (H := fun q' ↦ H (l • q')) hg hHl hg').trans
    (isShapeLevelMarginAt_comp_const_smul_iff hl)

/-- **The slope of a level, read along a curve in it.** Let `γ` be differentiable at `x` with
`γ₁' = (deriv γ x).1 ≠ 0`, let `H` be differentiable at `q = γ x` with `Hₜ ≠ 0`, and let `H ∘ γ`
be constant on `[x, x + δ)` for some `δ > 0`. Then the slope `c = -Hₛ / Hₜ` is `γ₂' / γ₁'`. -/
theorem slope_eq_of_curve {x : ℝ} {γ : ℝ → ℝ × ℝ} {H : ℝ × ℝ → ℝ}
    (hγ : DifferentiableAt ℝ γ x) (hγ₁ : (deriv γ x).1 ≠ 0)
    (hH : DifferentiableAt ℝ H (γ x)) (hβ : fderiv ℝ H (γ x) (0, 1) ≠ 0)
    (hHγ : ∀ᶠ x' in 𝓝[≥] x, H (γ x') = H (γ x)) :
    -fderiv ℝ H (γ x) (1, 0) / fderiv ℝ H (γ x) (0, 1) = (deriv γ x).2 / (deriv γ x).1 := by
  -- Differentiating `H ∘ γ` gives `Hₛ γ₁' + Hₜ γ₂' = 0`.
  have E1 := deriv_eq_zero_of_eventually_nhdsGE (f := H ∘ γ) hHγ
  rw [fderiv_comp_deriv x hH hγ] at E1
  generalize deriv γ x = v at *
  obtain ⟨v₁, v₂⟩ := v
  rw [ContinuousLinearMap.apply_mk_eq_smul_add_smul, smul_eq_mul, smul_eq_mul] at E1
  field_simp
  linear_combination -E1

/-- **The slope and `κ` of a level, read along a curve in it.** Let `γ` be `C²` at `x` with
`γ' = deriv γ x ≠ 0` and `γ'' = iteratedDeriv 2 γ x`, let `H` be `C²` at `q = γ x` with
`Hₜ ≠ 0`, and let `H ∘ γ` be constant on `[x, x + δ)` for some `δ > 0`. Then `γ₁' ≠ 0`, the slope
`c = -Hₛ / Hₜ` is `γ₂' / γ₁'`, and `κ = (Hₛₛ + 2 c Hₛₜ + c² Hₜₜ) / Hₜ` is
`(c γ₁'' - γ₂'') / γ₁' ^ 2`. So both depend only on the curve. -/
theorem slope_curvature_eq_of_curve {x : ℝ} {γ : ℝ → ℝ × ℝ} {H : ℝ × ℝ → ℝ}
    (hγ : ContDiffAt ℝ 2 γ x) (hγ' : deriv γ x ≠ 0) (hH : ContDiffAt ℝ 2 H (γ x))
    (hβ : fderiv ℝ H (γ x) (0, 1) ≠ 0) (hHγ : ∀ᶠ x' in 𝓝[≥] x, H (γ x') = H (γ x)) :
    (deriv γ x).1 ≠ 0 ∧
      -fderiv ℝ H (γ x) (1, 0) / fderiv ℝ H (γ x) (0, 1) = (deriv γ x).2 / (deriv γ x).1 ∧
      (fderiv ℝ (fderiv ℝ H) (γ x) (1, 0) (1, 0) +
          2 * (-fderiv ℝ H (γ x) (1, 0) / fderiv ℝ H (γ x) (0, 1)) *
            fderiv ℝ (fderiv ℝ H) (γ x) (1, 0) (0, 1) +
          (-fderiv ℝ H (γ x) (1, 0) / fderiv ℝ H (γ x) (0, 1)) ^ 2 *
            fderiv ℝ (fderiv ℝ H) (γ x) (0, 1) (0, 1)) / fderiv ℝ H (γ x) (0, 1) =
        ((deriv γ x).2 / (deriv γ x).1 * (iteratedDeriv 2 γ x).1 - (iteratedDeriv 2 γ x).2) /
          (deriv γ x).1 ^ 2 := by
  have hf' : ∀ᶠ x' in 𝓝[≥] x, (H ∘ γ) x' = (H ∘ γ) x := hHγ
  -- Differentiating `H ∘ γ` once gives `DH γ' = 0`, so `γ₁' = 0` would force `Hₜ γ₂' = 0`,
  -- hence `γ' = 0`.
  have hv₁ : (deriv γ x).1 ≠ 0 := by
    intro h0
    have E1 := deriv_eq_zero_of_eventually_nhdsGE hf'
    rw [fderiv_comp_deriv x (hH.differentiableAt two_ne_zero) (hγ.differentiableAt two_ne_zero),
      ← Prod.mk.eta (p := deriv γ x), ContinuousLinearMap.apply_mk_eq_smul_add_smul, h0] at E1
    exact hγ' (Prod.ext h0 (by simpa [hβ] using E1))
  have hc := slope_eq_of_curve (hγ.differentiableAt two_ne_zero) hv₁
    (hH.differentiableAt two_ne_zero) hβ hHγ
  -- Differentiating `H ∘ γ` twice gives `D²H (γ', γ') + Hₛ γ₁'' + Hₜ γ₂'' = 0`.
  have E2 := iteratedDeriv_eq_zero_of_eventually_nhdsGE two_ne_zero hf'
  rw [iteratedDeriv_two_comp hH hγ] at E2
  generalize deriv γ x = v at *
  generalize iteratedDeriv 2 γ x = w at *
  obtain ⟨v₁, v₂⟩ := v
  obtain ⟨w₁, w₂⟩ := w
  rw [ContinuousLinearMap.apply_mk_apply_mk_eq_smul_add_smul_add_smul
      (hH.isSymmSndFDerivAt (by simp) (0, 1) (1, 0)),
    ContinuousLinearMap.apply_mk_eq_smul_add_smul _ w₁] at E2
  simp only [smul_eq_mul] at E2
  generalize fderiv ℝ H (γ x) (1, 0) = α at *
  generalize fderiv ℝ H (γ x) (0, 1) = β at *
  generalize fderiv ℝ (fderiv ℝ H) (γ x) (1, 0) (1, 0) = A at *
  generalize fderiv ℝ (fderiv ℝ H) (γ x) (1, 0) (0, 1) = B at *
  generalize fderiv ℝ (fderiv ℝ H) (γ x) (0, 1) (0, 1) = C at *
  refine ⟨hv₁, hc, ?_⟩
  rw [hc]
  have hα : α = -(v₂ / v₁) * β := by rw [← hc]; field_simp
  rw [hα] at E2
  field_simp
  field_simp at E2
  linear_combination E2

/-- **The margin is read off any curve in the level.** Let `γ` be `C²` at `x` with
`deriv γ x ≠ 0`, and let `H` and `H'` be `C²` at `q = γ x`, with positive `Hₜ` and `H'ₜ`, and
both constant along `γ` on `[x, x + δ)` for some `δ > 0`. Then `H` and `H'` have the same margins
at `q`, since `c` and `κ` are given by `γ` alone (`slope_curvature_eq_of_curve`). The one-sided
hypothesis lets `γ x` lie at the end of a leaf, such as a point on the axis. -/
theorem isShapeLevelMarginAt_iff_of_curve {ε x : ℝ} {γ : ℝ → ℝ × ℝ} {H H' : ℝ × ℝ → ℝ}
    (hγ : ContDiffAt ℝ 2 γ x) (hγ' : deriv γ x ≠ 0) (hH : ContDiffAt ℝ 2 H (γ x))
    (hH' : ContDiffAt ℝ 2 H' (γ x)) (hpos : 0 < fderiv ℝ H (γ x) (0, 1))
    (hpos' : 0 < fderiv ℝ H' (γ x) (0, 1)) (hHγ : ∀ᶠ x' in 𝓝[≥] x, H (γ x') = H (γ x))
    (hH'γ : ∀ᶠ x' in 𝓝[≥] x, H' (γ x') = H' (γ x)) :
    IsShapeLevelMarginAt ε H (γ x) ↔ IsShapeLevelMarginAt ε H' (γ x) := by
  obtain ⟨-, hc, hκ⟩ := slope_curvature_eq_of_curve hγ hγ' hH hpos.ne' hHγ
  obtain ⟨-, hc', hκ'⟩ := slope_curvature_eq_of_curve hγ hγ' hH' hpos'.ne' hH'γ
  exact isShapeLevelMarginAt_congr (iff_of_true hpos hpos') (fun _ ↦ hc.trans hc'.symm)
    (fun _ ↦ hκ.trans hκ'.symm)

/-- **A margin over `r` is a margin over `R`.** Let `χ` be `C²` at `r`, with `0 < r`, `0 < χ r`
and `0 < χ'(r)`, and let `ρ` satisfy `ρ (χ r') = r'` for `r'` near `r`. Then the
leaf over `r` of `shapeGraph χ` and the leaf over `R` of `shapeGraphOverR ρ` are the same curve
near `(χ r ^ 2, r ^ 2)`, so the two functions have the same margins there
(`isShapeLevelMarginAt_iff_of_curve`). -/
theorem isShapeLevelMarginAt_shapeGraphOverR_iff_shapeGraph {ε r : ℝ} {χ ρ : ℝ → ℝ}
    (hχ : ContDiffAt ℝ 2 χ r) (hr : 0 < r) (hχr : 0 < χ r) (hd : 0 < deriv χ r)
    (hρχ : ∀ᶠ r' in 𝓝 r, ρ (χ r') = r') :
    IsShapeLevelMarginAt ε (shapeGraphOverR ρ) (χ r ^ 2, r ^ 2) ↔
      IsShapeLevelMarginAt ε (shapeGraph χ) (χ r ^ 2, r ^ 2) := by
  have hsr : √(r ^ 2) = r := Real.sqrt_sq hr.le
  have hsχ : √(χ r ^ 2) = χ r := Real.sqrt_sq hχr.le
  have hχd := hχ.differentiableAt two_ne_zero
  -- As a local left inverse of `χ`, whose derivative at `r` is nonzero, `ρ` is `C²` at `χ r`.
  have hρ : ContDiffAt ℝ 2 ρ (χ r) :=
    hχ.to_local_left_inverse (hχd.hasDerivAt.hasFDerivAt_equiv hd.ne') two_ne_zero hρχ
  -- Both functions vanish along the curve `γ r' = (χ r' ^ 2, r' ^ 2)` near `r`.
  set γ : ℝ → ℝ × ℝ := fun r' ↦ (χ r' ^ 2, r' ^ 2) with hγdef
  have hγ : ContDiffAt ℝ 2 γ r := (hχ.pow 2).prodMk (contDiffAt_id.pow 2)
  have hγ' : deriv γ r ≠ 0 := by
    rw [((hχd.hasDerivAt.fun_pow 2).prodMk (hasDerivAt_pow 2 r)).deriv]
    intro h
    have := congrArg Prod.snd h
    norm_num at this
    exact hr.ne' this
  have hnear : ∀ᶠ r' in 𝓝 r, 0 < r' ∧ 0 < χ r' :=
    (lt_mem_nhds hr).and (hχ.continuousAt.eventually (lt_mem_nhds hχr))
  have hρ' : ContDiffAt ℝ 2 ρ (√(χ r ^ 2)) := by rwa [hsχ]
  refine isShapeLevelMarginAt_iff_of_curve (γ := γ) hγ hγ'
    (contDiffAt_shapeGraphOverR hρ' (by positivity) (by positivity))
    (contDiffAt_shapeGraph (by rwa [hsr]) (by positivity) (by positivity)) ?_ ?_ ?_ ?_
  · rw [fderiv_shapeGraphOverR_apply (hρ'.differentiableAt two_ne_zero) (by positivity)
      (by positivity), hsr]
    simp only [neg_zero, zero_mul, zero_div, zero_add]
    positivity
  · rw [fderiv_shapeGraph_apply (by rwa [hsr]) (by positivity) (by positivity), hsr]
    simp only [neg_zero, zero_div, zero_add, one_mul]
    positivity
  · have hzero : ∀ᶠ r' in 𝓝 r, shapeGraphOverR ρ (γ r') = 0 := by
      filter_upwards [hnear, hρχ] with r' ⟨hr', hχr'⟩ h
      simpa [hγdef, h] using shapeGraphOverR_sq_sq (ρ := ρ) hχr'.le (by rw [h]; exact hr'.le)
    filter_upwards [nhdsWithin_le_nhds hzero] with r' h
    rw [h, hzero.self_of_nhds]
  · filter_upwards [nhdsWithin_le_nhds hnear] with r' ⟨hr', hχr'⟩
    rw [shapeGraph_sq_sq hχr'.le hr'.le, shapeGraph_sq_sq hχr.le hr.le]

/-- **The slope and `κ` of a leaf written as a graph.** Let the leaf of `H` through `q` be the
graph `t = T s'` near `s = q.1`: `T` is `C²` at `s`, `T s = q.2` and `H (s', T s') = H q` near
`s`, and let `H` be `C²` at `q` with `Hₜ ≠ 0`. Then the slope `c = -Hₛ / Hₜ` is `T'(s)` and
`κ = (Hₛₛ + 2 c Hₛₜ + c² Hₜₜ) / Hₜ` is `-T''(s)`. -/
theorem slope_curvature_eq_of_graph {H : ℝ × ℝ → ℝ} {T : ℝ → ℝ} {q : ℝ × ℝ}
    (hH : ContDiffAt ℝ 2 H q) (hβ : fderiv ℝ H q (0, 1) ≠ 0) (hT : ContDiffAt ℝ 2 T q.1)
    (hTq : T q.1 = q.2) (hlev : ∀ᶠ x in 𝓝 q.1, H (x, T x) = H q) :
    -fderiv ℝ H q (1, 0) / fderiv ℝ H q (0, 1) = deriv T q.1 ∧
      (fderiv ℝ (fderiv ℝ H) q (1, 0) (1, 0) +
          2 * (-fderiv ℝ H q (1, 0) / fderiv ℝ H q (0, 1)) *
            fderiv ℝ (fderiv ℝ H) q (1, 0) (0, 1) +
          (-fderiv ℝ H q (1, 0) / fderiv ℝ H q (0, 1)) ^ 2 *
            fderiv ℝ (fderiv ℝ H) q (0, 1) (0, 1)) / fderiv ℝ H q (0, 1) =
        -iteratedDeriv 2 T q.1 := by
  -- The graph is the curve `γ x = (x, T x)`, with `γ' = (1, T')` near `q.1` and
  -- `γ'' = (0, T'')` at `q.1`; `slope_curvature_eq_of_curve` reads `c` and `κ` off it.
  set γ : ℝ → ℝ × ℝ := fun x ↦ (x, T x)
  have hγs : γ q.1 = q := by simp [γ, hTq]
  have hγ : ContDiffAt ℝ 2 γ q.1 := contDiffAt_id.prodMk hT
  have hdγ : deriv γ =ᶠ[𝓝 q.1] fun x ↦ ((1 : ℝ), deriv T x) := by
    filter_upwards [hT.eventually (by simp)] with x hx
    exact ((hasDerivAt_id x).prodMk ((hx.differentiableAt two_ne_zero).hasDerivAt)).deriv
  have hTT : HasDerivAt (deriv T) (iteratedDeriv 2 T q.1) q.1 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((hT.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hd2γ : iteratedDeriv 2 γ q.1 = ((0 : ℝ), iteratedDeriv 2 T q.1) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdγ.deriv_eq]
    exact ((hasDerivAt_const q.1 (1 : ℝ)).prodMk hTT).deriv
  have hdγs : deriv γ q.1 = (1, deriv T q.1) := hdγ.self_of_nhds
  have hlev' : ∀ᶠ x in 𝓝[≥] q.1, H (γ x) = H (γ q.1) := by
    rw [hγs]
    exact hlev.filter_mono nhdsWithin_le_nhds
  obtain ⟨-, hc, hκ⟩ := slope_curvature_eq_of_curve hγ (by simp [hdγs]) (hγs ▸ hH)
    (hγs ▸ hβ) hlev'
  rw [hγs, hdγs] at hc
  rw [hγs, hdγs, hd2γ] at hκ
  dsimp only at hc hκ
  simp only [div_one, mul_zero, zero_sub, one_pow] at hc hκ
  exact ⟨hc, hκ⟩

/-- For a leaf of `H` through `q` written as the graph `t = T s'`, the margin at `q` depends
only on `q`, `T' = T'(q.1)` and `T'' = T''(q.1)`: it is the condition of the predicate with
`c = T'` and `κ = -T''`. -/
theorem isShapeLevelMarginAt_iff_forall_of_graph {ε : ℝ} {H : ℝ × ℝ → ℝ} {T : ℝ → ℝ}
    {q : ℝ × ℝ} (hH : ContDiffAt ℝ 2 H q) (hpos : 0 < fderiv ℝ H q (0, 1))
    (hT : ContDiffAt ℝ 2 T q.1) (hTq : T q.1 = q.2) (hlev : ∀ᶠ x in 𝓝 q.1, H (x, T x) = H q) :
    IsShapeLevelMarginAt ε H q ↔ ∀ a b S : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ S → S ≤ q.1 * a →
      (q.2 + deriv T q.1 ^ 2 * q.1) * S ≤ q.1 * q.2 * (a + b) →
      ε * (a + b) ≤ (1 - deriv T q.1) * a / 2 + b + -iteratedDeriv 2 T q.1 * S := by
  obtain ⟨hc, hκ⟩ := slope_curvature_eq_of_graph hH hpos.ne' hT hTq hlev
  constructor
  · intro h
    have h' := h.levi
    rwa [hκ, hc] at h'
  · intro h
    refine ⟨hpos, ?_⟩
    rw [hκ, hc]
    exact h

/-- **The margin condition for a slope and a curvature.** For `0 ≤ s` and `0 < t`, the
condition of `IsShapeLevelMarginAt` at `(s, t)` with slope `c = d` and `κ = -e`, that
`ε (a + b) ≤ (1 - d) a / 2 + b - e S` for all `a, b, S ≥ 0` with `S ≤ s a` and
`(t + d² s) S ≤ s t (a + b)`, holds if and only if `ε ≤ 1`, `d ≤ 1 - 2 ε`,
`2 ε (t + s d²) ≤ t (1 - d - 2 s e) + s d² (1 - d)` and
`2 ε (t + s d²) ≤ t (1 - d - 2 s e) + 2 s d²`.

The condition is affine in `(a, b)` on each of the two cones where one of the bounds on `S` is
the smaller, so it is enough to check it on their edges `a = 0`, `b = 0` and `t b = s d² a`. -/
theorem forall_shapeLevelMargin_iff {ε s t d e : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    (∀ a b S : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ S → S ≤ s * a → (t + d ^ 2 * s) * S ≤ s * t * (a + b) →
      ε * (a + b) ≤ (1 - d) * a / 2 + b + -e * S) ↔
      ε ≤ 1 ∧ d ≤ 1 - 2 * ε ∧
      2 * ε * (t + s * d ^ 2) ≤ t * (1 - d - 2 * s * e) + s * d ^ 2 * (1 - d) ∧
      2 * ε * (t + s * d ^ 2) ≤ t * (1 - d - 2 * s * e) + 2 * s * d ^ 2 := by
  have hsd : 0 ≤ s * d ^ 2 := by positivity
  constructor
  · intro h
    have k₁ := h 0 1 0 le_rfl zero_le_one le_rfl (by simp)
      (by simpa using mul_nonneg hs ht.le)
    have k₂ := h 1 0 0 zero_le_one le_rfl le_rfl (by simpa using hs)
      (by simpa using mul_nonneg hs ht.le)
    have k₃ := h (t + s * d ^ 2) 0 (s * t) (by positivity) le_rfl (by positivity)
      (by nlinarith) (by nlinarith)
    have k₄ := h t (s * d ^ 2) (s * t) ht.le hsd (by positivity) (by nlinarith)
      (by nlinarith)
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩ a b S ha hb hS hSa hSb
    rcases le_or_gt e 0 with he | he
    · nlinarith [mul_nonneg (sub_nonneg.2 h₁) hb, mul_nonneg (neg_nonneg.2 he) hS,
        mul_nonneg (show 0 ≤ 1 - d - 2 * ε by linarith) ha]
    rcases le_or_gt (s * d ^ 2 * a) (t * b) with hab | hab
    · -- The bound `S ≤ s a` is the binding one.
      have key : t * (ε * (a + b)) ≤ t * ((1 - d) * a / 2 + b + -e * S) := by
        nlinarith [mul_nonneg ha (show 0 ≤ t * (1 - d - 2 * s * e) + 2 * s * d ^ 2 -
            2 * ε * (t + s * d ^ 2) by linarith),
          mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 h₁),
          mul_le_mul_of_nonneg_left hSa (mul_nonneg ht.le he.le)]
      exact le_of_mul_le_mul_left key ht
    · -- The bound `(t + d² s) S ≤ s t (a + b)` is the binding one.
      have hP : 0 < t + d ^ 2 * s := by positivity
      have hsd' : 0 < s * d ^ 2 := by
        by_contra! h
        rw [le_antisymm h hsd, zero_mul] at hab
        nlinarith [mul_nonneg ht.le hb]
      have hY : 0 ≤ (t + d ^ 2 * s) * ((1 - d) * a / 2 + b - ε * (a + b)) -
          e * (s * t * (a + b)) := by
        have hA : 0 ≤ t * (1 - d - 2 * s * e) + s * d ^ 2 * (1 - d) -
            2 * ε * (t + s * d ^ 2) := by linarith
        have hC : 0 ≤ t * (1 - d - 2 * s * e) + 2 * s * d ^ 2 -
            2 * ε * (t + s * d ^ 2) := by linarith
        have := add_nonneg (mul_nonneg hA (sub_nonneg.2 hab.le))
          (mul_nonneg (mul_nonneg hb hP.le) hC)
        refine nonneg_of_mul_nonneg_right (a := s * d ^ 2) ?_ hsd'
        nlinarith
      have key : (t + d ^ 2 * s) * (ε * (a + b)) ≤
          (t + d ^ 2 * s) * ((1 - d) * a / 2 + b + -e * S) := by
        nlinarith [mul_le_mul_of_nonneg_left hSb he.le]
      exact le_of_mul_le_mul_left key hP

/-- **The margin of a leaf written as a graph.** Let the leaf of `H` through `q = (s, t)` be the
graph `t = T s'` near `s`: `T` is `C²` at `s`, `T s = t` and `H (s', T s') = H q` near `s`. Let
`H` be `C²` at `q` with `0 < Hₜ`, and let `0 ≤ s` and `0 < t`. Then, with `T'` and `T''` the
derivatives of `T` at `s`, `H` has the margin `ε` at `q` if and only if `ε ≤ 1`,
`T' ≤ 1 - 2 ε`, `2 ε (t + s T'²) ≤ t (1 - T' - 2 s T'') + s T'² (1 - T')` and
`2 ε (t + s T'²) ≤ t (1 - T' - 2 s T'') + 2 s T'²`. These are the inequalities of
`isConvexShapeOverRAt_sqrt_comp_sq_iff` with a margin.

Neither `0 ≤ s` nor `0 < t` can be dropped. For `s < 0` and `0 < t` the bounds on `S` force
`a = b = S = 0`, so every `ε` is a margin, while the right side still asks `T' ≤ 1 - 2 ε`. At
`t = 0`, `T' = 0` the bound `(t + T'² s) S ≤ s t (a + b)` is vacuous, so the margin asks
`s T'' ≤ 1 / 2 - ε` as well, which the four inequalities do not. -/
theorem isShapeLevelMarginAt_iff_of_graph {ε : ℝ} {H : ℝ × ℝ → ℝ} {T : ℝ → ℝ} {q : ℝ × ℝ}
    (hH : ContDiffAt ℝ 2 H q) (hpos : 0 < fderiv ℝ H q (0, 1)) (hT : ContDiffAt ℝ 2 T q.1)
    (hTq : T q.1 = q.2) (hlev : ∀ᶠ x in 𝓝 q.1, H (x, T x) = H q) (hs : 0 ≤ q.1)
    (ht : 0 < q.2) :
    IsShapeLevelMarginAt ε H q ↔ ε ≤ 1 ∧ deriv T q.1 ≤ 1 - 2 * ε ∧
      2 * ε * (q.2 + q.1 * deriv T q.1 ^ 2) ≤
        q.2 * (1 - deriv T q.1 - 2 * q.1 * iteratedDeriv 2 T q.1) +
          q.1 * deriv T q.1 ^ 2 * (1 - deriv T q.1) ∧
      2 * ε * (q.2 + q.1 * deriv T q.1 ^ 2) ≤
        q.2 * (1 - deriv T q.1 - 2 * q.1 * iteratedDeriv 2 T q.1) +
          2 * q.1 * deriv T q.1 ^ 2 := by
  rw [isShapeLevelMarginAt_iff_forall_of_graph hH hpos hT hTq hlev]
  exact forall_shapeLevelMargin_iff hs ht

/-- **A sufficient condition for the margin of a leaf written as a graph.** Let the leaf of `H`
through `q = (s, t)` be the graph `t = T s'` near `s`, as in
`isShapeLevelMarginAt_iff_of_graph`, with `H` `C²` at `q` and `0 < Hₜ`. If `ε ≤ 1` and
`T' + 2 s max T'' 0 ≤ 1 - 2 ε`, with `T'`, `T''` the derivatives of `T` at `s`, then `H` has
the margin `ε` at `q`. This is the margin form of `isConvexShapeOverRAt_sqrt_comp_sq`; it uses
only the bound `S ≤ s a`, and needs no sign of `s` or `t`. -/
theorem isShapeLevelMarginAt_of_graph {ε : ℝ} {H : ℝ × ℝ → ℝ} {T : ℝ → ℝ} {q : ℝ × ℝ}
    (hH : ContDiffAt ℝ 2 H q) (hpos : 0 < fderiv ℝ H q (0, 1)) (hT : ContDiffAt ℝ 2 T q.1)
    (hTq : T q.1 = q.2) (hlev : ∀ᶠ x in 𝓝 q.1, H (x, T x) = H q) (hε : ε ≤ 1)
    (h : deriv T q.1 + 2 * q.1 * max (iteratedDeriv 2 T q.1) 0 ≤ 1 - 2 * ε) :
    IsShapeLevelMarginAt ε H q := by
  rw [isShapeLevelMarginAt_iff_forall_of_graph hH hpos hT hTq hlev]
  intro a b S ha hb hS hSa _
  have hm := le_max_left (iteratedDeriv 2 T q.1) 0
  have hm₀ := le_max_right (iteratedDeriv 2 T q.1) 0
  have h₁ : -iteratedDeriv 2 T q.1 * S ≥ -max (iteratedDeriv 2 T q.1) 0 * (q.1 * a) := by
    nlinarith [mul_le_mul_of_nonneg_left hSa hm₀]
  nlinarith [mul_nonneg (sub_nonneg.2 hε) hb, mul_nonneg ha (show 0 ≤ 1 - 2 * ε -
    deriv T q.1 - 2 * q.1 * max (iteratedDeriv 2 T q.1) 0 by linarith)]

/-- **The slope and `κ` of the leaf over `r` of a shape.** For `χ` `C²` at `r`, `0 < r` and
`0 < χ r`, write `χ'`, `χ''` for the derivatives of `χ` at `r`. At `q = (χ r ^ 2, r ^ 2)`, the
defining function `shapeGraph χ` has `Hₜ = χ' / (2 r)`, slope `c = -Hₛ / Hₜ = r / (χ r χ')` and
`κ = (Hₛₛ + 2 c Hₛₜ + c² Hₜₜ) / Hₜ = r / (2 χ r³ χ') + (r χ'' - χ') / (2 χ r² χ'³)`. -/
theorem slope_curvature_shapeGraph_sq_sq {r : ℝ} {χ : ℝ → ℝ} (hχ : ContDiffAt ℝ 2 χ r)
    (hr : 0 < r) (hχr : 0 < χ r) :
    fderiv ℝ (shapeGraph χ) (χ r ^ 2, r ^ 2) (0, 1) = deriv χ r / (2 * r) ∧
      -fderiv ℝ (shapeGraph χ) (χ r ^ 2, r ^ 2) (1, 0) /
          fderiv ℝ (shapeGraph χ) (χ r ^ 2, r ^ 2) (0, 1) = r / (χ r * deriv χ r) ∧
      (fderiv ℝ (fderiv ℝ (shapeGraph χ)) (χ r ^ 2, r ^ 2) (1, 0) (1, 0) +
          2 * (-fderiv ℝ (shapeGraph χ) (χ r ^ 2, r ^ 2) (1, 0) /
            fderiv ℝ (shapeGraph χ) (χ r ^ 2, r ^ 2) (0, 1)) *
            fderiv ℝ (fderiv ℝ (shapeGraph χ)) (χ r ^ 2, r ^ 2) (1, 0) (0, 1) +
          (-fderiv ℝ (shapeGraph χ) (χ r ^ 2, r ^ 2) (1, 0) /
            fderiv ℝ (shapeGraph χ) (χ r ^ 2, r ^ 2) (0, 1)) ^ 2 *
            fderiv ℝ (fderiv ℝ (shapeGraph χ)) (χ r ^ 2, r ^ 2) (0, 1) (0, 1)) /
          fderiv ℝ (shapeGraph χ) (χ r ^ 2, r ^ 2) (0, 1) =
        r / (2 * χ r ^ 3 * deriv χ r) +
          (r * iteratedDeriv 2 χ r - deriv χ r) / (2 * χ r ^ 2 * deriv χ r ^ 3) := by
  have hs : 0 < χ r ^ 2 := by positivity
  have ht : 0 < r ^ 2 := by positivity
  have hst : √(r ^ 2) = r := Real.sqrt_sq hr.le
  have hχ' : ContDiffAt ℝ 2 χ √(r ^ 2) := by rwa [hst]
  simp only [fderiv_shapeGraph_apply (hχ'.differentiableAt two_ne_zero) hs ht,
    fderiv_fderiv_shapeGraph_apply hχ' hs ht, hst, Real.sqrt_sq hχr.le]
  rcases eq_or_ne (deriv χ r) 0 with hd | hd
  · simp [hd]
  refine ⟨by ring, by field_simp; ring, ?_⟩
  field_simp
  ring

/-- **The margin of a leaf over `r`.** Let `χ` be `C²` at `r`, with `0 < r`, `0 < χ r` and
`0 < χ'`, where `χ'`, `χ''` are the derivatives of `χ` at `r`. Then the defining function
`shapeGraph χ` has the margin `ε` at `(χ r ^ 2, r ^ 2)` if and only if
`2 ε χ' / r ≤ χ' / r - 1 / χ r` and `2 ε (χ'³ + χ') / r ≤ χ'' + χ'³ / r - 1 / χ r`: the two
inequalities of `isConvexShapeAt_iff` with margins relative to `χ' / r` and `(χ'³ + χ') / r`.

The first inequality forces `ε < 1 / 2`. No sign of `ε` is assumed. -/
theorem isShapeLevelMarginAt_shapeGraph_iff {ε r : ℝ} {χ : ℝ → ℝ} (hχ : ContDiffAt ℝ 2 χ r)
    (hr : 0 < r) (hχr : 0 < χ r) (hd : 0 < deriv χ r) :
    IsShapeLevelMarginAt ε (shapeGraph χ) (χ r ^ 2, r ^ 2) ↔
      2 * ε * deriv χ r / r ≤ deriv χ r / r - 1 / χ r ∧
      2 * ε * (deriv χ r ^ 3 + deriv χ r) / r ≤
        iteratedDeriv 2 χ r + deriv χ r ^ 3 / r - 1 / χ r := by
  obtain ⟨hβ, hc, hκ⟩ := slope_curvature_shapeGraph_sq_sq hχ hr hχr
  have hpos : 0 < fderiv ℝ (shapeGraph χ) (χ r ^ 2, r ^ 2) (0, 1) := by rw [hβ]; positivity
  -- Write `κ` as `-(-κ)`, so that the condition is that of `forall_shapeLevelMargin_iff` with
  -- `e = -κ`.
  replace hκ := hκ.trans (neg_neg _).symm
  rw [show IsShapeLevelMarginAt ε (shapeGraph χ) (χ r ^ 2, r ^ 2) ↔ _ from
    ⟨fun h ↦ h.levi, fun h ↦ ⟨hpos, h⟩⟩, hκ, hc]
  refine (forall_shapeLevelMargin_iff (by positivity) (by positivity)).trans ?_
  generalize χ r = X at hχr ⊢
  generalize deriv χ r = d at hd ⊢
  generalize iteratedDeriv 2 χ r = e
  -- The second and third inequalities of the leaf form are positive multiples of the two
  -- inequalities in `χ`; the first and the fourth follow from them.
  have key {P Q P' Q' k : ℝ} (hk : 0 < k) (h : Q' - P' = k * (Q - P)) : P ≤ Q ↔ P' ≤ Q' := by
    rw [← sub_nonneg, ← sub_nonneg (a := Q'), h, mul_nonneg_iff_of_pos_left hk]
  have logic {p a₁ a₂ a₃ b₁ b₂ : Prop} (h₁ : a₁ → p) (h₃ : a₂ → a₃) (e₁ : a₁ ↔ b₁)
      (e₂ : a₂ ↔ b₂) : p ∧ a₁ ∧ a₂ ∧ a₃ ↔ b₁ ∧ b₂ := by
    tauto
  have hD : 0 < r / (X * d) := by positivity
  refine logic (fun h ↦ by linarith) (fun h ↦ h.trans ?_)
    (key (k := d / r) (by positivity) (by field_simp; ring))
    (key (k := d ^ 3 / r ^ 3) (by positivity) (by field_simp; ring))
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg X) (sq_nonneg (r / (X * d)))) hD.le]
/-- **The margin of a leaf over `R`.** Let `ρ` be `C²` at `R`, with `0 < R` and `0 < ρ R`, and
write `ρ'`, `ρ''` for its derivatives at `R`. Then `shapeGraphOverR ρ`, whose leaf through
`(R ^ 2, ρ R ^ 2)` is the curve `r = ρ (R)`, has the margin `ε` there if and only if `ε ≤ 1`,
`2 ε / ρ R ≤ 1 / ρ R - ρ' / R`, `2 ε (1 + ρ'²) / ρ R ≤ 1 / ρ R - ρ'³ / R - ρ''` and
`2 ε (1 + ρ'²) / ρ R ≤ (1 + ρ'²) / ρ R - ρ''`: the three inequalities of
`isConvexShapeOverRAt_iff`, with margins.

The condition `ε ≤ 1` is not implied by the other three when `ρ' < 0`. -/
theorem isShapeLevelMarginAt_shapeGraphOverR_iff {ε : ℝ} {ρ : ℝ → ℝ} {R : ℝ}
    (hρ : ContDiffAt ℝ 2 ρ R) (hR : 0 < R) (hr : 0 < ρ R) :
    IsShapeLevelMarginAt ε (shapeGraphOverR ρ) (R ^ 2, ρ R ^ 2) ↔ ε ≤ 1 ∧
      2 * ε / ρ R ≤ 1 / ρ R - deriv ρ R / R ∧
      2 * ε * (1 + deriv ρ R ^ 2) / ρ R ≤
        1 / ρ R - deriv ρ R ^ 3 / R - iteratedDeriv 2 ρ R ∧
      2 * ε * (1 + deriv ρ R ^ 2) / ρ R ≤ (1 + deriv ρ R ^ 2) / ρ R - iteratedDeriv 2 ρ R := by
  have hR2 : 0 < R ^ 2 := by positivity
  have hsR : √(R ^ 2) = R := Real.sqrt_sq hR.le
  have hρ' : ContDiffAt ℝ 2 ρ (√(R ^ 2)) := by rwa [hsR]
  -- The leaf is the graph `t = T s` of `T = (ρ ∘ √·) ^ 2`, with `T' = ρ ρ' / R` and
  -- `T'' = (2 ρ'² + 2 ρ ρ'') / (4 R²) - 2 ρ ρ' / (4 R³)` at `s = R²`.
  have hsq : ContDiffAt ℝ 2 (fun y : ℝ ↦ y ^ 2) (ρ R) := (contDiff_id.pow 2).contDiffAt
  have hg : ContDiffAt ℝ 2 ((fun y : ℝ ↦ y ^ 2) ∘ ρ) R := hsq.comp R hρ
  have hdg : deriv ((fun y : ℝ ↦ y ^ 2) ∘ ρ) R = 2 * ρ R * deriv ρ R := by
    rw [deriv_comp R (by fun_prop) (hρ.differentiableAt two_ne_zero)]
    simp
  have hd2g : iteratedDeriv 2 ((fun y : ℝ ↦ y ^ 2) ∘ ρ) R =
      2 * deriv ρ R ^ 2 + 2 * ρ R * iteratedDeriv 2 ρ R := by
    rw [iteratedDeriv_comp_two hsq hρ]
    simp [iteratedDeriv_succ]
  have hg' : ContDiffAt ℝ 2 ((fun y : ℝ ↦ y ^ 2) ∘ ρ) (√(R ^ 2)) := by rwa [hsR]
  set T : ℝ → ℝ := ((fun y : ℝ ↦ y ^ 2) ∘ ρ) ∘ fun s ↦ √s with hTdef
  have hT : ContDiffAt ℝ 2 T (R ^ 2) := hg'.comp (R ^ 2) (Real.contDiffAt_sqrt hR2.ne')
  have hTq : T (R ^ 2) = ρ R ^ 2 := by simp [T, hsR]
  have hdT : deriv T (R ^ 2) = ρ R * deriv ρ R / R := by
    rw [hTdef, deriv_comp _ (hg'.differentiableAt two_ne_zero)
      (Real.hasDerivAt_sqrt hR2.ne').differentiableAt, hsR, hdg,
      (Real.hasDerivAt_sqrt hR2.ne').deriv, hsR]
    field_simp
  have hd2T : iteratedDeriv 2 T (R ^ 2) =
      (2 * deriv ρ R ^ 2 + 2 * ρ R * iteratedDeriv 2 ρ R) / (4 * R ^ 2) -
        2 * ρ R * deriv ρ R / (4 * R ^ 2 * R) := by
    rw [hTdef, Real.iteratedDeriv_two_comp_sqrt hg' hR2, hsR, hdg, hd2g]
  have hpos : 0 < fderiv ℝ (shapeGraphOverR ρ) (R ^ 2, ρ R ^ 2) (0, 1) := by
    rw [fderiv_shapeGraphOverR_apply (hρ'.differentiableAt two_ne_zero) hR2 (by positivity),
      Real.sqrt_sq hr.le]
    simpa using hr
  have hlev : ∀ᶠ x in 𝓝 (R ^ 2, ρ R ^ 2).1,
      shapeGraphOverR ρ (x, T x) = shapeGraphOverR ρ (R ^ 2, ρ R ^ 2) := by
    have hc : ContinuousAt (ρ ∘ fun s ↦ √s) (R ^ 2) :=
      hρ'.continuousAt.comp Real.continuous_sqrt.continuousAt
    filter_upwards [hc.eventually (lt_mem_nhds (by simpa [hsR] using hr))] with x hx
    rw [shapeGraphOverR_sq_sq hR.le hr.le, shapeGraphOverR_def]
    simp only [T, Function.comp_apply] at hx ⊢
    rw [Real.sqrt_sq hx.le, sub_self]
  rw [isShapeLevelMarginAt_iff_of_graph
    (contDiffAt_shapeGraphOverR hρ' hR2 (by positivity)) hpos hT hTq hlev hR2.le
    (by positivity : (0 : ℝ) < ρ R ^ 2)]
  dsimp only
  rw [hdT, hd2T]
  generalize deriv ρ R = d
  generalize iteratedDeriv 2 ρ R = e
  generalize ρ R = r at hr
  have hr3 : 0 < r ^ 3 := by positivity
  have k₂ : r * d / R ≤ 1 - 2 * ε ↔ 2 * ε / r ≤ 1 / r - d / R := by
    rw [← sub_nonneg, ← sub_nonneg (b := 2 * ε / r),
      show 1 - 2 * ε - r * d / R = r * (1 / r - d / R - 2 * ε / r) by field_simp; ring]
    exact mul_nonneg_iff_of_pos_left hr
  have k₃ : 2 * ε * (r ^ 2 + R ^ 2 * (r * d / R) ^ 2) ≤
      r ^ 2 * (1 - r * d / R - 2 * R ^ 2 * ((2 * d ^ 2 + 2 * r * e) / (4 * R ^ 2) -
        2 * r * d / (4 * R ^ 2 * R))) + R ^ 2 * (r * d / R) ^ 2 * (1 - r * d / R) ↔
      2 * ε * (1 + d ^ 2) / r ≤ 1 / r - d ^ 3 / R - e := by
    rw [← sub_nonneg, ← sub_nonneg (b := 2 * ε * (1 + d ^ 2) / r)]
    refine (iff_of_eq (congrArg (0 ≤ ·) ?_)).trans (mul_nonneg_iff_of_pos_left hr3)
    field_simp
    ring
  have k₄ : 2 * ε * (r ^ 2 + R ^ 2 * (r * d / R) ^ 2) ≤
      r ^ 2 * (1 - r * d / R - 2 * R ^ 2 * ((2 * d ^ 2 + 2 * r * e) / (4 * R ^ 2) -
        2 * r * d / (4 * R ^ 2 * R))) + 2 * R ^ 2 * (r * d / R) ^ 2 ↔
      2 * ε * (1 + d ^ 2) / r ≤ (1 + d ^ 2) / r - e := by
    rw [← sub_nonneg, ← sub_nonneg (b := 2 * ε * (1 + d ^ 2) / r)]
    refine (iff_of_eq (congrArg (0 ≤ ·) ?_)).trans (mul_nonneg_iff_of_pos_left hr3)
    field_simp
    ring
  rw [k₂, k₃, k₄]

/-- **The product `√s |c| + √t` along a leaf over `r`.** Let the leaf of `H` through
`q = (χ r ^ 2, r ^ 2)` be the curve `R = χ (r)`: `H (χ r' ^ 2, r' ^ 2) = H q` for `r'` near `r`.
If `H` is differentiable at `q` with `Hₜ ≠ 0`, `χ` is differentiable at `r`, `0 < r`,
`0 < χ r` and `0 < χ' r`, then the slope `c = -Hₛ / Hₜ` is `r / (χ r χ' r)`, so
`√q.1 |c| + √q.2 = r (1 + 1 / χ' r)`. -/
theorem sqrt_mul_abs_div_add_sqrt_eq_mul_one_add_one_div_deriv {H : ℝ × ℝ → ℝ} {χ : ℝ → ℝ}
    {r : ℝ} (hH : DifferentiableAt ℝ H (χ r ^ 2, r ^ 2))
    (hβ : fderiv ℝ H (χ r ^ 2, r ^ 2) (0, 1) ≠ 0)
    (hlev : ∀ᶠ r' in 𝓝 r, H (χ r' ^ 2, r' ^ 2) = H (χ r ^ 2, r ^ 2))
    (hχ : DifferentiableAt ℝ χ r) (hr : 0 < r) (hχr : 0 < χ r) (hχ' : 0 < deriv χ r) :
    √(χ r ^ 2) * |-fderiv ℝ H (χ r ^ 2, r ^ 2) (1, 0) / fderiv ℝ H (χ r ^ 2, r ^ 2) (0, 1)| +
      √(r ^ 2) = r * (1 + 1 / deriv χ r) := by
  -- The leaf is the curve `γ r' = (χ r' ^ 2, r' ^ 2)`, with `γ' = (2 χ χ', 2 r)`.
  set γ : ℝ → ℝ × ℝ := fun r' ↦ (χ r' ^ 2, r' ^ 2)
  have hγ : HasDerivAt γ (2 * χ r * deriv χ r, 2 * r) r := by
    simpa using (hχ.hasDerivAt.pow 2).prodMk ((hasDerivAt_id r).pow 2)
  have hc : -fderiv ℝ H (χ r ^ 2, r ^ 2) (1, 0) / fderiv ℝ H (χ r ^ 2, r ^ 2) (0, 1) =
      r / (χ r * deriv χ r) := by
    have h := slope_eq_of_curve (γ := γ) hγ.differentiableAt
      (by rw [hγ.deriv]; positivity) hH hβ (hlev.filter_mono nhdsWithin_le_nhds)
    rw [h, hγ.deriv]
    field_simp
  rw [hc, Real.sqrt_sq hχr.le, Real.sqrt_sq hr.le, abs_of_pos (by positivity)]
  field_simp
  ring

/-- **The product `√s |c| + √t` along a leaf over `R`.** Let the leaf of `H` through
`q = (R ^ 2, ρ R ^ 2)` be the curve `r = ρ (R)`: `H (R' ^ 2, ρ R' ^ 2) = H q` for `R'` near `R`.
If `H` is differentiable at `q` with `Hₜ ≠ 0`, `ρ` is differentiable at `R`, `0 < R` and
`0 < ρ R`, then the slope `c = -Hₛ / Hₜ` is `ρ R ρ' R / R`, so
`√q.1 |c| + √q.2 = ρ R (1 + |ρ' R|)`. -/
theorem sqrt_mul_abs_div_add_sqrt_eq_mul_one_add_abs_deriv {H : ℝ × ℝ → ℝ} {ρ : ℝ → ℝ}
    {R : ℝ} (hH : DifferentiableAt ℝ H (R ^ 2, ρ R ^ 2))
    (hβ : fderiv ℝ H (R ^ 2, ρ R ^ 2) (0, 1) ≠ 0)
    (hlev : ∀ᶠ R' in 𝓝 R, H (R' ^ 2, ρ R' ^ 2) = H (R ^ 2, ρ R ^ 2))
    (hρ : DifferentiableAt ℝ ρ R) (hR : 0 < R) (hr : 0 < ρ R) :
    √(R ^ 2) * |-fderiv ℝ H (R ^ 2, ρ R ^ 2) (1, 0) / fderiv ℝ H (R ^ 2, ρ R ^ 2) (0, 1)| +
      √(ρ R ^ 2) = ρ R * (1 + |deriv ρ R|) := by
  -- The leaf is the curve `γ R' = (R' ^ 2, ρ R' ^ 2)`, with `γ' = (2 R, 2 ρ ρ')`.
  set γ : ℝ → ℝ × ℝ := fun R' ↦ (R' ^ 2, ρ R' ^ 2)
  have hγ : HasDerivAt γ (2 * R, 2 * ρ R * deriv ρ R) R := by
    simpa using ((hasDerivAt_id R).pow 2).prodMk (hρ.hasDerivAt.pow 2)
  have hc : -fderiv ℝ H (R ^ 2, ρ R ^ 2) (1, 0) / fderiv ℝ H (R ^ 2, ρ R ^ 2) (0, 1) =
      ρ R * deriv ρ R / R := by
    have h := slope_eq_of_curve (γ := γ) hγ.differentiableAt
      (by rw [hγ.deriv]; positivity) hH hβ (hlev.filter_mono nhdsWithin_le_nhds)
    rw [h, hγ.deriv]
    field_simp
  rw [hc, Real.sqrt_sq hR.le, Real.sqrt_sq hr.le, abs_div, abs_mul, abs_of_pos hr,
    abs_of_pos hR]
  field_simp
  ring

end SymplecticGeometry

end
