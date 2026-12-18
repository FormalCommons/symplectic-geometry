/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ConvexShape.Basic

import SymplecticGeometry.Analysis.Calculus.Deriv.MeanValue
import SymplecticGeometry.Analysis.Calculus.Deriv.Rectangle
import SymplecticGeometry.Analysis.Calculus.FDeriv.LineMap
import SymplecticGeometry.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import SymplecticGeometry.Topology.Algebra.Module.Equiv.Prod
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.InverseFunctionTheorem.DomRestrict
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Normed.Operator.Prod

/-!
# The level function of a foliation by `i`-convex shapes

Let `χ : ℝ → ℝ → ℝ` be a family of shapes `R = χ ℓ r`, smooth in `(ℓ, r)` on a product of open
intervals, each `χ ℓ` an `i`-convex shape (`SymplecticGeometry.IsConvexShapeAt`) at each point,
with `∂χ/∂ℓ > 0`. Its leaves `{(s, t) = (χ ℓ r ², r ²)}` in the quadrant of the shape coordinates
`(s, t)` are then disjoint, and this file builds the function that is `-ℓ` on the leaf `ℓ`, and
its form for families of curves `r = ρ ℓ R` over `R`.

* `SymplecticGeometry.IsLeviPosShapeLevelAt φ q`: at every point `p` over `q` of the shape
  map, the Levi form of `φ ∘ shape` is positive on the nonzero complex tangencies of its level
  through `p`. It depends only on the germ of `φ` at `q` within the closed quadrant, where the
  shape map takes its values
  (`SymplecticGeometry.IsLeviPosShapeLevelAt.congr_of_eventuallyEq_nhdsWithin`), so it passes
  from `L` to a blend `z ↦ AffineMap.lineMap (H z) (L z) (w z)` when `H` agrees with `L` there
  (`SymplecticGeometry.IsLeviPosShapeLevelAt.lineMap_of_eventuallyEq_nhdsWithin`). The level
  functions below have this property at the points they control, and so does `g t - s` where
  `1 < g' t + 2 min (g'' t, 0) t` (`SymplecticGeometry.isLeviPosShapeLevelAt_sub_fst`), with its
  differential in `SymplecticGeometry.hasFDerivAt_sub_fst`.
* `SymplecticGeometry.exists_contDiff_shapeLevel`: there is `φ : ℝ × ℝ → ℝ`, equal to `-ℓ` at
  `(χ ℓ r ², r ²)` and smooth there, with `∂φ/∂s < 0` and `∂φ/∂t > 0`, such that the Levi form
  of `φ ∘ shape` is positive on the nonzero complex tangencies of its levels at every point over
  the swept region.
* `SymplecticGeometry.exists_contDiff_shapeLevel_overR`: the same for a smooth family of curves
  `r = ρ ℓ R` satisfying `SymplecticGeometry.IsConvexShapeOverRAt`, with `∂ρ/∂ℓ < 0`: `φ` is
  `-ℓ` at `(R ², ρ ℓ R ²)`, with `∂φ/∂t > 0` and `∂φ/∂s = ρ' / (2 R ∂ρ/∂ℓ)`. Unlike the form
  over `r`, `∂φ/∂s` has the sign of `-ρ'`, which the criterion over `R` leaves free.
* `SymplecticGeometry.exists_contDiff_shapeLevel_overS`: the same for leaves `t = T u s` that are
  graphs over `s`, with `∂T/∂u < 0`: `φ` is `-u` at `(s, T u s)`, with `∂φ/∂t = -1 / ∂T/∂u` and
  `∂φ/∂s = ∂T/∂s / ∂T/∂u`, and the Levi form is positive where `0 < T u s` and
  `T' + 2 s max(T'', 0) < 1`. The map `(u, s) ↦ (s, T u s)` stays a local diffeomorphism at
  `s = 0`, where the leaves over `R = √s` degenerate, so these leaves may reach the axis.
* `SymplecticGeometry.exists_contDiff_shapeLevel_overR_overS`: one `H` for a family of leaves
  `r = ρ u R`, `u ∈ Icc u₀ u₂`, over all `R ≥ 0`, that near the axis are the leaves `t = T u s`
  in the form over `s`: `H` is `-u` on the leaf `u`, and on the leaves `u ∈ Ioo u₀ u₂` it has
  the properties of the two level functions above, with `∂H/∂s ≤ 0` where `ρ'` and `∂T/∂s` are
  nonnegative. Off the leaves `H` is the level function over `s`, on a strip past the axis
  where `∂T/∂u < 0` (`ContDiffOn.exists_pos_forall_deriv_uncurry_neg`). Near a point of a
  leaf, `H` agrees with the level function over `R` for `R > 0`, since the nearby leaves
  sweep a neighbourhood by the intermediate value theorem, and with the one over `s` at `R = 0`,
  since the nearby leaves have labels in `Ioo u₀ u₂`.

All of them take `φ` to be minus the first component of `Function.invFunOn` of the map from the
parameters to the leaves, which is smooth by the inverse function theorem
(`ContDiffAt.invFunOn_of_injOn`) where that map is injective with an invertible differential.
Two further steps are shared.

* `SymplecticGeometry.exists_contDiffAt_familyLevel`, for the first two: the part that needs no
  convexity, only `0 < r`, `0 < χ ℓ r` and `∂χ/∂ℓ > 0`: the value `-ℓ`, the smoothness and the
  differential of `φ`. The map `(ℓ, r) ↦ (χ ℓ r ², r ²)` is injective, with an invertible
  differential, triangular with diagonal `2 χ ∂χ/∂ℓ` and `2 r`. Over `R` it is
  applied to `ℓ ↦ ρ (-ℓ)`, with the two coordinates exchanged.
* `SymplecticGeometry.isLeviPosLevelAt_comp_shape_of_fderiv_eq_smul`: if `dφ = c • dG` with
  `c > 0` at a zero of `G`, and the level of `φ` contains `{G = 0}` nearby, the positivity of the
  Levi form on complex tangencies passes from `G ∘ shape` to `φ ∘ shape`, by
  `SymplecticGeometry.isManifoldLeviPosLevelAt_iff_of_mvfderiv_eq_smul`. It is applied with
  `G = shapeGraph (χ ℓ)` and `c = 1 / ∂χ/∂ℓ`, using
  `SymplecticGeometry.IsConvexShapeAt.isLeviPosLevelAt` and
  `SymplecticGeometry.fderiv_shapeGraph_comp_shape_ne_zero`, and with `G = shapeGraphOverR (ρ ℓ)`
  and `c = -1 / ∂ρ/∂ℓ`, using `SymplecticGeometry.IsConvexShapeOverRAt.isLeviPosLevelAt` and
  `SymplecticGeometry.fderiv_shapeGraphOverR_comp_shape_ne_zero`. The level condition comes from
  `SymplecticGeometry.eventually_eq_of_shapeGraph_eq_zero` and
  `SymplecticGeometry.eventually_eq_of_shapeGraphOverR_eq_zero`. Over `s` it is applied with
  `G = t - T u s` and `c = -1 / ∂T/∂u`, using
  `SymplecticGeometry.isStrictlyPlurisubharmonicAt_shape_snd_sub` and
  `SymplecticGeometry.fderiv_comp_shape_ne_zero`.

For the leaves of `SymplecticGeometry.exists_contDiff_shapeLevel_overR_overS`, the label of the
leaf through a point is found by `SymplecticGeometry.existsUnique_cylinderLeaf_sq_eq`: at each
`s ≥ 0`, a height `t` between the squared leaves `ρ w √s ^ 2` and `ρ v √s ^ 2` of labels
`v ≤ w` is `ρ u √s ^ 2` for exactly one `u ∈ Icc v w`. At `s = 0` the continuity and strict
antitonicity in `u` come from `T`, through `ρ u 0 ^ 2 = T u 0`
(`SymplecticGeometry.continuousOn_cylinderLeaf_sq`,
`SymplecticGeometry.strictAntiOn_cylinderLeaf_sq`).
`SymplecticGeometry.strictAntiOn_cylinderLeaf_sq_of_deriv_neg` and
`SymplecticGeometry.existsUnique_cylinderLeaf_sq_eq_of_deriv_neg` state both for positive
leaves with `∂ρ/∂u < 0` off the axis, `ρ u 0 ^ 2 = T u 0` and `∂T/∂u < 0`: the signs of the
derivatives give the continuity and the strict antitonicity.
`SymplecticGeometry.cylinderLeaf_pos_and_deriv_neg_of_overR_overS` derives these four
hypotheses from those of `SymplecticGeometry.exists_contDiff_shapeLevel_overR_overS`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Proposition 3.25 (the function of a foliation), Corollary 4.29 for the curves over `R`, and
  §4.5 for the leaves over `s` near the axis.
-/

public section

noncomputable section

namespace SymplecticGeometry

open Set Filter Topology Complex TauCeti
open scoped ContDiff Manifold

/-! ### Levi positivity of the levels over a point of the shape coordinates -/

/-- The Levi form of `φ ∘ shape` is positive on the complex tangencies of its levels over `q`:
at every `p ∈ ℂᵏ × ℂᵐ` with `shape p = q`, for all `k` and `m`, the Levi form of `φ ∘ shape` at
`p` is positive on the complex tangencies of the level of `φ ∘ shape` through `p`. -/
def IsLeviPosShapeLevelAt (φ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : Prop :=
  ∀ {k m : ℕ} (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)),
    shape p = q → IsLeviPosLevelAt (φ ∘ shape) p

theorem isLeviPosShapeLevelAt_iff {φ : ℝ × ℝ → ℝ} {q : ℝ × ℝ} :
    IsLeviPosShapeLevelAt φ q ↔
      ∀ {k m : ℕ} (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)),
        shape p = q → IsLeviPosLevelAt (φ ∘ shape) p :=
  Iff.rfl

/-- Levi positivity of the levels over `q` passes to a function that agrees with `φ` near `q`
on the closed quadrant `Ici 0 ×ˢ Ici 0`, where the shape coordinates take their values. -/
theorem IsLeviPosShapeLevelAt.congr_of_eventuallyEq_nhdsWithin {H φ : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hφ : IsLeviPosShapeLevelAt φ q) (h : H =ᶠ[𝓝[Ici 0 ×ˢ Ici 0] q] φ) :
    IsLeviPosShapeLevelAt H q := by
  rw [isLeviPosShapeLevelAt_iff] at hφ ⊢
  rintro k m p rfl
  exact (hφ p rfl).congr_of_eventuallyEq ((tendsto_shape_nhdsWithin p).eventually h)

/-- Levi positivity of the levels over `q` passes to a function that agrees with `φ` near `q`. -/
theorem IsLeviPosShapeLevelAt.congr_of_eventuallyEq {H φ : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hφ : IsLeviPosShapeLevelAt φ q) (h : H =ᶠ[𝓝 q] φ) : IsLeviPosShapeLevelAt H q :=
  hφ.congr_of_eventuallyEq_nhdsWithin (h.filter_mono nhdsWithin_le_nhds)

/-- If `H` agrees with `L` near `q` on the closed quadrant, Levi positivity of the levels over
`q` passes from `L` to any blend `z ↦ lineMap (H z) (L z) (w z)` of them, such as the blend by a
cutoff `w = χ ∘ L` of `L`. -/
theorem IsLeviPosShapeLevelAt.lineMap_of_eventuallyEq_nhdsWithin {H L : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hL : IsLeviPosShapeLevelAt L q) (h : H =ᶠ[𝓝[Ici 0 ×ˢ Ici 0] q] L) (w : ℝ × ℝ → ℝ) :
    IsLeviPosShapeLevelAt (fun z ↦ AffineMap.lineMap (H z) (L z) (w z)) q :=
  hL.congr_of_eventuallyEq_nhdsWithin (h.lineMap_eventuallyEq_right w)

/-- The differential of `g t - s` in the coordinates `(s, t)`. -/
theorem hasFDerivAt_sub_fst {g : ℝ → ℝ} {q : ℝ × ℝ} (hg : DifferentiableAt ℝ g q.2) :
    HasFDerivAt (fun z : ℝ × ℝ ↦ g z.2 - z.1)
      (deriv g q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
  (hg.hasDerivAt.comp_hasFDerivAt q hasFDerivAt_snd).sub hasFDerivAt_fst

/-- The derivative of `g t - s` in `t` is `g' t`. -/
theorem fderiv_sub_fst_apply_zero_one {g : ℝ → ℝ} {q : ℝ × ℝ} (hg : DifferentiableAt ℝ g q.2) :
    fderiv ℝ (fun z : ℝ × ℝ ↦ g z.2 - z.1) q (0, 1) = deriv g q.2 := by
  simp [(hasFDerivAt_sub_fst hg).fderiv]

/-- The derivative of `g t - s` in `s` is `-1`. -/
theorem fderiv_sub_fst_apply_one_zero {g : ℝ → ℝ} {q : ℝ × ℝ} (hg : DifferentiableAt ℝ g q.2) :
    fderiv ℝ (fun z : ℝ × ℝ ↦ g z.2 - z.1) q (1, 0) = -1 := by
  simp [(hasFDerivAt_sub_fst hg).fderiv]

/-- For `g` of class `C²` at `t` with `1 < g' t + 2 min (g'' t, 0) t`, the levels of `g t - s`
over the point `q = (s, t)` are Levi-positive. -/
theorem isLeviPosShapeLevelAt_sub_fst {g : ℝ → ℝ} {q : ℝ × ℝ} (hg : ContDiffAt ℝ 2 g q.2)
    (hg' : 1 < deriv g q.2 + 2 * min (iteratedDeriv 2 g q.2) 0 * q.2) :
    IsLeviPosShapeLevelAt (fun z ↦ g z.2 - z.1) q := by
  rw [isLeviPosShapeLevelAt_iff]
  rintro k m p rfl
  exact (isStrictlyPlurisubharmonicAt_sub_shape_fst hg hg').isLeviPosLevelAt

variable {χ : ℝ → ℝ → ℝ} {ℓ₀ ℓ₁ r₁ r₂ : ℝ}

/-- The point `(χ ℓ r ², r ²)` of the leaf `ℓ` over `r`, as a function of `x = (ℓ, r)`. -/
private def leafPoint (χ : ℝ → ℝ → ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (χ x.1 x.2 ^ 2, x.2 ^ 2)

private theorem leafPoint_def (χ : ℝ → ℝ → ℝ) (x : ℝ × ℝ) :
    leafPoint χ x = (χ x.1 x.2 ^ 2, x.2 ^ 2) :=
  (rfl)

private theorem leafPoint_eq (χ : ℝ → ℝ → ℝ) :
    leafPoint χ = fun y ↦ (Function.uncurry χ y ^ 2, y.2 ^ 2) :=
  funext fun y ↦ by rw [leafPoint_def, Function.uncurry_apply_pair]

/-- The positivity of `r` and of `χ ℓ r` that the criterion gives. -/
private theorem forall_pos_of_isConvexShapeAt
    (hconv : ∀ ℓ ∈ Ioo ℓ₀ ℓ₁, ∀ r ∈ Ioo r₁ r₂, IsConvexShapeAt (χ ℓ) r) :
    ∀ ℓ ∈ Ioo ℓ₀ ℓ₁, ∀ r ∈ Ioo r₁ r₂, 0 < r ∧ 0 < χ ℓ r :=
  fun ℓ hℓ r hr ↦ ⟨(hconv ℓ hℓ r hr).pos, (hconv ℓ hℓ r hr).pos_value⟩

/-- The leaf map is injective on the product of intervals. -/
private theorem injOn_leafPoint
    (hpos : ∀ ℓ ∈ Ioo ℓ₀ ℓ₁, ∀ r ∈ Ioo r₁ r₂, 0 < r ∧ 0 < χ ℓ r)
    (hmono : ∀ ℓ ∈ Ioo ℓ₀ ℓ₁, ∀ r ∈ Ioo r₁ r₂, 0 < deriv (fun ℓ' ↦ χ ℓ' r) ℓ) :
    InjOn (leafPoint χ) (Ioo ℓ₀ ℓ₁ ×ˢ Ioo r₁ r₂) := by
  rintro ⟨ℓ, r⟩ ⟨hℓ, hr⟩ ⟨ℓ', r'⟩ ⟨hℓ', hr'⟩ h
  simp only [leafPoint_def, Prod.mk.injEq] at h
  have hrr : r = r' := by
    have h0 := (hpos ℓ hℓ r hr).1
    have h1 := (hpos ℓ' hℓ' r' hr').1
    nlinarith [h.2]
  subst hrr
  have h0 := (hpos ℓ hℓ r hr).2
  have h1 := (hpos ℓ' hℓ' r hr').2
  have hχχ : χ ℓ r = χ ℓ' r := by nlinarith [h.1]
  have hmonoℓ := StrictMonoOn.of_forall_deriv_pos (convex_Ioo _ _) fun ℓ hℓ ↦ hmono ℓ hℓ r hr
  exact Prod.ext (hmonoℓ.injOn hℓ hℓ' hχχ) rfl

/-- At `x = (ℓ, r)` with `χ ℓ r`, `r` and `∂χ/∂ℓ` nonzero, the leaf map
`(ℓ, r) ↦ (χ ℓ r ², r ²)` has the invertible differential
`(a, b) ↦ (2 χ (a ∂χ/∂ℓ + b ∂χ/∂r), 2 r b)`, whose inverse has first component
`(a, b) ↦ a / (2 χ ∂χ/∂ℓ) - b ∂χ/∂r / (2 r ∂χ/∂ℓ)`. -/
private theorem hasFDerivAt_leafPoint {x : ℝ × ℝ}
    (hdx : DifferentiableAt ℝ (Function.uncurry χ) x) (hc : χ x.1 x.2 ≠ 0) (hr : x.2 ≠ 0)
    (hA : deriv (fun ℓ ↦ χ ℓ x.2) x.1 ≠ 0) :
    ∃ e : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ, HasFDerivAt (leafPoint χ) (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) x ∧
      ∀ a b : ℝ, (e.symm (a, b)).1 =
        a / (2 * χ x.1 x.2 * deriv (fun ℓ ↦ χ ℓ x.2) x.1) -
          deriv (χ x.1) x.2 * b / (2 * x.2 * deriv (fun ℓ ↦ χ ℓ x.2) x.1) := by
  have hdx' : DifferentiableAt ℝ (Function.uncurry χ) (x.1, x.2) := by rwa [Prod.mk.eta]
  have hA' := hasDerivAt_parameterCurve_uncurry hdx'
  have hB' := hasDerivAt_timeSlice_uncurry hdx'
  rw [Prod.mk.eta] at hA' hB'
  rw [hA'.deriv] at hA ⊢
  rw [hB'.deriv]
  set A := fderiv ℝ (Function.uncurry χ) x (1, 0)
  set B := fderiv ℝ (Function.uncurry χ) x (0, 1)
  set c := χ x.1 x.2
  have hDlin (a b : ℝ) : fderiv ℝ (Function.uncurry χ) x (a, b) = a * A + b * B := by
    rw [ContinuousLinearMap.apply_mk_eq_smul_add_smul, smul_eq_mul, smul_eq_mul]
  -- The differential `(a, b) ↦ (2 c (A a + B b), 2 r b)`, triangular after the exchange of
  -- coordinates on both sides.
  have hr₂ : 2 * x.2 ≠ 0 := mul_ne_zero two_ne_zero hr
  have hcA : 2 * c * A ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hc) hA
  let e : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans
    (((ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (2 * x.2) hr₂)).skewProd
      (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (2 * c * A) hcA))
      ((2 * c * B) • ContinuousLinearMap.id ℝ ℝ)).trans (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ))
  have hcx : Function.uncurry χ x = c := by rw [Function.uncurry_def]
  refine ⟨e, ?_, fun a b ↦ ?_⟩
  · rw [leafPoint_eq]
    refine (hdx.hasFDerivAt.pow 2).prodMk ((hasFDerivAt_snd (p := x)).pow 2) |>.congr_fderiv
      (ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ ?_)
    simp [e, hDlin, hcx]
    constructor <;> ring
  · simp [e]
    field_simp

/-- At a point `(χ ℓ r ², r ²)` of the swept region, minus the first component of the inverse of
the leaf map on the product of intervals is smooth, with differential
`(a, b) ↦ -(a / (2 χ) - b ∂χ/∂r / (2 r)) / ∂χ/∂ℓ`. -/
private theorem contDiffAt_invFunOn_leafPoint
    (hχ : ContDiffOn ℝ ∞ (Function.uncurry χ) (Ioo ℓ₀ ℓ₁ ×ˢ Ioo r₁ r₂))
    (hpos : ∀ ℓ ∈ Ioo ℓ₀ ℓ₁, ∀ r ∈ Ioo r₁ r₂, 0 < r ∧ 0 < χ ℓ r)
    (hmono : ∀ ℓ ∈ Ioo ℓ₀ ℓ₁, ∀ r ∈ Ioo r₁ r₂, 0 < deriv (fun ℓ' ↦ χ ℓ' r) ℓ)
    {x : ℝ × ℝ} (hx : x ∈ Ioo ℓ₀ ℓ₁ ×ˢ Ioo r₁ r₂) :
    ContDiffAt ℝ ∞ (fun q ↦ -(Function.invFunOn (leafPoint χ) (Ioo ℓ₀ ℓ₁ ×ˢ Ioo r₁ r₂) q).1)
        (leafPoint χ x) ∧
      ∀ a b : ℝ, fderiv ℝ (fun q ↦ -(Function.invFunOn (leafPoint χ) (Ioo ℓ₀ ℓ₁ ×ˢ Ioo r₁ r₂) q).1)
          (leafPoint χ x) (a, b) =
        -(a / (2 * χ x.1 x.2) - b * deriv (χ x.1) x.2 / (2 * x.2)) /
          deriv (fun ℓ ↦ χ ℓ x.2) x.1 := by
  have hD : IsOpen (Ioo ℓ₀ ℓ₁ ×ˢ Ioo r₁ r₂) := isOpen_Ioo.prod isOpen_Ioo
  have hχx : ContDiffAt ℝ ∞ (Function.uncurry χ) x := hχ.contDiffAt (hD.mem_nhds hx)
  have hposx := hpos x.1 hx.1 x.2 hx.2
  have hA := hmono x.1 hx.1 x.2 hx.2
  obtain ⟨e, hΦ, he⟩ := hasFDerivAt_leafPoint (hχx.differentiableAt (by simp))
    hposx.2.ne' hposx.1.ne' hA.ne'
  have hcΦ : ContDiffAt ℝ ∞ (leafPoint χ) x := by
    rw [leafPoint_eq]
    exact (hχx.pow 2).prodMk (contDiffAt_snd.pow 2)
  have hc := hcΦ.invFunOn_of_injOn hΦ (by simp) (hD.mem_nhds hx) (injOn_leafPoint hpos hmono)
  have hd := ((hcΦ.hasStrictFDerivAt hΦ (by simp)).hasStrictFDerivAt_invFunOn (hD.mem_nhds hx)
    (injOn_leafPoint hpos hmono)).hasFDerivAt
  refine ⟨(contDiffAt_fst.comp _ hc).neg, fun a b ↦ ?_⟩
  rw [hd.fst.fun_neg.fderiv, neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearEquiv.coe_coe, he]
  field_simp

/-- **The level function of a family of curves.** Let `χ : ℝ → ℝ → ℝ` be smooth in `(ℓ, r)` on
`Ioo ℓ₀ ℓ₁ ×ˢ Ioo r₁ r₂`, with `0 < r`, `0 < χ ℓ r` and `∂χ/∂ℓ > 0` there. Then there is
`φ : ℝ × ℝ → ℝ` such that at each point `q = (χ ℓ r ², r ²)` of the swept region, `φ q = -ℓ`,
`φ` is smooth at `q`, and its differential there is
`(a, b) ↦ -(a / (2 χ ℓ r) - b ∂χ/∂r / (2 r)) / ∂χ/∂ℓ`. No convexity is assumed: this is the
part of `exists_contDiff_shapeLevel` that the inverse function theorem gives, shared with its
form over `R`. -/
theorem exists_contDiffAt_familyLevel
    (hχ : ContDiffOn ℝ ∞ (Function.uncurry χ) (Ioo ℓ₀ ℓ₁ ×ˢ Ioo r₁ r₂))
    (hpos : ∀ ℓ ∈ Ioo ℓ₀ ℓ₁, ∀ r ∈ Ioo r₁ r₂, 0 < r ∧ 0 < χ ℓ r)
    (hmono : ∀ ℓ ∈ Ioo ℓ₀ ℓ₁, ∀ r ∈ Ioo r₁ r₂, 0 < deriv (fun ℓ' ↦ χ ℓ' r) ℓ) :
    ∃ φ : ℝ × ℝ → ℝ, ∀ ℓ ∈ Ioo ℓ₀ ℓ₁, ∀ r ∈ Ioo r₁ r₂,
      φ (χ ℓ r ^ 2, r ^ 2) = -ℓ ∧ ContDiffAt ℝ ∞ φ (χ ℓ r ^ 2, r ^ 2) ∧
      ∀ a b : ℝ, fderiv ℝ φ (χ ℓ r ^ 2, r ^ 2) (a, b) =
        -(a / (2 * χ ℓ r) - b * deriv (χ ℓ) r / (2 * r)) / deriv (fun ℓ' ↦ χ ℓ' r) ℓ := by
  refine ⟨fun q ↦ -(Function.invFunOn (leafPoint χ) (Ioo ℓ₀ ℓ₁ ×ˢ Ioo r₁ r₂) q).1,
    fun ℓ hℓ r hr ↦ ?_⟩
  have hx : (ℓ, r) ∈ Ioo ℓ₀ ℓ₁ ×ˢ Ioo r₁ r₂ := ⟨hℓ, hr⟩
  obtain ⟨hH, hdH⟩ := contDiffAt_invFunOn_leafPoint hχ hpos hmono hx
  have hval : -(Function.invFunOn (leafPoint χ) (Ioo ℓ₀ ℓ₁ ×ˢ Ioo r₁ r₂) (leafPoint χ (ℓ, r))).1 =
      -ℓ := by
    rw [(injOn_leafPoint hpos hmono).leftInvOn_invFunOn hx]
  rw [leafPoint_def] at hH hdH hval
  exact ⟨hval, hH, hdH⟩

/-! ### The level function of a foliation by shapes -/

/-- **The level function of a foliation by `i`-convex shapes.** Let `χ : ℝ → ℝ → ℝ` be smooth in
`(ℓ, r)` on `Ioo ℓ₀ ℓ₁ ×ˢ Ioo r₁ r₂`, with each `χ ℓ` an `i`-convex shape at each `r` there and
`∂χ/∂ℓ > 0` there. Then there is `φ : ℝ × ℝ → ℝ` such that at each point `q = (χ ℓ r ², r ²)`
of the region swept by the leaves, `φ q = -ℓ`, `φ` is smooth at `q` with `∂φ/∂s < 0` and
`∂φ/∂t > 0`, and at every `p ∈ ℂᵏ × ℂᵐ` with `shape p = q` the Levi form of `φ ∘ shape` has
positive real part on the nonzero `v` with `d(φ ∘ shape)_p v = 0` and `d(φ ∘ shape)_p (i v) = 0`,
the nonzero complex tangent vectors of its level through `p`. -/
theorem exists_contDiff_shapeLevel
    (hχ : ContDiffOn ℝ ∞ (Function.uncurry χ) (Ioo ℓ₀ ℓ₁ ×ˢ Ioo r₁ r₂))
    (hconv : ∀ ℓ ∈ Ioo ℓ₀ ℓ₁, ∀ r ∈ Ioo r₁ r₂, IsConvexShapeAt (χ ℓ) r)
    (hmono : ∀ ℓ ∈ Ioo ℓ₀ ℓ₁, ∀ r ∈ Ioo r₁ r₂, 0 < deriv (fun ℓ' ↦ χ ℓ' r) ℓ) :
    ∃ φ : ℝ × ℝ → ℝ, ∀ ℓ ∈ Ioo ℓ₀ ℓ₁, ∀ r ∈ Ioo r₁ r₂,
      φ (χ ℓ r ^ 2, r ^ 2) = -ℓ ∧ ContDiffAt ℝ ∞ φ (χ ℓ r ^ 2, r ^ 2) ∧
      fderiv ℝ φ (χ ℓ r ^ 2, r ^ 2) (1, 0) < 0 ∧ 0 < fderiv ℝ φ (χ ℓ r ^ 2, r ^ 2) (0, 1) ∧
      IsLeviPosShapeLevelAt φ (χ ℓ r ^ 2, r ^ 2) := by
  obtain ⟨φ, hφ⟩ := exists_contDiffAt_familyLevel hχ (forall_pos_of_isConvexShapeAt hconv) hmono
  refine ⟨φ, fun ℓ hℓ r hr ↦ ?_⟩
  obtain ⟨hval, hH, hdH⟩ := hφ ℓ hℓ r hr
  have hconvx := hconv ℓ hℓ r hr
  have hr0 := hconvx.pos
  have hc := hconvx.pos_value
  have hd := hconvx.deriv_pos
  have hA := hmono ℓ hℓ r hr
  refine ⟨hval, hH, ?_, ?_, ?_⟩
  · rw [hdH]
    refine div_neg_of_neg_of_pos ?_ hA
    simp only [zero_mul, zero_div, sub_zero, neg_neg_iff_pos]
    positivity
  · rw [hdH]
    refine div_pos ?_ hA
    simp only [zero_div, zero_sub, one_mul, neg_neg]
    positivity
  rw [isLeviPosShapeLevelAt_iff]
  intro k m p hp
  have hχr : ContDiffAt ℝ ∞ (χ ℓ) r :=
    (hχ.contDiffAt (x := (ℓ, r)) ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hℓ, hr⟩)).uncurry_left
  have hG : ContDiffAt ℝ ∞ (shapeGraph (χ ℓ)) (χ ℓ r ^ 2, r ^ 2) :=
    contDiffAt_shapeGraph (by rwa [Real.sqrt_sq hr0.le]) (by positivity) (by positivity)
  -- At the point of the leaf, `dφ` is `1 / ∂χ/∂ℓ` times the differential of `shapeGraph (χ ℓ)`.
  have hdφ : fderiv ℝ φ (χ ℓ r ^ 2, r ^ 2) =
      (1 / deriv (fun ℓ' ↦ χ ℓ' r) ℓ) • fderiv ℝ (shapeGraph (χ ℓ)) (χ ℓ r ^ 2, r ^ 2) := by
    refine ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ ?_
    rw [smul_apply, hdH, fderiv_shapeGraph_apply (by
        rw [Real.sqrt_sq hr0.le]; exact hχr.differentiableAt (by simp))
        (by positivity) (by positivity), Real.sqrt_sq hc.le, Real.sqrt_sq hr0.le, smul_eq_mul]
    field_simp
    ring
  refine isLeviPosLevelAt_comp_shape_of_fderiv_eq_smul hp (hG.of_le (by simp))
    (hH.of_le (by simp)) (shapeGraph_sq_sq hc.le hr0.le)
    (fderiv_shapeGraph_comp_shape_ne_zero (hχr.differentiableAt (by simp)) hc hr0 hp)
    (one_div_pos.2 hA) hdφ (eventually_eq_of_shapeGraph_eq_zero (c₀ := -ℓ) hr0 hc ?_)
    (hconvx.isLeviPosLevelAt (hχr.of_le (by simp)) hp)
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with r' hr' using (hφ ℓ hℓ r' hr').1

/-! ### The level function of a foliation by shapes over `R` -/

/-- **The level function of a foliation by shapes over `R`.** Let `ρ : ℝ → ℝ → ℝ` be smooth in
`(ℓ, R)` on `Ioo ℓ₀ ℓ₁ ×ˢ Ioo R₁ R₂`, with each curve `r = ρ ℓ R` satisfying the criterion over
`R` (`SymplecticGeometry.IsConvexShapeOverRAt`) at each `R` there and `∂ρ/∂ℓ < 0` there. Then
there is `φ : ℝ × ℝ → ℝ` such that at each point `q = (R ², ρ ℓ R ²)` of the region swept by the
leaves, `φ q = -ℓ`, `φ` is smooth at `q` with `∂φ/∂t > 0` and
`∂φ/∂s = ρ' / (2 R ∂ρ/∂ℓ)`, for `ρ' = ∂ρ/∂R` (so `∂φ/∂s ≤ 0` where `ρ' ≥ 0`, and `< 0` where
`ρ' > 0`), and at every `p ∈ ℂᵏ × ℂᵐ` with `shape p = q` the Levi form of `φ ∘ shape` has
positive real part on the nonzero `v` with `d(φ ∘ shape)_p v = 0` and `d(φ ∘ shape)_p (i v) = 0`,
the nonzero complex tangent vectors of its level through `p`. -/
theorem exists_contDiff_shapeLevel_overR {ρ : ℝ → ℝ → ℝ} {R₁ R₂ : ℝ}
    (hρ : ContDiffOn ℝ ∞ (Function.uncurry ρ) (Ioo ℓ₀ ℓ₁ ×ˢ Ioo R₁ R₂))
    (hconv : ∀ ℓ ∈ Ioo ℓ₀ ℓ₁, ∀ R ∈ Ioo R₁ R₂, IsConvexShapeOverRAt (ρ ℓ) R)
    (hmono : ∀ ℓ ∈ Ioo ℓ₀ ℓ₁, ∀ R ∈ Ioo R₁ R₂, deriv (fun ℓ' ↦ ρ ℓ' R) ℓ < 0) :
    ∃ φ : ℝ × ℝ → ℝ, ∀ ℓ ∈ Ioo ℓ₀ ℓ₁, ∀ R ∈ Ioo R₁ R₂,
      φ (R ^ 2, ρ ℓ R ^ 2) = -ℓ ∧ ContDiffAt ℝ ∞ φ (R ^ 2, ρ ℓ R ^ 2) ∧
      0 < fderiv ℝ φ (R ^ 2, ρ ℓ R ^ 2) (0, 1) ∧
      fderiv ℝ φ (R ^ 2, ρ ℓ R ^ 2) (1, 0) =
        deriv (ρ ℓ) R / (2 * R * deriv (fun ℓ' ↦ ρ ℓ' R) ℓ) ∧
      IsLeviPosShapeLevelAt φ (R ^ 2, ρ ℓ R ^ 2) := by
  -- The family `ℓ ↦ ρ (-ℓ)`, with the coordinates swapped, is a family as in
  -- `exists_contDiffAt_familyLevel`.
  have hneg' : ∀ ℓ ∈ Ioo (-ℓ₁) (-ℓ₀), -ℓ ∈ Ioo ℓ₀ ℓ₁ := fun ℓ hℓ ↦
    ⟨lt_neg_of_lt_neg hℓ.2, neg_lt.1 hℓ.1⟩
  have hneg : MapsTo (fun x : ℝ × ℝ ↦ (-x.1, x.2)) (Ioo (-ℓ₁) (-ℓ₀) ×ˢ Ioo R₁ R₂)
      (Ioo ℓ₀ ℓ₁ ×ˢ Ioo R₁ R₂) := fun x hx ↦ ⟨hneg' x.1 hx.1, hx.2⟩
  obtain ⟨ψ, hψ⟩ := exists_contDiffAt_familyLevel (χ := fun ℓ R ↦ ρ (-ℓ) R)
    (hρ.comp (contDiff_fst.neg.prodMk contDiff_snd).contDiffOn hneg)
    (fun ℓ hℓ R hR ↦ ⟨(hconv (-ℓ) (hneg' ℓ hℓ) R hR).pos,
      (hconv (-ℓ) (hneg' ℓ hℓ) R hR).pos_value⟩)
    (fun ℓ hℓ R hR ↦ by
      rw [deriv_comp_neg (f := fun ℓ' ↦ ρ ℓ' R)]
      exact neg_pos.2 (hmono (-ℓ) (hneg' ℓ hℓ) R hR))
  set L := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ with hLdef
  refine ⟨fun q ↦ -ψ (L q), fun ℓ hℓ R hR ↦ ?_⟩
  have hℓ' : -ℓ ∈ Ioo (-ℓ₁) (-ℓ₀) := ⟨neg_lt_neg hℓ.2, neg_lt_neg hℓ.1⟩
  obtain ⟨hv, hc, hd⟩ := hψ (-ℓ) hℓ' R hR
  have hconvx := hconv ℓ hℓ R hR
  have hR0 := hconvx.pos
  have hr0 := hconvx.pos_value
  have hA := hmono ℓ hℓ R hR
  have hAeq : deriv (fun ℓ' ↦ ρ (-ℓ') R) (-ℓ) = -deriv (fun ℓ' ↦ ρ ℓ' R) ℓ := by
    rw [deriv_comp_neg (f := fun ℓ' ↦ ρ ℓ' R), neg_neg]
  simp only [neg_neg] at hv hc hd
  rw [hAeq] at hd
  have hLq : L (R ^ 2, ρ ℓ R ^ 2) = (ρ ℓ R ^ 2, R ^ 2) := by
    rw [hLdef, ContinuousLinearEquiv.coe_prodComm, Prod.swap_prod_mk]
  have hφd : HasFDerivAt (fun q ↦ -ψ (L q))
      (-(fderiv ℝ ψ (ρ ℓ R ^ 2, R ^ 2)).comp (L : ℝ × ℝ →L[ℝ] ℝ × ℝ)) (R ^ 2, ρ ℓ R ^ 2) := by
    have h := (hc.differentiableAt (by simp)).hasFDerivAt
    rw [← hLq] at h
    exact (h.comp _ L.hasFDerivAt).neg
  have hdφ (a b : ℝ) : fderiv ℝ (fun q ↦ -ψ (L q)) (R ^ 2, ρ ℓ R ^ 2) (a, b) =
      (b / (2 * ρ ℓ R) - a * deriv (ρ ℓ) R / (2 * R)) / -deriv (fun ℓ' ↦ ρ ℓ' R) ℓ := by
    rw [hφd.fderiv, neg_apply, ContinuousLinearMap.comp_apply]
    have hL : (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (a, b) = (b, a) := by
      rw [ContinuousLinearEquiv.coe_coe, hLdef, ContinuousLinearEquiv.coe_prodComm,
        Prod.swap_prod_mk]
    rw [hL, hd]
    ring
  have hφc : ContDiffAt ℝ ∞ (fun q ↦ -ψ (L q)) (R ^ 2, ρ ℓ R ^ 2) :=
    ((hLq ▸ hc).comp _ L.contDiff.contDiffAt).neg
  have hval : ∀ R' ∈ Ioo R₁ R₂, -ψ (L (R' ^ 2, ρ ℓ R' ^ 2)) = -ℓ := fun R' hR' ↦ by
    have h := (hψ (-ℓ) hℓ' R' hR').1
    simp only [neg_neg] at h
    rw [hLdef, ContinuousLinearEquiv.coe_prodComm, Prod.swap_prod_mk, h]
  refine ⟨hval R hR, hφc, ?_, ?_, ?_⟩
  · rw [hdφ]
    refine div_pos ?_ (neg_pos.2 hA)
    simp only [zero_mul, zero_div, sub_zero]
    positivity
  · rw [hdφ]
    field_simp
    ring
  rw [isLeviPosShapeLevelAt_iff]
  intro k m p hp
  have hρℓ : ContDiffAt ℝ ∞ (ρ ℓ) R :=
    (hρ.contDiffAt (x := (ℓ, R)) ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hℓ, hR⟩)).uncurry_left
  have hG : ContDiffAt ℝ ∞ (shapeGraphOverR (ρ ℓ)) (R ^ 2, ρ ℓ R ^ 2) :=
    contDiffAt_shapeGraphOverR (by rwa [Real.sqrt_sq hR0.le]) (by positivity) (by positivity)
  refine isLeviPosLevelAt_comp_shape_of_fderiv_eq_smul hp (hG.of_le (by simp)) (hφc.of_le (by simp))
    (shapeGraphOverR_sq_sq hR0.le hr0.le)
    (fderiv_shapeGraphOverR_comp_shape_ne_zero (hρℓ.differentiableAt (by simp)) hR0 hr0 hp)
    (c := 1 / -deriv (fun ℓ' ↦ ρ ℓ' R) ℓ) (one_div_pos.2 (neg_pos.2 hA)) ?_
    (eventually_eq_of_shapeGraphOverR_eq_zero hR0 hr0
      (Filter.eventually_of_mem (Ioo_mem_nhds hR.1 hR.2) hval))
    (hconvx.isLeviPosLevelAt (hρℓ.of_le (by simp)) hp)
  refine ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ ?_
  rw [smul_apply, hdφ, fderiv_shapeGraphOverR_apply (by
      rw [Real.sqrt_sq hR0.le]; exact hρℓ.differentiableAt (by simp)) (by positivity)
      (by positivity), Real.sqrt_sq hR0.le, Real.sqrt_sq hr0.le, smul_eq_mul]
  field_simp
  ring

/-! ### The level function of leaves that are graphs over `s` -/

section OverS

variable {T : ℝ → ℝ → ℝ} {a b s₁ s₂ : ℝ}

/-- The point `(s, T u s)` of the leaf `u` over `s`, as a function of `x = (u, s)`. -/
private def graphPoint (T : ℝ → ℝ → ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.2, Function.uncurry T x)

private theorem graphPoint_eq (T : ℝ → ℝ → ℝ) :
    graphPoint T = fun x ↦ (x.2, Function.uncurry T x) :=
  (rfl)

private theorem graphPoint_mk (T : ℝ → ℝ → ℝ) (u s : ℝ) : graphPoint T (u, s) = (s, T u s) :=
  (rfl)

/-- Where `∂T/∂u < 0`, the map `(u, s) ↦ (s, T u s)` is injective on the product of intervals. -/
private theorem injOn_graphPoint
    (hmono : ∀ u ∈ Ioo a b, ∀ s ∈ Ioo s₁ s₂, deriv (fun u' ↦ T u' s) u < 0) :
    InjOn (graphPoint T) (Ioo a b ×ˢ Ioo s₁ s₂) := by
  rintro ⟨u, s⟩ ⟨hu, hs⟩ ⟨u', s'⟩ ⟨hu', hs'⟩ h
  rw [graphPoint_mk, graphPoint_mk, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  have hanti := StrictAntiOn.of_forall_deriv_neg (convex_Ioo _ _) fun u hu ↦ hmono u hu s hs
  exact Prod.ext (hanti.injOn hu hu' h) rfl

/-- At `(u, s)` with `∂T/∂u ≠ 0`, the map `(u, s) ↦ (s, T u s)` has the invertible differential
`(a, b) ↦ (b, a ∂T/∂u + b ∂T/∂s)`, whose inverse has first component
`(a, b) ↦ (b - a ∂T/∂s) / ∂T/∂u`. -/
private theorem hasFDerivAt_graphPoint {u s : ℝ}
    (hd : DifferentiableAt ℝ (Function.uncurry T) (u, s)) (hA : deriv (fun u' ↦ T u' s) u ≠ 0) :
    ∃ e : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ, HasFDerivAt (graphPoint T) (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) (u, s) ∧
      ∀ x y : ℝ, (e.symm (x, y)).1 = (y - deriv (T u) s * x) / deriv (fun u' ↦ T u' s) u := by
  rw [(hasDerivAt_parameterCurve_uncurry hd).deriv] at hA ⊢
  rw [(hasDerivAt_timeSlice_uncurry hd).deriv]
  set A := fderiv ℝ (Function.uncurry T) (u, s) (1, 0)
  set B := fderiv ℝ (Function.uncurry T) (u, s) (0, 1)
  have hDlin (x y : ℝ) : fderiv ℝ (Function.uncurry T) (u, s) (x, y) = x * A + y * B := by
    rw [ContinuousLinearMap.apply_mk_eq_smul_add_smul, smul_eq_mul, smul_eq_mul]
  -- The differential `(x, y) ↦ (y, A x + B y)`, triangular after the exchange of coordinates.
  let e : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans
    ((ContinuousLinearEquiv.refl ℝ ℝ).skewProd
      (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 A hA)) (B • ContinuousLinearMap.id ℝ ℝ))
  refine ⟨e, ?_, fun x y ↦ ?_⟩
  · rw [graphPoint_eq]
    refine (hasFDerivAt_snd.prodMk hd.hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ ?_)
    simp [e, hDlin, mul_comm]
  · simp [e]
    field_simp

/-- **The level function of leaves that are graphs over `s`.** Let `T : ℝ → ℝ → ℝ` be smooth in
`(u, s)` on `Ioo a b ×ˢ Ioo s₁ s₂`, with `∂T/∂u < 0` there, so that the curves `t = T u s` in the
plane of the shape coordinates `(s, t)` are disjoint. Then there is `φ : ℝ × ℝ → ℝ` such that at
each point `q = (s, T u s)`, `φ q = -u`, `φ` is smooth at `q`, with `∂φ/∂t = -1 / ∂T/∂u`, which
is positive, and `∂φ/∂s = ∂T/∂s / ∂T/∂u`. If moreover `0 < T u s` and
`T' + 2 s max(T'', 0) < 1` there, for the derivatives `T'` and `T''` of `T u` at `s`, then at every
`p ∈ ℂᵏ × ℂᵐ` with `shape p = q` the Levi form of `φ ∘ shape` has positive real part on the
nonzero `v` with `d(φ ∘ shape)_p v = 0` and `d(φ ∘ shape)_p (i v) = 0`, the nonzero complex
tangent vectors of its level through `p`.

Unlike the leaves of `exists_contDiff_shapeLevel_overR`, written over `R = √s`, these may reach
the axis `s = 0`. -/
theorem exists_contDiff_shapeLevel_overS
    (hT : ContDiffOn ℝ ∞ (Function.uncurry T) (Ioo a b ×ˢ Ioo s₁ s₂))
    (hmono : ∀ u ∈ Ioo a b, ∀ s ∈ Ioo s₁ s₂, deriv (fun u' ↦ T u' s) u < 0) :
    ∃ φ : ℝ × ℝ → ℝ, ∀ u ∈ Ioo a b, ∀ s ∈ Ioo s₁ s₂,
      φ (s, T u s) = -u ∧ ContDiffAt ℝ ∞ φ (s, T u s) ∧
      fderiv ℝ φ (s, T u s) (0, 1) = -1 / deriv (fun u' ↦ T u' s) u ∧
      fderiv ℝ φ (s, T u s) (1, 0) = deriv (T u) s / deriv (fun u' ↦ T u' s) u ∧
      (0 < T u s → deriv (T u) s + 2 * s * max (iteratedDeriv 2 (T u) s) 0 < 1 →
        IsLeviPosShapeLevelAt φ (s, T u s)) := by
  have hD : IsOpen (Ioo a b ×ˢ Ioo s₁ s₂) := isOpen_Ioo.prod isOpen_Ioo
  have hinj := injOn_graphPoint hmono
  refine ⟨fun q ↦ -(Function.invFunOn (graphPoint T) (Ioo a b ×ˢ Ioo s₁ s₂) q).1,
    fun u hu s hs ↦ ?_⟩
  set φ := fun q ↦ -(Function.invFunOn (graphPoint T) (Ioo a b ×ˢ Ioo s₁ s₂) q).1
  have hx : (u, s) ∈ Ioo a b ×ˢ Ioo s₁ s₂ := ⟨hu, hs⟩
  have hTx : ContDiffAt ℝ ∞ (Function.uncurry T) (u, s) := hT.contDiffAt (hD.mem_nhds hx)
  have hA := hmono u hu s hs
  obtain ⟨e, hΦ, he⟩ := hasFDerivAt_graphPoint (hTx.differentiableAt (by simp)) hA.ne
  have hcΦ : ContDiffAt ℝ ∞ (graphPoint T) (u, s) := by
    rw [graphPoint_eq]
    exact contDiffAt_snd.prodMk hTx
  have hci := hcΦ.invFunOn_of_injOn hΦ (by simp) (hD.mem_nhds hx) hinj
  have hdi := ((hcΦ.hasStrictFDerivAt hΦ (by simp)).hasStrictFDerivAt_invFunOn (hD.mem_nhds hx)
    hinj).hasFDerivAt
  rw [graphPoint_mk] at hci hdi
  have hc : ContDiffAt ℝ ∞ φ (s, T u s) := (contDiffAt_fst.comp _ hci).neg
  have hdφ (x y : ℝ) : fderiv ℝ φ (s, T u s) (x, y) =
      (deriv (T u) s * x - y) / deriv (fun u' ↦ T u' s) u := by
    rw [hdi.fst.fun_neg.fderiv, neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearEquiv.coe_coe, he]
    ring
  have hval : ∀ s' ∈ Ioo s₁ s₂, φ (s', T u s') = -u := fun s' hs' ↦ by
    simp only [φ]
    rw [← graphPoint_mk, hinj.leftInvOn_invFunOn ⟨hu, hs'⟩]
  refine ⟨hval s hs, hc, by rw [hdφ]; ring, by rw [hdφ]; ring, ?_⟩
  intro hpos hconv
  rw [isLeviPosShapeLevelAt_iff]
  intro k m p hp
  have hTu : ContDiffAt ℝ ∞ (T u) s := hTx.uncurry_left
  -- `φ` is constant on the zero set of `G = t - T u s`, with `dφ = -1 / ∂T/∂u • dG` there.
  set G : ℝ × ℝ → ℝ := fun z ↦ z.2 - T u z.1 with hG
  have hGd : HasFDerivAt G (ContinuousLinearMap.snd ℝ ℝ ℝ -
      deriv (T u) s • ContinuousLinearMap.fst ℝ ℝ ℝ) (s, T u s) :=
    hasFDerivAt_snd.sub
      ((hTu.differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt (s, T u s) hasFDerivAt_fst)
  have hGc : ContDiffAt ℝ ∞ G (s, T u s) := contDiffAt_snd.sub (hTu.comp _ contDiffAt_fst)
  have hφG : fderiv ℝ φ (s, T u s) = (-1 / deriv (fun u' ↦ T u' s) u) •
      fderiv ℝ G (s, T u s) := by
    refine ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ ?_
    rw [smul_apply, hdφ, hGd.fderiv, sub_apply, smul_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.coe_fst', smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  have hlevel : ∀ᶠ z in 𝓝 (s, T u s), G z = 0 → φ z = -u := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hs.1 hs.2)]
      with z hz hGz
    have hz' : z = (z.1, T u z.1) := Prod.ext rfl (sub_eq_zero.1 hGz)
    rw [hz']
    exact hval z.1 hz
  have hpsh : IsStrictlyPlurisubharmonicAt (G ∘ shape) p := by
    have h := isStrictlyPlurisubharmonicAt_shape_snd_sub (f := T u) (p := p)
      (by rw [hp]; exact hTu.of_le (by simp)) (by rw [hp]; linarith)
    rwa [hG, Function.comp_def]
  refine isLeviPosLevelAt_comp_shape_of_fderiv_eq_smul hp (hGc.of_le (by simp))
    (hc.of_le (by simp)) (by simp only [hG, sub_self]) ?_ (div_pos_of_neg_of_neg (by norm_num) hA)
    hφG hlevel hpsh.isLeviPosLevelAt
  refine fderiv_comp_shape_ne_zero (by rw [hp]; exact hGd.differentiableAt) (by rw [hp]; exact hpos)
    ?_
  rw [hp, hGd.fderiv, sub_apply, smul_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.coe_fst', smul_eq_mul, mul_zero, sub_zero]
  exact one_ne_zero

end OverS

/-! ### One level function for the leaves over `R` and near the axis -/

section Cylinder

variable {T : ℝ → ℝ → ℝ} {u₀ u₂ σ : ℝ}

/-- A function that is `-u` on the leaf `u` of a family of leaves `(R ², ρ u R ²)`, `R ≥ 0`, no
two of which meet at the same `R`, and `φ` off the leaves. -/
private theorem exists_eq_neg_on_leaves (ρ : ℝ → ℝ → ℝ) (φ : ℝ × ℝ → ℝ)
    (hinj : ∀ u ∈ Icc u₀ u₂, ∀ u' ∈ Icc u₀ u₂, ∀ R, 0 ≤ R → ρ u R ^ 2 = ρ u' R ^ 2 → u = u') :
    ∃ H : ℝ × ℝ → ℝ, (∀ u ∈ Icc u₀ u₂, ∀ R, 0 ≤ R → H (R ^ 2, ρ u R ^ 2) = -u) ∧
      ∀ z, (¬∃ u ∈ Icc u₀ u₂, ∃ R, 0 ≤ R ∧ (R ^ 2, ρ u R ^ 2) = z) → H z = φ z := by
  classical
  refine ⟨fun z ↦ if h : ∃ u ∈ Icc u₀ u₂, ∃ R, 0 ≤ R ∧ (R ^ 2, ρ u R ^ 2) = z then -h.choose
    else φ z, fun u hu R hR ↦ ?_, fun z hz ↦ dite_eq_right hz⟩
  have h : ∃ u' ∈ Icc u₀ u₂, ∃ R', 0 ≤ R' ∧ (R' ^ 2, ρ u' R' ^ 2) = (R ^ 2, ρ u R ^ 2) :=
    ⟨u, hu, R, hR, rfl⟩
  dsimp only
  rw [dite_eq_left h]
  obtain ⟨hu', R', hR', he⟩ := h.choose_spec
  rw [Prod.mk.injEq] at he
  obtain rfl := (sq_eq_sq₀ hR' hR).1 he.1
  rw [hinj _ hu' u hu R' hR' he.2]

/-- Near the point `(0, T u 0)` of an interior leaf on the axis, a function `H` that is `-u` on
each leaf `u` and `φS` off the leaves agrees with `φS`, if `φS` is `-u` on the leaves `t = T u s`
over `s ∈ Ioo (-e) σ`: the nearby leaves have labels in `Ioo u₀ u₂`. -/
private theorem eventuallyEq_of_overS {ρ : ℝ → ℝ → ℝ} {H φS : ℝ × ℝ → ℝ} {e u : ℝ} (he : 0 < e)
    (hσ : 0 < σ) (hT : ContinuousOn (Function.uncurry T) (Icc u₀ u₂ ×ˢ Ioo (-σ) σ))
    (hρT : ∀ u ∈ Icc u₀ u₂, ∀ R, 0 ≤ R → R ^ 2 < σ → ρ u R ^ 2 = T u (R ^ 2))
    (hantiT : ∀ s ∈ Ico 0 σ, StrictAntiOn (fun u ↦ T u s) (Icc u₀ u₂))
    (hH : ∀ u ∈ Icc u₀ u₂, ∀ R, 0 ≤ R → H (R ^ 2, ρ u R ^ 2) = -u)
    (hHn : ∀ z, (¬∃ u ∈ Icc u₀ u₂, ∃ R, 0 ≤ R ∧ (R ^ 2, ρ u R ^ 2) = z) → H z = φS z)
    (hφS : ∀ u ∈ Ioo u₀ u₂, ∀ s ∈ Ioo (-e) σ, φS (s, T u s) = -u) (hu : u ∈ Ioo u₀ u₂) :
    H =ᶠ[𝓝 (0, T u 0)] φS := by
  obtain ⟨a, hua, hau⟩ := exists_between hu.1
  obtain ⟨b, hub, hbu⟩ := exists_between hu.2
  have hab : Icc a b ⊆ Ioo u₀ u₂ := Icc_subset_Ioo hua hbu
  have ha : a ∈ Icc u₀ u₂ := Ioo_subset_Icc_self (hab ⟨le_rfl, (hau.trans hub).le⟩)
  have hb : b ∈ Icc u₀ u₂ := Ioo_subset_Icc_self (hab ⟨(hau.trans hub).le, le_rfl⟩)
  have hu' := Ioo_subset_Icc_self hu
  have h0 : (0 : ℝ) ∈ Ico 0 σ := ⟨le_rfl, hσ⟩
  have hcont (c : ℝ) (hc : c ∈ Icc u₀ u₂) :
      ContinuousAt (fun z : ℝ × ℝ ↦ T c z.1) (0, T u 0) :=
    ((hT.uncurry_left c hc).continuousAt (Ioo_mem_nhds (neg_lt_zero.2 hσ) hσ)).comp
      (f := Prod.fst) continuousAt_fst
  filter_upwards [continuousAt_snd.eventually_lt (hcont a ha) (hantiT 0 h0 ha hu' hau),
    (hcont b hb).eventually_lt continuousAt_snd (hantiT 0 h0 hu' hb hub),
    continuousAt_fst.eventually (Ioo_mem_nhds (neg_lt_zero.2 he) hσ)] with z h1 h2 h3
  by_cases hz : ∃ u ∈ Icc u₀ u₂, ∃ R, 0 ≤ R ∧ (R ^ 2, ρ u R ^ 2) = z
  · obtain ⟨u', hu'', R', hR', rfl⟩ := hz
    dsimp only at h1 h2 h3
    rw [hH u' hu'' R' hR']
    rw [hρT u' hu'' R' hR' h3.2] at h1 h2 ⊢
    have hs : R' ^ 2 ∈ Ico 0 σ := ⟨sq_nonneg _, h3.2⟩
    have h1' := ((hantiT _ hs).lt_iff_gt hu'' ha).1 h1
    have h2' := ((hantiT _ hs).lt_iff_gt hb hu'').1 h2
    exact (hφS u' (hab ⟨h1'.le, h2'.le⟩) _ h3).symm
  · exact hHn z hz

/-- A point `q` with `0 ≤ q.1` on the leaf `u`, that is, with `ρ u √q.1 ^ 2 = q.2`, is the
point `(R ^ 2, ρ u R ^ 2)` of that leaf at `R = √q.1`. -/
theorem mk_sq_sqrt_eq_of_cylinderLeaf_sq_eq {ρ : ℝ → ℝ → ℝ} {u : ℝ} {q : ℝ × ℝ}
    (hq₁ : 0 ≤ q.1) (hq : ρ u √q.1 ^ 2 = q.2) : (√q.1 ^ 2, ρ u √q.1 ^ 2) = q := by
  rw [Real.sq_sqrt hq₁, hq]

/-- A function `H` that is `-u` at the points `(R ^ 2, ρ u R ^ 2)`, `R ≥ 0`, of the leaf `u` is
`-u` at each point `q` with `0 ≤ q.1` on that leaf, that is, with `ρ u √q.1 ^ 2 = q.2`. -/
theorem apply_eq_neg_of_cylinderLeaf_sq_eq {ρ : ℝ → ℝ → ℝ} {H : ℝ × ℝ → ℝ} {u : ℝ}
    {q : ℝ × ℝ} (hH : ∀ R, 0 ≤ R → H (R ^ 2, ρ u R ^ 2) = -u) (hq₁ : 0 ≤ q.1)
    (hq : ρ u √q.1 ^ 2 = q.2) : H q = -u := by
  rw [← mk_sq_sqrt_eq_of_cylinderLeaf_sq_eq hq₁ hq]
  exact hH _ (Real.sqrt_nonneg q.1)

/-- Near the point `(R ², ρ u R ²)` of an interior leaf over `R > 0`, a function `H` that is `-u`
on each leaf `u` agrees with a function `φR` that is `-u` on the leaves over `R' ∈ Ioo 0 R₂`: by
the intermediate value theorem, the leaves with labels near `u` sweep a neighbourhood of the
point. -/
private theorem eventuallyEq_of_overR {ρ : ℝ → ℝ → ℝ} {H φR : ℝ × ℝ → ℝ} {u R R₂ : ℝ}
    (hρ : ContinuousOn (Function.uncurry ρ) (Icc u₀ u₂ ×ˢ Ioi 0))
    (hpos : ∀ c ∈ Icc u₀ u₂, 0 < ρ c R) (hantiρ : StrictAntiOn (fun u ↦ ρ u R) (Icc u₀ u₂))
    (hH : ∀ u ∈ Icc u₀ u₂, ∀ R, 0 ≤ R → H (R ^ 2, ρ u R ^ 2) = -u)
    (hφR : ∀ u ∈ Ioo u₀ u₂, ∀ R' ∈ Ioo 0 R₂, φR (R' ^ 2, ρ u R' ^ 2) = -u)
    (hu : u ∈ Ioo u₀ u₂) (hR : R ∈ Ioo 0 R₂) :
    H =ᶠ[𝓝 (R ^ 2, ρ u R ^ 2)] φR := by
  obtain ⟨a, hua, hau⟩ := exists_between hu.1
  obtain ⟨b, hub, hbu⟩ := exists_between hu.2
  have hab : Icc a b ⊆ Ioo u₀ u₂ := Icc_subset_Ioo hua hbu
  have ha : a ∈ Icc u₀ u₂ := Ioo_subset_Icc_self (hab ⟨le_rfl, (hau.trans hub).le⟩)
  have hb : b ∈ Icc u₀ u₂ := Ioo_subset_Icc_self (hab ⟨(hau.trans hub).le, le_rfl⟩)
  have hu' := Ioo_subset_Icc_self hu
  have hsq : √((R ^ 2, ρ u R ^ 2) : ℝ × ℝ).1 = R := Real.sqrt_sq hR.1.le
  have hcont (c : ℝ) (hc : c ∈ Icc u₀ u₂) :
      ContinuousAt (fun z : ℝ × ℝ ↦ ρ c √z.1 ^ 2) (R ^ 2, ρ u R ^ 2) := by
    have h : ContinuousAt (ρ c) √((R ^ 2, ρ u R ^ 2) : ℝ × ℝ).1 := by
      rw [hsq]
      exact (hρ.uncurry_left c hc).continuousAt (Ioi_mem_nhds hR.1)
    exact (h.comp (f := fun z : ℝ × ℝ ↦ √z.1)
      (Real.continuous_sqrt.continuousAt.comp (f := Prod.fst) continuousAt_fst)).pow 2
  have hTa : ρ u R ^ 2 < ρ a √((R ^ 2, ρ u R ^ 2) : ℝ × ℝ).1 ^ 2 := by
    rw [hsq]
    exact pow_lt_pow_left₀ (hantiρ ha hu' hau) (hpos u hu').le two_ne_zero
  have hTb : ρ b √((R ^ 2, ρ u R ^ 2) : ℝ × ℝ).1 ^ 2 < ρ u R ^ 2 := by
    rw [hsq]
    exact pow_lt_pow_left₀ (hantiρ hu' hb hub) (hpos b hb).le two_ne_zero
  have hsqrt : √((R ^ 2, ρ u R ^ 2) : ℝ × ℝ).1 < R₂ := by
    rw [hsq]
    exact hR.2
  filter_upwards [continuousAt_snd.eventually_lt (hcont a ha) hTa,
    (hcont b hb).eventually_lt continuousAt_snd hTb,
    continuousAt_fst.eventually (lt_mem_nhds (pow_pos hR.1 2)),
    (Real.continuous_sqrt.continuousAt.comp (f := Prod.fst) (x := ((R ^ 2, ρ u R ^ 2) : ℝ × ℝ))
      continuousAt_fst).eventually (gt_mem_nhds hsqrt)] with z h1 h2 h3 h4
  have hz1 : 0 < √z.1 := Real.sqrt_pos.2 h3
  obtain ⟨u', hu'', hz⟩ := intermediate_value_Icc' (f := fun c ↦ ρ c √z.1 ^ 2)
    (hau.trans hub).le
    (((hρ.uncurry_right _ hz1).mono fun c hc ↦ Ioo_subset_Icc_self (hab hc)).pow 2) ⟨h2.le, h1.le⟩
  have hz' := (mk_sq_sqrt_eq_of_cylinderLeaf_sq_eq h3.le hz).symm
  rw [hz', hH u' (Ioo_subset_Icc_self (hab hu'')) _ hz1.le, hφR u' (hab hu'') _ ⟨hz1, h4⟩]

/-- At each height `s ≥ 0`, the squared leaves `u ↦ ρ u √s ^ 2` of a family of curves `r = ρ u R`,
positive and strictly antitone in `u` at each `R > 0` and with `ρ u 0 ^ 2 = T u 0` on the axis
for some `T` with `u ↦ T u 0` strictly antitone, are strictly antitone in `u`. -/
theorem strictAntiOn_cylinderLeaf_sq {ρ : ℝ → ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hpos : ∀ u ∈ Icc u₀ u₂, ∀ R, 0 < R → 0 < ρ u R)
    (hantiρ : ∀ R, 0 < R → StrictAntiOn (fun u ↦ ρ u R) (Icc u₀ u₂))
    (hρT : ∀ u ∈ Icc u₀ u₂, ρ u 0 ^ 2 = T u 0)
    (hantiT : StrictAntiOn (fun u ↦ T u 0) (Icc u₀ u₂)) :
    StrictAntiOn (fun u ↦ ρ u √s ^ 2) (Icc u₀ u₂) := by
  intro v hv w hw hvw
  rcases hs.eq_or_lt with rfl | hs
  · simpa only [Real.sqrt_zero, hρT v hv, hρT w hw] using hantiT hv hw hvw
  · have hs' := Real.sqrt_pos.2 hs
    exact pow_lt_pow_left₀ (hantiρ _ hs' hv hw hvw) (hpos w hw _ hs').le two_ne_zero

/-- At each height `s ≥ 0`, the squared leaves `u ↦ ρ u √s ^ 2` of a family of curves
`r = ρ u R`, continuous in `u` at each `R > 0` and with `ρ u 0 ^ 2 = T u 0` on the axis for some
`T` with `u ↦ T u 0` continuous, are continuous in `u`. -/
theorem continuousOn_cylinderLeaf_sq {ρ : ℝ → ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hρ : ∀ R, 0 < R → ContinuousOn (fun u ↦ ρ u R) (Icc u₀ u₂))
    (hρT : ∀ u ∈ Icc u₀ u₂, ρ u 0 ^ 2 = T u 0)
    (hT : ContinuousOn (fun u ↦ T u 0) (Icc u₀ u₂)) :
    ContinuousOn (fun u ↦ ρ u √s ^ 2) (Icc u₀ u₂) := by
  rcases hs.eq_or_lt with rfl | hs
  · simp only [Real.sqrt_zero]
    exact hT.congr hρT
  · exact (hρ _ (Real.sqrt_pos.2 hs)).pow 2

/-- **The leaf through a point between two leaves.** Under the hypotheses of
`SymplecticGeometry.strictAntiOn_cylinderLeaf_sq` and
`SymplecticGeometry.continuousOn_cylinderLeaf_sq`, at a height `s ≥ 0`, every `t` with
`ρ w √s ^ 2 ≤ t ≤ ρ v √s ^ 2` for two labels `v ≤ w` in `Icc u₀ u₂` is `ρ u √s ^ 2` for exactly
one label `u ∈ Icc v w`. -/
theorem existsUnique_cylinderLeaf_sq_eq {ρ : ℝ → ℝ → ℝ} {s t v w : ℝ} (hs : 0 ≤ s)
    (hρ : ∀ R, 0 < R → ContinuousOn (fun u ↦ ρ u R) (Icc u₀ u₂))
    (hpos : ∀ u ∈ Icc u₀ u₂, ∀ R, 0 < R → 0 < ρ u R)
    (hantiρ : ∀ R, 0 < R → StrictAntiOn (fun u ↦ ρ u R) (Icc u₀ u₂))
    (hρT : ∀ u ∈ Icc u₀ u₂, ρ u 0 ^ 2 = T u 0) (hT : ContinuousOn (fun u ↦ T u 0) (Icc u₀ u₂))
    (hantiT : StrictAntiOn (fun u ↦ T u 0) (Icc u₀ u₂)) (hv : u₀ ≤ v) (hw : w ≤ u₂)
    (hvw : v ≤ w) (ht : t ∈ Icc (ρ w √s ^ 2) (ρ v √s ^ 2)) :
    ∃! u, u ∈ Icc v w ∧ ρ u √s ^ 2 = t := by
  have hsub : Icc v w ⊆ Icc u₀ u₂ := Icc_subset_Icc hv hw
  obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc' hvw
    ((continuousOn_cylinderLeaf_sq hs hρ hρT hT).mono hsub) ht
  exact ⟨u, ⟨hu, rfl⟩, fun u' hu' ↦
    (strictAntiOn_cylinderLeaf_sq hs hpos hantiρ hρT hantiT).injOn (hsub hu'.1) (hsub hu) hu'.2⟩

/-- The squared leaves `u ↦ ρ u √s ^ 2`, at a height `s ≥ 0`, of leaves `r = ρ u R` that are
positive with `∂ρ/∂u < 0` at `R > 0`, and have `ρ u 0 ^ 2 = T u 0` with `∂T/∂u < 0`, are
strictly antitone in `u`. -/
theorem strictAntiOn_cylinderLeaf_sq_of_deriv_neg {ρ : ℝ → ℝ → ℝ} {s : ℝ}
    (hpos : ∀ u ∈ Icc u₀ u₂, ∀ R, 0 < R → 0 < ρ u R)
    (hρu : ∀ u ∈ Icc u₀ u₂, ∀ R, 0 < R → deriv (fun u' ↦ ρ u' R) u < 0)
    (hρT : ∀ u ∈ Icc u₀ u₂, ρ u 0 ^ 2 = T u 0)
    (hTu : ∀ u ∈ Icc u₀ u₂, deriv (fun u' ↦ T u' 0) u < 0) (hs : 0 ≤ s) :
    StrictAntiOn (fun u ↦ ρ u √s ^ 2) (Icc u₀ u₂) :=
  strictAntiOn_cylinderLeaf_sq hs hpos
    (fun R hR ↦ StrictAntiOn.of_forall_deriv_neg (convex_Icc _ _) fun u hu ↦ hρu u hu R hR)
    hρT (StrictAntiOn.of_forall_deriv_neg (convex_Icc _ _) hTu)

/-- **The leaf through a point between two leaves**, for leaves as in
`SymplecticGeometry.strictAntiOn_cylinderLeaf_sq_of_deriv_neg`: at a height `s ≥ 0`, every `t`
with `ρ w √s ^ 2 ≤ t ≤ ρ v √s ^ 2` for labels `u₀ ≤ v ≤ w ≤ u₂` is `ρ u √s ^ 2` for exactly one
label `u ∈ Icc v w`. -/
theorem existsUnique_cylinderLeaf_sq_eq_of_deriv_neg {ρ : ℝ → ℝ → ℝ} {s t v w : ℝ}
    (hpos : ∀ u ∈ Icc u₀ u₂, ∀ R, 0 < R → 0 < ρ u R)
    (hρu : ∀ u ∈ Icc u₀ u₂, ∀ R, 0 < R → deriv (fun u' ↦ ρ u' R) u < 0)
    (hρT : ∀ u ∈ Icc u₀ u₂, ρ u 0 ^ 2 = T u 0)
    (hTu : ∀ u ∈ Icc u₀ u₂, deriv (fun u' ↦ T u' 0) u < 0) (hv : u₀ ≤ v) (hw : w ≤ u₂)
    (hvw : v ≤ w) (hs : 0 ≤ s) (ht : t ∈ Icc (ρ w √s ^ 2) (ρ v √s ^ 2)) :
    ∃! u, u ∈ Icc v w ∧ ρ u √s ^ 2 = t :=
  existsUnique_cylinderLeaf_sq_eq hs
    (fun R hR u hu ↦ (differentiableAt_of_deriv_ne_zero
      (hρu u hu R hR).ne).continuousAt.continuousWithinAt) hpos
    (fun R hR ↦ StrictAntiOn.of_forall_deriv_neg (convex_Icc _ _) fun u hu ↦ hρu u hu R hR) hρT
    (fun u hu ↦ (differentiableAt_of_deriv_ne_zero
      (hTu u hu).ne).continuousAt.continuousWithinAt)
    (StrictAntiOn.of_forall_deriv_neg (convex_Icc _ _) hTu) hv hw hvw ht

/-- **The leaves of `SymplecticGeometry.exists_contDiff_shapeLevel_overR_overS` in the form of
`SymplecticGeometry.strictAntiOn_cylinderLeaf_sq_of_deriv_neg`.** Let the leaves `r = ρ u R`,
`u ∈ Icc u₀ u₂`, be convex shapes over `R` with `∂ρ/∂u < 0` at `R > 0`, let
`ρ u R ^ 2 = T u (R ^ 2)` for `0 ≤ R` with `R ^ 2 < σ`, where `σ > 0`, and let `T` have the
properties of that theorem at the heights `s ∈ Ico 0 σ`, among them `∂T/∂u < 0`. Then the leaves
are positive with `∂ρ/∂u < 0` at `R > 0`, and `ρ u 0 ^ 2 = T u 0` with `∂T/∂u < 0` at
`s = 0`. -/
theorem cylinderLeaf_pos_and_deriv_neg_of_overR_overS {ρ : ℝ → ℝ → ℝ} (hσ : 0 < σ)
    (hρc : ∀ u ∈ Icc u₀ u₂, ∀ R, 0 < R →
      IsConvexShapeOverRAt (ρ u) R ∧ deriv (fun u' ↦ ρ u' R) u < 0 ∧ 0 ≤ deriv (ρ u) R)
    (hρT : ∀ u ∈ Icc u₀ u₂, ∀ R, 0 ≤ R → R ^ 2 < σ → ρ u R ^ 2 = T u (R ^ 2))
    (hTc : ∀ u ∈ Icc u₀ u₂, ∀ s ∈ Ico 0 σ, 0 < T u s ∧ 0 ≤ deriv (T u) s ∧
      deriv (T u) s + 2 * s * max (iteratedDeriv 2 (T u) s) 0 < 1 ∧
      deriv (fun u' ↦ T u' s) u < 0) :
    (∀ u ∈ Icc u₀ u₂, ∀ R, 0 < R → 0 < ρ u R) ∧
      (∀ u ∈ Icc u₀ u₂, ∀ R, 0 < R → deriv (fun u' ↦ ρ u' R) u < 0) ∧
      (∀ u ∈ Icc u₀ u₂, ρ u 0 ^ 2 = T u 0) ∧
      ∀ u ∈ Icc u₀ u₂, deriv (fun u' ↦ T u' 0) u < 0 :=
  ⟨fun u hu R hR ↦ (hρc u hu R hR).1.pos_value, fun u hu R hR ↦ (hρc u hu R hR).2.1,
    fun u hu ↦ by simpa using hρT u hu 0 le_rfl (by simpa using hσ),
    fun u hu ↦ (hTc u hu 0 ⟨le_rfl, hσ⟩).2.2.2⟩

/-- **One level function for leaves over `R` that reach the axis.** Let `ρ : ℝ → ℝ → ℝ` be smooth
in `(u, R)` on `Icc u₀ u₂ ×ˢ Ioi 0`, each curve `r = ρ u R` satisfying the criterion over `R`
(`SymplecticGeometry.IsConvexShapeOverRAt`) at each `R > 0`, with `∂ρ/∂u < 0` and
`0 ≤ ∂ρ/∂R` there. Near the axis, let `ρ u R ^ 2 = T u (R ^ 2)` for `0 ≤ R` with `R ^ 2 < σ`,
where `T` is smooth in `(u, s)` on `Icc u₀ u₂ ×ˢ Ioo (-σ) σ`, and for `s ∈ Ico 0 σ` let
`0 < T u s`, `0 ≤ ∂T/∂s`, `T' + 2 s max(T'', 0) < 1` and `∂T/∂u < 0`. Then there is one
`H : ℝ × ℝ → ℝ` that is `-u` at the points `(R ², ρ u R ²)` of the leaves, `R ≥ 0`, and at each
such point of a leaf `u ∈ Ioo u₀ u₂` is smooth with `∂H/∂t > 0` and `∂H/∂s ≤ 0`, and at every
`p ∈ ℂᵏ × ℂᵐ` over that point the Levi form of `H ∘ shape` has positive real part on the nonzero
`v` with `d(H ∘ shape)_p v = 0` and `d(H ∘ shape)_p (i v) = 0`. -/
theorem exists_contDiff_shapeLevel_overR_overS {ρ : ℝ → ℝ → ℝ} (hσ : 0 < σ)
    (hρ : ContDiffOn ℝ ∞ (Function.uncurry ρ) (Icc u₀ u₂ ×ˢ Ioi 0))
    (hρc : ∀ u ∈ Icc u₀ u₂, ∀ R, 0 < R →
      IsConvexShapeOverRAt (ρ u) R ∧ deriv (fun u' ↦ ρ u' R) u < 0 ∧ 0 ≤ deriv (ρ u) R)
    (hT : ContDiffOn ℝ ∞ (Function.uncurry T) (Icc u₀ u₂ ×ˢ Ioo (-σ) σ))
    (hρT : ∀ u ∈ Icc u₀ u₂, ∀ R, 0 ≤ R → R ^ 2 < σ → ρ u R ^ 2 = T u (R ^ 2))
    (hTc : ∀ u ∈ Icc u₀ u₂, ∀ s ∈ Ico 0 σ, 0 < T u s ∧ 0 ≤ deriv (T u) s ∧
      deriv (T u) s + 2 * s * max (iteratedDeriv 2 (T u) s) 0 < 1 ∧
      deriv (fun u' ↦ T u' s) u < 0) :
    ∃ H : ℝ × ℝ → ℝ, (∀ u ∈ Icc u₀ u₂, ∀ R, 0 ≤ R → H (R ^ 2, ρ u R ^ 2) = -u) ∧
      ∀ u ∈ Ioo u₀ u₂, ∀ R, 0 ≤ R →
        ContDiffAt ℝ ∞ H (R ^ 2, ρ u R ^ 2) ∧ 0 < fderiv ℝ H (R ^ 2, ρ u R ^ 2) (0, 1) ∧
        fderiv ℝ H (R ^ 2, ρ u R ^ 2) (1, 0) ≤ 0 ∧
        IsLeviPosShapeLevelAt H (R ^ 2, ρ u R ^ 2) := by
  obtain ⟨hpos, hρu, hρT₀, hTu⟩ := cylinderLeaf_pos_and_deriv_neg_of_overR_overS hσ hρc hρT hTc
  -- At each height, the leaves are strictly ordered by their labels.
  have hantiT (s : ℝ) (hs : s ∈ Ico 0 σ) : StrictAntiOn (fun u ↦ T u s) (Icc u₀ u₂) :=
    StrictAntiOn.of_forall_deriv_neg (convex_Icc _ _) fun u hu ↦ (hTc u hu s hs).2.2.2
  have hantiρ (R : ℝ) (hR : 0 < R) : StrictAntiOn (fun u ↦ ρ u R) (Icc u₀ u₂) :=
    StrictAntiOn.of_forall_deriv_neg (convex_Icc _ _) fun u hu ↦ hρu u hu R hR
  have hinj (u : ℝ) (hu : u ∈ Icc u₀ u₂) (u' : ℝ) (hu' : u' ∈ Icc u₀ u₂) (R : ℝ) (hR : 0 ≤ R)
      (h : ρ u R ^ 2 = ρ u' R ^ 2) : u = u' := by
    have h' := (strictAntiOn_cylinderLeaf_sq_of_deriv_neg hpos hρu hρT₀ hTu (sq_nonneg R)).injOn
      hu hu'
    rw [Real.sqrt_sq hR] at h'
    exact h' h
  -- The level function of the leaves over `s`, on a strip that reaches past the axis.
  obtain ⟨ε, hε, hεT⟩ := (hT.of_le (by simp)).exists_pos_forall_deriv_uncurry_neg hσ hTu
  set e := min ε σ
  have he0 : 0 < e := lt_min hε hσ
  have hTneg : ∀ u ∈ Ioo u₀ u₂, ∀ s ∈ Ioo (-e) σ, deriv (fun u' ↦ T u' s) u < 0 := by
    intro u hu s hs
    rcases lt_or_ge s 0 with h | h
    · exact hεT u hu s ⟨(neg_le_neg (min_le_left _ _)).trans_lt hs.1, h.trans hε⟩
    · exact (hTc u (Ioo_subset_Icc_self hu) s ⟨h, hs.2⟩).2.2.2
  obtain ⟨φS, hφS⟩ := exists_contDiff_shapeLevel_overS
    (hT.mono (prod_mono Ioo_subset_Icc_self (Ioo_subset_Ioo_left
      (neg_le_neg (min_le_right ε σ))))) hTneg
  -- `H` is `-u` on the leaf `u`, and `φS` off the leaves.
  obtain ⟨H, hH, hHn⟩ := exists_eq_neg_on_leaves ρ φS hinj
  refine ⟨H, hH, fun u hu R hR ↦ ?_⟩
  have hu' := Ioo_subset_Icc_self hu
  rcases hR.eq_or_lt with rfl | hR
  · -- Near the axis, `H` agrees with `φS`.
    rw [hρT₀ u hu', zero_pow two_ne_zero]
    have hHφ := eventuallyEq_of_overS he0 hσ hT.continuousOn hρT hantiT hH hHn
      (fun u hu s hs ↦ (hφS u hu s hs).1) hu
    obtain ⟨-, hc, hd₁, hd₂, hlevi⟩ := hφS u hu 0 ⟨neg_lt_zero.2 he0, hσ⟩
    obtain ⟨hpos, hd, hconv, hA⟩ := hTc u hu' 0 ⟨le_rfl, hσ⟩
    rw [hHφ.fderiv_eq]
    refine ⟨hc.congr_of_eventuallyEq hHφ, ?_, ?_,
      IsLeviPosShapeLevelAt.congr_of_eventuallyEq (hlevi hpos hconv) hHφ⟩
    · rw [hd₁]
      exact div_pos_of_neg_of_neg (by norm_num) hA
    · rw [hd₂]
      exact div_nonpos_iff.2 (Or.inl ⟨hd, hA.le⟩)
  · -- Over `R > 0`, `H` agrees with the level function over `R`.
    obtain ⟨φR, hφR⟩ := exists_contDiff_shapeLevel_overR (R₁ := 0) (R₂ := R + 1)
      (hρ.mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Ioi_self))
      (fun u hu R' hR' ↦ (hρc u (Ioo_subset_Icc_self hu) R' hR'.1).1)
      (fun u hu R' hR' ↦ hρu u (Ioo_subset_Icc_self hu) R' hR'.1)
    have hRI : R ∈ Ioo 0 (R + 1) := ⟨hR, by linarith⟩
    have hHφ := eventuallyEq_of_overR hρ.continuousOn
      (fun c hc ↦ hpos c hc R hR) (hantiρ R hR) hH
      (fun u hu R' hR' ↦ (hφR u hu R' hR').1) hu hRI
    obtain ⟨-, hc, hd₁, hd₂, hlevi⟩ := hφR u hu R hRI
    obtain ⟨-, hA, hd⟩ := hρc u hu' R hR
    rw [hHφ.fderiv_eq]
    refine ⟨hc.congr_of_eventuallyEq hHφ, hd₁, ?_, hlevi.congr_of_eventuallyEq hHφ⟩
    rw [hd₂]
    exact div_nonpos_iff.2 (Or.inl ⟨hd, (mul_neg_of_pos_of_neg (by positivity) hA).le⟩)

end Cylinder

end SymplecticGeometry

end
