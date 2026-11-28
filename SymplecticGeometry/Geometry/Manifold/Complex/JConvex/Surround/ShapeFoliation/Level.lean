/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ConvexShape.Basic

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Shift
import SymplecticGeometry.Topology.Algebra.Module.Equiv.Prod
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Normed.Operator.Prod

/-!
# The level function of a foliation by `i`-convex shapes

Let `χ : ℝ → ℝ → ℝ` be a family of shapes `R = χ ℓ r`, smooth in `(ℓ, r)` on a product of open
intervals, each `χ ℓ` an `i`-convex shape (`SymplecticGeometry.IsConvexShapeAt`) at each point,
with `∂χ/∂ℓ > 0`. Its leaves `{(s, t) = (χ ℓ r ², r ²)}` in the quadrant of the shape coordinates
`(s, t)` are then disjoint, and this file builds the function that is `-ℓ` on the leaf `ℓ`, and
its form for families of curves `r = ρ ℓ R` over `R`.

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

All of them take `φ` to be minus the first component of the inverse of the map from the
parameters to the leaves, which is smooth by the inverse function theorem
(`ContDiffAt.to_localInverse`, `HasStrictFDerivAt.to_localInverse`) where that map is injective
with an invertible differential. Two further steps are shared.

* `SymplecticGeometry.exists_contDiffAt_familyLevel`, for the first two: the part that needs no
  convexity, only `0 < r`, `0 < χ ℓ r` and `∂χ/∂ℓ > 0`: the value `-ℓ`, the smoothness and the
  differential of `φ`. The map `(ℓ, r) ↦ (χ ℓ r ², r ²)` is injective, with an invertible
  differential, triangular with diagonal `2 χ ∂χ/∂ℓ` and `2 r`. Over `R` it is
  applied to `ℓ ↦ ρ (-ℓ)`, with the two coordinates exchanged.
* `SymplecticGeometry.re_leviForm_comp_shape_pos_of_fderiv_eq_smul`: if `dφ = c • dG` with
  `c > 0` at a zero of `G`, and the level of `φ` contains `{G = 0}` nearby, the positivity of the
  Levi form on complex tangencies passes from `G ∘ shape` to `φ ∘ shape`, by
  `SymplecticGeometry.forall_re_manifoldLeviForm_pos_iff_of_mvfderiv_eq_smul`. It is applied with
  `G = shapeGraph (χ ℓ)` and `c = 1 / ∂χ/∂ℓ`, using
  `SymplecticGeometry.IsConvexShapeAt.re_leviForm_pos` and
  `SymplecticGeometry.fderiv_shapeGraph_comp_shape_ne_zero`, and with `G = shapeGraphOverR (ρ ℓ)`
  and `c = -1 / ∂ρ/∂ℓ`, using `SymplecticGeometry.IsConvexShapeOverRAt.re_leviForm_pos` and
  `SymplecticGeometry.fderiv_shapeGraphOverR_comp_shape_ne_zero`. The level condition comes from
  `SymplecticGeometry.eventually_eq_of_shapeGraph_eq_zero` and
  `SymplecticGeometry.eventually_eq_of_shapeGraphOverR_eq_zero`. Over `s` it is applied with
  `G = t - T u s` and `c = -1 / ∂T/∂u`, using
  `SymplecticGeometry.isStrictlyPlurisubharmonicAt_shape_snd_sub` and
  `SymplecticGeometry.fderiv_comp_shape_ne_zero`.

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

variable {χ : ℝ → ℝ → ℝ} {ℓ₀ ℓ₁ r₁ r₂ : ℝ}

/-- The point `(χ ℓ r ², r ²)` of the leaf `ℓ` over `r`, as a function of `x = (ℓ, r)`. -/
private def leafPoint (χ : ℝ → ℝ → ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (χ x.1 x.2 ^ 2, x.2 ^ 2)

private theorem leafPoint_def (χ : ℝ → ℝ → ℝ) (x : ℝ × ℝ) :
    leafPoint χ x = (χ x.1 x.2 ^ 2, x.2 ^ 2) :=
  (rfl)

/-- On a product of open intervals where the family is `C¹` with `∂χ/∂ℓ > 0`, each `χ · r` is
strictly increasing. -/
private theorem strictMonoOn_shapeFamily
    (hχ : ContDiffOn ℝ 1 (Function.uncurry χ) (Ioo ℓ₀ ℓ₁ ×ˢ Ioo r₁ r₂))
    (hmono : ∀ ℓ ∈ Ioo ℓ₀ ℓ₁, ∀ r ∈ Ioo r₁ r₂, 0 < deriv (fun ℓ' ↦ χ ℓ' r) ℓ)
    {r : ℝ} (hr : r ∈ Ioo r₁ r₂) : StrictMonoOn (fun ℓ ↦ χ ℓ r) (Ioo ℓ₀ ℓ₁) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) ?_ fun ℓ hℓ ↦
    hmono ℓ (by rwa [interior_Ioo] at hℓ) r hr
  have h := hχ.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
    fun ℓ hℓ ↦ Set.mk_mem_prod hℓ hr
  simpa [Function.comp_def] using h

/-- The positivity of `r` and of `χ ℓ r` that the criterion gives. -/
private theorem forall_pos_of_isConvexShapeAt
    (hconv : ∀ ℓ ∈ Ioo ℓ₀ ℓ₁, ∀ r ∈ Ioo r₁ r₂, IsConvexShapeAt (χ ℓ) r) :
    ∀ ℓ ∈ Ioo ℓ₀ ℓ₁, ∀ r ∈ Ioo r₁ r₂, 0 < r ∧ 0 < χ ℓ r :=
  fun ℓ hℓ r hr ↦ ⟨(hconv ℓ hℓ r hr).pos, (hconv ℓ hℓ r hr).pos_value⟩

/-- The leaf map is injective on the product of intervals. -/
private theorem injOn_leafPoint
    (hχ : ContDiffOn ℝ 1 (Function.uncurry χ) (Ioo ℓ₀ ℓ₁ ×ˢ Ioo r₁ r₂))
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
  exact Prod.ext ((strictMonoOn_shapeFamily hχ hmono hr).injOn hℓ hℓ' hχχ) rfl

open Classical in
/-- The level function of a map `Φ` injective on `D`: `-x.1` at `Φ x` for `x ∈ D`, and `0` off
`Φ '' D`. -/
private def levelFun (Φ : ℝ × ℝ → ℝ × ℝ) (D : Set (ℝ × ℝ)) (q : ℝ × ℝ) : ℝ :=
  if h : ∃ x ∈ D, Φ x = q then -h.choose.1 else 0

private theorem levelFun_apply {Φ : ℝ × ℝ → ℝ × ℝ} {D : Set (ℝ × ℝ)} (hinj : InjOn Φ D)
    {x : ℝ × ℝ} (hx : x ∈ D) : levelFun Φ D (Φ x) = -x.1 := by
  have h : ∃ y ∈ D, Φ y = Φ x := ⟨x, hx, rfl⟩
  rw [levelFun, dite_eq_left_of_eq_true (eq_true h), hinj h.choose_spec.1 hx h.choose_spec.2]

/-- At `Φ x`, for `x` in an open set `D` on which `Φ` is injective, where `Φ` is smooth with an
invertible differential `e`, the level function is smooth, with differential
`y ↦ -(e⁻¹ y).1`: near `Φ x` it is minus the first component of a local inverse of `Φ`. -/
private theorem contDiffAt_levelFun {Φ : ℝ × ℝ → ℝ × ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hinj : InjOn Φ D) {x : ℝ × ℝ} (hx : x ∈ D) (hΦ : ContDiffAt ℝ ∞ Φ x)
    {e : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ} (he : HasFDerivAt Φ (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) x) :
    ContDiffAt ℝ ∞ (levelFun Φ D) (Φ x) ∧
      ∀ y, fderiv ℝ (levelFun Φ D) (Φ x) y = -(e.symm y).1 := by
  have hs := hΦ.hasStrictFDerivAt he (by simp)
  have heq : levelFun Φ D =ᶠ[𝓝 (Φ x)] fun q ↦ -(hs.localInverse Φ e x q).1 := by
    filter_upwards [hs.eventually_right_inverse, hs.localInverse_tendsto (hD.mem_nhds hx)]
      with q hq₁ hq₂
    have h := levelFun_apply hinj hq₂
    rwa [hq₁] at h
  refine ⟨(contDiffAt_fst.comp _ (hΦ.to_localInverse he (by simp))).neg.congr_of_eventuallyEq
    heq, fun y ↦ ?_⟩
  have hd := ((hasFDerivAt_fst.comp _ hs.to_localInverse.hasFDerivAt).neg).congr_of_eventuallyEq
    heq
  rw [hd.fderiv, neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearEquiv.coe_coe]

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
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ := ((2 * c) • fderiv ℝ (Function.uncurry χ) x).prod
    ((2 * x.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  let L' : ℝ × ℝ →L[ℝ] ℝ × ℝ := ((1 / (2 * c * A)) • ContinuousLinearMap.fst ℝ ℝ ℝ -
    (B / (2 * x.2 * A)) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((1 / (2 * x.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL (a b : ℝ) : L (a, b) = (2 * c * (a * A + b * B), 2 * x.2 * b) := by
    simp [L, hDlin, mul_assoc]
  have hL' (a b : ℝ) : L' (a, b) = (a / (2 * c * A) - B * b / (2 * x.2 * A), b / (2 * x.2)) := by
    simp only [L', ContinuousLinearMap.prod_apply, sub_apply,
      smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, Prod.mk.injEq]
    constructor <;> ring
  have hL'L : L'.comp L = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    refine ContinuousLinearMap.ext ?_
    rintro ⟨a, b⟩
    rw [ContinuousLinearMap.comp_apply, hL, hL', ContinuousLinearMap.id_apply]
    ext
    · field_simp
      ring
    · field_simp
  have hLL' : L.comp L' = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    refine ContinuousLinearMap.ext ?_
    rintro ⟨a, b⟩
    rw [ContinuousLinearMap.comp_apply, hL', hL, ContinuousLinearMap.id_apply]
    ext
    · field_simp
      ring
    · field_simp
  refine ⟨ContinuousLinearEquiv.ofContinuousLinearMap L L' hLL' hL'L, ?_, fun a b ↦ ?_⟩
  · rw [ContinuousLinearEquiv.toContinuousLinearMap_ofContinuousLinearMap]
    have hleaf : leafPoint χ = fun y ↦ (Function.uncurry χ y ^ 2, y.2 ^ 2) := by
      funext y
      rw [leafPoint_def, Function.uncurry_apply_pair]
    rw [hleaf]
    refine (hdx.hasFDerivAt.pow 2).prodMk ((hasFDerivAt_snd (p := x)).pow 2) |>.congr_fderiv ?_
    ext <;> simp [L, c, mul_comm, Function.uncurry_def]
  · rw [ContinuousLinearEquiv.symm_ofContinuousLinearMap,
      ContinuousLinearEquiv.coe_ofContinuousLinearMap, hL']

/-- At a point `(χ ℓ r ², r ²)` of the swept region, the level function of the leaf map is
smooth, with differential `(a, b) ↦ -(a / (2 χ) - b ∂χ/∂r / (2 r)) / ∂χ/∂ℓ`. -/
private theorem contDiffAt_levelFun_leafPoint
    (hχ : ContDiffOn ℝ ∞ (Function.uncurry χ) (Ioo ℓ₀ ℓ₁ ×ˢ Ioo r₁ r₂))
    (hpos : ∀ ℓ ∈ Ioo ℓ₀ ℓ₁, ∀ r ∈ Ioo r₁ r₂, 0 < r ∧ 0 < χ ℓ r)
    (hmono : ∀ ℓ ∈ Ioo ℓ₀ ℓ₁, ∀ r ∈ Ioo r₁ r₂, 0 < deriv (fun ℓ' ↦ χ ℓ' r) ℓ)
    {x : ℝ × ℝ} (hx : x ∈ Ioo ℓ₀ ℓ₁ ×ˢ Ioo r₁ r₂) :
    ContDiffAt ℝ ∞ (levelFun (leafPoint χ) (Ioo ℓ₀ ℓ₁ ×ˢ Ioo r₁ r₂)) (leafPoint χ x) ∧
      ∀ a b : ℝ, fderiv ℝ (levelFun (leafPoint χ) (Ioo ℓ₀ ℓ₁ ×ˢ Ioo r₁ r₂)) (leafPoint χ x) (a, b) =
        -(a / (2 * χ x.1 x.2) - b * deriv (χ x.1) x.2 / (2 * x.2)) /
          deriv (fun ℓ ↦ χ ℓ x.2) x.1 := by
  have hD : IsOpen (Ioo ℓ₀ ℓ₁ ×ˢ Ioo r₁ r₂) := isOpen_Ioo.prod isOpen_Ioo
  have hχx : ContDiffAt ℝ ∞ (Function.uncurry χ) x := hχ.contDiffAt (hD.mem_nhds hx)
  have hposx := hpos x.1 hx.1 x.2 hx.2
  have hA := hmono x.1 hx.1 x.2 hx.2
  obtain ⟨e, hΦ, he⟩ := hasFDerivAt_leafPoint (hχx.differentiableAt (by simp))
    hposx.2.ne' hposx.1.ne' hA.ne'
  have hcΦ : ContDiffAt ℝ ∞ (leafPoint χ) x := by
    have hleaf : leafPoint χ = fun y ↦ (Function.uncurry χ y ^ 2, y.2 ^ 2) := by
      funext y
      rw [leafPoint_def, Function.uncurry_apply_pair]
    rw [hleaf]
    exact (hχx.pow 2).prodMk (contDiffAt_snd.pow 2)
  obtain ⟨hc, hd⟩ := contDiffAt_levelFun hD (injOn_leafPoint (hχ.of_le (by simp)) hpos hmono) hx
    hcΦ hΦ
  refine ⟨hc, fun a b ↦ ?_⟩
  rw [hd, he]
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
  refine ⟨levelFun (leafPoint χ) (Ioo ℓ₀ ℓ₁ ×ˢ Ioo r₁ r₂), fun ℓ hℓ r hr ↦ ?_⟩
  have hx : (ℓ, r) ∈ Ioo ℓ₀ ℓ₁ ×ˢ Ioo r₁ r₂ := ⟨hℓ, hr⟩
  obtain ⟨hH, hdH⟩ := contDiffAt_levelFun_leafPoint hχ hpos hmono hx
  have hval := levelFun_apply (injOn_leafPoint (hχ.of_le (by simp)) hpos hmono) hx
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
      ∀ {k m : ℕ} (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)),
        shape p = (χ ℓ r ^ 2, r ^ 2) → ∀ v, v ≠ 0 → fderiv ℝ (φ ∘ shape) p v = 0 →
          fderiv ℝ (φ ∘ shape) p (I • v) = 0 → 0 < (leviForm (φ ∘ shape) p v v).re := by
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
  intro k m p hp v hv hv₁ hv₂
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
  refine re_leviForm_comp_shape_pos_of_fderiv_eq_smul hp (hG.of_le (by simp))
    (hH.of_le (by simp)) (shapeGraph_sq_sq hc.le hr0.le)
    (fderiv_shapeGraph_comp_shape_ne_zero (hχr.differentiableAt (by simp)) hc hr0 hp)
    (one_div_pos.2 hA) hdφ (eventually_eq_of_shapeGraph_eq_zero (c₀ := -ℓ) hr0 hc ?_)
    (fun u hu hu₁ hu₂ ↦ hconvx.re_leviForm_pos (hχr.of_le (by simp)) hp hu hu₁ hu₂) hv hv₁ hv₂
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
      ∀ {k m : ℕ} (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)),
        shape p = (R ^ 2, ρ ℓ R ^ 2) → ∀ v, v ≠ 0 → fderiv ℝ (φ ∘ shape) p v = 0 →
          fderiv ℝ (φ ∘ shape) p (I • v) = 0 → 0 < (leviForm (φ ∘ shape) p v v).re := by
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
  intro k m p hp v hv0 hv₁ hv₂
  have hρℓ : ContDiffAt ℝ ∞ (ρ ℓ) R :=
    (hρ.contDiffAt (x := (ℓ, R)) ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hℓ, hR⟩)).uncurry_left
  have hG : ContDiffAt ℝ ∞ (shapeGraphOverR (ρ ℓ)) (R ^ 2, ρ ℓ R ^ 2) :=
    contDiffAt_shapeGraphOverR (by rwa [Real.sqrt_sq hR0.le]) (by positivity) (by positivity)
  refine re_leviForm_comp_shape_pos_of_fderiv_eq_smul hp (hG.of_le (by simp)) (hφc.of_le (by simp))
    (shapeGraphOverR_sq_sq hR0.le hr0.le)
    (fderiv_shapeGraphOverR_comp_shape_ne_zero (hρℓ.differentiableAt (by simp)) hR0 hr0 hp)
    (c := 1 / -deriv (fun ℓ' ↦ ρ ℓ' R) ℓ) (one_div_pos.2 (neg_pos.2 hA)) ?_
    (eventually_eq_of_shapeGraphOverR_eq_zero hR0 hr0
      (Filter.eventually_of_mem (Ioo_mem_nhds hR.1 hR.2) hval))
    (fun u hu hu₁ hu₂ ↦ hconvx.re_leviForm_pos (hρℓ.of_le (by simp)) hp hu hu₁ hu₂) hv0 hv₁ hv₂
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
  (x.2, T x.1 x.2)

private theorem graphPoint_mk (T : ℝ → ℝ → ℝ) (u s : ℝ) : graphPoint T (u, s) = (s, T u s) :=
  (rfl)

/-- Where `∂T/∂u < 0`, the map `(u, s) ↦ (s, T u s)` is injective on the product of intervals. -/
private theorem injOn_graphPoint
    (hT : ContDiffOn ℝ 1 (Function.uncurry T) (Ioo a b ×ˢ Ioo s₁ s₂))
    (hmono : ∀ u ∈ Ioo a b, ∀ s ∈ Ioo s₁ s₂, deriv (fun u' ↦ T u' s) u < 0) :
    InjOn (graphPoint T) (Ioo a b ×ˢ Ioo s₁ s₂) := by
  rintro ⟨u, s⟩ ⟨hu, hs⟩ ⟨u', s'⟩ ⟨hu', hs'⟩ h
  rw [graphPoint_mk, graphPoint_mk, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  have hT' : ContDiffOn ℝ 1 (Function.uncurry fun u s ↦ -T u s) (Ioo a b ×ˢ Ioo s₁ s₂) := by
    simpa [Function.uncurry_def] using hT.neg
  have hanti := strictMonoOn_shapeFamily hT' (fun u hu s hs ↦ by
    rw [deriv.fun_neg]
    exact neg_pos.2 (hmono u hu s hs)) hs
  exact Prod.ext (hanti.injOn hu hu' (by rw [h])) rfl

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
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (fderiv ℝ (Function.uncurry T) (u, s))
  let L' : ℝ × ℝ →L[ℝ] ℝ × ℝ := ((1 / A) • ContinuousLinearMap.snd ℝ ℝ ℝ -
    (B / A) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hL (x y : ℝ) : L (x, y) = (y, x * A + y * B) := by
    simp only [L, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_snd', hDlin]
  have hL' (x y : ℝ) : L' (x, y) = ((y - B * x) / A, x) := by
    simp only [L', ContinuousLinearMap.prod_apply, sub_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, Prod.mk.injEq]
    exact ⟨by ring, trivial⟩
  have hL'L : L'.comp L = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    refine ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ ?_
    rw [ContinuousLinearMap.comp_apply, hL, hL', ContinuousLinearMap.id_apply, Prod.mk.injEq]
    exact ⟨by field_simp; ring, rfl⟩
  have hLL' : L.comp L' = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    refine ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ ?_
    rw [ContinuousLinearMap.comp_apply, hL', hL, ContinuousLinearMap.id_apply, Prod.mk.injEq]
    exact ⟨rfl, by field_simp; ring⟩
  refine ⟨ContinuousLinearEquiv.ofContinuousLinearMap L L' hLL' hL'L, ?_, fun x y ↦ ?_⟩
  · rw [ContinuousLinearEquiv.toContinuousLinearMap_ofContinuousLinearMap]
    have hg : graphPoint T = fun z ↦ (z.2, Function.uncurry T z) := by
      funext z
      rw [graphPoint, Function.uncurry_def]
    rw [hg]
    exact hasFDerivAt_snd.prodMk hd.hasFDerivAt
  · rw [ContinuousLinearEquiv.symm_ofContinuousLinearMap,
      ContinuousLinearEquiv.coe_ofContinuousLinearMap, hL']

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
        ∀ {k m : ℕ} (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)),
          shape p = (s, T u s) → ∀ v, v ≠ 0 → fderiv ℝ (φ ∘ shape) p v = 0 →
            fderiv ℝ (φ ∘ shape) p (I • v) = 0 → 0 < (leviForm (φ ∘ shape) p v v).re) := by
  have hD : IsOpen (Ioo a b ×ˢ Ioo s₁ s₂) := isOpen_Ioo.prod isOpen_Ioo
  have hinj := injOn_graphPoint (hT.of_le (by simp)) hmono
  refine ⟨levelFun (graphPoint T) (Ioo a b ×ˢ Ioo s₁ s₂), fun u hu s hs ↦ ?_⟩
  set φ := levelFun (graphPoint T) (Ioo a b ×ˢ Ioo s₁ s₂)
  have hx : (u, s) ∈ Ioo a b ×ˢ Ioo s₁ s₂ := ⟨hu, hs⟩
  have hTx : ContDiffAt ℝ ∞ (Function.uncurry T) (u, s) := hT.contDiffAt (hD.mem_nhds hx)
  have hA := hmono u hu s hs
  obtain ⟨e, hΦ, he⟩ := hasFDerivAt_graphPoint (hTx.differentiableAt (by simp)) hA.ne
  have hcΦ : ContDiffAt ℝ ∞ (graphPoint T) (u, s) := by
    have hg : graphPoint T = fun z ↦ (z.2, Function.uncurry T z) := by
      funext z
      rw [graphPoint, Function.uncurry_def]
    rw [hg]
    exact contDiffAt_snd.prodMk hTx
  obtain ⟨hc, hd⟩ := contDiffAt_levelFun hD hinj hx hcΦ hΦ
  rw [graphPoint_mk] at hc hd
  have hdφ (x y : ℝ) : fderiv ℝ φ (s, T u s) (x, y) =
      (deriv (T u) s * x - y) / deriv (fun u' ↦ T u' s) u := by
    rw [hd, he]
    ring
  have hval : ∀ s' ∈ Ioo s₁ s₂, φ (s', T u s') = -u := fun s' hs' ↦ by
    rw [← graphPoint_mk]
    exact levelFun_apply hinj ⟨hu, hs'⟩
  refine ⟨hval s hs, hc, by rw [hdφ]; ring, by rw [hdφ]; ring, ?_⟩
  intro hpos hconv k m p hp v hv hv₁ hv₂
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
  refine re_leviForm_comp_shape_pos_of_fderiv_eq_smul hp (hGc.of_le (by simp))
    (hc.of_le (by simp)) (by simp only [hG, sub_self]) ?_ (div_pos_of_neg_of_neg (by norm_num) hA)
    hφG hlevel (fun w hw _ _ ↦ isStrictlyPlurisubharmonicAt_iff.1 hpsh w hw) hv hv₁ hv₂
  refine fderiv_comp_shape_ne_zero (by rw [hp]; exact hGd.differentiableAt) (by rw [hp]; exact hpos)
    ?_
  rw [hp, hGd.fderiv, sub_apply, smul_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.coe_fst', smul_eq_mul, mul_zero, sub_zero]
  exact one_ne_zero

end OverS

end SymplecticGeometry

end
