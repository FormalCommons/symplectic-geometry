/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Liouville.Correction
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Liouville.Filling
public import SymplecticGeometry.Geometry.Symplectic.Liouville.Truncation
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.SpecialFunctions.Sqrt
import SymplecticGeometry.Geometry.Manifold.VectorField.Pullback
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Topology.ContinuousMap.CodRestrict
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Deriv
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import SymplecticGeometry.Geometry.Manifold.RegularValue.SublevelInterior

/-!
# The complement of the zero set as a Liouville domain

This file is for Giroux's Proposition 5: the complement of the zero set of the section `s` is the
interior of a Liouville domain `F`, built from the region `W_ε` outside a thin tube around the
zero set (`Complement/Liouville/Filling.lean`) by attaching a part of the end of its completion.
On that end, the map to the complement follows the radial integral curves of the Liouville field
`X' = correctedLiouvilleField` of the corrected primitive of Giroux's Lemma 7.

So far it contains these radial curves, the collar of `W_ε` along them, the radial map along
them as a local diffeomorphism, and the map `q` from a truncation of the completion of `W_ε` to
`M`, with the diffeomorphism it gives from the interior of that truncation onto the complement.
For `0 < k` and `0 < ε` with `π k ε² < 1`, the radius
`ρ = radialRadius k ε` is `ρ t = √((1 - (1 - π k ε²) eᵗ) / (π k))`: it solves
`π k ρ(t)² = 1 - (1 - π k ε²) eᵗ`, starts at `ρ 0 = ε`, is positive and strictly decreasing for
`t < T = -log (1 - π k ε²)`, vanishes at `T`, and satisfies `ρ' = (π ρ² - 1/k) / (2 π ρ)` there.
This derivative is the component along `ℝ` of the Liouville field
`X₀ = sphereLiouvilleField IB k` of the model primitive at `(φ, ρ)`, which is `0` along `S`; so
`t ↦ (φ, ρ t)` is an integral curve of `X₀` on `S × ℝ`.

In the setting of Giroux's Lemma 7, with the band `|r| < r₁` inside `polarQuotientOpens` and the
pull-back of the corrected primitive along `g = tubePolarMap` equal to the model primitive for
`0 < r < r₁`, the field `X'` at `g (φ, r)` is `dg (X₀ (φ, r))`
(`PowerBundle.correctedLiouvilleField_tubePolarMap`). By the chain rule, the curve
`t ↦ g (φ, ρ t)`, read in `nonzeroOpens hs`, is then an integral curve of `X'` on the times
`t < T` with `ρ t < r₁`.

Let `W_ε = {F ≤ c}` be the strong filling of
`PowerBundle.isStrongFilling_correctedLiouvilleField_scalarRegularSublevel`, whose boundary is the
image of the slice `r = ε`, identified with `S` by `PowerBundle.tubeSliceDiffeomorph`. Read in
`nonzeroOpens hs` through the inclusion, whose differential is invertible, the collar flow of
`W_ε` from the boundary point of a frame `φ` is an integral curve of `X'` on `(-collarWidth, 0]`
ending at `g (φ, ε)`. Since `ρ 0 = ε`, the radial curve `t ↦ g (φ, ρ t)` is one as well, on the
times where `ρ t < r₁`. As `ρ` decreases, these times form an interval, so Tau Ceti's uniqueness
of integral curves on a preconnected set with a common value at an endpoint
(`IsMIntegralCurveOn.eqOn_of_isPreconnected`) makes the two curves agree there. The end of the
completion of `W_ε` starts inside the collar, so this lets the radial curves describe it.

The map `q` (`PowerBundle.truncationMap`) is stated for any strong filling `W` with a continuous
map `ι : W → M` and a homeomorphism `e : S ≃ ∂W` with `ι (e φ) = Ψ (discBundlePolar (φ, ε))`,
such as `W_ε` with the inclusion and `tubeSliceDiffeomorph`. It is the restriction to the part
`W' = {completionHeight ≤ T}` of a continuous map on the whole completion
(`PowerBundle.completionMap`), which is `ι` on `W` and `Ψ (discBundlePolar (e⁻¹ x, ρ s))` at the
point `(s, x)` of the end with `s ≥ 0`. That map is glued along `∂W` from these two continuous
pieces (`IsStrongFilling.completionGlue`), which agree there since `ρ 0 = ε`; the end is used only
for `s ≥ 0`, where the radius stays in `[0, ε]`. At
`T = -log (1 - π k ε²)` the radius vanishes, so `q (T, x)` is the point of the zero set over the
base point of `e⁻¹ x`, when `Ψ` sends the zero section to `f`.

When `ι` sends the collar of `W` along the radial curves, as for `W_ε`, the formula
`Ψ (discBundlePolar (e⁻¹ x, ρ s))` extends to the times `s > -collarWidth` of the end with
`ρ s < r₁`, because there the end is the collar. On the charted interior of `W'`, for
`T ≤ -log (1 - π k ε²)`, the map `q` avoids the zero set: on `W` when `ι` does, and on the end
`[0, T) × ∂W` because the radius is positive there. So `q` restricts to a continuous map from
that interior to `nonzeroOpens hs` (`PowerBundle.truncationInteriorMap`), through Tau Ceti's
`ContinuousMap.codRestrict`.

Since the inclusion of the charted interior of the truncation into the completion is a local
diffeomorphism (`TauCeti.isLocalDiffeomorph_coe_interior_scalarRegularSublevel`), that
restriction is one at a point exactly when `completionMap` is one at its image in the completion.
Take `p` interior to `W` with `ι` a local diffeomorphism at `p`, as the inclusion of `W_ε` is.
Near `toCompletion p` the map `completionMap` is `ι` read through the inclusion of `W` in its
completion, a local diffeomorphism on the interior of `W`
(`IsStrongFilling.isLocalDiffeomorphAt_toCompletion`). So `completionMap` is a local
diffeomorphism at `toCompletion p` (`PowerBundle.isLocalDiffeomorphAt_completionMap_toCompletion`).

Below `T`, the radius is a smooth local diffeomorphism of `ℝ`
(`isLocalDiffeomorphAt_radialRadius`): it is the square root of a positive smooth function there,
(`contDiffOn_radialRadius`), and its derivative does not vanish since `π k ρ² < 1`
(`mul_sq_radialRadius_lt_one`), so the inverse function theorem in one variable
`HasDerivAt.isLocalDiffeomorphAt` applies. Hence, for a
diffeomorphism `e : S ≃ N` onto any manifold, such as `tubeSliceDiffeomorph` onto `∂W`, the radial
map `(t, x) ↦ Ψ (discBundlePolar (e⁻¹ x, ρ t))` on `ℝ × N` is a local diffeomorphism at the points
with `t < T` whose polar point lies in the source of `Ψ`: it is the swap of the factors, then
the product of `e⁻¹` and `ρ`, then the polar coordinates `discBundlePolarPartialDiffeomorph`,
then `Ψ`.

The map `completionMap` is also a local diffeomorphism at the points `(t, x)` of the end with
`0 ≤ t < T`, when `e` is such a diffeomorphism and the collar of `W` runs along the radial
curves. Near `(t, x)`, the composite of `completionMap` with the end map `completionEnd` is the
radial map, by the end formula below the collar, which also covers the negative times near
`t = 0`. Since `completionEnd` is a local diffeomorphism there
(`IsStrongFilling.isLocalDiffeomorphOn_completionEnd`), Tau Ceti's
`IsLocalDiffeomorphAt.of_comp_right` makes `completionMap` one at `completionEnd (t, x)`
(`PowerBundle.isLocalDiffeomorphAt_completionMap_completionEnd`), with no truncation involved.

Since the charted interior of the truncation is made of these two kinds of points
(`IsStrongFilling.interior_setOf_completionHeight_le`), the two pointwise results together make
`completionMap` a local diffeomorphism at the image of each of its points, when `ι` is one at each
interior point of `W` (`PowerBundle.isLocalDiffeomorphAt_completionMap_of_mem_interior`), and
`isLocalDiffeomorphAt_truncationInteriorMap_iff` passes this on to `q`.

For `T = -log (1 - π k ε²) > 0`, the map `q` on that interior is also a bijection onto
`nonzeroOpens hs`, under two hypotheses that the region `W_ε` satisfies: no point of `W` goes to a
point `Ψ (discBundlePolar (φ, r))` with `0 < r < ε`, and every point of the complement is either
in the image of `ι` or such a point. For injectivity, two points of the end below `T` with the
same image agree, since `ρ` is injective there and polar coordinates followed by `Ψ` are
injective on the band (`injOn_discBundlePolar_radialRadius`); a point of the end at a time `t > 0`
is sent to the band, so off the image of `ι`, while the end at `t = 0` is `∂W`. For surjectivity,
a point of the image of `ι` comes from the interior of `W` or from its boundary, which is the end
at `t = 0`, inside the interior of the truncation as `T > 0`; a point of the band at a radius
`r ∈ (0, ε)` is reached at a time `t ∈ [0, T)` with `ρ t = r`, by intermediate values between
`ρ 0 = ε` and `ρ T = 0`. A bijective local diffeomorphism is a diffeomorphism
(`IsLocalDiffeomorph.diffeomorphOfBijective`), which gives `truncationInteriorDiffeomorph`.

## Main results

* `SymplecticGeometry.radialRadius`: the radius `ρ`, with `radialRadius_zero`,
  `mul_sq_radialRadius`, `mul_sq_radialRadius_lt_one`, `radialRadius_pos`,
  `radialRadius_neg_log`, `neg_log_one_sub_pi_mul_sq_pos`, `strictAntiOn_radialRadius`,
  `exists_Ioo_subset_radialRadius_lt`,
  `contDiffOn_radialRadius` and
  `hasDerivAt_radialRadius`.
* `SymplecticGeometry.isLocalDiffeomorphAt_radialRadius`: below `T`, the radius is a local
  diffeomorphism.
* `SymplecticGeometry.PowerBundle.isLocalDiffeomorphAt_discBundlePolar_radialRadius`: the radial
  map `(t, x) ↦ Ψ (discBundlePolar (e⁻¹ x, ρ t))` is a local diffeomorphism below `T`.
* `SymplecticGeometry.PowerBundle.radialMap`: the radial map `(t, x) ↦ g (e⁻¹ x, ρ t)` into
  `nonzeroOpens hs`, with `coe_radialMap_apply` and `coe_radialMap_apply_of_pos`.
* `SymplecticGeometry.PowerBundle.isMIntegralCurveOn_correctedLiouvilleField_radialMap`: the
  lines `t ↦ radialMap (t, x)` are integral curves of `X'`.
* `SymplecticGeometry.PowerBundle.coe_collarFlow_tubeSliceDiffeomorph`: the collar of the strong
  filling `W_ε` runs along these curves.
* `SymplecticGeometry.PowerBundle.completionMap`: the map on the whole completion, with
  `completionMap_toCompletion` and `completionMap_completionEnd`.
* `SymplecticGeometry.PowerBundle.truncationMap`: the map `q`, its restriction, with
  `truncationMap_toCompletion`, `truncationMap_completionEnd` and
  `truncationMap_completionEnd_neg_log`.
* `SymplecticGeometry.PowerBundle.completionMap_completionEnd_of_collarFlow`: the end formula
  below the collar.
* `SymplecticGeometry.PowerBundle.truncationInteriorMap`: the map `q` from the interior of the
  truncation to the complement of the zero set, with `truncationMap_mem_nonzeroOpens`,
  `coe_truncationInteriorMap_apply` and `val_comp_truncationInteriorMap`.
* `SymplecticGeometry.PowerBundle.isLocalDiffeomorphAt_truncationInteriorMap_iff`: it is a local
  diffeomorphism at a point exactly when `completionMap` is one at its image in the completion.
* `SymplecticGeometry.PowerBundle.isLocalDiffeomorphAt_completionMap_toCompletion`: the map
  `completionMap` is a local diffeomorphism at `toCompletion p`, for `p` interior to `W` with `ι`
  a local diffeomorphism at `p`.
* `SymplecticGeometry.PowerBundle.isLocalDiffeomorphAt_completionMap_completionEnd`: the map
  `completionMap` is a local diffeomorphism at the points of the end below `T`.
* `SymplecticGeometry.PowerBundle.isLocalDiffeomorphAt_completionMap_of_mem_interior`: the map
  `completionMap` is a local diffeomorphism at the image of each point of the charted interior of
  the truncation.
* `SymplecticGeometry.PowerBundle.isLocalDiffeomorph_truncationInteriorMap`: the map `q` is a
  local diffeomorphism on the whole charted interior of the truncation.
* `SymplecticGeometry.PowerBundle.injective_truncationInteriorMap` and
  `SymplecticGeometry.PowerBundle.surjective_truncationInteriorMap`: for `T = -log (1 - π k ε²)`,
  it is a bijection onto the complement of the zero set.
* `SymplecticGeometry.PowerBundle.truncationInteriorDiffeomorph`: the diffeomorphism of the
  charted interior of the truncation onto the complement of the zero set, whose function is
  `truncationInteriorMap` (`coe_truncationInteriorDiffeomorph`), and which is `completionMap` read
  in `M` (`val_comp_truncationInteriorDiffeomorph`).

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section A, proof
  of Proposition 5.
-/

public section

noncomputable section

open Bundle Set TauCeti TauCeti.OrthonormalFrameBundle Real
open scoped Manifold ContDiff Topology

namespace SymplecticGeometry

/-! ### The radius along the radial curves -/

section Radius

variable {k ε t : ℝ}

/-- The **radius of the radial integral curves**: for `k > 0` and `ε > 0` with `π k ε² < 1`,
the function `ρ t = √((1 - (1 - π k ε²) eᵗ) / (π k))`, so that `π k ρ(t)² = 1 - (1 - π k ε²) eᵗ`
for `t ≤ -log (1 - π k ε²)`, with `ρ 0 = ε`. It solves `ρ' = (π ρ² - 1/k) / (2 π ρ)` where it is
positive. Past `-log (1 - π k ε²)` it is `0`. -/
def radialRadius (k ε t : ℝ) : ℝ :=
  √((1 - (1 - π * k * ε ^ 2) * exp t) / (π * k))

theorem radialRadius_def (k ε t : ℝ) :
    radialRadius k ε t = √((1 - (1 - π * k * ε ^ 2) * exp t) / (π * k)) :=
  (rfl)

/-- Up to `T = -log (1 - π k ε²)`, the radius solves `π k ρ(t)² = 1 - (1 - π k ε²) eᵗ`. -/
theorem mul_sq_radialRadius (hk : 0 < k) (hε : π * k * ε ^ 2 < 1)
    (ht : t ≤ -log (1 - π * k * ε ^ 2)) :
    π * k * radialRadius k ε t ^ 2 = 1 - (1 - π * k * ε ^ 2) * exp t := by
  have hA : 0 < 1 - π * k * ε ^ 2 := by linarith
  have hle : (1 - π * k * ε ^ 2) * exp t ≤ 1 := by
    calc (1 - π * k * ε ^ 2) * exp t ≤ (1 - π * k * ε ^ 2) * exp (-log (1 - π * k * ε ^ 2)) :=
          mul_le_mul_of_nonneg_left (exp_le_exp.2 ht) hA.le
      _ = 1 := by rw [exp_neg, exp_log hA, mul_inv_cancel₀ hA.ne']
  have hπk : 0 < π * k := mul_pos pi_pos hk
  rw [radialRadius_def, sq_sqrt (div_nonneg (by linarith) hπk.le)]
  field_simp

/-- Before `T = -log (1 - π k ε²)`, the radius satisfies `π k ρ(t)² < 1`. -/
theorem mul_sq_radialRadius_lt_one (hk : 0 < k) (hε : π * k * ε ^ 2 < 1)
    (ht : t < -log (1 - π * k * ε ^ 2)) : π * k * radialRadius k ε t ^ 2 < 1 := by
  rw [mul_sq_radialRadius hk hε ht.le]
  linarith [mul_pos (sub_pos.2 hε) (exp_pos t)]

/-- The radius starts at `ρ 0 = ε`. -/
@[simp]
theorem radialRadius_zero (hk : 0 < k) (hε : 0 ≤ ε) : radialRadius k ε 0 = ε := by
  have hπk : π * k ≠ 0 := (mul_pos pi_pos hk).ne'
  rw [radialRadius_def, exp_zero, mul_one, sub_sub_cancel, mul_div_cancel_left₀ _ hπk,
    sqrt_sq hε]

/-- The radius vanishes at `T = -log (1 - π k ε²)`. -/
theorem radialRadius_neg_log (hε : π * k * ε ^ 2 < 1) :
    radialRadius k ε (-log (1 - π * k * ε ^ 2)) = 0 := by
  have hA : 0 < 1 - π * k * ε ^ 2 := by linarith
  rw [radialRadius_def, exp_neg, exp_log hA, mul_inv_cancel₀ hA.ne', sub_self, zero_div,
    sqrt_zero]

/-- Before `T = -log (1 - π k ε²)`, the radius is positive. -/
theorem radialRadius_pos (hk : 0 < k) (hε : π * k * ε ^ 2 < 1)
    (ht : t < -log (1 - π * k * ε ^ 2)) : 0 < radialRadius k ε t := by
  have hA : 0 < 1 - π * k * ε ^ 2 := by linarith
  have hlt : (1 - π * k * ε ^ 2) * exp t < 1 := by
    calc (1 - π * k * ε ^ 2) * exp t < (1 - π * k * ε ^ 2) * exp (-log (1 - π * k * ε ^ 2)) :=
          mul_lt_mul_of_pos_left (exp_lt_exp.2 ht) hA
      _ = 1 := by rw [exp_neg, exp_log hA, mul_inv_cancel₀ hA.ne']
  rw [radialRadius_def, sqrt_pos]
  exact div_pos (by linarith) (mul_pos pi_pos hk)

/-- Before `T = -log (1 - π k ε²)`, the radius is strictly decreasing. -/
theorem strictAntiOn_radialRadius (hk : 0 < k) (hε : π * k * ε ^ 2 < 1) :
    StrictAntiOn (radialRadius k ε) (Iio (-log (1 - π * k * ε ^ 2))) := by
  intro t _ u hu htu
  have hA : 0 < 1 - π * k * ε ^ 2 := by linarith
  have hu' := radialRadius_pos hk hε hu
  rw [radialRadius_def, sqrt_pos] at hu'
  rw [radialRadius_def, radialRadius_def]
  refine sqrt_lt_sqrt hu'.le (div_lt_div_of_pos_right ?_ (mul_pos pi_pos hk))
  linarith [mul_lt_mul_of_pos_left (exp_lt_exp.2 htu) hA]

/-- The radius is nonnegative. -/
theorem radialRadius_nonneg (k ε t : ℝ) : 0 ≤ radialRadius k ε t :=
  sqrt_nonneg _

/-- The radius is continuous. -/
@[fun_prop]
theorem continuous_radialRadius (k ε : ℝ) : Continuous (radialRadius k ε) := by
  simp only [funext (radialRadius_def k ε)]
  fun_prop

/-- At nonnegative times, the radius is at most `ε`. -/
theorem radialRadius_le (hk : 0 < k) (hε : 0 ≤ ε) (hkε : π * k * ε ^ 2 ≤ 1) (ht : 0 ≤ t) :
    radialRadius k ε t ≤ ε := by
  have hπk : 0 < π * k := mul_pos pi_pos hk
  rw [radialRadius_def]
  refine (sqrt_le_sqrt ((div_le_iff₀ hπk).2 ?_)).trans_eq (sqrt_sq hε)
  nlinarith [mul_nonneg (sub_nonneg.2 hkε) (sub_nonneg.2 (one_le_exp ht))]

/-- Before `T = -log (1 - π k ε²)`, the radius is smooth. -/
theorem contDiffOn_radialRadius (hk : 0 < k) (hε : π * k * ε ^ 2 < 1) :
    ContDiffOn ℝ ∞ (radialRadius k ε) (Iio (-log (1 - π * k * ε ^ 2))) := by
  rw [funext (radialRadius_def k ε)]
  refine ContDiffOn.sqrt (by fun_prop) fun u hu ↦ ?_
  have := radialRadius_pos hk hε hu
  rw [radialRadius_def, sqrt_pos] at this
  exact this.ne'

/-- Before `T = -log (1 - π k ε²)`, the radius solves `ρ' = (π ρ² - 1/k) / (2 π ρ)`. -/
theorem hasDerivAt_radialRadius (hk : 0 < k) (hε : π * k * ε ^ 2 < 1)
    (ht : t < -log (1 - π * k * ε ^ 2)) :
    HasDerivAt (radialRadius k ε)
      ((π * radialRadius k ε t ^ 2 - k⁻¹) / (2 * π * radialRadius k ε t)) t := by
  have hρ := radialRadius_pos hk hε ht
  have hsq := mul_sq_radialRadius hk hε ht.le
  have hpos := hρ
  rw [radialRadius_def, sqrt_pos] at hpos
  have hu : HasDerivAt (fun t ↦ (1 - (1 - π * k * ε ^ 2) * exp t) / (π * k))
      (-((1 - π * k * ε ^ 2) * exp t) / (π * k)) t := by
    simpa using (((hasDerivAt_exp t).const_mul (1 - π * k * ε ^ 2)).const_sub 1).div_const
      (π * k)
  convert hu.sqrt hpos.ne' using 1
  · exact funext fun u ↦ radialRadius_def k ε u
  rw [← radialRadius_def]
  have h2 : (1 - π * k * ε ^ 2) * exp t = 1 - π * k * radialRadius k ε t ^ 2 := by linarith
  rw [h2]
  field_simp
  ring

/-- Before `T = -log (1 - π k ε²)`, the radius is a smooth local diffeomorphism of `ℝ`: it is
smooth there, and its derivative `(π ρ² - 1/k) / (2 π ρ)` does not vanish since `π k ρ² < 1`. -/
theorem isLocalDiffeomorphAt_radialRadius (hk : 0 < k) (hε : π * k * ε ^ 2 < 1)
    (ht : t < -log (1 - π * k * ε ^ 2)) :
    IsLocalDiffeomorphAt 𝓘(ℝ) 𝓘(ℝ) ∞ (radialRadius k ε) t := by
  have hlt := mul_sq_radialRadius_lt_one hk hε ht
  have hne : (π * radialRadius k ε t ^ 2 - k⁻¹) / (2 * π * radialRadius k ε t) ≠ 0 := by
    have hρ := radialRadius_pos hk hε ht
    refine div_ne_zero (sub_ne_zero.2 (ne_of_lt ?_)) (by positivity)
    rw [← one_div, lt_div_iff₀ hk]
    linarith
  exact (hasDerivAt_radialRadius hk hε ht).isLocalDiffeomorphAt (contDiffOn_radialRadius hk hε)
    isOpen_Iio ht (by simp) hne

/-- For `0 < k`, `0 < ε` and `π k ε² < 1`, the time `T = -log (1 - π k ε²)`, where the radius
vanishes, is positive. -/
theorem neg_log_one_sub_pi_mul_sq_pos (hk : 0 < k) (hε : 0 < ε) (hkε : π * k * ε ^ 2 < 1) :
    0 < -log (1 - π * k * ε ^ 2) := by
  have := mul_pos (mul_pos pi_pos hk) (pow_pos hε 2)
  exact neg_pos.2 (log_neg (by linarith) (by linarith))

/-- For `0 < k`, `0 < ε < r₁` and `π k ε² < 1`, each time `t < T = -log (1 - π k ε²)` with
`ρ t < r₁`, `ρ = radialRadius k ε`, lies with `0` in an interval `(a, T)` on which `ρ < r₁`. -/
theorem exists_Ioo_subset_radialRadius_lt {r₁ : ℝ} (hk : 0 < k) (hε : 0 < ε)
    (hkε : π * k * ε ^ 2 < 1) (hεr : ε < r₁) (ht : t < -log (1 - π * k * ε ^ 2))
    (htr : radialRadius k ε t < r₁) :
    ∃ a, t ∈ Ioo a (-log (1 - π * k * ε ^ 2)) ∧ (0 : ℝ) ∈ Ioo a (-log (1 - π * k * ε ^ 2)) ∧
      Ioo a (-log (1 - π * k * ε ^ 2)) ⊆
        {s | s < -log (1 - π * k * ε ^ 2) ∧ radialRadius k ε s < r₁} := by
  have hT := neg_log_one_sub_pi_mul_sq_pos hk hε hkε
  have hm : radialRadius k ε (min t 0) < r₁ := by
    rcases min_choice t 0 with h | h <;> rw [h]
    · exact htr
    · rwa [radialRadius_zero hk hε.le]
  obtain ⟨a, ha, har⟩ := ((continuous_radialRadius k ε).continuousAt.eventually
    (gt_mem_nhds hm)).exists_lt
  have haT : a < -log (1 - π * k * ε ^ 2) := ha.trans_le ((min_le_right _ _).trans hT.le)
  refine ⟨a, ⟨ha.trans_le (min_le_left _ _), ht⟩, ⟨ha.trans_le (min_le_right _ _), hT⟩,
    fun s hs ↦ ⟨hs.2, ?_⟩⟩
  exact ((strictAntiOn_radialRadius hk hkε) haT hs.2 hs.1).trans har

end Radius

/-! ### The radial integral curves of the corrected Liouville field -/

attribute [local instance] finrank_real_complex_fact'

namespace PowerBundle

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {Q : B → Type*} [TopologicalSpace (TotalSpace Circle Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle Circle Q] [∀ b, MulAction Circleᵐᵒᵖ (Q b)] [PrincipalBundle Circle Q]
  [ContMDiffFiberBundle ∞ Circle Q IB (𝓡 1)] [FiniteDimensional ℝ EB] [IB.Boundaryless] {k : ℤ}

attribute [local instance] SymplecticGeometry.Bundle.contMDiffFiberBundle_circleFiber

omit [IsManifold IB ∞ B] [FiniteDimensional ℝ EB] [IB.Boundaryless]
  [ContMDiffFiberBundle ∞ Circle Q IB (𝓡 1)] in
/-- **The radial integral curves of the model Liouville field.** For `0 < k`, `π k ε² < 1` and a
frame `φ` of `S`, the curve `t ↦ (φ, ρ t)` in `S × ℝ`, with `ρ = radialRadius k ε`, is an
integral curve of the Liouville field `X₀ = sphereLiouvilleField IB k` of the model primitive
for `t < -log (1 - π k ε²)`. -/
theorem isMIntegralCurveOn_sphereLiouvilleField_radialRadius (hk : 0 < k) {ε : ℝ}
    (hε : π * k * ε ^ 2 < 1)
    (φ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ)) :
    IsMIntegralCurveOn (fun t ↦ (φ, radialRadius k ε t)) (sphereLiouvilleField IB k)
      (Iio (-log (1 - π * k * ε ^ 2))) := by
  have hk' : (0 : ℝ) < k := Int.cast_pos.2 hk
  intro t hT
  have hρ := (radialRadius_pos hk' hε hT).ne'
  refine (HasMFDerivAt.prodMk_curve (I := IB.prod (𝓡 1)) (I' := 𝓘(ℝ))
    (v := sphereLiouvilleField IB k (φ, radialRadius k ε t)) ?_ ?_).hasMFDerivWithinAt
  · rw [sphereLiouvilleField_fst]
    exact (hasMFDerivAt_const (I := 𝓘(ℝ)) (I' := IB.prod (𝓡 1)) φ t).congr_mfderiv
      (by ext1; exact (smul_zero (1 : ℝ)).symm)
  · convert (hasDerivAt_radialRadius hk' hε hT).hasFDerivAt.hasMFDerivAt using 2
    rw [sphereLiouvilleField_snd]
    field_simp [hρ]
    -- `smulRight 1 x` is `toSpanSingleton ℝ x`, but here `x` is read in `TangentSpace 𝓘(ℝ) _`,
    -- which is `ℝ` only by definition, so `smulRight_one_eq_toSpanSingleton` does not rewrite it.
    rfl

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1}
  {s : Π x, PowerBundle P k x} {σ : SmoothTwoForm I M}
  (f : C^∞⟮IB, B; I, M⟯)
  {Ψ : haveI := nonempty_fiber_of_nonempty Circle P
    PartialDiffeomorph (IB.prod 𝓘(ℝ, PowerModel k)) I
      (discBundleOpens ((f : B → M) *ᵖ P) k) M ∞}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- **The radial map.** For a band `|r| < r₁` inside `polarQuotientOpens`, a radius
`0 < ε < r₁` and a bijection `e` from the frames `S` onto a type `Z`, the map
`ℝ × Z → nonzeroOpens hs` that sends `(t, x)` to `Ψ (discBundlePolar (e⁻¹ x, ρ t))`,
`ρ = radialRadius k ε`, where `0 < ρ t < r₁`, and to `Ψ (discBundlePolar (e⁻¹ x, ε))` elsewhere
(`coe_radialMap_apply`). -/
def radialMap
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (h0 : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ b, s (Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b)) = 0)
    {r₁ : ℝ}
    (hband : haveI := nonempty_fiber_of_nonempty Circle P; {p : ManifoldTotalSpace Circle
            (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) × ℝ | |p.2| < r₁} ⊆
          polarQuotientOpens Ψ hs h0)
    {Z : Type*}
    (e : haveI := nonempty_fiber_of_nonempty Circle P
      ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) ≃
        Z)
    {ε : ℝ} (hε : 0 < ε) (hεr : ε < r₁) (q : ℝ × Z) : nonzeroOpens hs :=
  haveI := nonempty_fiber_of_nonempty Circle P
  if hq : 0 < radialRadius k ε q.1 ∧ radialRadius k ε q.1 < r₁ then
    ⟨tubePolarMap Ψ hs h0 ⟨(e.symm q.2, radialRadius k ε q.1),
        hband (show |radialRadius k ε q.1| < r₁ by rw [abs_of_pos hq.1]; exact hq.2)⟩,
      tubePolarMap_mem_nonzeroOpens hs h0 hq.1.ne'⟩
  else
    ⟨tubePolarMap Ψ hs h0 ⟨(e.symm q.2, ε),
        hband (show |ε| < r₁ by rw [abs_of_pos hε]; exact hεr)⟩,
      tubePolarMap_mem_nonzeroOpens hs h0 hε.ne'⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem radialMap_def
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (h0 : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ b, s (Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b)) = 0)
    {r₁ : ℝ}
    (hband : haveI := nonempty_fiber_of_nonempty Circle P; {p : ManifoldTotalSpace Circle
            (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) × ℝ | |p.2| < r₁} ⊆
          polarQuotientOpens Ψ hs h0)
    {Z : Type*}
    (e : haveI := nonempty_fiber_of_nonempty Circle P
      ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) ≃
        Z)
    {ε : ℝ} (hε : 0 < ε) (hεr : ε < r₁) (q : ℝ × Z) :
    haveI := nonempty_fiber_of_nonempty Circle P
    radialMap f hs h0 hband e hε hεr q =
      if hq : 0 < radialRadius k ε q.1 ∧ radialRadius k ε q.1 < r₁ then
        ⟨tubePolarMap Ψ hs h0 ⟨(e.symm q.2, radialRadius k ε q.1),
            hband (show |radialRadius k ε q.1| < r₁ by rw [abs_of_pos hq.1]; exact hq.2)⟩,
          tubePolarMap_mem_nonzeroOpens hs h0 hq.1.ne'⟩
      else
        ⟨tubePolarMap Ψ hs h0 ⟨(e.symm q.2, ε),
            hband (show |ε| < r₁ by rw [abs_of_pos hε]; exact hεr)⟩,
          tubePolarMap_mem_nonzeroOpens hs h0 hε.ne'⟩ :=
  haveI := nonempty_fiber_of_nonempty Circle P
  (rfl)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- At the times `t` with `0 < ρ t < r₁`, `ρ = radialRadius k ε`, the radial map sends `(t, x)`
to `Ψ (discBundlePolar (e⁻¹ x, ρ t))`. -/
theorem coe_radialMap_apply_of_pos
    {hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x)}
    {h0 : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ b, s (Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b)) = 0}
    {r₁ : ℝ}
    {hband : haveI := nonempty_fiber_of_nonempty Circle P; {p : ManifoldTotalSpace Circle
            (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) × ℝ | |p.2| < r₁} ⊆
          polarQuotientOpens Ψ hs h0}
    {Z : Type*}
    {e : haveI := nonempty_fiber_of_nonempty Circle P
      ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) ≃
        Z}
    {ε : ℝ} {hε : 0 < ε} {hεr : ε < r₁} {t : ℝ} (hρ : 0 < radialRadius k ε t)
    (htr : radialRadius k ε t < r₁) (x : Z) :
    haveI := nonempty_fiber_of_nonempty Circle P
    (radialMap f hs h0 hband e hε hεr (t, x) : M) =
      Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (e.symm x, radialRadius k ε t)) := by
  have := nonempty_fiber_of_nonempty Circle P
  have hq : 0 < radialRadius k ε t ∧ radialRadius k ε t < r₁ := ⟨hρ, htr⟩
  simp only [radialMap_def, hq, and_self, ↓reduceDIte, tubePolarMap_apply]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- At the times `t < T = -log (1 - π k ε²)` with `ρ t < r₁`, `ρ = radialRadius k ε`, the radial
map sends `(t, x)` to `Ψ (discBundlePolar (e⁻¹ x, ρ t))`. -/
theorem coe_radialMap_apply (hk : 0 < k)
    {hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x)}
    {h0 : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ b, s (Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b)) = 0}
    {r₁ : ℝ}
    {hband : haveI := nonempty_fiber_of_nonempty Circle P; {p : ManifoldTotalSpace Circle
            (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) × ℝ | |p.2| < r₁} ⊆
          polarQuotientOpens Ψ hs h0}
    {Z : Type*}
    {e : haveI := nonempty_fiber_of_nonempty Circle P
      ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) ≃
        Z}
    {ε : ℝ} {hε : 0 < ε} {hεr : ε < r₁} (hkε : π * k * ε ^ 2 < 1) {t : ℝ}
    (ht : t < -log (1 - π * k * ε ^ 2)) (htr : radialRadius k ε t < r₁) (x : Z) :
    haveI := nonempty_fiber_of_nonempty Circle P
    (radialMap f hs h0 hband e hε hεr (t, x) : M) =
      Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (e.symm x, radialRadius k ε t)) :=
  haveI := nonempty_fiber_of_nonempty Circle P
  coe_radialMap_apply_of_pos f (radialRadius_pos (Int.cast_pos.2 hk) hkε ht) htr x

/-- **The radial integral curves of the corrected Liouville field.** In the setting of
`exists_isRegularValue_mvfderiv_correctedLiouvilleField_pos`, with `0 < k`, the band `|r| < r₁`
inside `polarQuotientOpens`, and the pull-back of `λ' = zeroSetPrimitive α k hα hs - dh` along
`g = tubePolarMap` equal to the model primitive for `0 < r < r₁`, let `X'` be the Liouville
field `correctedLiouvilleField` of `λ'`. For `0 < ε < r₁` with `π k ε² < 1`, let `ρ` be
`radialRadius k ε` and `T = -log (1 - π k ε²)`. Then for a bijection `e` from the frames onto a
type `Z` and a point `x` of `Z`, the line `t ↦ radialMap (t, x)` is an integral curve of `X'` on
the set of times `t < T` with `ρ t < r₁`. -/
theorem isMIntegralCurveOn_correctedLiouvilleField_radialMap (hk : 0 < k)
    (hα : IsCircleConnectionForm α)
    {τ : SmoothForm IB B ℝ 2}
    (hcurv : haveI := nonempty_fiber_of_nonempty Circle P
      (k : ℝ) • (hα.mpullback_pullbackLift f).curvature = -(2 * π * k) • τ)
    (hτ : SmoothTwoForm.IsNondegenerate τ)
    (hΨ : haveI := nonempty_fiber_of_nonempty Circle P; SmoothTwoForm.IsSymplecticMapOn
        (SmoothForm.mpullback (Subtype.val : discBundleOpens ((f : B → M) *ᵖ P) k → _)
          contMDiff_subtypeVal
          (modelForm k τ (isConnectionForm_mapCoeff_iff.2 (hα.mpullback_pullbackLift f)))) σ Ψ
        Ψ.source)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (h0 : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ b, s (Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b)) = 0)
    (hσ : SmoothTwoForm.IsNondegenerate
      (SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal σ))
    {h : M → ℝ} (hh : ContMDiffOn I 𝓘(ℝ) ∞ h (nonzeroOpens hs)) {r₁ : ℝ}
    (hband : haveI := nonempty_fiber_of_nonempty Circle P; {p : ManifoldTotalSpace Circle
            (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) × ℝ | |p.2| < r₁} ⊆
          polarQuotientOpens Ψ hs h0)
    (hprim : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ (p : polarQuotientOpens Ψ hs h0) (hp : 0 < p.val.2), p.val.2 < r₁ →
          ∀ v : TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) p,
            (zeroSetPrimitive α k hα hs).val
                ⟨tubePolarMap Ψ hs h0 p, tubePolarMap_mem_nonzeroOpens hs h0 hp.ne'⟩
                ![mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (tubePolarMap Ψ hs h0) p v] -
              (show ℝ from mfderiv I 𝓘(ℝ) h (tubePolarMap Ψ hs h0 p)
                (mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (tubePolarMap Ψ hs h0) p v)) =
            (spherePrimitive k (hα.mpullback_pullbackLift f)).val p ![v])
    {Z : Type*}
    (e : haveI := nonempty_fiber_of_nonempty Circle P
      ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) ≃
        Z)
    {ε : ℝ} (hε : 0 < ε) (hkε : π * k * ε ^ 2 < 1) (hεr : ε < r₁) (x : Z) :
    IsMIntegralCurveOn (fun t ↦ radialMap f hs h0 hband e hε hεr (t, x))
      (correctedLiouvilleField k α hα hs hσ hh)
      {t | t < -log (1 - π * k * ε ^ 2) ∧ radialRadius k ε t < r₁} := by
  have := nonempty_fiber_of_nonempty Circle P
  have hk' : (0 : ℝ) < k := Int.cast_pos.2 hk
  set φ := e.symm x
  -- The radii `ρ t` are positive.
  have hρ {t : ℝ} (ht : t ∈ {t | t < -log (1 - π * k * ε ^ 2) ∧ radialRadius k ε t < r₁}) :
      0 < radialRadius k ε t :=
    radialRadius_pos hk' hkε ht.1
  rw [← VectorField.mpullback_subtypeVal_extendByZeroOfOpens
      (correctedLiouvilleField k α hα hs hσ hh),
    VectorField.isMIntegralCurveOn_mpullback_subtypeVal_iff]
  refine IsMIntegralCurveOn.congr ?_ fun t ht ↦ coe_radialMap_apply_of_pos f (hρ ht) ht.2 x
  -- The points `p = (φ, ρ t)` lie in the band.
  have hp {t : ℝ} (ht : t ∈ {t | t < -log (1 - π * k * ε ^ 2) ∧ radialRadius k ε t < r₁}) :
      (φ, radialRadius k ε t) ∈ polarQuotientOpens Ψ hs h0 :=
    hband (show |radialRadius k ε t| < r₁ by rw [abs_of_pos (hρ ht)]; exact ht.2)
  set G : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) ×
      ℝ → M := fun p ↦ Ψ (discBundlePolar ((f : B → M) *ᵖ P) k p)
  have hg : ⇑(tubePolarMap Ψ hs h0) = G ∘ Subtype.val := funext tubePolarMap_apply
  refine IsMIntegralCurveOn.map_of_mfderiv_eq (f := G) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    ((isMIntegralCurveOn_sphereLiouvilleField_radialRadius (IB := IB) hk hkε φ).mono
      fun t ht ↦ ht.1)
  · exact (contMDiffAt_subtype_iff (f := G) (x := ⟨_, hp ht⟩)).1
      (hg ▸ (tubePolarMap Ψ hs h0).contMDiff ⟨_, hp ht⟩) |>.mdifferentiableAt (by simp)
  -- There `X' = dg (X₀ p)`.
  have hX := correctedLiouvilleField_tubePolarMap f hk.ne' hα hcurv hτ hΨ hs h0 hσ hh
    (p := ⟨_, hp ht⟩) (hρ ht).ne' (hprim ⟨_, hp ht⟩ (hρ ht) ht.2)
  simp only [tubePolarMap_apply] at hX
  have hmem : G (φ, radialRadius k ε t) ∈ nonzeroOpens hs := by
    simpa [hg] using tubePolarMap_mem_nonzeroOpens hs h0 (p := ⟨_, hp ht⟩) (hρ ht).ne'
  rw [VectorField.extendByZeroOfOpens_apply_of_mem (I := I) _ hmem, hX, hg]
  exact (Manifold.mfderiv_comp_subtype_val_apply (f := G) (x := ⟨_, hp ht⟩) _).symm

/-- **The collar of the region outside a thin tube follows the radial integral curves.** In the
setting of `isMIntegralCurveOn_correctedLiouvilleField_radialMap`, over a compact base, with
`M` Hausdorff and boundaryless of dimension `n + 1` and `α` of curvature `-(2π) σ`, let `F` be
a smooth function on `nonzeroOpens hs` with regular value `c` and `dF(X') > 0` along the level
`{F = c}`, and `W` the
strong filling `{F ≤ c}` of `isStrongFilling_correctedLiouvilleField_scalarRegularSublevel`. Let
`0 < ε < r₁`, with the slice `r = ε` in `polarQuotientOpens` and the level `{F = c}` its image, so
that `tubeSliceDiffeomorph` identifies `S` with the boundary of `W`. Then for a frame `φ`, the
point `collarFlow (t, tubeSliceDiffeomorph φ)` of `W`, read in `M`, is
`Ψ (discBundlePolar (φ, ρ t))`, with `ρ = radialRadius k ε`, at each time `t` of
`(-collarWidth, 0]` with `ρ t < r₁`. -/
theorem coe_collarFlow_tubeSliceDiffeomorph [CompactSpace B] [I.Boundaryless] [T2Space M] {n : ℕ}
    (hn : Module.finrank ℝ E = n + 1) (hk : 0 < k) (hα : IsCircleConnectionForm α)
    (hασ : hα.curvature = -(2 * π) • σ)
    {τ : SmoothForm IB B ℝ 2}
    (hcurv : haveI := nonempty_fiber_of_nonempty Circle P
      (k : ℝ) • (hα.mpullback_pullbackLift f).curvature = -(2 * π * k) • τ)
    (hτ : SmoothTwoForm.IsNondegenerate τ)
    (hΨ : haveI := nonempty_fiber_of_nonempty Circle P; SmoothTwoForm.IsSymplecticMapOn
        (SmoothForm.mpullback (Subtype.val : discBundleOpens ((f : B → M) *ᵖ P) k → _)
          contMDiff_subtypeVal
          (modelForm k τ (isConnectionForm_mapCoeff_iff.2 (hα.mpullback_pullbackLift f)))) σ Ψ
        Ψ.source)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (h0 : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ b, s (Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b)) = 0)
    (hσ : SmoothTwoForm.IsNondegenerate
      (SmoothForm.mpullback (Subtype.val : nonzeroOpens hs → M) contMDiff_subtypeVal σ))
    {h : M → ℝ} (hh : ContMDiffOn I 𝓘(ℝ) ∞ h (nonzeroOpens hs)) {r₁ : ℝ}
    (hband : haveI := nonempty_fiber_of_nonempty Circle P; {p : ManifoldTotalSpace Circle
            (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) × ℝ | |p.2| < r₁} ⊆
          polarQuotientOpens Ψ hs h0)
    (hprim : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ (p : polarQuotientOpens Ψ hs h0) (hp : 0 < p.val.2), p.val.2 < r₁ →
          ∀ v : TangentSpace ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) p,
            (zeroSetPrimitive α k hα hs).val
                ⟨tubePolarMap Ψ hs h0 p, tubePolarMap_mem_nonzeroOpens hs h0 hp.ne'⟩
                ![mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (tubePolarMap Ψ hs h0) p v] -
              (show ℝ from mfderiv I 𝓘(ℝ) h (tubePolarMap Ψ hs h0 p)
                (mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I (tubePolarMap Ψ hs h0) p v)) =
            (spherePrimitive k (hα.mpullback_pullbackLift f)).val p ![v])
    {F : nonzeroOpens hs → ℝ} (hF : ContMDiff I 𝓘(ℝ) ∞ F) {c : ℝ}
    (hc : IsRegularValue I 𝓘(ℝ) F c)
    (hXF : ∀ x, F x = c → 0 < mvfderiv I F x (correctedLiouvilleField k α hα hs hσ hh x))
    {ε : ℝ} (hε : 0 < ε) (hεr₁ : ε < r₁)
    (hεS : haveI := nonempty_fiber_of_nonempty Circle P; ∀ φ, (φ, ε) ∈ polarQuotientOpens Ψ hs h0)
    (hlevel : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ x, F x = c ↔ ∃ φ, Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, ε)) = x)
    (φ : haveI := nonempty_fiber_of_nonempty Circle P
      ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ)) :
    haveI := nonempty_fiber_of_nonempty Circle P
    letI := scalarRegularSublevelChartedSpace (hF.of_le (by simp)) hc hn
    haveI := isManifold_scalarRegularSublevel hc hn (by simp) hF
    haveI : CompactSpace ((𝓡∂ (n + 1)).boundary {x | F x ≤ c}) :=
      (tubeSliceDiffeomorph f hn hs h0 hF hc hε hεS hlevel).toHomeomorph.compactSpace
    ∀ t ∈ Ioc (-(isStrongFilling_correctedLiouvilleField_scalarRegularSublevel hn hk.ne' hα hασ
        hs hσ hh hF hc hXF).collarWidth) 0, radialRadius k ε t < r₁ →
      ((((isStrongFilling_correctedLiouvilleField_scalarRegularSublevel hn hk.ne' hα hασ hs hσ hh
          hF hc hXF).collarFlow (t, tubeSliceDiffeomorph f hn hs h0 hF hc hε hεS hlevel φ) :
          {x | F x ≤ c}) : nonzeroOpens hs) : M) =
        Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, radialRadius k ε t)) := by
  have := nonempty_fiber_of_nonempty Circle P
  let _ := scalarRegularSublevelChartedSpace (hF.of_le (by simp)) hc hn
  have _ := isManifold_scalarRegularSublevel hc hn (by simp) hF
  have _ : CompactSpace ((𝓡∂ (n + 1)).boundary {x | F x ≤ c}) :=
    (tubeSliceDiffeomorph f hn hs h0 hF hc hε hεS hlevel).toHomeomorph.compactSpace
  intro t ht htr
  set hW := isStrongFilling_correctedLiouvilleField_scalarRegularSublevel hn hk.ne' hα hασ hs hσ
    hh hF hc hXF
  set x := tubeSliceDiffeomorph f hn hs h0 hF hc hε hεS hlevel φ
  set X' := correctedLiouvilleField k α hα hs hσ hh
  have hk' : (0 : ℝ) < k := Int.cast_pos.2 hk
  have hkε : π * k * ε ^ 2 < 1 := (mem_polarQuotientOpens.1 (hεS φ)).1
  -- The radial curves are defined up to `T = -log (1 - π k ε²)`, which is positive.
  have hT := neg_log_one_sub_pi_mul_sq_pos hk' hε hkε
  -- Read in `nonzeroOpens hs`, the collar flow is an integral curve of `X'`.
  have hδ : IsMIntegralCurveOn (fun t ↦ (hW.collarFlow (t, x) : nonzeroOpens hs)) X'
      (Ioc (-hW.collarWidth) 0) :=
    (hW.isMIntegralCurveOn_collarFlow x).map_of_mfderiv_eq (f := Subtype.val)
      (fun _ _ ↦ (contMDiff_subtypeVal_scalarRegularSublevel hc hn (by simp) hF
        _).mdifferentiableAt (by simp))
      fun _ _ ↦ VectorField.mfderiv_apply_mpullback
        (isInvertible_mfderiv_subtypeVal_scalarRegularSublevel (hF.of_le (by simp)) hc hn _) _
  -- The radial curve through `φ`, read in `nonzeroOpens hs`.
  let γ : ℝ → nonzeroOpens hs := fun t ↦ radialMap f hs h0 hband (Equiv.refl _) hε hεr₁ (t, φ)
  have hγ (t : ℝ) (htT : t < -log (1 - π * k * ε ^ 2)) (htr : radialRadius k ε t < r₁) :
      (γ t : M) = Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, radialRadius k ε t)) :=
    coe_radialMap_apply f hk hkε htT htr φ
  have hγc : IsMIntegralCurveOn γ X'
      {t | t < -log (1 - π * k * ε ^ 2) ∧ radialRadius k ε t < r₁} :=
    isMIntegralCurveOn_correctedLiouvilleField_radialMap f hk hα hcurv hτ hΨ hs h0 hσ hh hband
      hprim (Equiv.refl _) hε hkε hεr₁ φ
  -- The times of `(-collarWidth, 0]` where `ρ < r₁` form an interval, since `ρ` decreases.
  set J := {t ∈ Ioc (-hW.collarWidth) 0 | radialRadius k ε t < r₁}
  have hJT {t : ℝ} (ht : t ∈ J) : t < -log (1 - π * k * ε ^ 2) := ht.1.2.trans_lt hT
  have hJ : IsPreconnected J :=
    OrdConnected.isPreconnected ⟨fun a ha b hb u hu ↦
      ⟨⟨ha.1.1.trans_le hu.1, hu.2.trans hb.1.2⟩,
        ((strictAntiOn_radialRadius hk' hkε).antitoneOn (hJT ha)
          (show u ∈ Iio _ from hu.2.trans_lt (hJT hb)) hu.1).trans_lt ha.2⟩⟩
  have h0J : (0 : ℝ) ∈ J :=
    ⟨⟨neg_lt_zero.2 hW.collarWidth_pos, le_rfl⟩, by rwa [radialRadius_zero hk' hε.le]⟩
  have heq := (hδ.mono fun _ (ht : _ ∈ J) ↦ ht.1).eqOn_of_isPreconnected
    (hγc.mono fun _ (ht : _ ∈ J) ↦ ⟨hJT ht, ht.2⟩) hJ h0J
    (fun _ _ ↦ (X'.contMDiff _).of_le (by simp)) (Subtype.ext ?_)
  · rw [← hγ t (hJT ⟨ht, htr⟩) htr]
    exact congrArg Subtype.val (heq ⟨ht, htr⟩)
  · rw [hγ 0 (hJT h0J) h0J.2, radialRadius_zero hk' hε.le]
    simp only [hW.collarFlow_zero, x]
    exact coe_tubeSliceDiffeomorph_apply f hn hs h0 hF hc hε hεS hlevel φ

/-! ### The radial map is a local diffeomorphism below `T` -/

section RadialMap

variable {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {J : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N]

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- **The radial map is a local diffeomorphism below `T`.** Let `e` be a diffeomorphism from
the frames `S` of the power bundle onto a manifold `N`, such as `tubeSliceDiffeomorph` onto the
boundary `∂W` of a manifold with boundary, and `ρ = radialRadius k ε` with `0 < k` and
`π k ε² < 1`. Then the map
`(t, x) ↦ Ψ (discBundlePolar (e⁻¹ x, ρ t))` from `ℝ × N` to `M` is a smooth local
diffeomorphism at each point `(t, x)` with `t < -log (1 - π k ε²)` whose polar point
`discBundlePolar (e⁻¹ x, ρ t)` lies in the source of `Ψ`. -/
theorem isLocalDiffeomorphAt_discBundlePolar_radialRadius
    (e : haveI := nonempty_fiber_of_nonempty Circle P
      ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ)
        ≃ₘ⟮IB.prod (𝓡 1), J⟯ N)
    (hk : 0 < k) {ε : ℝ} (hkε : π * k * ε ^ 2 < 1) {t : ℝ} (ht : t < -log (1 - π * k * ε ^ 2))
    {x : N}
    (hx : haveI := nonempty_fiber_of_nonempty Circle P
      discBundlePolar ((f : B → M) *ᵖ P) k (e.symm x, radialRadius k ε t) ∈ Ψ.source) :
    haveI := nonempty_fiber_of_nonempty Circle P
    IsLocalDiffeomorphAt (𝓘(ℝ).prod J) I ∞
      (fun p : ℝ × N ↦
        Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (e.symm p.2, radialRadius k ε p.1))) (t, x) := by
  have := nonempty_fiber_of_nonempty Circle P
  have hk' : (0 : ℝ) < k := Int.cast_pos.2 hk
  let D := discBundlePolarPartialDiffeomorph IB ((f : B → M) *ᵖ P) k
  -- The point `(e⁻¹ x, ρ t)` lies in the source of the polar coordinates.
  have hD : (e.symm x, radialRadius k ε t) ∈ D.source := by
    rw [discBundlePolarPartialDiffeomorph_source]
    exact ⟨radialRadius_pos hk' hkε ht, mul_sq_radialRadius_lt_one hk' hkε ht⟩
  have hswap := (Diffeomorph.prodComm 𝓘(ℝ) J ℝ N ∞).isLocalDiffeomorph (t, x)
  have hprod := (e.symm.isLocalDiffeomorph x).prodMap
    (isLocalDiffeomorphAt_radialRadius hk' hkε ht)
  have hΨ : D (e.symm x, radialRadius k ε t) ∈ Ψ.source := by
    rwa [coe_discBundlePolarPartialDiffeomorph]
  have h := hswap.comp (hg := hprod.comp (hg := (D.isLocalDiffeomorphAt _ _ _ hD).comp
    (hg := Ψ.isLocalDiffeomorphAt _ _ _ hΨ)))
  rw [coe_discBundlePolarPartialDiffeomorph, Diffeomorph.coe_prodComm] at h
  exact h

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- **The radial formula is injective below `T`.** For `0 < k` and `π k ε² < 1`, the map
`(φ, t) ↦ Ψ (discBundlePolar (φ, ρ t))`, with `ρ = radialRadius k ε`, is injective on the pairs
with `t < -log (1 - π k ε²)` whose polar point lies in the source of `Ψ`. -/
theorem injOn_discBundlePolar_radialRadius (hk : 0 < k) {ε : ℝ} (hkε : π * k * ε ^ 2 < 1) :
    haveI := nonempty_fiber_of_nonempty Circle P
    InjOn
      (fun p : ManifoldTotalSpace Circle
          (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) × ℝ ↦
        Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (p.1, radialRadius k ε p.2)))
      {p | p.2 < -log (1 - π * k * ε ^ 2) ∧
        discBundlePolar ((f : B → M) *ᵖ P) k (p.1, radialRadius k ε p.2) ∈ Ψ.source} := by
  have := nonempty_fiber_of_nonempty Circle P
  have hk' : (0 : ℝ) < k := Int.cast_pos.2 hk
  rintro ⟨φ, t⟩ ⟨ht, hΨ⟩ ⟨φ', t'⟩ ⟨ht', hΨ'⟩ h
  let D := discBundlePolarPartialDiffeomorph IB ((f : B → M) *ᵖ P) k
  have hD {φ : ManifoldTotalSpace Circle
      (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ)} {t : ℝ}
      (ht : t < -log (1 - π * k * ε ^ 2)) : (φ, radialRadius k ε t) ∈ D.source := by
    rw [discBundlePolarPartialDiffeomorph_source]
    exact ⟨radialRadius_pos hk' hkε ht, mul_sq_radialRadius_lt_one hk' hkε ht⟩
  have h' : D (φ, radialRadius k ε t) = D (φ', radialRadius k ε t') := by
    rw [coe_discBundlePolarPartialDiffeomorph]
    exact Ψ.toPartialEquiv.injOn hΨ hΨ' h
  have h1 := D.toPartialEquiv.injOn (hD ht) (hD ht') h'
  simp only [Prod.mk.injEq] at h1
  obtain ⟨rfl, h2⟩ := h1
  exact Prod.ext rfl ((strictAntiOn_radialRadius hk' hkε).injOn ht ht' h2)

end RadialMap

/-! ### The map from the truncated completion to `M` -/

section TruncationMap

variable {n : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [IsManifold (𝓡∂ (n + 1)) ∞ W] [T2Space W] [CompactSpace ((𝓡∂ (n + 1)).boundary W)]
  {σW : SmoothTwoForm (𝓡∂ (n + 1)) W} {U : Set W} {Y : (x : W) → TangentSpace (𝓡∂ (n + 1)) x}
  (hW : IsStrongFilling σW U Y) (ι : C(W, M))
  (e : haveI := nonempty_fiber_of_nonempty Circle P
    ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ) ≃ₜ
      (𝓡∂ (n + 1)).boundary W)
  {ε : ℝ} (hk : 0 < k) (hε : 0 ≤ ε) (hkε : π * k * ε ^ 2 < 1)
  (hsrc : haveI := nonempty_fiber_of_nonempty Circle P
    ∀ φ, ∀ r ∈ Icc 0 ε, discBundlePolar ((f : B → M) *ᵖ P) k (φ, r) ∈ Ψ.source)
  (he : haveI := nonempty_fiber_of_nonempty Circle P
    ∀ φ, ι (e φ) = Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, ε)))

/-- The radial formula on the end: `(t, x) ↦ Ψ (discBundlePolar (e⁻¹ x, ρ t))`, with
`ρ = radialRadius k ε`. -/
private def radialEndMap (t : ℝ) (x : (𝓡∂ (n + 1)).boundary W) : M :=
  haveI := nonempty_fiber_of_nonempty Circle P
  Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (e.symm x, radialRadius k ε t))

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [IsManifold (𝓡∂ (n + 1)) ∞ W] [T2Space W] [CompactSpace ((𝓡∂ (n + 1)).boundary W)] in
include hk hε hkε hsrc in
private theorem continuousOn_radialEndMap :
    haveI := nonempty_fiber_of_nonempty Circle P
    ContinuousOn (fun p : ℝ × (𝓡∂ (n + 1)).boundary W ↦ radialEndMap f (Ψ := Ψ) e (ε := ε) p.1 p.2)
      (Ici 0 ×ˢ univ) := by
  have := nonempty_fiber_of_nonempty Circle P
  have hk' : (0 : ℝ) < k := Int.cast_pos.2 hk
  have hρ {t : ℝ} (ht : 0 ≤ t) : radialRadius k ε t ∈ Icc 0 ε :=
    ⟨radialRadius_nonneg k ε t, radialRadius_le hk' hε hkε.le ht⟩
  have hP : ContinuousOn
      (fun p : ℝ × (𝓡∂ (n + 1)).boundary W ↦
        discBundlePolar ((f : B → M) *ᵖ P) k (e.symm p.2, radialRadius k ε p.1))
      (Ici 0 ×ˢ univ) :=
    (contMDiffOn_discBundlePolar IB _ k).continuousOn.comp
      ((e.symm.continuous.comp continuous_snd).prodMk
        ((continuous_radialRadius k ε).comp continuous_fst)).continuousOn
      fun p hp ↦ by
        have := hρ hp.1
        -- The membership in `{q | π k q.2 ² < 1}` unfolds to this inequality.
        change π * k * radialRadius k ε p.1 ^ 2 < 1
        calc π * k * radialRadius k ε p.1 ^ 2 ≤ π * k * ε ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ this.1 this.2 2) (mul_pos pi_pos hk').le
          _ < 1 := hkε
  exact Ψ.contMDiffOn.continuousOn.comp hP fun p hp ↦ hsrc _ _ (hρ hp.1)

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The continuous map from the completion of a strong filling `(W, σ, Y)` to `M` that is `ι` on
`W` (`completionMap_toCompletion`) and `Ψ (discBundlePolar (e⁻¹ x, ρ s))`, with
`ρ = radialRadius k ε`, at the point `(s, x)` of the end with `s ≥ 0`
(`completionMap_completionEnd`). Here `ι` is a continuous map from `W` to `M`, and `e` a
homeomorphism from the frames `S` of the power bundle onto `∂W` such that
`ι (e φ) = Ψ (discBundlePolar (φ, ε))`, where `0 ≤ ε`, `π k ε² < 1` and the polar map sends the
radii `0 ≤ r ≤ ε` into the source of `Ψ`. -/
def completionMap : C(hW.Completion, M) :=
  haveI := nonempty_fiber_of_nonempty Circle P
  hW.completionGlue ι (fun p ↦ radialEndMap f (Ψ := Ψ) e (ε := ε) p.1 p.2)
    (continuousOn_radialEndMap f e hk hε hkε hsrc) fun x ↦ by
      rw [radialEndMap, radialRadius_zero (Int.cast_pos.2 hk) hε, ← he,
        Homeomorph.apply_symm_apply]

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- On `W`, the map `completionMap` is `ι`. -/
@[simp]
theorem completionMap_toCompletion (p : W) :
    completionMap f hW ι e hk hε hkε hsrc he (hW.toCompletion p) = ι p := by
  have := nonempty_fiber_of_nonempty Circle P
  rw [completionMap, IsStrongFilling.completionGlue_toCompletion]

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- At the point `(s, x)` of the end with `s ≥ 0`, the map `completionMap` is
`Ψ (discBundlePolar (e⁻¹ x, ρ s))`, with `ρ = radialRadius k ε`. -/
theorem completionMap_completionEnd {s : ℝ} (hs : 0 ≤ s) (x : (𝓡∂ (n + 1)).boundary W) :
    haveI := nonempty_fiber_of_nonempty Circle P
    completionMap f hW ι e hk hε hkε hsrc he (hW.completionEnd (s, x)) =
      Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (e.symm x, radialRadius k ε s)) := by
  have := nonempty_fiber_of_nonempty Circle P
  rw [completionMap, IsStrongFilling.completionGlue_completionEnd _ _ _ _ hs, radialEndMap]

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- **The map `q` from the truncated completion to `M`.** For `T : ℝ`, the restriction of
`completionMap` to the part `{completionHeight ≤ T}` of the completion of `W`. It is `ι` on `W`
(`truncationMap_toCompletion`) and `Ψ (discBundlePolar (e⁻¹ x, ρ s))`, with
`ρ = radialRadius k ε`, at the point `(s, x)` of the end with `0 ≤ s ≤ T`
(`truncationMap_completionEnd`). -/
def truncationMap (T : ℝ) : C({z | hW.completionHeight z ≤ T}, M) :=
  haveI := nonempty_fiber_of_nonempty Circle P
  (completionMap f hW ι e hk hε hkε hsrc he).restrict _

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The map `truncationMap` is `completionMap` at each point of the truncation. -/
@[simp]
theorem truncationMap_apply (T : ℝ) (z : {z | hW.completionHeight z ≤ T}) :
    truncationMap f hW ι e hk hε hkε hsrc he T z = completionMap f hW ι e hk hε hkε hsrc he z := by
  have := nonempty_fiber_of_nonempty Circle P
  rw [truncationMap, ContinuousMap.restrict_apply]

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- On `W`, the map `truncationMap` is `ι`. -/
theorem truncationMap_toCompletion {T : ℝ} (p : W)
    (hp : hW.toCompletion p ∈ {z | hW.completionHeight z ≤ T}) :
    truncationMap f hW ι e hk hε hkε hsrc he T ⟨_, hp⟩ = ι p := by
  have := nonempty_fiber_of_nonempty Circle P
  rw [truncationMap_apply, completionMap_toCompletion]

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- At the point `(s, x)` of the end with `0 ≤ s ≤ T`, the map `truncationMap` is
`Ψ (discBundlePolar (e⁻¹ x, ρ s))`, with `ρ = radialRadius k ε`. -/
theorem truncationMap_completionEnd {T s : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T)
    (x : (𝓡∂ (n + 1)).boundary W) :
    haveI := nonempty_fiber_of_nonempty Circle P
    truncationMap f hW ι e hk hε hkε hsrc he T
        ⟨_, ((hW.completionHeight_completionEnd (q := (s, x))
          (by linarith [hW.collarWidth_pos])).trans_le hsT :)⟩ =
      Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (e.symm x, radialRadius k ε s)) := by
  have := nonempty_fiber_of_nonempty Circle P
  rw [truncationMap_apply, completionMap_completionEnd f hW ι e hk hε hkε hsrc he hs]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- If `Ψ` sends the zero section to `f`, then at the point `(T, x)` of the end with
`T = -log (1 - π k ε²)`, where the radius vanishes, the map `truncationMap` is `f` at the base
point of the frame `e⁻¹ x`. -/
theorem truncationMap_completionEnd_neg_log
    (hΨf : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ b, Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b) = f b)
    (x : (𝓡∂ (n + 1)).boundary W) :
    truncationMap f hW ι e hk hε hkε hsrc he (-log (1 - π * k * ε ^ 2))
        ⟨_, ((hW.completionHeight_completionEnd (q := (-log (1 - π * k * ε ^ 2), x)) (by
          have := mul_nonneg (mul_nonneg pi_pos.le (Int.cast_pos.2 hk).le) (sq_nonneg ε)
          linarith [hW.collarWidth_pos, log_nonpos (x := 1 - π * k * ε ^ 2) (by linarith)
            (by linarith)])).le :)⟩ =
      f ((ManifoldTotalSpace.homeomorph _ _).symm (e.symm x)).proj := by
  have := nonempty_fiber_of_nonempty Circle P
  have hT : 0 ≤ -log (1 - π * k * ε ^ 2) := by
    have := mul_nonneg (mul_nonneg pi_pos.le (Int.cast_pos.2 hk).le) (sq_nonneg ε)
    exact neg_nonneg.2 (log_nonpos (by linarith) (by linarith))
  rw [truncationMap_apply, completionMap_completionEnd f hW ι e hk hε hkε hsrc he hT,
    radialRadius_neg_log hkε, discBundlePolar_zero IB, hΨf]

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- **The end formula below the collar.** Suppose that for each frame `φ`, the map `ι` sends the
point `Φ (t, e φ)` of the collar of `W` to `Ψ (discBundlePolar (φ, ρ t))`, with
`ρ = radialRadius k ε`, at each time `t ∈ (-collarWidth, 0]` with `ρ t < r₁`, as
`coe_collarFlow_tubeSliceDiffeomorph` gives for the region `W_ε` outside a thin tube. Then
`completionMap` is `Ψ (discBundlePolar (e⁻¹ x, ρ t))` at each point `(t, x)` of the end with
`t > -collarWidth` and `ρ t < r₁`. -/
theorem completionMap_completionEnd_of_collarFlow {r₁ : ℝ}
    (hcollar : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ φ, ∀ t ∈ Ioc (-hW.collarWidth) 0, radialRadius k ε t < r₁ →
        ι (hW.collarFlow (t, e φ)) =
          Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, radialRadius k ε t)))
    {t : ℝ} (ht : -hW.collarWidth < t) (htr : radialRadius k ε t < r₁)
    (x : (𝓡∂ (n + 1)).boundary W) :
    haveI := nonempty_fiber_of_nonempty Circle P
    completionMap f hW ι e hk hε hkε hsrc he (hW.completionEnd (t, x)) =
      Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (e.symm x, radialRadius k ε t)) := by
  have := nonempty_fiber_of_nonempty Circle P
  rcases le_total 0 t with h | h
  · exact completionMap_completionEnd f hW ι e hk hε hkε hsrc he h x
  · rw [hW.completionEnd_eq_toCompletion ⟨ht, h⟩, completionMap_toCompletion,
      ← hcollar _ t ⟨ht, h⟩ htr, e.apply_symm_apply]

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- **The end formula near a point below the collar.** In the setting of
`completionMap_completionEnd_of_collarFlow`, near each point `(t, x)` of the end with
`t > -collarWidth` and `ρ t < r₁`, the map `completionMap ∘ completionEnd` is
`(t', x') ↦ Ψ (discBundlePolar (e⁻¹ x', ρ t'))`. -/
theorem completionMap_comp_completionEnd_eventuallyEq {r₁ : ℝ}
    (hcollar : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ φ, ∀ t ∈ Ioc (-hW.collarWidth) 0, radialRadius k ε t < r₁ →
        ι (hW.collarFlow (t, e φ)) =
          Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, radialRadius k ε t)))
    {t : ℝ} (ht : -hW.collarWidth < t) (htr : radialRadius k ε t < r₁)
    (x : (𝓡∂ (n + 1)).boundary W) :
    haveI := nonempty_fiber_of_nonempty Circle P
    completionMap f hW ι e hk hε hkε hsrc he ∘ hW.completionEnd =ᶠ[𝓝 (t, x)]
      fun p : ℝ × (𝓡∂ (n + 1)).boundary W ↦
        Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (e.symm p.2, radialRadius k ε p.1)) := by
  have := nonempty_fiber_of_nonempty Circle P
  filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds
      (show (t, x) ∈ Prod.fst ⁻¹' Ioi (-hW.collarWidth) from ht),
    ((isOpen_Iio.preimage (continuous_radialRadius k ε)).preimage continuous_fst).mem_nhds
      (show (t, x) ∈ Prod.fst ⁻¹' (radialRadius k ε ⁻¹' Iio r₁) from htr)] with p hp1 hp2
  exact completionMap_completionEnd_of_collarFlow f hW ι e hk hε hkε hsrc he hcollar hp1 hp2 p.2

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- **The map `q` sends the interior of the truncation into the complement of the zero set.**
Suppose that `ι` takes its values in `nonzeroOpens hs`, the complement of the zero set of `s`,
and that the points `(φ, r)` with `0 < r ≤ ε` lie in `polarQuotientOpens`. Then for
`0 ≤ T ≤ -log (1 - π k ε²)`, the map `truncationMap` sends each point of the charted interior of
the truncation `{completionHeight ≤ T}`, with the atlas
`IsStrongFilling.truncationChartedSpace`, into `nonzeroOpens hs`. -/
theorem truncationMap_mem_nonzeroOpens
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (h0 : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ b, s (Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b)) = 0)
    (hι : ∀ p, ι p ∈ nonzeroOpens hs)
    (hpq : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ φ, ∀ r ∈ Ioc 0 ε, (φ, r) ∈ polarQuotientOpens Ψ hs h0)
    {T : ℝ} (hT : 0 ≤ T) (hTρ : T ≤ -log (1 - π * k * ε ^ 2)) :
    letI := hW.truncationChartedSpace hT
    ∀ z ∈ (𝓡∂ (n + 1)).interior {z | hW.completionHeight z ≤ T},
      truncationMap f hW ι e hk hε hkε hsrc he T z ∈ nonzeroOpens hs := by
  have := nonempty_fiber_of_nonempty Circle P
  let _ := hW.truncationChartedSpace hT
  have hk' : (0 : ℝ) < k := Int.cast_pos.2 hk
  intro z hz
  rw [IsStrongFilling.interior_setOf_completionHeight_le (h := hW) hT] at hz
  rcases hz with ⟨p, -, hp⟩ | ⟨⟨t, x⟩, ⟨ht, -⟩, hq⟩
  · rw [truncationMap_apply, ← hp, completionMap_toCompletion]
    exact hι p
  · rw [truncationMap_apply, ← hq, completionMap_completionEnd f hW ι e hk hε hkε hsrc he ht.1]
    -- Below `T`, the radius is positive, so the point lies off the zero set.
    have hρ := radialRadius_pos hk' hkε (ht.2.trans_le hTρ)
    have hmem := hpq (e.symm x) _ ⟨hρ, radialRadius_le hk' hε hkε.le ht.1⟩
    simpa using tubePolarMap_mem_nonzeroOpens hs h0 (p := ⟨_, hmem⟩) hρ.ne'

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- **The map `q` on the interior of the truncation**, as a continuous map into the complement
`nonzeroOpens hs` of the zero set of `s`: the restriction of `truncationMap` to the charted
interior of `{completionHeight ≤ T}`, with the atlas
`IsStrongFilling.truncationChartedSpace`, for `0 ≤ T ≤ -log (1 - π k ε²)`, when `ι` takes its
values in `nonzeroOpens hs` and the points `(φ, r)` with `0 < r ≤ ε` lie in
`polarQuotientOpens` (`truncationMap_mem_nonzeroOpens`). -/
def truncationInteriorMap
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (h0 : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ b, s (Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b)) = 0)
    (hι : ∀ p, ι p ∈ nonzeroOpens hs)
    (hpq : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ φ, ∀ r ∈ Ioc 0 ε, (φ, r) ∈ polarQuotientOpens Ψ hs h0)
    {T : ℝ} (hT : 0 ≤ T) (hTρ : T ≤ -log (1 - π * k * ε ^ 2)) :
    letI := hW.truncationChartedSpace hT
    C((𝓡∂ (n + 1)).interior {z | hW.completionHeight z ≤ T}, nonzeroOpens hs) :=
  haveI := nonempty_fiber_of_nonempty Circle P
  letI := hW.truncationChartedSpace hT
  ((truncationMap f hW ι e hk hε hkε hsrc he T).restrict _).codRestrict (nonzeroOpens hs)
    fun z ↦
      truncationMap_mem_nonzeroOpens f hW ι e hk hε hkε hsrc he hs h0 hι hpq hT hTρ z z.property

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The map `truncationInteriorMap`, read in `M`, is `truncationMap`. -/
@[simp]
theorem coe_truncationInteriorMap_apply
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (h0 : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ b, s (Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b)) = 0)
    (hι : ∀ p, ι p ∈ nonzeroOpens hs)
    (hpq : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ φ, ∀ r ∈ Ioc 0 ε, (φ, r) ∈ polarQuotientOpens Ψ hs h0)
    {T : ℝ} (hT : 0 ≤ T) (hTρ : T ≤ -log (1 - π * k * ε ^ 2)) :
    letI := hW.truncationChartedSpace hT
    ∀ z : (𝓡∂ (n + 1)).interior {z | hW.completionHeight z ≤ T},
      (truncationInteriorMap f hW ι e hk hε hkε hsrc he hs h0 hι hpq hT hTρ z : M) =
        truncationMap f hW ι e hk hε hkε hsrc he T z :=
  haveI := nonempty_fiber_of_nonempty Circle P
  fun z ↦ by
    rw [truncationInteriorMap]
    exact (ContinuousMap.coe_codRestrict_apply _ _ _ _).trans (ContinuousMap.restrict_apply _ _ _)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The map `truncationInteriorMap`, read in `M`, is `completionMap` at the image of each point
in the completion. -/
@[simp]
theorem val_comp_truncationInteriorMap
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (h0 : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ b, s (Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b)) = 0)
    (hι : ∀ p, ι p ∈ nonzeroOpens hs)
    (hpq : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ φ, ∀ r ∈ Ioc 0 ε, (φ, r) ∈ polarQuotientOpens Ψ hs h0)
    {T : ℝ} (hT : 0 ≤ T) (hTρ : T ≤ -log (1 - π * k * ε ^ 2)) :
    letI := hW.truncationChartedSpace hT
    Subtype.val ∘ truncationInteriorMap f hW ι e hk hε hkε hsrc he hs h0 hι hpq hT hTρ =
      fun z : (𝓡∂ (n + 1)).interior {z | hW.completionHeight z ≤ T} ↦
        completionMap f hW ι e hk hε hkε hsrc he
          ((z : {z | hW.completionHeight z ≤ T}) : hW.Completion) := by
  have := nonempty_fiber_of_nonempty Circle P
  let _ := hW.truncationChartedSpace hT
  ext z
  simp

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- At the image of an interior point `p` of `W` at which `ι` is a smooth local diffeomorphism,
the map `completionMap` on the completion, modelled on `ℝⁿ⁺¹`, is one too: near `p`, it is `ι`
read through the inclusion of `W` in its completion. -/
theorem isLocalDiffeomorphAt_completionMap_toCompletion {p : W}
    (hp : p ∈ (𝓡∂ (n + 1)).interior W) (hιp : IsLocalDiffeomorphAt (𝓡∂ (n + 1)) I ∞ ι p) :
    IsLocalDiffeomorphAt (𝓡 (n + 1)) I ∞ (completionMap f hW ι e hk hε hkε hsrc he)
      (hW.toCompletion p) := by
  have := nonempty_fiber_of_nonempty Circle P
  refine IsLocalDiffeomorphAt.of_comp_right ?_ (hW.isLocalDiffeomorphAt_toCompletion hp)
  convert hιp using 1
  ext p'
  simp

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- **The map `q` is a local diffeomorphism where the completion map is one.** In the setting of
`truncationInteriorMap`, at a point `z` of the charted interior of `{completionHeight ≤ T}`,
modelled on `ℝⁿ⁺¹`, the map `truncationInteriorMap` to `nonzeroOpens hs` is a smooth local
diffeomorphism at `z` exactly when `completionMap` is one at the image of `z` in the
completion. -/
theorem isLocalDiffeomorphAt_truncationInteriorMap_iff
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (h0 : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ b, s (Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b)) = 0)
    (hι : ∀ p, ι p ∈ nonzeroOpens hs)
    (hpq : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ φ, ∀ r ∈ Ioc 0 ε, (φ, r) ∈ polarQuotientOpens Ψ hs h0)
    {T : ℝ} (hT : 0 ≤ T) (hTρ : T ≤ -log (1 - π * k * ε ^ 2)) :
    letI := hW.truncationChartedSpace hT
    ∀ z : (𝓡∂ (n + 1)).interior {z | hW.completionHeight z ≤ T},
      IsLocalDiffeomorphAt (𝓡 (n + 1)) I ∞
          (truncationInteriorMap f hW ι e hk hε hkε hsrc he hs h0 hι hpq hT hTρ) z ↔
        IsLocalDiffeomorphAt (𝓡 (n + 1)) I ∞ (completionMap f hW ι e hk hε hkε hsrc he)
          ((z : {z | hW.completionHeight z ≤ T}) : hW.Completion) := by
  have := nonempty_fiber_of_nonempty Circle P
  let _ := hW.truncationChartedSpace hT
  intro z
  -- The inclusion of the charted interior of the truncation into the completion.
  have hj := isLocalDiffeomorph_coe_interior_scalarRegularSublevel
    (IsStrongFilling.isRegularValue_completionHeight (h := hW) hT) finrank_euclideanSpace_fin
    (by simp) hW.contMDiff_completionHeight z
  rw [← IsLocalDiffeomorphAt.subtypeVal_comp_iff, ← (hj.comp_iff_right (f := completionMap f hW ι
    e hk hε hkε hsrc he))]
  -- Read in `M`, the map is `completionMap` after that inclusion.
  congr! 1
  ext z'
  simp

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- **The map on the completion is a local diffeomorphism on the end below `T`.** Let `e` be a
diffeomorphism from the frames `S` of the power bundle onto `∂W`, and suppose that for each frame
`φ`, the map `ι` sends the point `Φ (t, e φ)` of the collar of `W` to
`Ψ (discBundlePolar (φ, ρ t))`, with `ρ = radialRadius k ε`, at each time `t ∈ (-collarWidth, 0]`
with `ρ t < r₁`, where `ε < r₁`. Then `completionMap` is a smooth local diffeomorphism at the
point `(t, x)` of the end, for `0 ≤ t < -log (1 - π k ε²)`. -/
theorem isLocalDiffeomorphAt_completionMap_completionEnd
    (e : haveI := nonempty_fiber_of_nonempty Circle P
      ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ)
        ≃ₘ⟮IB.prod (𝓡 1), 𝓡 n⟯ (𝓡∂ (n + 1)).boundary W)
    (he : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ φ, ι (e φ) = Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, ε)))
    {r₁ : ℝ} (hεr : ε < r₁)
    (hcollar : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ φ, ∀ t ∈ Ioc (-hW.collarWidth) 0, radialRadius k ε t < r₁ →
        ι (hW.collarFlow (t, e φ)) =
          Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, radialRadius k ε t)))
    {t : ℝ} (ht : 0 ≤ t) (htT : t < -log (1 - π * k * ε ^ 2)) (x : (𝓡∂ (n + 1)).boundary W) :
    IsLocalDiffeomorphAt (𝓡 (n + 1)) I ∞
      (completionMap f hW ι e.toHomeomorph hk hε hkε hsrc he) (hW.completionEnd (t, x)) := by
  have := nonempty_fiber_of_nonempty Circle P
  have hk' : (0 : ℝ) < k := Int.cast_pos.2 hk
  have hρ : radialRadius k ε t < r₁ := (radialRadius_le hk' hε hkε.le ht).trans_lt hεr
  have ht' : -hW.collarWidth < t := (neg_neg_of_pos hW.collarWidth_pos).trans_le ht
  -- Near `(t, x)`, the map `completionMap ∘ completionEnd` is the radial map, also for `t = 0`,
  -- where the nearby times may be negative.
  have heq : completionMap f hW ι e.toHomeomorph hk hε hkε hsrc he ∘ hW.completionEnd
      =ᶠ[𝓝 (t, x)] fun p : ℝ × (𝓡∂ (n + 1)).boundary W ↦
        Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (e.symm p.2, radialRadius k ε p.1)) := by
    simpa only [Diffeomorph.coe_toHomeomorph_symm] using
      completionMap_comp_completionEnd_eventuallyEq f hW ι e.toHomeomorph hk hε hkε hsrc he
        hcollar ht' hρ x
  have hrad := isLocalDiffeomorphAt_discBundlePolar_radialRadius f e hk hkε htT (x := x)
    (hsrc _ _ ⟨radialRadius_nonneg k ε t, radialRadius_le hk' hε hkε.le ht⟩)
  exact (IsLocalDiffeomorphAt.congr_of_eventuallyEq hrad heq).of_comp_right
    (hW.isLocalDiffeomorphOn_completionEnd ⟨(t, x), ht', trivial⟩)

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- **The map on the completion is a local diffeomorphism on the interior of the truncation.**
Let `e` be a diffeomorphism from the frames `S` of the power bundle onto `∂W`, let `ι` be a
smooth local diffeomorphism at each interior point of `W`, and suppose that for each frame `φ`,
the map `ι` sends the point `Φ (t, e φ)` of the collar of `W` to `Ψ (discBundlePolar (φ, ρ t))`,
with `ρ = radialRadius k ε`, at each time `t ∈ (-collarWidth, 0]` with `ρ t < r₁`, where
`ε < r₁`. Then for `0 ≤ T ≤ -log (1 - π k ε²)`, the map `completionMap` is a smooth local
diffeomorphism at the image in the completion of each point of the charted interior of the
truncation `{completionHeight ≤ T}`. -/
theorem isLocalDiffeomorphAt_completionMap_of_mem_interior
    (e : haveI := nonempty_fiber_of_nonempty Circle P
      ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ)
        ≃ₘ⟮IB.prod (𝓡 1), 𝓡 n⟯ (𝓡∂ (n + 1)).boundary W)
    (he : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ φ, ι (e φ) = Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, ε)))
    {T : ℝ} (hT : 0 ≤ T) (hTρ : T ≤ -log (1 - π * k * ε ^ 2))
    (hιW : ∀ p ∈ (𝓡∂ (n + 1)).interior W, IsLocalDiffeomorphAt (𝓡∂ (n + 1)) I ∞ ι p)
    {r₁ : ℝ} (hεr : ε < r₁)
    (hcollar : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ φ, ∀ t ∈ Ioc (-hW.collarWidth) 0, radialRadius k ε t < r₁ →
        ι (hW.collarFlow (t, e φ)) =
          Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, radialRadius k ε t))) :
    letI := hW.truncationChartedSpace hT
    ∀ z : (𝓡∂ (n + 1)).interior {z | hW.completionHeight z ≤ T},
      IsLocalDiffeomorphAt (𝓡 (n + 1)) I ∞ (completionMap f hW ι e.toHomeomorph hk hε hkε hsrc he)
        ((z : {z | hW.completionHeight z ≤ T}) : hW.Completion) := by
  have := nonempty_fiber_of_nonempty Circle P
  let _ := hW.truncationChartedSpace hT
  intro z
  rcases (IsStrongFilling.interior_setOf_completionHeight_le (h := hW) hT).subset z.property with
    ⟨p, hp, hpz⟩ | ⟨⟨t, x⟩, ⟨ht, -⟩, htz⟩
  · rw [← hpz]
    exact isLocalDiffeomorphAt_completionMap_toCompletion f hW ι e.toHomeomorph hk hε hkε hsrc he
      hp (hιW p hp)
  · rw [← htz]
    exact isLocalDiffeomorphAt_completionMap_completionEnd f hW ι hk hε hkε hsrc e he hεr hcollar
      ht.1 (ht.2.trans_le hTρ) x

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- **The map `q` on the interior of the truncation is a local diffeomorphism.** Let `e` be a
diffeomorphism from the frames `S` of the power bundle onto `∂W`, let `ι` be a smooth local
diffeomorphism at each interior point of `W`, and suppose that for each frame `φ`, the map `ι`
sends the point `Φ (t, e φ)` of the collar of `W` to `Ψ (discBundlePolar (φ, ρ t))`, with
`ρ = radialRadius k ε`, at each time `t ∈ (-collarWidth, 0]` with `ρ t < r₁`, where `ε < r₁`.
Then for `0 ≤ T ≤ -log (1 - π k ε²)`, the map `truncationInteriorMap`, from the charted interior
of the truncation `{completionHeight ≤ T}`, modelled on `ℝⁿ⁺¹`, to `nonzeroOpens hs`, is a smooth
local diffeomorphism. -/
theorem isLocalDiffeomorph_truncationInteriorMap
    (e : haveI := nonempty_fiber_of_nonempty Circle P
      ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ)
        ≃ₘ⟮IB.prod (𝓡 1), 𝓡 n⟯ (𝓡∂ (n + 1)).boundary W)
    (he : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ φ, ι (e φ) = Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, ε)))
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (h0 : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ b, s (Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b)) = 0)
    (hι : ∀ p, ι p ∈ nonzeroOpens hs)
    (hpq : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ φ, ∀ r ∈ Ioc 0 ε, (φ, r) ∈ polarQuotientOpens Ψ hs h0)
    {T : ℝ} (hT : 0 ≤ T) (hTρ : T ≤ -log (1 - π * k * ε ^ 2))
    (hιW : ∀ p ∈ (𝓡∂ (n + 1)).interior W, IsLocalDiffeomorphAt (𝓡∂ (n + 1)) I ∞ ι p)
    {r₁ : ℝ} (hεr : ε < r₁)
    (hcollar : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ φ, ∀ t ∈ Ioc (-hW.collarWidth) 0, radialRadius k ε t < r₁ →
        ι (hW.collarFlow (t, e φ)) =
          Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, radialRadius k ε t))) :
    letI := hW.truncationChartedSpace hT
    IsLocalDiffeomorph (𝓡 (n + 1)) I ∞
      (truncationInteriorMap f hW ι e.toHomeomorph hk hε hkε hsrc he hs h0 hι hpq hT hTρ) :=
  haveI := nonempty_fiber_of_nonempty Circle P
  fun z ↦ (isLocalDiffeomorphAt_truncationInteriorMap_iff f hW ι e.toHomeomorph hk hε hkε hsrc he
    hs h0 hι hpq hT hTρ z).2
    (isLocalDiffeomorphAt_completionMap_of_mem_interior f hW ι hk hε hkε hsrc e he hT hTρ hιW hεr
      hcollar z)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- **The map `q` on the interior of the truncation is injective.** In the setting of
`truncationInteriorMap`, suppose that `ι` is injective and that no point of `W` is sent by `ι` to
a point `Ψ (discBundlePolar (φ, r))` with `0 < r < ε`, as for the region `W_ε` outside a thin
tube. Then `truncationInteriorMap` is injective. -/
theorem injective_truncationInteriorMap
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (h0 : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ b, s (Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b)) = 0)
    (hι : ∀ p, ι p ∈ nonzeroOpens hs)
    (hpq : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ φ, ∀ r ∈ Ioc 0 ε, (φ, r) ∈ polarQuotientOpens Ψ hs h0)
    {T : ℝ} (hT : 0 ≤ T) (hTρ : T ≤ -log (1 - π * k * ε ^ 2)) (hιinj : Function.Injective ι)
    (hband : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ p φ, ∀ r ∈ Ioo 0 ε, ι p ≠ Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, r))) :
    letI := hW.truncationChartedSpace hT
    Function.Injective (truncationInteriorMap f hW ι e hk hε hkε hsrc he hs h0 hι hpq hT hTρ) := by
  have := nonempty_fiber_of_nonempty Circle P
  let _ := hW.truncationChartedSpace hT
  have hk' : (0 : ℝ) < k := Int.cast_pos.2 hk
  have hρ {t : ℝ} (ht : 0 ≤ t) : radialRadius k ε t ∈ Icc 0 ε :=
    ⟨radialRadius_nonneg k ε t, radialRadius_le hk' hε hkε.le ht⟩
  -- A point of `W` and a point `(t, x)` of the end with `0 ≤ t < T` with the same image are the
  -- same point of the completion: for `t > 0` the radius is in `(0, ε)`.
  have hmix (p : W) {t : ℝ} (x : (𝓡∂ (n + 1)).boundary W) (ht : t ∈ Ico 0 T)
      (hpx : completionMap f hW ι e hk hε hkε hsrc he (hW.toCompletion p) =
        completionMap f hW ι e hk hε hkε hsrc he (hW.completionEnd (t, x))) :
      hW.toCompletion p = hW.completionEnd (t, x) := by
    rw [completionMap_toCompletion, completionMap_completionEnd f hW ι e hk hε hkε hsrc he ht.1]
      at hpx
    rcases ht.1.eq_or_lt with rfl | ht0
    · rw [radialRadius_zero hk' hε, ← he, e.apply_symm_apply] at hpx
      rw [hW.completionEnd_zero, hιinj hpx]
    · have htT := ht.2.trans_le hTρ
      have hlt := strictAntiOn_radialRadius hk' hkε (show (0 : ℝ) ∈ Iio _ from ht0.trans htT)
        htT ht0
      rw [radialRadius_zero hk' hε] at hlt
      exact absurd hpx (hband p _ _ ⟨radialRadius_pos hk' hkε htT, hlt⟩)
  intro z z' hzz'
  have hc := congrArg Subtype.val hzz'
  simp only [coe_truncationInteriorMap_apply, truncationMap_apply] at hc
  refine Subtype.ext (Subtype.ext ?_)
  have hz := (IsStrongFilling.interior_setOf_completionHeight_le (h := hW) hT).subset z.property
  have hz' := (IsStrongFilling.interior_setOf_completionHeight_le (h := hW) hT).subset z'.property
  rcases hz with ⟨p, -, hp⟩ | ⟨⟨t, x⟩, ⟨ht, -⟩, hq⟩ <;>
    rcases hz' with ⟨p', -, hp'⟩ | ⟨⟨t', x'⟩, ⟨ht', -⟩, hq'⟩
  · rw [← hp, ← hp', completionMap_toCompletion, completionMap_toCompletion] at hc
    rw [← hp, ← hp', hιinj hc]
  · rw [← hp, ← hq'] at hc ⊢
    exact hmix p x' ht' hc
  · rw [← hq, ← hp'] at hc ⊢
    exact (hmix p' x ht hc.symm).symm
  · rw [← hq, ← hq', completionMap_completionEnd f hW ι e hk hε hkε hsrc he ht.1,
      completionMap_completionEnd f hW ι e hk hε hkε hsrc he ht'.1] at hc
    have h := injOn_discBundlePolar_radialRadius f hk hkε (Ψ := Ψ)
      (show (e.symm x, t) ∈ _ from ⟨ht.2.trans_le hTρ, hsrc _ _ (hρ ht.1)⟩)
      (show (e.symm x', t') ∈ _ from ⟨ht'.2.trans_le hTρ, hsrc _ _ (hρ ht'.1)⟩) hc
    simp only [Prod.mk.injEq, e.symm.injective.eq_iff] at h
    rw [← hq, ← hq', h.1, h.2]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- **The map `q` on the interior of the truncation is onto the complement.** In the setting of
`truncationInteriorMap`, let `0 < ε`, so that `T = -log (1 - π k ε²)`, where the radius vanishes,
is positive, and truncate at `T`. Suppose that each point of `nonzeroOpens hs` is either in the
image of `ι` or a point `Ψ (discBundlePolar (φ, r))` with `0 < r < ε`, as for the region `W_ε`
outside a thin tube. Then `truncationInteriorMap` is surjective. -/
theorem surjective_truncationInteriorMap
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (h0 : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ b, s (Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b)) = 0)
    (hι : ∀ p, ι p ∈ nonzeroOpens hs)
    (hpq : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ φ, ∀ r ∈ Ioc 0 ε, (φ, r) ∈ polarQuotientOpens Ψ hs h0)
    (hε : 0 < ε)
    (hcover : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ y : nonzeroOpens hs, (y : M) ∈ range ι ∨
        ∃ φ, ∃ r ∈ Ioo 0 ε, Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, r)) = y) :
    letI := hW.truncationChartedSpace (neg_log_one_sub_pi_mul_sq_pos (Int.cast_pos.2 hk) hε hkε).le
    Function.Surjective
      (truncationInteriorMap f hW ι e hk hε.le hkε hsrc he hs h0 hι hpq
        (neg_log_one_sub_pi_mul_sq_pos (Int.cast_pos.2 hk) hε hkε).le le_rfl) := by
  have := nonempty_fiber_of_nonempty Circle P
  have hk' : (0 : ℝ) < k := Int.cast_pos.2 hk
  have hT := neg_log_one_sub_pi_mul_sq_pos hk' hε hkε
  let _ := hW.truncationChartedSpace hT.le
  intro y
  -- A point of the completion in the image of the interior of `W` or of `[0, T) × ∂W` that is
  -- sent to `y` gives a preimage of `y`.
  have hlift (w : hW.Completion)
      (hw : w ∈ hW.toCompletion '' (𝓡∂ (n + 1)).interior W ∪
        hW.completionEnd '' (Ico 0 (-log (1 - π * k * ε ^ 2)) ×ˢ univ))
      (hwy : completionMap f hW ι e hk hε.le hkε hsrc he w = y) :
      ∃ z, truncationInteriorMap f hW ι e hk hε.le hkε hsrc he hs h0 hι hpq hT.le le_rfl z = y := by
    have hwT : hW.completionHeight w ≤ -log (1 - π * k * ε ^ 2) := by
      rcases hw with ⟨p, -, rfl⟩ | ⟨⟨t, x⟩, ⟨ht, -⟩, rfl⟩
      · exact (hW.completionHeight_toCompletion_nonpos p).trans hT.le
      · rw [hW.completionHeight_completionEnd (by linarith [hW.collarWidth_pos, ht.1])]
        exact ht.2.le
    refine ⟨⟨⟨w, hwT⟩, ?_⟩, Subtype.ext ?_⟩
    · rw [IsStrongFilling.interior_setOf_completionHeight_le (h := hW) hT.le]
      exact hw
    · rw [coe_truncationInteriorMap_apply, truncationMap_apply]
      exact hwy
  rcases hcover y with ⟨p, hp⟩ | ⟨φ, r, hr, hry⟩
  · by_cases hpi : p ∈ (𝓡∂ (n + 1)).interior W
    · exact hlift _ (Or.inl ⟨p, hpi, rfl⟩) (by rw [completionMap_toCompletion, hp])
    · have hpb : p ∈ (𝓡∂ (n + 1)).boundary W := by
        rwa [← ModelWithCorners.compl_interior]
      refine hlift (hW.completionEnd (0, ⟨p, hpb⟩)) (Or.inr ⟨_, ⟨⟨le_rfl, hT⟩, trivial⟩, rfl⟩) ?_
      rw [hW.completionEnd_zero, completionMap_toCompletion, hp]
  · -- The radius takes the value `r` at some time in `[0, T]`, by intermediate values.
    obtain ⟨t, ht, htr⟩ := intermediate_value_Icc' hT.le
      (continuous_radialRadius k ε).continuousOn
      (show r ∈ Icc _ _ by
        rw [radialRadius_neg_log hkε, radialRadius_zero hk' hε.le]
        exact Ioo_subset_Icc_self hr)
    have htT : t < -log (1 - π * k * ε ^ 2) := ht.2.lt_of_ne <| by
      rintro rfl
      rw [radialRadius_neg_log hkε] at htr
      exact hr.1.ne htr
    refine hlift (hW.completionEnd (t, e φ)) (Or.inr ⟨_, ⟨⟨ht.1, htT⟩, trivial⟩, rfl⟩) ?_
    rw [completionMap_completionEnd f hW ι e hk hε.le hkε hsrc he ht.1, e.symm_apply_apply, htr,
      hry]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- **The interior of the truncation is diffeomorphic to the complement of the zero set.** Let
`e` be a diffeomorphism from the frames `S` of the power bundle onto `∂W`, let `ι` be injective
and a smooth local diffeomorphism at each interior point of `W`, and suppose that for each frame
`φ`, the map `ι` sends the point `Φ (t, e φ)` of the collar of `W` to
`Ψ (discBundlePolar (φ, ρ t))`, with `ρ = radialRadius k ε`, at each time
`t ∈ (-collarWidth, 0]` with `ρ t < r₁`, where `0 < ε < r₁`. Suppose also that the points of
`nonzeroOpens hs` off the image of `ι` are exactly the points `Ψ (discBundlePolar (φ, r))` with
`0 < r < ε`. Then for `T = -log (1 - π k ε²)`, which is positive, the map `truncationInteriorMap`
is a diffeomorphism from the charted interior of the truncation `{completionHeight ≤ T}`, modelled
on `ℝⁿ⁺¹`, onto `nonzeroOpens hs` (`coe_truncationInteriorDiffeomorph`). -/
def truncationInteriorDiffeomorph
    (e : haveI := nonempty_fiber_of_nonempty Circle P
      ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ)
        ≃ₘ⟮IB.prod (𝓡 1), 𝓡 n⟯ (𝓡∂ (n + 1)).boundary W)
    (he : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ φ, ι (e φ) = Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, ε)))
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (h0 : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ b, s (Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b)) = 0)
    (hι : ∀ p, ι p ∈ nonzeroOpens hs)
    (hpq : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ φ, ∀ r ∈ Ioc 0 ε, (φ, r) ∈ polarQuotientOpens Ψ hs h0)
    (hε : 0 < ε)
    (hιW : ∀ p ∈ (𝓡∂ (n + 1)).interior W, IsLocalDiffeomorphAt (𝓡∂ (n + 1)) I ∞ ι p)
    {r₁ : ℝ} (hεr : ε < r₁)
    (hcollar : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ φ, ∀ t ∈ Ioc (-hW.collarWidth) 0, radialRadius k ε t < r₁ →
        ι (hW.collarFlow (t, e φ)) =
          Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, radialRadius k ε t)))
    (hιinj : Function.Injective ι)
    (hband : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ p φ, ∀ r ∈ Ioo 0 ε, ι p ≠ Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, r)))
    (hcover : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ y : nonzeroOpens hs, (y : M) ∈ range ι ∨
        ∃ φ, ∃ r ∈ Ioo 0 ε, Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, r)) = y) :
    letI := hW.truncationChartedSpace (neg_log_one_sub_pi_mul_sq_pos (Int.cast_pos.2 hk) hε hkε).le
    (𝓡∂ (n + 1)).interior {z | hW.completionHeight z ≤ -log (1 - π * k * ε ^ 2)} ≃ₘ⟮𝓡 (n + 1), I⟯
      nonzeroOpens hs :=
  haveI := nonempty_fiber_of_nonempty Circle P
  letI := hW.truncationChartedSpace (neg_log_one_sub_pi_mul_sq_pos (Int.cast_pos.2 hk) hε hkε).le
  (isLocalDiffeomorph_truncationInteriorMap f hW ι hk hε.le hkε hsrc e he hs h0 hι hpq
    (neg_log_one_sub_pi_mul_sq_pos (Int.cast_pos.2 hk) hε hkε).le le_rfl hιW hεr
    hcollar).diffeomorphOfBijective
    ⟨injective_truncationInteriorMap f hW ι e.toHomeomorph hk hε.le hkε hsrc he hs h0 hι hpq
      (neg_log_one_sub_pi_mul_sq_pos (Int.cast_pos.2 hk) hε hkε).le le_rfl hιinj hband,
    surjective_truncationInteriorMap f hW ι e.toHomeomorph hk hkε hsrc he hs h0 hι hpq hε hcover⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The function of `truncationInteriorDiffeomorph` is `truncationInteriorMap`. -/
@[simp]
theorem coe_truncationInteriorDiffeomorph
    (e : haveI := nonempty_fiber_of_nonempty Circle P
      ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ)
        ≃ₘ⟮IB.prod (𝓡 1), 𝓡 n⟯ (𝓡∂ (n + 1)).boundary W)
    (he : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ φ, ι (e φ) = Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, ε)))
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (h0 : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ b, s (Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b)) = 0)
    (hι : ∀ p, ι p ∈ nonzeroOpens hs)
    (hpq : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ φ, ∀ r ∈ Ioc 0 ε, (φ, r) ∈ polarQuotientOpens Ψ hs h0)
    (hε : 0 < ε)
    (hιW : ∀ p ∈ (𝓡∂ (n + 1)).interior W, IsLocalDiffeomorphAt (𝓡∂ (n + 1)) I ∞ ι p)
    {r₁ : ℝ} (hεr : ε < r₁)
    (hcollar : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ φ, ∀ t ∈ Ioc (-hW.collarWidth) 0, radialRadius k ε t < r₁ →
        ι (hW.collarFlow (t, e φ)) =
          Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, radialRadius k ε t)))
    (hιinj : Function.Injective ι)
    (hband : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ p φ, ∀ r ∈ Ioo 0 ε, ι p ≠ Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, r)))
    (hcover : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ y : nonzeroOpens hs, (y : M) ∈ range ι ∨
        ∃ φ, ∃ r ∈ Ioo 0 ε, Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, r)) = y) :
    letI := hW.truncationChartedSpace (neg_log_one_sub_pi_mul_sq_pos (Int.cast_pos.2 hk) hε hkε).le
    ⇑(truncationInteriorDiffeomorph f hW ι hk hkε hsrc e he hs h0 hι hpq hε hιW hεr hcollar
        hιinj hband hcover) =
      truncationInteriorMap f hW ι e.toHomeomorph hk hε.le hkε hsrc he hs h0 hι hpq
        (neg_log_one_sub_pi_mul_sq_pos (Int.cast_pos.2 hk) hε hkε).le le_rfl :=
  haveI := nonempty_fiber_of_nonempty Circle P
  IsLocalDiffeomorph.coe_diffeomorphOfBijective _ _

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The diffeomorphism `truncationInteriorDiffeomorph`, read in `M`, is `completionMap` at the
image of each point in the completion. -/
theorem val_comp_truncationInteriorDiffeomorph
    (e : haveI := nonempty_fiber_of_nonempty Circle P
      ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ)
        ≃ₘ⟮IB.prod (𝓡 1), 𝓡 n⟯ (𝓡∂ (n + 1)).boundary W)
    (he : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ φ, ι (e φ) = Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, ε)))
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (h0 : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ b, s (Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b)) = 0)
    (hι : ∀ p, ι p ∈ nonzeroOpens hs)
    (hpq : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ φ, ∀ r ∈ Ioc 0 ε, (φ, r) ∈ polarQuotientOpens Ψ hs h0)
    (hε : 0 < ε)
    (hιW : ∀ p ∈ (𝓡∂ (n + 1)).interior W, IsLocalDiffeomorphAt (𝓡∂ (n + 1)) I ∞ ι p)
    {r₁ : ℝ} (hεr : ε < r₁)
    (hcollar : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ φ, ∀ t ∈ Ioc (-hW.collarWidth) 0, radialRadius k ε t < r₁ →
        ι (hW.collarFlow (t, e φ)) =
          Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, radialRadius k ε t)))
    (hιinj : Function.Injective ι)
    (hband : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ p φ, ∀ r ∈ Ioo 0 ε, ι p ≠ Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, r)))
    (hcover : haveI := nonempty_fiber_of_nonempty Circle P
      ∀ y : nonzeroOpens hs, (y : M) ∈ range ι ∨
        ∃ φ, ∃ r ∈ Ioo 0 ε, Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, r)) = y) :
    letI := hW.truncationChartedSpace (neg_log_one_sub_pi_mul_sq_pos (Int.cast_pos.2 hk) hε hkε).le
    Subtype.val ∘ ⇑(truncationInteriorDiffeomorph f hW ι hk hkε hsrc e he hs h0 hι hpq hε hιW
        hεr hcollar hιinj hband hcover) =
      fun z : (𝓡∂ (n + 1)).interior {z | hW.completionHeight z ≤ -log (1 - π * k * ε ^ 2)} ↦
        completionMap f hW ι e.toHomeomorph hk hε.le hkε hsrc he
          ((z : {z | hW.completionHeight z ≤ -log (1 - π * k * ε ^ 2)}) : hW.Completion) := by
  have := nonempty_fiber_of_nonempty Circle P
  rw [coe_truncationInteriorDiffeomorph]
  exact val_comp_truncationInteriorMap f hW ι e.toHomeomorph hk hε.le hkε hsrc he hs h0 hι hpq
    (neg_log_one_sub_pi_mul_sq_pos (Int.cast_pos.2 hk) hε hkε).le le_rfl

end TruncationMap

end PowerBundle

end SymplecticGeometry
