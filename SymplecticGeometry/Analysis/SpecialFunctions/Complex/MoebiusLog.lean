/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import SymplecticGeometry.Analysis.SpecialFunctions.Complex.CylinderCoord
public import SymplecticGeometry.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# A logarithm of a Möbius transformation on a closed disc

Let `A ∈ GL(2, ℂ)` be a Möbius transformation, `w ↦ (a w + b) / (c w + d)`, that sends the closed
disc `‖w‖ ≤ ρ` into the punctured plane `ℂ \ {0}`, neither to `0` nor to `∞` of the Riemann sphere.
Then `a w + b` and `c w + d` do not vanish on the disc, so `b ≠ 0`, `d ≠ 0`, and
`‖(a / b) w‖ < 1`, `‖(c / d) w‖ < 1` there. Hence

  `log (1 + (a / b) w) - log (1 + (c / d) w) + log (b / d)`

(`Matrix.GeneralLinearGroup.moebiusLog`) is a holomorphic branch of `log (A • w)` near the disc.
Divided by `2π` and split into its real and imaginary parts, it gives cylinder coordinates
`(s, t) ∈ ℝ × ℝ` of `A • w`, with a real lift `t` of the angle
(`Matrix.GeneralLinearGroup.cylinderChart`): `A • w = exp (2π (s + i t))`.

This chart is smooth on an open neighbourhood of the disc, injective on the disc, and its
derivative is invertible there: the chart is an injective immersion of the disc into the strip
`ℝ × ℝ`, in the form that the charts of `Analysis/Sobolev/Cylinder/ChartLp.lean` take. It reads
the cylinder coordinates of a point of a cylinder of a nodal curve in a coordinate centred at a
node, which [Pardon2016], §C.4 and §C.6, uses on the ends and necks of glued curves.

## Main definitions

* `Matrix.GeneralLinearGroup.moebiusLog`: the branch of `log (A • w)` above.
* `Matrix.GeneralLinearGroup.moebiusLogDeriv`: its complex derivative,
  `(a / b) / (1 + (a / b) w) - (c / d) / (1 + (c / d) w)`.
* `Matrix.GeneralLinearGroup.moebiusLogDomain`: the open set where both logarithms are taken in
  the slit plane.
* `Matrix.GeneralLinearGroup.cylinderChart`: the map `w ↦ (Re, Im) (moebiusLog A w / (2π))`.
* `Matrix.GeneralLinearGroup.cylinderChartDeriv`: its real derivative.

## Main results

* `Matrix.GeneralLinearGroup.smul_coe_eq_cylinderExp_cylinderChart`: on the disc,
  `A • w = cylinderExp ((cylinderChart A w).1, [(cylinderChart A w).2])` in `OnePoint ℂ`.
* `Matrix.GeneralLinearGroup.hasFDerivAt_cylinderChart`,
  `Matrix.GeneralLinearGroup.contDiffOn_cylinderChart`: the chart is smooth on an open set
  `Matrix.GeneralLinearGroup.moebiusLogDomain A` that contains the disc
  (`Matrix.GeneralLinearGroup.closedBall_subset_moebiusLogDomain`).
* `Matrix.GeneralLinearGroup.continuousOn_cylinderChartDeriv`,
  `Matrix.GeneralLinearGroup.isInvertible_cylinderChartDeriv`,
  `Matrix.GeneralLinearGroup.injOn_cylinderChart`: its derivative is continuous and invertible
  on the disc, and the chart is injective there.
* `Matrix.GeneralLinearGroup.moebiusLogDeriv_eq_det_div`: on the disc, the derivative of
  `moebiusLog` is `(ad - bc) / ((a w + b) (c w + d))`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.4 and §C.6.
-/

public section

open Metric Real
open scoped OnePoint

namespace Matrix.GeneralLinearGroup

variable (A : GL (Fin 2) ℂ)

/-- **A logarithm of a Möbius transformation**: for `A = (a b; c d)`, the function
`log (1 + (a / b) w) - log (1 + (c / d) w) + log (b / d)`, a branch of `log (A • w)` on the discs
about `0` that `A` sends into `ℂ \ {0}` (`Matrix.GeneralLinearGroup.exp_moebiusLog`). -/
noncomputable def moebiusLog (w : ℂ) : ℂ :=
  Complex.log (1 + A 0 0 / A 0 1 * w) - Complex.log (1 + A 1 0 / A 1 1 * w) +
    Complex.log (A 0 1 / A 1 1)

theorem moebiusLog_def (w : ℂ) :
    A.moebiusLog w = Complex.log (1 + A 0 0 / A 0 1 * w) -
      Complex.log (1 + A 1 0 / A 1 1 * w) + Complex.log (A 0 1 / A 1 1) :=
  (rfl)

/-- The complex derivative `(a / b) / (1 + (a / b) w) - (c / d) / (1 + (c / d) w)` of
`Matrix.GeneralLinearGroup.moebiusLog`. -/
noncomputable def moebiusLogDeriv (w : ℂ) : ℂ :=
  A 0 0 / A 0 1 / (1 + A 0 0 / A 0 1 * w) - A 1 0 / A 1 1 / (1 + A 1 0 / A 1 1 * w)

theorem moebiusLogDeriv_def (w : ℂ) :
    A.moebiusLogDeriv w =
      A 0 0 / A 0 1 / (1 + A 0 0 / A 0 1 * w) - A 1 0 / A 1 1 / (1 + A 1 0 / A 1 1 * w) :=
  (rfl)

/-- The open set of the `w` at which both logarithms of `Matrix.GeneralLinearGroup.moebiusLog`
are taken in the slit plane, where it is holomorphic. -/
def moebiusLogDomain : Set ℂ :=
  {w | 1 + A 0 0 / A 0 1 * w ∈ Complex.slitPlane ∧ 1 + A 1 0 / A 1 1 * w ∈ Complex.slitPlane}

theorem mem_moebiusLogDomain_iff {w : ℂ} :
    w ∈ A.moebiusLogDomain ↔
      1 + A 0 0 / A 0 1 * w ∈ Complex.slitPlane ∧ 1 + A 1 0 / A 1 1 * w ∈ Complex.slitPlane :=
  Iff.rfl

theorem isOpen_moebiusLogDomain : IsOpen A.moebiusLogDomain :=
  (Complex.isOpen_slitPlane.preimage (by fun_prop)).inter
    (Complex.isOpen_slitPlane.preimage (by fun_prop))

/-- **Cylinder coordinates through a Möbius transformation**: the point
`(Re, Im) (moebiusLog A w / (2π))` of `ℝ × ℝ`, cylinder coordinates `(s, t)` of `A • w` with a
real lift `t` of the angle (`Matrix.GeneralLinearGroup.smul_coe_eq_cylinderExp_cylinderChart`). -/
noncomputable def cylinderChart (w : ℂ) : ℝ × ℝ :=
  Complex.equivRealProdCLM (A.moebiusLog w / (2 * π))

theorem cylinderChart_def (w : ℂ) :
    A.cylinderChart w = Complex.equivRealProdCLM (A.moebiusLog w / (2 * π)) :=
  (rfl)

private theorem two_mul_ofReal_pi : (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) := by
  push_cast
  rfl

@[simp]
theorem cylinderChart_fst (w : ℂ) : (A.cylinderChart w).1 = (A.moebiusLog w).re / (2 * π) := by
  rw [cylinderChart_def, Complex.equivRealProdCLM_apply, two_mul_ofReal_pi, Complex.div_ofReal_re]

@[simp]
theorem cylinderChart_snd (w : ℂ) : (A.cylinderChart w).2 = (A.moebiusLog w).im / (2 * π) := by
  rw [cylinderChart_def, Complex.equivRealProdCLM_apply, two_mul_ofReal_pi, Complex.div_ofReal_im]

/-- The real derivative of `Matrix.GeneralLinearGroup.cylinderChart`: multiplication by
`moebiusLogDeriv A w / (2π)`, followed by `ℂ ≃ ℝ × ℝ`. -/
noncomputable def cylinderChartDeriv (w : ℂ) : ℂ →L[ℝ] ℝ × ℝ :=
  (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).comp
    (ContinuousLinearMap.lsmul ℝ ℂ (A.moebiusLogDeriv w / (2 * π)))

theorem cylinderChartDeriv_def (w : ℂ) :
    A.cylinderChartDeriv w = (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).comp
      (ContinuousLinearMap.lsmul ℝ ℂ (A.moebiusLogDeriv w / (2 * π))) :=
  (rfl)

@[simp]
theorem cylinderChartDeriv_apply (w v : ℂ) :
    A.cylinderChartDeriv w v = Complex.equivRealProdCLM (A.moebiusLogDeriv w / (2 * π) * v) := by
  rw [cylinderChartDeriv_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.lsmul_apply,
    smul_eq_mul, ContinuousLinearEquiv.coe_coe]

variable {A} {ρ : ℝ}

/-- If `x w + y` vanishes nowhere on the closed disc of radius `ρ`, then `‖(x / y) w‖ < 1` on it:
otherwise the root `-y / x` would lie in the disc. -/
private theorem norm_div_mul_lt_one {x y w : ℂ} (hw : ‖w‖ ≤ ρ)
    (h : ∀ w' ∈ closedBall (0 : ℂ) ρ, x * w' + y ≠ 0) : ‖x / y * w‖ < 1 := by
  have hy : y ≠ 0 := by
    simpa using h 0 (by simpa using (norm_nonneg w).trans hw)
  by_contra hle
  push Not at hle
  have hx : x ≠ 0 := by
    rintro rfl
    norm_num at hle
  refine h (-y / x) ?_ (by field_simp; ring)
  rw [mem_closedBall_zero_iff, norm_div, norm_neg]
  rw [norm_mul, norm_div, div_mul_eq_mul_div, one_le_div (norm_pos_iff.2 hy)] at hle
  rw [div_le_iff₀ (norm_pos_iff.2 hx)]
  exact hle.trans (by rw [mul_comm]; gcongr)

/-- The complex derivative of `Matrix.GeneralLinearGroup.moebiusLog` on its domain. -/
theorem hasDerivAt_moebiusLog {w : ℂ} (hw : w ∈ A.moebiusLogDomain) :
    HasDerivAt A.moebiusLog (A.moebiusLogDeriv w) w := by
  have h₁ : HasDerivAt (fun w ↦ 1 + A 0 0 / A 0 1 * w) (A 0 0 / A 0 1) w := by
    simpa using ((hasDerivAt_id w).const_mul (A 0 0 / A 0 1)).const_add 1
  have h₂ : HasDerivAt (fun w ↦ 1 + A 1 0 / A 1 1 * w) (A 1 0 / A 1 1) w := by
    simpa using ((hasDerivAt_id w).const_mul (A 1 0 / A 1 1)).const_add 1
  exact ((h₁.clog hw.1).sub (h₂.clog hw.2)).add_const _

/-- `Matrix.GeneralLinearGroup.moebiusLog` is holomorphic on its domain. -/
theorem contDiffAt_moebiusLog {n : WithTop ℕ∞} {w : ℂ} (hw : w ∈ A.moebiusLogDomain) :
    ContDiffAt ℂ n A.moebiusLog w := by
  rw [show A.moebiusLog = _ from funext A.moebiusLog_def]
  exact (((Complex.contDiffAt_log hw.1).comp w
      (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id))).sub
    ((Complex.contDiffAt_log hw.2).comp w
      (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)))).add contDiffAt_const

theorem continuousOn_moebiusLogDeriv : ContinuousOn A.moebiusLogDeriv A.moebiusLogDomain :=
  (continuousOn_const.div (by fun_prop) fun _ (hw : _ ∈ A.moebiusLogDomain) ↦
      Complex.slitPlane_ne_zero hw.1).sub
    (continuousOn_const.div (by fun_prop) fun _ (hw : _ ∈ A.moebiusLogDomain) ↦
      Complex.slitPlane_ne_zero hw.2)

/-- **The derivative of the cylinder chart**: on the domain of
`Matrix.GeneralLinearGroup.moebiusLog`, `Matrix.GeneralLinearGroup.cylinderChart` has the
derivative `Matrix.GeneralLinearGroup.cylinderChartDeriv`. -/
theorem hasFDerivAt_cylinderChart {w : ℂ} (hw : w ∈ A.moebiusLogDomain) :
    HasFDerivAt A.cylinderChart (A.cylinderChartDeriv w) w := by
  have h := (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).hasFDerivAt.comp w
    ((((hasDerivAt_moebiusLog hw).div_const (2 * π)).hasFDerivAt).restrictScalars ℝ)
  convert h using 1
  · ext v <;> simp [cylinderChart_def, -cylinderChart_fst, -cylinderChart_snd]
  · ext v <;> simp [mul_comm]

/-- The cylinder chart is smooth on the domain of `Matrix.GeneralLinearGroup.moebiusLog`, an open
set (`Matrix.GeneralLinearGroup.isOpen_moebiusLogDomain`) that contains the closed disc that `A`
sends into `ℂ \ {0}` (`Matrix.GeneralLinearGroup.closedBall_subset_moebiusLogDomain`). -/
theorem contDiffOn_cylinderChart {n : WithTop ℕ∞} :
    ContDiffOn ℝ n A.cylinderChart A.moebiusLogDomain := fun w hw ↦
  ((Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).contDiff.contDiffAt.comp w
    (((contDiffAt_moebiusLog hw).div_const _).restrict_scalars ℝ)).contDiffWithinAt

/-- The derivative of the cylinder chart is continuous on the domain of
`Matrix.GeneralLinearGroup.moebiusLog`. -/
theorem continuousOn_cylinderChartDeriv :
    ContinuousOn A.cylinderChartDeriv A.moebiusLogDomain := by
  simp_rw [funext A.cylinderChartDeriv_def]
  exact continuousOn_const.clm_comp ((ContinuousLinearMap.lsmul ℝ ℂ).continuous.comp_continuousOn
    (continuousOn_moebiusLogDeriv.div_const _))

variable (hA : ∀ w ∈ closedBall (0 : ℂ) ρ,
  A • (w : OnePoint ℂ) ≠ OnePoint.infty ∧ A • (w : OnePoint ℂ) ≠ ((0 : ℂ) : OnePoint ℂ))
include hA

/-- On the closed disc that `A` sends into `ℂ \ {0}`, the denominator `c w + d` vanishes
nowhere. -/
theorem denom_ne_zero_of_mem_closedBall {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) ρ) :
    A 1 0 * w + A 1 1 ≠ 0 :=
  mt OnePoint.smul_some_eq_infty_iff.2 (hA w hw).1

/-- On the closed disc that `A` sends into `ℂ \ {0}`, the numerator `a w + b` vanishes nowhere. -/
theorem num_ne_zero_of_mem_closedBall {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) ρ) :
    A 0 0 * w + A 0 1 ≠ 0 := by
  intro h0
  have h := (hA w hw).2
  rw [OnePoint.smul_coe_of_ne_zero (denom_ne_zero_of_mem_closedBall hA hw), h0, zero_div] at h
  exact h rfl

/-- The closed disc that `A` sends into `ℂ \ {0}` lies in the domain of holomorphy of
`Matrix.GeneralLinearGroup.moebiusLog`. -/
theorem closedBall_subset_moebiusLogDomain : closedBall (0 : ℂ) ρ ⊆ A.moebiusLogDomain :=
  fun _ hw ↦ ⟨Complex.mem_slitPlane_of_norm_lt_one
      (norm_div_mul_lt_one (mem_closedBall_zero_iff.1 hw) fun _ ↦
        num_ne_zero_of_mem_closedBall hA),
    Complex.mem_slitPlane_of_norm_lt_one
      (norm_div_mul_lt_one (mem_closedBall_zero_iff.1 hw) fun _ ↦
        denom_ne_zero_of_mem_closedBall hA)⟩

/-- On the closed disc that `A` sends into `ℂ \ {0}`, the cylinder chart has the derivative
`Matrix.GeneralLinearGroup.cylinderChartDeriv` within the disc. -/
theorem hasFDerivWithinAt_cylinderChart {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) ρ) :
    HasFDerivWithinAt A.cylinderChart (A.cylinderChartDeriv w) (closedBall (0 : ℂ) ρ) w :=
  (hasFDerivAt_cylinderChart (closedBall_subset_moebiusLogDomain hA hw)).hasFDerivWithinAt

/-- On the closed disc that `A` sends into `ℂ \ {0}`, the entries `b` and `d` of `A` and the
arguments `1 + (a / b) w` and `1 + (c / d) w` of the two logarithms of
`Matrix.GeneralLinearGroup.moebiusLog` do not vanish. -/
theorem ne_zero_of_mem_closedBall {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) ρ) :
    A 0 1 ≠ 0 ∧ A 1 1 ≠ 0 ∧ 1 + A 0 0 / A 0 1 * w ≠ 0 ∧ 1 + A 1 0 / A 1 1 * w ≠ 0 := by
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) ρ := by
    simpa using (norm_nonneg w).trans (mem_closedBall_zero_iff.1 hw)
  exact ⟨by simpa using num_ne_zero_of_mem_closedBall hA h0,
    by simpa using denom_ne_zero_of_mem_closedBall hA h0,
    Complex.slitPlane_ne_zero (closedBall_subset_moebiusLogDomain hA hw).1,
    Complex.slitPlane_ne_zero (closedBall_subset_moebiusLogDomain hA hw).2⟩

/-- **`moebiusLog` is a logarithm of the Möbius transformation** on the closed disc that `A`
sends into `ℂ \ {0}`: `exp (moebiusLog A w) = (a w + b) / (c w + d)`. -/
theorem exp_moebiusLog {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) ρ) :
    Complex.exp (A.moebiusLog w) = (A 0 0 * w + A 0 1) / (A 1 0 * w + A 1 1) := by
  obtain ⟨hb, hd, hnum, hden⟩ := ne_zero_of_mem_closedBall hA hw
  rw [moebiusLog_def, Complex.exp_add, Complex.exp_sub, Complex.exp_log hnum,
    Complex.exp_log hden, Complex.exp_log (div_ne_zero hb hd)]
  have := denom_ne_zero_of_mem_closedBall hA hw
  field_simp
  ring

/-- **The disc in cylinder coordinates**: on the closed disc that `A` sends into `ℂ \ {0}`, the
point `A • w` of the Riemann sphere is `exp (2π (s + i t))` for `(s, t) = cylinderChart A w`. -/
theorem smul_coe_eq_cylinderExp_cylinderChart {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) ρ) :
    A • (w : OnePoint ℂ) = ((Complex.cylinderExp
      ((A.cylinderChart w).1, ((A.cylinderChart w).2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ) := by
  rw [OnePoint.smul_coe_of_ne_zero (denom_ne_zero_of_mem_closedBall hA hw),
    ← exp_moebiusLog hA hw, cylinderChart_fst, cylinderChart_snd, Complex.cylinderExp_re_div_im_div]

/-- **The derivative of `moebiusLog` in closed form**: on the closed disc that `A` sends into
`ℂ \ {0}`, `moebiusLogDeriv A w = (ad - bc) / ((a w + b) (c w + d))`. -/
theorem moebiusLogDeriv_eq_det_div {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) ρ) :
    A.moebiusLogDeriv w =
      (A : Matrix (Fin 2) (Fin 2) ℂ).det / ((A 0 0 * w + A 0 1) * (A 1 0 * w + A 1 1)) := by
  obtain ⟨hb, hd, -, -⟩ := ne_zero_of_mem_closedBall hA hw
  have hnum := num_ne_zero_of_mem_closedBall hA hw
  have hden := denom_ne_zero_of_mem_closedBall hA hw
  rw [moebiusLogDeriv_def, Matrix.det_fin_two,
    show 1 + A 0 0 / A 0 1 * w = (A 0 0 * w + A 0 1) / A 0 1 by field_simp; ring,
    show 1 + A 1 0 / A 1 1 * w = (A 1 0 * w + A 1 1) / A 1 1 by field_simp; ring,
    div_div_div_cancel_right₀ hb, div_div_div_cancel_right₀ hd, div_sub_div _ _ hnum hden]
  ring

/-- The derivative of `Matrix.GeneralLinearGroup.moebiusLog` vanishes nowhere on the closed disc
that `A` sends into `ℂ \ {0}`. -/
theorem moebiusLogDeriv_ne_zero {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) ρ) :
    A.moebiusLogDeriv w ≠ 0 := by
  rw [moebiusLogDeriv_eq_det_div hA hw]
  exact div_ne_zero A.det_ne_zero
    (mul_ne_zero (num_ne_zero_of_mem_closedBall hA hw) (denom_ne_zero_of_mem_closedBall hA hw))

/-- The derivative of the cylinder chart is invertible on the closed disc that `A` sends into
`ℂ \ {0}`. -/
theorem isInvertible_cylinderChartDeriv {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) ρ) :
    (A.cylinderChartDeriv w).IsInvertible := by
  have hc : A.moebiusLogDeriv w / (2 * π) ≠ 0 :=
    div_ne_zero (moebiusLogDeriv_ne_zero hA hw) (by simp [Real.pi_ne_zero])
  rw [cylinderChartDeriv_def]
  refine ContinuousLinearMap.isInvertible_equiv.comp
    ⟨ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (Units.mk0 _ hc), ?_⟩
  ext v
  simp

/-- The cylinder chart is injective on the closed disc that `A` sends into `ℂ \ {0}`: there it
determines `A • w`, and `A` acts injectively on the Riemann sphere. -/
theorem injOn_cylinderChart : Set.InjOn A.cylinderChart (closedBall (0 : ℂ) ρ) := by
  intro w hw w' hw' h
  have h' := smul_coe_eq_cylinderExp_cylinderChart hA hw
  rw [h, ← smul_coe_eq_cylinderExp_cylinderChart hA hw'] at h'
  exact OnePoint.coe_injective (smul_left_cancel A h')

end Matrix.GeneralLinearGroup
