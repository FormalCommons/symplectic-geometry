/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import SymplecticGeometry.Geometry.Manifold.DifferentialForm.SmoothFamily.Graph
public import SymplecticGeometry.Geometry.Manifold.Morse.GradientLike
public import SymplecticGeometry.Geometry.Symplectic.Moser.Field
public import SymplecticGeometry.Geometry.Symplectic.Liouville.OfPrimitive
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Homotopy
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth
import SymplecticGeometry.Geometry.Symplectic.Manifold.Flat
import SymplecticGeometry.LinearAlgebra.BilinearForm.Nondegenerate
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Regularity
import TauCeti.Topology.ContinuousOn.CompactDomination
import SymplecticGeometry.Geometry.Manifold.Flow.Complete
import TauCeti.Analysis.Calculus.Deriv.Const
import TauCeti.Topology.Maps.Proper.Basic
import SymplecticGeometry.Order.Monotone.Basic
import SymplecticGeometry.Topology.Maps.Proper

/-!
# Interpolating Liouville forms on a regular collar

Let `Λ` be a smooth one-form on `ℝ × M`, read as the path of one-forms `λ s` on `M` given by
its slices at `s` (`TauCeti.SmoothForm.mpullback (Prod.mk s)`), with `Ω s = d (λ s)` and with
`μ s` the slice of the time derivative `TauCeti.SmoothForm.timeDeriv Λ`, the velocity of the
path at `s`. For a smooth function `f` on `M`, a smooth cut-off `χ : ℝ → ℝ` and real `C` and
`t`, this file defines the one-form

  `collarForm Λ f χ C t = exp (C t (1 - χ ∘ f)) • λ (t χ ∘ f)`,

whose value at `x` is that of `λ (t χ (f x))` at `x`, rescaled by `exp (C t (1 - χ (f x)))`.
For a cut-off equal to `1` below a level `c'` and to `0` above a level `c''` of `f`, it is
`λ t` on `{f ≤ c'}` and `exp (C t) • λ 0` on `{f ≥ c''}`; on the collar
`{c' ≤ f ≤ c''}` it interpolates between the two. This file gives its values, its exterior
derivative and its smoothness in `t`. It defines the Liouville field of that derivative, the
field dual to the form under it, smooth in `(t, x)` where that derivative is nondegenerate, and
shows the derivative nondegenerate at each point where `Ω ρ` is and a scalar factor does not
vanish. It bounds `C` on a compact collar, and shows that for an antitone cut-off the exterior
derivatives, their Liouville fields and `f` form a Weinstein homotopy.

## Main definitions

* `SymplecticGeometry.collarForm Λ f χ C t`: the one-form above, the product of the function
  `x ↦ exp (C t (1 - χ (f x)))` (`TauCeti.SmoothForm.funSMulₗ`) with the slice of the path
  along `x ↦ t χ (f x)` (`SymplecticGeometry.IsSmoothFamily.sliceAlong`).
* `SymplecticGeometry.collarField Λ f χ C t`: the Liouville field of that form
  (`TauCeti.SmoothForm.liouvilleField`), at each `x` the inverse flat map of its exterior
  derivative at `x` applied to its value at `x`.

## Main results

* `SymplecticGeometry.collarForm_apply`: its value at `x`.
* `SymplecticGeometry.collarForm_apply_of_eq_one`, `SymplecticGeometry.collarForm_apply_of_eq_zero`
  and `SymplecticGeometry.collarForm_zero`: it is `λ t` where `χ ∘ f = 1`, `exp (C t) • λ 0`
  where `χ ∘ f = 0`, and `λ 0` at `t = 0`.
* `SymplecticGeometry.mextDeriv_collarForm_apply`: with `ρ = t χ (f x)`,
  `g = C t (1 - χ (f x))` and `τ = t χ' (f x)`, its exterior derivative at `x` is
  `exp g • (Ω ρ + a ∧ b)` for `a = τ df` and `b = μ ρ - C λ ρ`: on `v` and `w` it is
  `exp g * (Ω ρ (v, w) + a v * b w - b v * a w)`, the form of
  `LinearMap.BilinForm.IsAlt.nondegenerate_add_linMulLin_sub`;
  `SymplecticGeometry.bilinFormAt_mextDeriv_collarForm` states it with
  `LinearMap.BilinForm.linMulLin`.
* `SymplecticGeometry.mextDeriv_collarForm_apply_of_mul_deriv_eq_zero`: where `τ = 0`, it is
  `exp g • Ω ρ` at `x`, so that its flat map at `x` is invertible where that of `Ω ρ` is
  (`SymplecticGeometry.isInvertible_flat_mextDeriv_collarForm_of_mul_deriv_eq_zero`, in any
  dimension).
* `SymplecticGeometry.mextDeriv_collarForm_apply_of_eq_one` and
  `SymplecticGeometry.mextDeriv_collarForm_apply_of_eq_zero`: where moreover `χ' (f x) = 0`, it
  is `Ω t` at `x` where `χ (f x) = 1`, and `exp (C t) • Ω 0` where `χ (f x) = 0`. A cut-off
  constant on `(-∞, c']` and on `[c'', ∞)` has `χ' = 0` off `(c', c'')`, by Tau Ceti's
  `TauCeti.deriv_eq_zero_of_not_mem_Ioo`.
* `SymplecticGeometry.isInvertible_flat_mextDeriv_collarForm`: with `Y s` and `Z s` the Moser
  fields of `mextDerivₗ _ 1 Λ` with `-Λ` and `-Λ.timeDeriv` and cut-off `1`, the flat map of
  the exterior derivative at `x` is invertible where that of `Ω ρ` is and
  `1 + τ df (Z ρ - C Y ρ) ≠ 0`, by
  `LinearMap.BilinForm.IsAlt.nondegenerate_add_linMulLin_sub` with `w = Z ρ - C Y ρ`, which is
  dual to `b` under `Ω ρ`
  (`SymplecticGeometry.bilinFormAt_mextDeriv_mpullback_moserField_timeDeriv_sub_smul`); and
  `SymplecticGeometry.one_le_one_add_mul_mvfderiv_moserField_sub`: that factor is at least `1`
  where `|df (Z ρ)| ≤ C df (Y ρ)` and `τ ≤ 0`.
* `SymplecticGeometry.interior_collarField`: where the flat map of the exterior derivative at
  `x` is invertible, the interior product of the field with the derivative is the form at `x`;
  and `SymplecticGeometry.collarField_eq_iff`: the field is then the only vector with that
  property.
* `SymplecticGeometry.collarField_eq`: with `H s` the Moser field of `mextDerivₗ _ 1 Λ` with the
  pullback of `-df` along `Prod.snd` (cut-off `1`), so that `ι_{H ρ} Ω ρ = df` at `x`
  (`SymplecticGeometry.bilinFormAt_mextDeriv_mpullback_moserField_mvfderiv`), and under the
  hypotheses of the nondegeneracy lemma, the field at `x` is
  `Y ρ + (1 + a w)⁻¹ • (τ μ ρ (Y ρ) • H ρ - τ df (Y ρ) • (Z ρ - C Y ρ))`, by
  `LinearMap.BilinForm.IsAlt.eq_add_smul_of_add_linMulLin_sub` with `u = τ H ρ` and `y = Y ρ`,
  as `λ ρ (Y ρ) = Ω ρ (Y ρ, Y ρ) = 0`; and `SymplecticGeometry.mvfderiv_collarField`: then
  `df` of the field is `(1 + a w)⁻¹ df (Y ρ)`.
* `SymplecticGeometry.collarField_eq_moserField_of_mul_deriv_eq_zero`,
  `SymplecticGeometry.collarField_apply_of_eq_one`,
  `SymplecticGeometry.collarField_apply_of_eq_zero`
  and `SymplecticGeometry.collarField_zero`: the field is `Y ρ` where `τ = 0`, `Y t` where
  moreover `χ ∘ f = 1`, the field `X` with `λ 0 = ι_X η` where `χ ∘ f = 0` and `d (λ 0) = η`,
  and `X` at `t = 0`. These are proved from `SymplecticGeometry.collarField_eq_iff`, not from the
  formula.
* `SymplecticGeometry.isSmoothFamily_collarForm` and
  `SymplecticGeometry.isSmoothFamily_mextDeriv_collarForm`: the forms and their exterior
  derivatives are smooth families in `t`.
* `SymplecticGeometry.contMDiffAt_collarField`: the field is jointly smooth in `(t, x)` at each
  point where the flat map of the exterior derivative is invertible, as it is the Liouville field
  of the interpolated form, a smooth family
  (`SymplecticGeometry.IsSmoothFamily.contMDiffAt_liouvilleField`);
  `SymplecticGeometry.contMDiff_unitInterval_collarField`: so it is smooth on
  `unitInterval × M` where that flat map is invertible at every time and point; and
  `SymplecticGeometry.contMDiff_collarField` and
  `SymplecticGeometry.isLiouvilleVectorField_collarField`: at a fixed time where the exterior
  derivative is nondegenerate, the field is smooth and a Liouville field of it.
* `SymplecticGeometry.exists_forall_abs_mvfderiv_le_mul`: the constant `C`. Let `Y s` and `Z s`
  be the Moser fields of `dΛ` with `-Λ` and `-Λ.timeDeriv` (cut-off `1`), so that
  `ι_{Y s} Ω s = λ s` and `ι_{Z s} Ω s = μ s` where `Ω s` is nondegenerate. For a proper `f`
  whose collar `{c' ≤ f ≤ c''}` holds no critical point, with `Ω s` nondegenerate and `Y s`
  gradient-like for `f` on the collar for `s ∈ [0, 1]`, there is `C₀` with
  `|df (Z s)| ≤ C df (Y s)` on the collar for all `s ∈ [0, 1]` and `C ≥ C₀`.
* `SymplecticGeometry.one_le_one_add_mul_mvfderiv_moserField_sub_of_antitone`: for an antitone
  `χ` equal to `1` below `c'` and to `0` above `c''`, and `C` with the bound on the collar, the
  factor of the nondegeneracy condition is at least `1` at every point and time in `[0, 1]`: by
  the bound on the collar, and as `χ' = 0` off it.
* `SymplecticGeometry.IsWeinsteinStructure.isNondegenerate_mextDeriv_collarForm`,
  `SymplecticGeometry.IsWeinsteinStructure.collarField_apply_of_le`,
  `SymplecticGeometry.IsWeinsteinStructure.isCompleteVectorField_collarField`,
  `SymplecticGeometry.IsWeinsteinStructure.isGradientLike_collarField` and
  `SymplecticGeometry.IsWeinsteinStructure.isWeinsteinStructure_collarForm`: for a Weinstein
  structure `(η, X, f)` with `λ 0 = ι_X η`, `Ω s` nondegenerate and `Y s` gradient-like for `f`
  on `{f ≤ c''}`, no critical point on the collar, the bound for `C` and such a `χ`, at each time
  in `[0, 1]` the exterior derivative is nondegenerate (by the factor below `c''`, and as a
  multiple of `η` above), the field is `X` above `c''` and so complete, as `{f ≤ c''}` is
  compact, the field is gradient-like (it is `Y t` below `c'`, `X` above `c''`, and on the
  collar `df` of it is a positive multiple of `df (Y ρ)`), and these make a Weinstein structure.
* `SymplecticGeometry.IsWeinsteinStructure.isWeinsteinHomotopy_collarForm`: under the same
  hypotheses, the exterior derivatives of the interpolated forms, their fields and `f` form a
  Weinstein homotopy. It starts at `(η, X, f)`, is the path below `c'` and
  `(exp (C t) • η, X)` above `c''`.
* `SymplecticGeometry.IsWeinsteinHomotopy.isWeinsteinHomotopy_collarForm`: the same interpolation
  above a Weinstein homotopy `(ωt t, Xt t, Ft t)` with `Ft 0 = f`, whose Liouville forms are the
  slices of `Λ` and whose functions are `f + e t` near the collar, for a smooth `e ≤ 0`. The
  path's forms are then nondegenerate everywhere, and its fields are the Moser fields `Y s`
  (`SymplecticGeometry.moserField_neg_apply_of_val_eq_interior`). The functions of the new
  homotopy are `Ft t` on `{f ≤ c'}` and `f + e t * χ ∘ f` elsewhere: on the collar their
  derivative along the field is `(1 + e t χ' (f x))` times that of `f`, a positive multiple, and
  above `c''` they are `f`, so that regular values of `f` above `c''` give the barrier.

## Implementation notes

The exterior derivative is computed by the Leibniz rule for the product with a function
(`TauCeti.mextDeriv_fun_smul_apply`), as for `SymplecticGeometry.rescaledForm_apply`
(`Liouville/Rescale.lean`), and by the formula
`d (λ ∘ σ) = Ω ∘ σ + dσ ∧ μ ∘ σ` for the slice along a function
(`SymplecticGeometry.IsSmoothFamily.mextDeriv_sliceAlong_apply`). The bound on `C` holds as
`df (Y s)` is positive on the collar and both `df (Y s)` and `df (Z s)` are continuous in
`(s, x)` there (`SymplecticGeometry.contMDiffAt_moserField` and
`ContMDiffAt.continuousAt_mvfderiv_apply`), so that their ratio is bounded on the compact
`[0, 1] × {c' ≤ f ≤ c''}`. The statements are pointwise,
with hypotheses on `χ (f x)` and `χ' (f x)` at the point only, so that they apply on any part of
`M` where the path is known. `SymplecticGeometry.interior_collarField` is the case of
`TauCeti.SmoothForm.interior_liouvilleField_apply` for the interpolated form.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Lemma 12.7 (i) and Lemma 12.1.
-/

public section

noncomputable section

open TauCeti
open scoped Manifold ContDiff

namespace SymplecticGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **The interpolated Liouville form on a collar.** For a one-form `Λ` on `ℝ × M`, with slices
`λ s`, a smooth function `f` on `M`, a smooth `χ : ℝ → ℝ` and real `C` and `t`, the one-form on
`M` whose value at `x` is `exp (C t (1 - χ (f x))) • (λ (t χ (f x)))_x`
(`SymplecticGeometry.collarForm_apply`). -/
def collarForm (Λ : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1) (f : C^∞⟮I, M; ℝ⟯)
    (χ : C^∞⟮𝓘(ℝ), ℝ; ℝ⟯) (C t : ℝ) : SmoothForm I M ℝ 1 :=
  SmoothForm.funSMulₗ
    (⟨fun x ↦ Real.exp (C * t * (1 - χ (f x))), Real.contDiff_exp.comp_contMDiff
      (contMDiff_const.mul (contMDiff_const.sub (χ.contMDiff.comp f.contMDiff)))⟩ :
        C^∞⟮I, M; ℝ⟯)
    ((isSmoothFamily_mpullback_prodMk Λ).sliceAlong (fun x ↦ t * χ (f x))
      (contMDiff_const.mul (χ.contMDiff.comp f.contMDiff)))

variable (Λ : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1) (f : C^∞⟮I, M; ℝ⟯)
  (χ : C^∞⟮𝓘(ℝ), ℝ; ℝ⟯) (C t : ℝ)

/-- The definition of `SymplecticGeometry.collarForm`. -/
theorem collarForm_def :
    collarForm Λ f χ C t = SmoothForm.funSMulₗ
      (⟨fun x ↦ Real.exp (C * t * (1 - χ (f x))), Real.contDiff_exp.comp_contMDiff
        (contMDiff_const.mul (contMDiff_const.sub (χ.contMDiff.comp f.contMDiff)))⟩ :
          C^∞⟮I, M; ℝ⟯)
      ((isSmoothFamily_mpullback_prodMk Λ).sliceAlong (fun x ↦ t * χ (f x))
        (contMDiff_const.mul (χ.contMDiff.comp f.contMDiff))) :=
  (rfl)

/-- The value of `SymplecticGeometry.collarForm Λ f χ C t` at `x` is
`exp (C t (1 - χ (f x))) • (λ (t χ (f x)))_x`, for the slices `λ s` of `Λ`. -/
theorem collarForm_apply (x : M) :
    (collarForm Λ f χ C t).val x = Real.exp (C * t * (1 - χ (f x))) •
      (SmoothForm.mpullback (Prod.mk (t * χ (f x))) (contMDiff_const.prodMk contMDiff_id)
        Λ).val x := by
  rw [collarForm_def]
  refine (congrFun (SmoothForm.coe_funSMulₗ _ _) x).trans ?_
  rw [ContMDiffMap.coeFn_mk, IsSmoothFamily.sliceAlong_val]

/-- Where `χ (f x) = 1`, the value of `SymplecticGeometry.collarForm Λ f χ C t` at `x` is that of
the slice `λ t`. -/
theorem collarForm_apply_of_eq_one {x : M} (hx : χ (f x) = 1) :
    (collarForm Λ f χ C t).val x =
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) Λ).val x := by
  rw [collarForm_apply, hx, sub_self, mul_zero, Real.exp_zero, one_smul, mul_one]

/-- Where `χ (f x) = 0`, the value of `SymplecticGeometry.collarForm Λ f χ C t` at `x` is that of
`exp (C t) • λ 0`. -/
theorem collarForm_apply_of_eq_zero {x : M} (hx : χ (f x) = 0) :
    (collarForm Λ f χ C t).val x = Real.exp (C * t) •
      (SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) Λ).val x := by
  rw [collarForm_apply, hx, sub_zero, mul_one, mul_zero]

/-- At `t = 0`, `SymplecticGeometry.collarForm Λ f χ C 0` is the slice `λ 0`. -/
@[simp]
theorem collarForm_zero :
    collarForm Λ f χ C 0 =
      SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) Λ :=
  Subtype.ext <| funext fun x ↦ by
    rw [collarForm_apply, zero_mul, mul_zero, zero_mul, Real.exp_zero, one_smul]

/-- **The exterior derivative of the interpolated form.** Write `λ s`, `Ω s = d (λ s)` and `μ s`
for the slices of `Λ`, of its exterior derivative and of its time derivative at `s`, and
`ρ = t χ (f x)`, `g = C t (1 - χ (f x))` and `τ = t χ' (f x)`. The exterior derivative of
`SymplecticGeometry.collarForm Λ f χ C t` at `x` is `exp g • (Ω ρ + a ∧ b)`, for the linear forms
`a = τ df` and `b = μ ρ - C λ ρ` at `x`: on `v` and `w` it is
`exp g * (Ω ρ (v, w) + a v * b w - b v * a w)`. -/
theorem mextDeriv_collarForm_apply (x : M) (v w : TangentSpace I x) :
    (mextDerivₗ I 1 (collarForm Λ f χ C t)).val x ![v, w] =
      Real.exp (C * t * (1 - χ (f x))) *
        ((mextDerivₗ I 1 (SmoothForm.mpullback (Prod.mk (t * χ (f x)))
            (contMDiff_const.prodMk contMDiff_id) Λ)).val x ![v, w] +
          t * deriv χ (f x) * mvfderiv I f x v *
            ((SmoothForm.mpullback (Prod.mk (t * χ (f x))) (contMDiff_const.prodMk contMDiff_id)
                Λ.timeDeriv).val x ![w] -
              C * (SmoothForm.mpullback (Prod.mk (t * χ (f x)))
                (contMDiff_const.prodMk contMDiff_id) Λ).val x ![w]) -
          ((SmoothForm.mpullback (Prod.mk (t * χ (f x))) (contMDiff_const.prodMk contMDiff_id)
                Λ.timeDeriv).val x ![v] -
              C * (SmoothForm.mpullback (Prod.mk (t * χ (f x)))
                (contMDiff_const.prodMk contMDiff_id) Λ).val x ![v]) *
            (t * deriv χ (f x) * mvfderiv I f x w)) := by
  have hχ : Differentiable ℝ χ :=
    (contMDiff_iff_contDiff.1 χ.contMDiff).differentiable (by simp)
  have hf : MDifferentiableAt I 𝓘(ℝ) f x := f.contMDiff.mdifferentiableAt (by simp)
  -- The derivatives of the two functions of `f`, by the chain rule.
  have hdg : ∀ u : TangentSpace I x,
      mvfderiv I (fun y ↦ Real.exp (C * t * (1 - χ (f y)))) x u =
        Real.exp (C * t * (1 - χ (f x))) * (-(C * (t * deriv χ (f x)))) *
          mvfderiv I f x u := fun u ↦ by
    have hd : HasDerivAt (fun r ↦ Real.exp (C * t * (1 - χ r)))
        (Real.exp (C * t * (1 - χ (f x))) * (C * t * (0 - deriv χ (f x)))) (f x) :=
      (((hasDerivAt_const (f x) (1 : ℝ)).sub (hχ (f x)).hasDerivAt).const_mul (C * t)).exp
    rw [← Function.comp_def (fun r ↦ Real.exp (C * t * (1 - χ r))) f,
      mvfderiv_scalar_comp hf hd.differentiableAt, hd.deriv, smul_apply,
      smul_eq_mul]
    ring
  have hdσ : ∀ u : TangentSpace I x,
      mvfderiv I (fun y ↦ t * χ (f y)) x u = t * deriv χ (f x) * mvfderiv I f x u := fun u ↦ by
    have hd : HasDerivAt (fun r ↦ t * χ r) (t * deriv χ (f x)) (f x) :=
      (hχ (f x)).hasDerivAt.const_mul t
    rw [← Function.comp_def (fun r ↦ t * χ r) f, mvfderiv_scalar_comp hf hd.differentiableAt,
      hd.deriv, smul_apply, smul_eq_mul]
  have hβ := ((isSmoothFamily_mpullback_prodMk Λ).sliceAlong (fun y ↦ t * χ (f y))
    (contMDiff_const.mul (χ.contMDiff.comp f.contMDiff))).mdifferentiableAt x
  have hc : (collarForm Λ f χ C t).val = fun y ↦ Real.exp (C * t * (1 - χ (f y))) •
      ((isSmoothFamily_mpullback_prodMk Λ).sliceAlong (fun y ↦ t * χ (f y))
        (contMDiff_const.mul (χ.contMDiff.comp f.contMDiff))).val y :=
    funext fun y ↦ by rw [collarForm_apply, IsSmoothFamily.sliceAlong_val]
  have hgd : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ Real.exp (C * t * (1 - χ (f y)))) x :=
    (Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul (contMDiff_const.sub
      (χ.contMDiff.comp f.contMDiff)))).mdifferentiableAt (by simp)
  rw [mextDerivₗ_apply, hc, mextDeriv_fun_smul_apply hgd hβ v w,
    IsSmoothFamily.mextDeriv_sliceAlong_apply _ (fun _ ↦ rfl), hdg, hdg, hdσ, hdσ,
    IsSmoothFamily.sliceAlong_val]
  ring

/-- **The exterior derivative of the interpolated form as a bilinear form.** With the notation of
`SymplecticGeometry.mextDeriv_collarForm_apply`, the bilinear form of the exterior derivative of
`SymplecticGeometry.collarForm Λ f χ C t` at `x` is `exp g` times
`Ω ρ + linMulLin a b - linMulLin b a`, for `a = τ df` and `b = μ ρ - C λ ρ` at `x`. -/
theorem bilinFormAt_mextDeriv_collarForm (x : M) (v w : TangentSpace I x) :
    (mextDerivₗ I 1 (collarForm Λ f χ C t)).bilinFormAt x v w =
      Real.exp (C * t * (1 - χ (f x))) *
        (((mextDerivₗ I 1 (SmoothForm.mpullback (Prod.mk (t * χ (f x)))
            (contMDiff_const.prodMk contMDiff_id) Λ)).bilinFormAt x +
          LinearMap.BilinForm.linMulLin ((t * deriv χ (f x)) • (mvfderiv I f x).toLinearMap)
            (SmoothForm.degreeOneEquiv (SmoothForm.mpullback (Prod.mk (t * χ (f x)))
                (contMDiff_const.prodMk contMDiff_id) Λ.timeDeriv) x -
              C • SmoothForm.degreeOneEquiv (SmoothForm.mpullback (Prod.mk (t * χ (f x)))
                (contMDiff_const.prodMk contMDiff_id) Λ) x).toLinearMap -
          LinearMap.BilinForm.linMulLin
            (SmoothForm.degreeOneEquiv (SmoothForm.mpullback (Prod.mk (t * χ (f x)))
                (contMDiff_const.prodMk contMDiff_id) Λ.timeDeriv) x -
              C • SmoothForm.degreeOneEquiv (SmoothForm.mpullback (Prod.mk (t * χ (f x)))
                (contMDiff_const.prodMk contMDiff_id) Λ) x).toLinearMap
            ((t * deriv χ (f x)) • (mvfderiv I f x).toLinearMap)) v w) := by
  rw [SmoothForm.bilinFormAt_apply, SmoothBundleForm.eval₂_apply, mextDeriv_collarForm_apply]
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.BilinForm.linMulLin_apply,
    SmoothForm.bilinFormAt_apply, SmoothBundleForm.eval₂_apply, LinearMap.smul_apply,
    ContinuousLinearMap.coe_coe, sub_apply, smul_apply,
    SmoothForm.degreeOneEquiv_apply_apply_vec, smul_eq_mul]

/-- Where `t χ' (f x) = 0`, the exterior derivative of `SymplecticGeometry.collarForm Λ f χ C t`
at `x` is `exp (C t (1 - χ (f x))) • Ω ρ` at `x`, for `ρ = t χ (f x)`. -/
theorem mextDeriv_collarForm_apply_of_mul_deriv_eq_zero {x : M} (hτ : t * deriv χ (f x) = 0) :
    (mextDerivₗ I 1 (collarForm Λ f χ C t)).val x = Real.exp (C * t * (1 - χ (f x))) •
      (mextDerivₗ I 1 (SmoothForm.mpullback (Prod.mk (t * χ (f x)))
        (contMDiff_const.prodMk contMDiff_id) Λ)).val x := by
  ext u
  rw [show u = ![u 0, u 1] from (FinVec.etaExpand_eq u).symm, mextDeriv_collarForm_apply, hτ]
  simp only [zero_mul, mul_zero, sub_zero, add_zero, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul]

/-- Where `t χ' (f x) = 0` and the flat map of `Ω ρ` at `x` is invertible, for `ρ = t χ (f x)`,
the flat map of the exterior derivative of `SymplecticGeometry.collarForm Λ f χ C t` at `x` is
invertible. -/
theorem isInvertible_flat_mextDeriv_collarForm_of_mul_deriv_eq_zero {x : M}
    (hΩ : (SmoothTwoForm.flat (mextDerivₗ I 1 (SmoothForm.mpullback (Prod.mk (t * χ (f x)))
      (contMDiff_const.prodMk contMDiff_id) Λ)) x).IsInvertible)
    (hτ : t * deriv χ (f x) = 0) :
    (SmoothTwoForm.flat (mextDerivₗ I 1 (collarForm Λ f χ C t)) x).IsInvertible := by
  have h : SmoothTwoForm.flat (mextDerivₗ I 1 (collarForm Λ f χ C t)) x =
      Real.exp (C * t * (1 - χ (f x))) • SmoothTwoForm.flat (mextDerivₗ I 1
        (SmoothForm.mpullback (Prod.mk (t * χ (f x))) (contMDiff_const.prodMk contMDiff_id) Λ)) x
      := by
    ext v w
    simp [SmoothBundleForm.eval₂_apply,
      mextDeriv_collarForm_apply_of_mul_deriv_eq_zero Λ f χ C t hτ]
  rwa [h, ContinuousLinearMap.isInvertible_smul_iff (Real.exp_pos _).ne']

/-- Where `χ (f x) = 1` and `χ' (f x) = 0`, the exterior derivative of
`SymplecticGeometry.collarForm Λ f χ C t` at `x` is that of the slice `λ t`. -/
theorem mextDeriv_collarForm_apply_of_eq_one {x : M} (hx : χ (f x) = 1)
    (hx' : deriv χ (f x) = 0) :
    (mextDerivₗ I 1 (collarForm Λ f χ C t)).val x =
      (mextDerivₗ I 1
        (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) Λ)).val x := by
  simpa [hx] using mextDeriv_collarForm_apply_of_mul_deriv_eq_zero Λ f χ C t (x := x)
    (by simp [hx'])

/-- Where `χ (f x) = 0` and `χ' (f x) = 0`, the exterior derivative of
`SymplecticGeometry.collarForm Λ f χ C t` at `x` is that of `exp (C t) • λ 0`. -/
theorem mextDeriv_collarForm_apply_of_eq_zero {x : M} (hx : χ (f x) = 0)
    (hx' : deriv χ (f x) = 0) :
    (mextDerivₗ I 1 (collarForm Λ f χ C t)).val x = Real.exp (C * t) •
      (mextDerivₗ I 1
        (SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) Λ)).val x := by
  simpa [hx] using mextDeriv_collarForm_apply_of_mul_deriv_eq_zero Λ f χ C t (x := x)
    (by simp [hx'])

/-- The interpolated forms `SymplecticGeometry.collarForm Λ f χ C t` are a smooth family in
`t`. -/
theorem isSmoothFamily_collarForm :
    IsSmoothFamily 𝓘(ℝ, ℝ) fun t ↦ collarForm Λ f χ C t := by
  simp_rw [collarForm_def]
  exact ((isSmoothFamily_mpullback_prodMk Λ).sliceAlong_family
    (σ := fun p : ℝ × M ↦ p.1 * χ (f p.2))
    (contMDiff_fst.mul (χ.contMDiff.comp (f.contMDiff.comp contMDiff_snd)))).funSMul_family _
    (Real.contDiff_exp.comp_contMDiff ((contMDiff_const.mul contMDiff_fst).mul
      (contMDiff_const.sub (χ.contMDiff.comp (f.contMDiff.comp contMDiff_snd)))))

/-- The exterior derivatives of the interpolated forms `SymplecticGeometry.collarForm Λ f χ C t`
are a smooth family in `t`. -/
theorem isSmoothFamily_mextDeriv_collarForm :
    IsSmoothFamily 𝓘(ℝ, ℝ) fun t ↦ mextDerivₗ I 1 (collarForm Λ f χ C t) :=
  (isSmoothFamily_collarForm Λ f χ C).mextDeriv

/-- **The Liouville field of the interpolated form.** The Liouville field
`TauCeti.SmoothForm.liouvilleField` of `SymplecticGeometry.collarForm Λ f χ C t`: at `x`, the
inverse of the flat map `v ↦ ι_v d (collarForm Λ f χ C t)` at `x` applied to the value of the
form at `x`. Where the flat map is invertible it is the vector `X` with
`ι_X d (collarForm t) = collarForm t` at `x` (`SymplecticGeometry.interior_collarField`); where
it is not, it is `0`. -/
def collarField (x : M) : TangentSpace I x :=
  (collarForm Λ f χ C t).liouvilleField x

/-- The definition of `SymplecticGeometry.collarField`: it is the Liouville field of
`SymplecticGeometry.collarForm Λ f χ C t`. -/
theorem collarField_def : collarField Λ f χ C t = (collarForm Λ f χ C t).liouvilleField :=
  (rfl)

/-- **The field is dual to the form.** Where the flat map of the exterior derivative of
`SymplecticGeometry.collarForm Λ f χ C t` at `x` is invertible, the interior product of
`SymplecticGeometry.collarField Λ f χ C t` with that exterior derivative is, at `x`, the value of
the form. -/
theorem interior_collarField {x : M}
    (hx : (SmoothTwoForm.flat (mextDerivₗ I 1 (collarForm Λ f χ C t)) x).IsInvertible) :
    RoughForm.interior (collarField Λ f χ C t) (mextDerivₗ I 1 (collarForm Λ f χ C t)).val x =
      (collarForm Λ f χ C t).val x := by
  rw [collarField_def, SmoothForm.interior_liouvilleField_apply hx]

/-- **The field is the vector dual to the form.** Where the flat map of the exterior derivative
of `SymplecticGeometry.collarForm Λ f χ C t` at `x` is invertible,
`SymplecticGeometry.collarField Λ f χ C t x` is the unique tangent vector `y` at `x` with
`d (collarForm t) (y, w) = collarForm t (w)` at `x` for every `w`. -/
theorem collarField_eq_iff {x : M}
    (hx : (SmoothTwoForm.flat (mextDerivₗ I 1 (collarForm Λ f χ C t)) x).IsInvertible)
    {y : TangentSpace I x} :
    collarField Λ f χ C t x = y ↔ ∀ w, (mextDerivₗ I 1 (collarForm Λ f χ C t)).val x ![y, w] =
      (collarForm Λ f χ C t).val x ![w] := by
  rw [collarField_def, SmoothForm.liouvilleField_eq_iff hx]
  simp only [SmoothBundleForm.eval₂_apply]

/-- **Joint smoothness of the Liouville field of the interpolated form.** The map
`(t, x) ↦ SymplecticGeometry.collarField Λ f χ C t x`, into the tangent bundle, is smooth at
each point `(t, x)` of `ℝ × M` where the flat map of the exterior derivative of
`SymplecticGeometry.collarForm Λ f χ C t` at `x` is invertible. -/
theorem contMDiffAt_collarField [FiniteDimensional ℝ E] {p : ℝ × M}
    (hp : (SmoothTwoForm.flat (mextDerivₗ I 1 (collarForm Λ f χ C p.1)) p.2).IsInvertible) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun q : ℝ × M ↦ (⟨q.2, collarField Λ f χ C q.1 q.2⟩ : TangentBundle I M)) p := by
  simp_rw [collarField_def]
  exact (isSmoothFamily_collarForm Λ f χ C).contMDiffAt_liouvilleField hp

/-- **Joint smoothness over the unit interval.** If, for every `t ∈ [0, 1]`, the flat map of the
exterior derivative of `SymplecticGeometry.collarForm Λ f χ C t` is invertible at every point,
then `(t, x) ↦ SymplecticGeometry.collarField Λ f χ C t x`, from `unitInterval × M` into the
tangent bundle, is smooth. -/
theorem contMDiff_unitInterval_collarField [FiniteDimensional ℝ E]
    (h : ∀ (t : unitInterval) x,
      (SmoothTwoForm.flat (mextDerivₗ I 1 (collarForm Λ f χ C t)) x).IsInvertible) :
    ContMDiff ((𝓡∂ 1).prod I) I.tangent ∞
      fun p : unitInterval × M ↦ (⟨p.2, collarField Λ f χ C p.1 p.2⟩ : TangentBundle I M) :=
  fun p ↦ (contMDiffAt_collarField Λ f χ C (p := ((p.1 : ℝ), p.2)) (h p.1 p.2)).comp p
    (((contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk contMDiff_snd) p)

/-- Where the exterior derivative of `SymplecticGeometry.collarForm Λ f χ C t` is nondegenerate,
the field `SymplecticGeometry.collarField Λ f χ C t` is smooth. -/
theorem contMDiff_collarField [FiniteDimensional ℝ E]
    (hn : SmoothTwoForm.IsNondegenerate (mextDerivₗ I 1 (collarForm Λ f χ C t))) :
    ContMDiff I I.tangent ∞ (T% (collarField Λ f χ C t)) := by
  rw [collarField_def]
  exact SmoothForm.contMDiff_liouvilleField hn

/-- Where the exterior derivative of `SymplecticGeometry.collarForm Λ f χ C t` is nondegenerate,
the field `SymplecticGeometry.collarField Λ f χ C t` is a Liouville vector field of it. -/
theorem isLiouvilleVectorField_collarField [FiniteDimensional ℝ E]
    (hn : SmoothTwoForm.IsNondegenerate (mextDerivₗ I 1 (collarForm Λ f χ C t))) :
    IsLiouvilleVectorField (mextDerivₗ I 1 (collarForm Λ f χ C t)).val (collarField Λ f χ C t) := by
  rw [collarField_def]
  exact SmoothForm.isLiouvilleVectorField_liouvilleField hn

/-- Write `λ s` and `μ s` for the slices of `Λ` and of its time derivative at `s`, and `Y s`,
`Z s` for the Moser fields of `mextDerivₗ _ 1 Λ` with `-Λ` and `-Λ.timeDeriv` and cut-off `1`.
Where the flat map of `Ω s = d (λ s)` at `x` is invertible,
`Ω s (Z s x - C Y s x, v) = μ s (v) - C λ s (v)` at `x`. -/
theorem bilinFormAt_mextDeriv_mpullback_moserField_timeDeriv_sub_smul {s : ℝ} {x : M}
    (hΩ : (SmoothTwoForm.flat (mextDerivₗ I 1 (SmoothForm.mpullback (Prod.mk s)
      (contMDiff_const.prodMk contMDiff_id) Λ)) x).IsInvertible) (v : TangentSpace I x) :
    (mextDerivₗ I 1 (SmoothForm.mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id)
        Λ)).bilinFormAt x (moserField (mextDerivₗ _ 1 Λ) (-Λ.timeDeriv) 1 s x -
          C • moserField (mextDerivₗ _ 1 Λ) (-Λ) 1 s x) v =
      (SmoothForm.degreeOneEquiv (SmoothForm.mpullback (Prod.mk s)
          (contMDiff_const.prodMk contMDiff_id) Λ.timeDeriv) x -
        C • SmoothForm.degreeOneEquiv (SmoothForm.mpullback (Prod.mk s)
          (contMDiff_const.prodMk contMDiff_id) Λ) x) v := by
  rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    bilinFormAt_mextDeriv_mpullback_moserField_neg Λ _ hΩ,
    bilinFormAt_mextDeriv_mpullback_moserField_neg Λ _ hΩ]
  simp

/-- Write `H s` for the Moser field of `mextDerivₗ _ 1 Λ` with the pullback of `-df` along
`Prod.snd` and cut-off `1`. Where the flat map of `Ω s = d (λ s)` at `x` is invertible,
`Ω s (H s x, v) = df (v)` at `x`: that is, `ι_{H s} Ω s = df` at `x`. -/
theorem bilinFormAt_mextDeriv_mpullback_moserField_mvfderiv {s : ℝ} {x : M}
    (hΩ : (SmoothTwoForm.flat (mextDerivₗ I 1 (SmoothForm.mpullback (Prod.mk s)
      (contMDiff_const.prodMk contMDiff_id) Λ)) x).IsInvertible) (v : TangentSpace I x) :
    (mextDerivₗ I 1 (SmoothForm.mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id)
        Λ)).bilinFormAt x (moserField (mextDerivₗ _ 1 Λ)
          (-SmoothForm.mpullback Prod.snd contMDiff_snd
            (mextDerivₗ I 0 (SmoothForm.ofFunction f))) 1 s x) v =
      mvfderiv I f x v := by
  rw [bilinFormAt_mextDeriv_mpullback_moserField_neg Λ _ hΩ,
    SmoothForm.mpullback_prodMk_mpullback_snd, SmoothForm.mextDerivₗ_ofFunction_apply]

/-- **Nondegeneracy of the interpolated form.** Write `ρ = t χ (f x)`, `τ = t χ' (f x)`, and
`Y s`, `Z s` for the Moser fields of `mextDerivₗ _ 1 Λ` with `-Λ` and `-Λ.timeDeriv` and
cut-off `1`. If the flat map of `Ω ρ = d (λ ρ)` at `x` is invertible and
`1 + τ df (Z ρ x - C Y ρ x) ≠ 0`, then the flat map of the exterior derivative of
`SymplecticGeometry.collarForm Λ f χ C t` at `x` is invertible. -/
theorem isInvertible_flat_mextDeriv_collarForm [FiniteDimensional ℝ E] {x : M}
    (hΩ : (SmoothTwoForm.flat (mextDerivₗ I 1 (SmoothForm.mpullback (Prod.mk (t * χ (f x)))
      (contMDiff_const.prodMk contMDiff_id) Λ)) x).IsInvertible)
    (haw : 1 + t * deriv χ (f x) * mvfderiv I f x
      (moserField (mextDerivₗ _ 1 Λ) (-Λ.timeDeriv) 1 (t * χ (f x)) x -
        C • moserField (mextDerivₗ _ 1 Λ) (-Λ) 1 (t * χ (f x)) x) ≠ 0) :
    (SmoothTwoForm.flat (mextDerivₗ I 1 (collarForm Λ f χ C t)) x).IsInvertible := by
  set s := t * χ (f x)
  set ls := SmoothForm.mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) Λ
  set ms := SmoothForm.mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) Λ.timeDeriv
  set B := (mextDerivₗ I 1 ls).bilinFormAt x
  set a : TangentSpace I x →ₗ[ℝ] ℝ := (t * deriv χ (f x)) • (mvfderiv I f x).toLinearMap
  set b : TangentSpace I x →ₗ[ℝ] ℝ :=
    (SmoothForm.degreeOneEquiv ms x - C • SmoothForm.degreeOneEquiv ls x).toLinearMap
  have hB := (SmoothForm.isAlt_bilinFormAt _ x).nondegenerate_add_linMulLin_sub
    (SmoothTwoForm.isInvertible_flat_iff.1 hΩ)
    (bilinFormAt_mextDeriv_mpullback_moserField_timeDeriv_sub_smul Λ C hΩ) (a := a) (by
      simpa only [a, LinearMap.smul_apply, ContinuousLinearMap.coe_coe, smul_eq_mul] using haw)
  rw [SmoothTwoForm.isInvertible_flat_iff, LinearMap.BilinForm.Nondegenerate,
    (SmoothForm.isAlt_bilinFormAt _ x).isRefl.nondegenerate_iff_separatingLeft]
  intro v hv
  refine hB.1 v fun w ↦ ?_
  have h := hv w
  rw [bilinFormAt_mextDeriv_collarForm] at h
  exact (mul_eq_zero.1 h).resolve_left (Real.exp_pos _).ne'

/-- **The factor of the nondegeneracy condition is at least one.** With `ρ`, `τ`, `Y` and `Z` as
in `SymplecticGeometry.isInvertible_flat_mextDeriv_collarForm`, if
`|df (Z ρ x)| ≤ C df (Y ρ x)` and `τ ≤ 0`, then `1 ≤ 1 + τ df (Z ρ x - C Y ρ x)`. -/
theorem one_le_one_add_mul_mvfderiv_moserField_sub {x : M}
    (hC : |mvfderiv I f x (moserField (mextDerivₗ _ 1 Λ) (-Λ.timeDeriv) 1 (t * χ (f x)) x)| ≤
      C * mvfderiv I f x (moserField (mextDerivₗ _ 1 Λ) (-Λ) 1 (t * χ (f x)) x))
    (hτ : t * deriv χ (f x) ≤ 0) :
    1 ≤ 1 + t * deriv χ (f x) * mvfderiv I f x
      (moserField (mextDerivₗ _ 1 Λ) (-Λ.timeDeriv) 1 (t * χ (f x)) x -
        C • moserField (mextDerivₗ _ 1 Λ) (-Λ) 1 (t * χ (f x)) x) := by
  rw [map_sub, map_smul, smul_eq_mul, le_add_iff_nonneg_right]
  exact mul_nonneg_of_nonpos_of_nonpos hτ (by linarith [le_abs_self (mvfderiv I f x
    (moserField (mextDerivₗ _ 1 Λ) (-Λ.timeDeriv) 1 (t * χ (f x)) x))])

/-- **The Liouville field of the interpolated form.** Write `ρ = t χ (f x)`, `τ = t χ' (f x)`,
`λ ρ` and `μ ρ` for the slices of `Λ` and of its time derivative at `ρ`, and `Y s`, `Z s` and
`H s` for the Moser fields of `mextDerivₗ _ 1 Λ` with cut-off `1` and with `-Λ`,
`-Λ.timeDeriv` and the pullback of `-df` along `Prod.snd`, so that `ι_{Y ρ} Ω ρ = λ ρ`,
`ι_{Z ρ} Ω ρ = μ ρ` and `ι_{H ρ} Ω ρ = df` at `x`. If the flat map of `Ω ρ = d (λ ρ)` at `x` is
invertible and `1 + τ df (Z ρ x - C Y ρ x) ≠ 0`, then
`SymplecticGeometry.collarField Λ f χ C t x` is
`Y ρ x + (1 + τ df (Z ρ x - C Y ρ x))⁻¹ •
  (τ μ ρ (Y ρ x) • H ρ x - τ df (Y ρ x) • (Z ρ x - C Y ρ x))`. -/
theorem collarField_eq [FiniteDimensional ℝ E] {x : M}
    (hΩ : (SmoothTwoForm.flat (mextDerivₗ I 1 (SmoothForm.mpullback (Prod.mk (t * χ (f x)))
      (contMDiff_const.prodMk contMDiff_id) Λ)) x).IsInvertible)
    (haw : 1 + t * deriv χ (f x) * mvfderiv I f x
      (moserField (mextDerivₗ _ 1 Λ) (-Λ.timeDeriv) 1 (t * χ (f x)) x -
        C • moserField (mextDerivₗ _ 1 Λ) (-Λ) 1 (t * χ (f x)) x) ≠ 0) :
    collarField Λ f χ C t x = moserField (mextDerivₗ _ 1 Λ) (-Λ) 1 (t * χ (f x)) x +
      (1 + t * deriv χ (f x) * mvfderiv I f x
        (moserField (mextDerivₗ _ 1 Λ) (-Λ.timeDeriv) 1 (t * χ (f x)) x -
          C • moserField (mextDerivₗ _ 1 Λ) (-Λ) 1 (t * χ (f x)) x))⁻¹ •
        ((t * deriv χ (f x) * (SmoothForm.mpullback (Prod.mk (t * χ (f x)))
            (contMDiff_const.prodMk contMDiff_id) Λ.timeDeriv).val x
              ![moserField (mextDerivₗ _ 1 Λ) (-Λ) 1 (t * χ (f x)) x]) •
            moserField (mextDerivₗ _ 1 Λ) (-SmoothForm.mpullback Prod.snd contMDiff_snd
              (mextDerivₗ I 0 (SmoothForm.ofFunction f))) 1 (t * χ (f x)) x -
          (t * deriv χ (f x) *
            mvfderiv I f x (moserField (mextDerivₗ _ 1 Λ) (-Λ) 1 (t * χ (f x)) x)) •
            (moserField (mextDerivₗ _ 1 Λ) (-Λ.timeDeriv) 1 (t * χ (f x)) x -
              C • moserField (mextDerivₗ _ 1 Λ) (-Λ) 1 (t * χ (f x)) x)) := by
  have hinv := isInvertible_flat_mextDeriv_collarForm Λ f χ C t hΩ haw
  have hX := (collarField_eq_iff Λ f χ C t hinv).1 rfl
  have hlY := mpullback_apply_moserField_neg_self Λ Λ hΩ
  set s := t * χ (f x)
  set τ := t * deriv χ (f x)
  set ls := SmoothForm.mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) Λ
  set ms := SmoothForm.mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) Λ.timeDeriv
  set B := (mextDerivₗ I 1 ls).bilinFormAt x
  set Y := moserField (mextDerivₗ _ 1 Λ) (-Λ) 1 s x
  set Z := moserField (mextDerivₗ _ 1 Λ) (-Λ.timeDeriv) 1 s x
  set a : TangentSpace I x →ₗ[ℝ] ℝ := τ • (mvfderiv I f x).toLinearMap
  set b : TangentSpace I x →ₗ[ℝ] ℝ :=
    (SmoothForm.degreeOneEquiv ms x - C • SmoothForm.degreeOneEquiv ls x).toLinearMap
  set l : TangentSpace I x →ₗ[ℝ] ℝ := (SmoothForm.degreeOneEquiv ls x).toLinearMap
  have hY (v : TangentSpace I x) : B Y v = l v := by
    rw [bilinFormAt_mextDeriv_mpullback_moserField_neg Λ _ hΩ]
    simp [l, ls, s]
  have hH (v : TangentSpace I x) : B (τ • moserField (mextDerivₗ _ 1 Λ)
      (-SmoothForm.mpullback Prod.snd contMDiff_snd
        (mextDerivₗ I 0 (SmoothForm.ofFunction f))) 1 s x) v = a v := by
    rw [map_smul, LinearMap.smul_apply, bilinFormAt_mextDeriv_mpullback_moserField_mvfderiv Λ f hΩ]
    simp [a]
  have hx (v : TangentSpace I x) :
      (B + LinearMap.BilinForm.linMulLin a b - LinearMap.BilinForm.linMulLin b a)
        (collarField Λ f χ C t x) v = l v := by
    have h := hX v
    rw [← SmoothBundleForm.eval₂_apply, ← SmoothForm.bilinFormAt_apply,
      bilinFormAt_mextDeriv_collarForm, collarForm_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul] at h
    rw [mul_left_cancel₀ (Real.exp_pos _).ne' h]
    simp [l, ls, s]
  rw [(SmoothForm.isAlt_bilinFormAt _ x).eq_add_smul_of_add_linMulLin_sub
    (SmoothTwoForm.isInvertible_flat_iff.1 hΩ) hH (b := b)
    (bilinFormAt_mextDeriv_mpullback_moserField_timeDeriv_sub_smul Λ C hΩ) hY
    (by simpa only [a, LinearMap.smul_apply, ContinuousLinearMap.coe_coe, smul_eq_mul] using haw)
    hx]
  simp only [a, b, LinearMap.smul_apply, ContinuousLinearMap.coe_coe, sub_apply, smul_apply,
    SmoothForm.degreeOneEquiv_apply_apply_vec, hlY, smul_eq_mul, mul_zero, sub_zero]
  module

/-- **The derivative of `f` along the Liouville field of the interpolated form.** Under the
hypotheses of `SymplecticGeometry.collarField_eq`, and with its notation,
`df (collarField Λ f χ C t x) = (1 + τ df (Z ρ x - C Y ρ x))⁻¹ * df (Y ρ x)`. -/
theorem mvfderiv_collarField [FiniteDimensional ℝ E] {x : M}
    (hΩ : (SmoothTwoForm.flat (mextDerivₗ I 1 (SmoothForm.mpullback (Prod.mk (t * χ (f x)))
      (contMDiff_const.prodMk contMDiff_id) Λ)) x).IsInvertible)
    (haw : 1 + t * deriv χ (f x) * mvfderiv I f x
      (moserField (mextDerivₗ _ 1 Λ) (-Λ.timeDeriv) 1 (t * χ (f x)) x -
        C • moserField (mextDerivₗ _ 1 Λ) (-Λ) 1 (t * χ (f x)) x) ≠ 0) :
    mvfderiv I f x (collarField Λ f χ C t x) =
      (1 + t * deriv χ (f x) * mvfderiv I f x
        (moserField (mextDerivₗ _ 1 Λ) (-Λ.timeDeriv) 1 (t * χ (f x)) x -
          C • moserField (mextDerivₗ _ 1 Λ) (-Λ) 1 (t * χ (f x)) x))⁻¹ *
        mvfderiv I f x (moserField (mextDerivₗ _ 1 Λ) (-Λ) 1 (t * χ (f x)) x) := by
  -- `df` vanishes on `H ρ x`, which is dual to `df` under the alternating form `Ω ρ`.
  have hH : mvfderiv I f x (moserField (mextDerivₗ _ 1 Λ)
      (-SmoothForm.mpullback Prod.snd contMDiff_snd
        (mextDerivₗ I 0 (SmoothForm.ofFunction f))) 1 (t * χ (f x)) x) = 0 :=
    (bilinFormAt_mextDeriv_mpullback_moserField_mvfderiv Λ f hΩ _).symm.trans
      ((SmoothForm.isAlt_bilinFormAt _ x).self_eq_zero _)
  rw [collarField_eq Λ f χ C t hΩ haw]
  simp only [map_add, map_sub, map_smul, smul_eq_mul, hH, mul_zero, zero_sub] at haw ⊢
  linear_combination (-mvfderiv I f x (moserField (mextDerivₗ _ 1 Λ) (-Λ) 1 (t * χ (f x)) x)) *
    mul_inv_cancel₀ haw

/-- **The field where the cut-off is flat.** Write `ρ = t χ (f x)` and `Y s` for the Moser field
of `mextDerivₗ _ 1 Λ` with `-Λ` and cut-off `1`. Where `t χ' (f x) = 0` and the flat map of
`Ω ρ = d (λ ρ)` at `x` is invertible, `SymplecticGeometry.collarField Λ f χ C t x = Y ρ x`. -/
theorem collarField_eq_moserField_of_mul_deriv_eq_zero {x : M}
    (hΩ : (SmoothTwoForm.flat (mextDerivₗ I 1 (SmoothForm.mpullback (Prod.mk (t * χ (f x)))
      (contMDiff_const.prodMk contMDiff_id) Λ)) x).IsInvertible)
    (hτ : t * deriv χ (f x) = 0) :
    collarField Λ f χ C t x = moserField (mextDerivₗ _ 1 Λ) (-Λ) 1 (t * χ (f x)) x := by
  refine (collarField_eq_iff Λ f χ C t
    (isInvertible_flat_mextDeriv_collarForm_of_mul_deriv_eq_zero Λ f χ C t hΩ hτ)).2 fun w ↦ ?_
  have h := bilinFormAt_mextDeriv_mpullback_moserField_neg Λ Λ hΩ w
  rw [SmoothForm.bilinFormAt_apply, SmoothBundleForm.eval₂_apply] at h
  rw [mextDeriv_collarForm_apply_of_mul_deriv_eq_zero Λ f χ C t hτ, collarForm_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply, h, smul_eq_mul]

/-- Where `χ (f x) = 1`, `χ' (f x) = 0` and the flat map of `Ω t = d (λ t)` at `x` is
invertible, `SymplecticGeometry.collarField Λ f χ C t x` is `Y t x`, for `Y s` the Moser field
of `mextDerivₗ _ 1 Λ` with `-Λ` and cut-off `1`. -/
theorem collarField_apply_of_eq_one {x : M} (hx : χ (f x) = 1)
    (hx' : deriv χ (f x) = 0)
    (hΩ : (SmoothTwoForm.flat (mextDerivₗ I 1 (SmoothForm.mpullback (Prod.mk t)
      (contMDiff_const.prodMk contMDiff_id) Λ)) x).IsInvertible) :
    collarField Λ f χ C t x = moserField (mextDerivₗ _ 1 Λ) (-Λ) 1 t x := by
  have h := collarField_eq_moserField_of_mul_deriv_eq_zero Λ f χ C t (x := x)
    (by rwa [hx, mul_one]) (by rw [hx', mul_zero])
  rwa [hx, mul_one] at h

/-- Let `η` be a two-form and `X` a vector field on `M`. Where `χ (f x) = 0`, `χ' (f x) = 0`,
the flat map of `Ω 0 = d (λ 0)` at `x` is invertible, `Ω 0` is `η` at `x` and `λ 0` is `ι_X η`
at `x`, `SymplecticGeometry.collarField Λ f χ C t x` is `X x`. -/
theorem collarField_apply_of_eq_zero {η : SmoothForm I M ℝ 2}
    {X : (x : M) → TangentSpace I x} {x : M} (hx : χ (f x) = 0) (hx' : deriv χ (f x) = 0)
    (hΩ : (SmoothTwoForm.flat (mextDerivₗ I 1 (SmoothForm.mpullback (Prod.mk 0)
      (contMDiff_const.prodMk contMDiff_id) Λ)) x).IsInvertible)
    (hη : (mextDerivₗ I 1 (SmoothForm.mpullback (Prod.mk 0)
      (contMDiff_const.prodMk contMDiff_id) Λ)).val x = η.val x)
    (hΛ : (SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) Λ).val x =
      RoughForm.interior X η.val x) :
    collarField Λ f χ C t x = X x := by
  have hinv := isInvertible_flat_mextDeriv_collarForm_of_mul_deriv_eq_zero Λ f χ C t (x := x)
    (by rwa [hx, mul_zero]) (by rw [hx', mul_zero])
  refine (collarField_eq_iff Λ f χ C t hinv).2 fun w ↦ ?_
  rw [mextDeriv_collarForm_apply_of_eq_zero Λ f χ C t hx hx',
    collarForm_apply_of_eq_zero Λ f χ C t hx, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.smul_apply, hη, hΛ,
    SmoothTwoForm.interior_apply_eq_ofSubsingleton_flat]
  simp

/-- **The field at time zero.** Let `η` be a two-form and `X` a vector field on `M` with
`λ 0 = ι_X η` and `d (λ 0) = η`, where the flat map of `d (λ 0)` is invertible at every point.
Then `SymplecticGeometry.collarField Λ f χ C 0 = X`. -/
theorem collarField_zero {η : SmoothForm I M ℝ 2} {X : (x : M) → TangentSpace I x}
    (hΩ : ∀ x, (SmoothTwoForm.flat (mextDerivₗ I 1 (SmoothForm.mpullback (Prod.mk 0)
      (contMDiff_const.prodMk contMDiff_id) Λ)) x).IsInvertible)
    (hη : mextDerivₗ I 1 (SmoothForm.mpullback (Prod.mk 0)
      (contMDiff_const.prodMk contMDiff_id) Λ) = η)
    (hΛ : ∀ x, (SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) Λ).val x =
      RoughForm.interior X η.val x) :
    collarField Λ f χ C 0 = X := by
  funext x
  refine (collarField_eq_iff Λ f χ C 0 (by rw [collarForm_zero]; exact hΩ x)).2 fun w ↦ ?_
  rw [collarForm_zero, hη, hΛ, SmoothTwoForm.interior_apply_eq_ofSubsingleton_flat]
  simp

section Bound

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

open Set in
/-- **The constant of the interpolation on a regular collar.** Let `Λ` be a one-form on `ℝ × M`,
with slices `λ s`, and let `Y s` and `Z s` be the Moser fields of its exterior derivative with
`-Λ` and with `-Λ.timeDeriv` (cut-off `1`), the fields with `ι_{Y s} Ω s = λ s` and
`ι_{Z s} Ω s = μ s` where the slice `Ω s` of `dΛ` is nondegenerate. Let `f` be a proper `C¹`
function with no critical point on the collar `{c' ≤ f ≤ c''}`. If for every `s ∈ [0, 1]` the
flat map of `Ω s` is invertible and `Y s` is gradient-like for `f` at each point of the collar,
then there is `C₀` such that `|df_x (Z s x)| ≤ C * df_x (Y s x)` for every `C ≥ C₀`, every
`s ∈ [0, 1]` and every `x` of the collar. -/
theorem exists_forall_abs_mvfderiv_le_mul
    (Λ : SmoothForm (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (ℝ × M) ℝ 1) {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 1 f) (hfp : IsProperMap f) {c' c'' : ℝ}
    (hnd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ f ⁻¹' Icc c' c'', (SmoothTwoForm.flat
      (SmoothForm.mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id)
        (mextDerivₗ (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 1 Λ)) x).IsInvertible)
    (hY : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ f ⁻¹' Icc c' c'',
      IsGradientLikeAt f (moserField (mextDerivₗ (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 1 Λ) (-Λ) 1 s) x)
    (hcrit : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Icc c' c'' = ∅) :
    ∃ C₀, ∀ C, C₀ ≤ C → ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ f ⁻¹' Icc c' c'',
      |mvfderiv 𝓘(ℝ, E) f x
          (moserField (mextDerivₗ (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 1 Λ) (-Λ.timeDeriv) 1 s x)| ≤
        C * mvfderiv 𝓘(ℝ, E) f x
          (moserField (mextDerivₗ (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 1 Λ) (-Λ) 1 s x) := by
  set σ := mextDerivₗ (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 1 Λ
  set S := Icc (0 : ℝ) 1 ×ˢ (f ⁻¹' Icc c' c'')
  -- `df` applied to a Moser field of `σ` is continuous at each point of `S`.
  have hcont (β : SmoothForm (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (ℝ × M) ℝ 1) (p : ℝ × M) (hp : p ∈ S) :
      ContinuousAt (fun q : ℝ × M ↦ mvfderiv 𝓘(ℝ, E) f q.2 (moserField σ β 1 q.1 q.2)) p := by
    have h1 := contMDiffAt_moserField σ β (ρ := 1) (p₀ := p) contMDiffAt_const
      fun _ ↦ hnd _ hp.1 _ hp.2
    exact hf.contMDiffAt.continuousAt_mvfderiv_apply (h1.of_le (by simp)) le_rfl
  -- `df (Y s) > 0` on the collar, which holds no critical point.
  have hpos (p : ℝ × M) (hp : p ∈ S) :
      0 < mvfderiv 𝓘(ℝ, E) f p.2 (moserField σ (-Λ) 1 p.1 p.2) :=
    (hY _ hp.1 _ hp.2).mvfderiv_apply_pos fun hc ↦
      eq_empty_iff_forall_notMem.1 hcrit _ ⟨hc, hp.2⟩
  -- `|df (Z s)|` is dominated by a multiple of `df (Y s)` on the compact set `S`.
  obtain ⟨C₀, -, hC₀⟩ :=
    (isCompact_Icc.prod (hfp.isCompact_preimage isCompact_Icc)).exists_pos_forall_lt_mul
      (f := fun q : ℝ × M ↦ |mvfderiv 𝓘(ℝ, E) f q.2 (moserField σ (-Λ.timeDeriv) 1 q.1 q.2)|)
      (w := fun q : ℝ × M ↦ mvfderiv 𝓘(ℝ, E) f q.2 (moserField σ (-Λ) 1 q.1 q.2))
      (continuousOn_of_forall_continuousAt fun p hp ↦ (hcont _ p hp).abs)
      (continuousOn_of_forall_continuousAt fun p hp ↦ hcont _ p hp)
      (fun p hp ↦ (hpos p hp).le) fun p hp h ↦ absurd h (hpos p hp).ne'
  refine ⟨C₀, fun C hC s hs x hx ↦ ?_⟩
  exact (hC₀ (s, x) ⟨hs, hx⟩).le.trans
    (mul_le_mul_of_nonneg_right hC (hpos (s, x) ⟨hs, hx⟩).le)

end Bound

section Weinstein

open Filter Set

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (Λ : SmoothForm (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (ℝ × M) ℝ 1) {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {η : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {c' c'' C : ℝ}
  {χ : C^∞⟮𝓘(ℝ), ℝ; ℝ⟯}

omit [FiniteDimensional ℝ E] in
/-- **The factor of the nondegeneracy condition, for an antitone cut-off.** Write `Y s` and
`Z s` for the Moser fields of `dΛ` with `-Λ` and `-Λ.timeDeriv` (cut-off `1`), and assume
`|df (Z s)| ≤ C df (Y s)` on the collar `{c' ≤ f ≤ c''}` for `s ∈ [0, 1]`. Let `χ` be antitone,
equal to `1` on `(-∞, c']` and to `0` on `[c'', ∞)`. Then for `t ∈ [0, 1]` and every `x`, with
`ρ = t χ (f x)` and `τ = t χ' (f x)`, `1 ≤ 1 + τ df (Z ρ x - C Y ρ x)`. -/
theorem one_le_one_add_mul_mvfderiv_moserField_sub_of_antitone
    (hC : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ f ⁻¹' Icc c' c'',
      |mvfderiv 𝓘(ℝ, E) f x (moserField (mextDerivₗ _ 1 Λ) (-Λ.timeDeriv) 1 s x)| ≤
        C * mvfderiv 𝓘(ℝ, E) f x (moserField (mextDerivₗ _ 1 Λ) (-Λ) 1 s x))
    (hχ : Antitone χ) (hχ₁ : ∀ r ≤ c', χ r = 1) (hχ₀ : ∀ r, c'' ≤ r → χ r = 0)
    (t : unitInterval) (x : M) :
    1 ≤ 1 + (t : ℝ) * deriv χ (f x) * mvfderiv 𝓘(ℝ, E) f x
      (moserField (mextDerivₗ _ 1 Λ) (-Λ.timeDeriv) 1 (t * χ (f x)) x -
        C • moserField (mextDerivₗ _ 1 Λ) (-Λ) 1 (t * χ (f x)) x) := by
  by_cases hx : f x ∈ Ioo c' c''
  · exact one_le_one_add_mul_mvfderiv_moserField_sub Λ f χ C t
      (hC _ (unitInterval.mul_mem t.property (hχ.mem_Icc_of_eqOn_Iic_of_eqOn_Ici hχ₁ hχ₀ _)) x
        (Ioo_subset_Icc_self hx))
      (mul_nonpos_of_nonneg_of_nonpos t.property.1 hχ.deriv_nonpos)
  · rw [deriv_eq_zero_of_not_mem_Ioo (fun r hr ↦ by rw [hχ₁ r hr, hχ₁ c' le_rfl]) hχ₀ _ hx,
      mul_zero, zero_mul, add_zero]

/-- **Nondegeneracy of the interpolated forms.** Let `(η, X, f)` be a Weinstein structure with
`λ 0 = ι_X η`, and `Y s`, `Z s`, `C` and `χ` as in
`SymplecticGeometry.one_le_one_add_mul_mvfderiv_moserField_sub_of_antitone`. If the flat map of
`Ω s` is invertible on `{f ≤ c''}` for `s ∈ [0, 1]`, then for `t ∈ [0, 1]` the exterior
derivative of `SymplecticGeometry.collarForm Λ f χ C t` is nondegenerate. -/
theorem IsWeinsteinStructure.isNondegenerate_mextDeriv_collarForm
    (hW : IsWeinsteinStructure η X f)
    (hΛ : ∀ x, (SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) Λ).val x =
      RoughForm.interior X η.val x)
    (hnd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ f ⁻¹' Iic c'', (SmoothTwoForm.flat (mextDerivₗ 𝓘(ℝ, E) 1
      (SmoothForm.mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) Λ)) x).IsInvertible)
    (hC : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ f ⁻¹' Icc c' c'',
      |mvfderiv 𝓘(ℝ, E) f x (moserField (mextDerivₗ _ 1 Λ) (-Λ.timeDeriv) 1 s x)| ≤
        C * mvfderiv 𝓘(ℝ, E) f x (moserField (mextDerivₗ _ 1 Λ) (-Λ) 1 s x))
    (hχ : Antitone χ) (hχ₁ : ∀ r ≤ c', χ r = 1) (hχ₀ : ∀ r, c'' ≤ r → χ r = 0)
    (t : unitInterval) :
    SmoothTwoForm.IsNondegenerate (mextDerivₗ 𝓘(ℝ, E) 1 (collarForm Λ f χ C t)) := by
  refine SmoothTwoForm.isNondegenerate_iff_isInvertible_flat.2 fun x ↦ ?_
  by_cases hx : f x ≤ c''
  · exact isInvertible_flat_mextDeriv_collarForm Λ f χ C t
      (hnd _ (unitInterval.mul_mem t.property (hχ.mem_Icc_of_eqOn_Iic_of_eqOn_Ici hχ₁ hχ₀ _)) x hx)
      (zero_lt_one.trans_le
        (one_le_one_add_mul_mvfderiv_moserField_sub_of_antitone Λ hC hχ hχ₁ hχ₀ t x)).ne'
  · -- Above `c''`, the form is a multiple of `d (λ 0) = η`.
    refine isInvertible_flat_mextDeriv_collarForm_of_mul_deriv_eq_zero Λ f χ C t ?_ (by
      rw [deriv_eq_zero_of_not_mem_Ioo (fun r hr ↦ by rw [hχ₁ r hr, hχ₁ c' le_rfl]) hχ₀ _
        fun h ↦ hx h.2.le, mul_zero])
    rw [hχ₀ _ (not_le.1 hx).le, mul_zero, hW.mextDerivₗ_eq_of_val_eq_interior hΛ]
    exact hW.isSymplectic.isNondegenerate.isInvertible_flat x

/-- **The field above the collar.** Let `(η, X, f)` be a Weinstein structure with
`λ 0 = ι_X η`, and `χ` equal to `1` on `(-∞, c']` and to `0` on `[c'', ∞)`. Then
`SymplecticGeometry.collarField Λ f χ C t` is `X` on `{f ≥ c''}`. -/
theorem IsWeinsteinStructure.collarField_apply_of_le (hW : IsWeinsteinStructure η X f)
    (hΛ : ∀ x, (SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) Λ).val x =
      RoughForm.interior X η.val x)
    (hχ₁ : ∀ r ≤ c', χ r = 1) (hχ₀ : ∀ r, c'' ≤ r → χ r = 0) (t : ℝ) {x : M}
    (hx : c'' ≤ f x) : collarField Λ f χ C t x = X x := by
  have hΩ₀ := hW.mextDerivₗ_eq_of_val_eq_interior hΛ
  exact collarField_apply_of_eq_zero Λ f χ C t (hχ₀ _ hx)
    (deriv_eq_zero_of_not_mem_Ioo (fun r hr ↦ by rw [hχ₁ r hr, hχ₁ c' le_rfl]) hχ₀ _
      fun h ↦ not_lt.2 hx h.2)
    (by rw [hΩ₀]; exact hW.isSymplectic.isNondegenerate.isInvertible_flat x) (by rw [hΩ₀]) (hΛ x)

/-- **Completeness of the field.** Under the hypotheses of
`SymplecticGeometry.IsWeinsteinStructure.collarField_apply_of_le`, where the exterior derivative
of `SymplecticGeometry.collarForm Λ f χ C t` is nondegenerate, the field
`SymplecticGeometry.collarField Λ f χ C t` is complete. -/
theorem IsWeinsteinStructure.isCompleteVectorField_collarField [T2Space M]
    (hW : IsWeinsteinStructure η X f)
    (hΛ : ∀ x, (SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) Λ).val x =
      RoughForm.interior X η.val x)
    (hχ₁ : ∀ r ≤ c', χ r = 1) (hχ₀ : ∀ r, c'' ≤ r → χ r = 0) (t : ℝ)
    (hn : SmoothTwoForm.IsNondegenerate (mextDerivₗ 𝓘(ℝ, E) 1 (collarForm Λ f χ C t))) :
    IsCompleteVectorField (collarField Λ f χ C t) := by
  -- The field is `X` off the compact set `{b ≤ f ≤ c''}`, `b` a lower bound of `f`.
  obtain ⟨b, hb⟩ := hW.bddBelow
  exact hW.isCompleteVectorField.of_eqOn_compl (hW.contMDiff_field.of_le (by simp))
    ((contMDiff_collarField Λ f χ C t hn).of_le (by simp))
    (hW.isProperMap.isCompact_preimage isCompact_Icc) fun x hx ↦
      hW.collarField_apply_of_le Λ hΛ hχ₁ hχ₀ t (not_le.1 fun h ↦ hx ⟨hb ⟨x, rfl⟩, h⟩).le

/-- **The field is gradient-like.** Let `(η, X, f)` be a Weinstein structure on a Hausdorff
manifold with `λ 0 = ι_X η`, and `Y s`, `Z s`, `C` and `χ` as in
`SymplecticGeometry.one_le_one_add_mul_mvfderiv_moserField_sub_of_antitone`. If for
`s ∈ [0, 1]` each `Ω s` is nondegenerate and each `Y s` is gradient-like for `f` on
`{f ≤ c''}`, and the collar `{c' ≤ f ≤ c''}` holds no critical point of `f`, then for
`t ∈ [0, 1]` the field `SymplecticGeometry.collarField Λ f χ C t` is gradient-like for `f`. -/
theorem IsWeinsteinStructure.isGradientLike_collarField [T2Space M]
    (hW : IsWeinsteinStructure η X f)
    (hΛ : ∀ x, (SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) Λ).val x =
      RoughForm.interior X η.val x)
    (hnd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ f ⁻¹' Iic c'', (SmoothTwoForm.flat (mextDerivₗ 𝓘(ℝ, E) 1
      (SmoothForm.mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) Λ)) x).IsInvertible)
    (hY : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ f ⁻¹' Iic c'',
      IsGradientLikeAt f (moserField (mextDerivₗ _ 1 Λ) (-Λ) 1 s) x)
    (hcrit : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Icc c' c'' = ∅)
    (hC : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ f ⁻¹' Icc c' c'',
      |mvfderiv 𝓘(ℝ, E) f x (moserField (mextDerivₗ _ 1 Λ) (-Λ.timeDeriv) 1 s x)| ≤
        C * mvfderiv 𝓘(ℝ, E) f x (moserField (mextDerivₗ _ 1 Λ) (-Λ) 1 s x))
    (hχ : Antitone χ) (hχ₁ : ∀ r ≤ c', χ r = 1) (hχ₀ : ∀ r, c'' ≤ r → χ r = 0)
    (t : unitInterval) : IsGradientLike f (collarField Λ f χ C t) := by
  have : SigmaCompactSpace M := hW.isProperMap.sigmaCompactSpace
  have hc : c' ≤ c'' := not_lt.1 fun h ↦ zero_ne_one ((hχ₀ c' h.le).symm.trans (hχ₁ c' le_rfl))
  have hdχ : ∀ r ∉ Ioo c' c'', deriv χ r = 0 :=
    deriv_eq_zero_of_not_mem_Ioo (fun r hr ↦ by rw [hχ₁ r hr, hχ₁ c' le_rfl]) hχ₀
  refine isGradientLike_of_forall_isGradientLikeAt fun x ↦ ?_
  rcases lt_or_ge (f x) c' with hx | hx
  · -- Below `c'`, the field is `Y t`.
    refine (hY t t.property x (hx.le.trans hc)).congr_field ?_
    filter_upwards [(isOpen_lt f.contMDiff.continuous continuous_const).mem_nhds hx] with y hy
      using collarField_apply_of_eq_one Λ f χ C t (hχ₁ _ hy.le)
        (hdχ _ fun h ↦ not_lt.2 hy.le h.1) (hnd _ t.property y (hy.le.trans hc))
  rcases le_or_gt (f x) c'' with hx' | hx'
  · -- On the collar, `df` of the field is a positive multiple of `df (Y ρ)`.
    have hfac := one_le_one_add_mul_mvfderiv_moserField_sub_of_antitone Λ hC hχ hχ₁ hχ₀ t x
    have hρ := unitInterval.mul_mem t.property (hχ.mem_Icc_of_eqOn_Iic_of_eqOn_Ici hχ₁ hχ₀ (f x))
    refine isGradientLikeAt_of_mvfderiv_apply_pos (f.contMDiff.contMDiffAt.of_le (by simp))
      ((contMDiff_collarField Λ f χ C t (hW.isNondegenerate_mextDeriv_collarForm Λ hΛ hnd hC hχ
        hχ₁ hχ₀ t)).contMDiffAt.of_le (by simp)) ?_
    rw [mvfderiv_collarField Λ f χ C t (hnd _ hρ x hx') (zero_lt_one.trans_le hfac).ne']
    exact mul_pos (inv_pos.2 (zero_lt_one.trans_le hfac))
      ((hY _ hρ x hx').mvfderiv_apply_pos fun h ↦
        eq_empty_iff_forall_notMem.1 hcrit x ⟨h, hx, hx'⟩)
  · -- Above `c''`, the field is `X`.
    refine (hW.isGradientLike.isGradientLikeAt x).congr_field ?_
    filter_upwards [(isOpen_lt continuous_const f.contMDiff.continuous).mem_nhds hx'] with y hy
      using hW.collarField_apply_of_le Λ hΛ hχ₁ hχ₀ t hy.le

/-- **The structure at each time.** Under the hypotheses of
`SymplecticGeometry.IsWeinsteinStructure.isGradientLike_collarField`, for `t ∈ [0, 1]` the
exterior derivative of `SymplecticGeometry.collarForm Λ f χ C t`, the field
`SymplecticGeometry.collarField Λ f χ C t` and `f` form a Weinstein structure. -/
theorem IsWeinsteinStructure.isWeinsteinStructure_collarForm [T2Space M]
    (hW : IsWeinsteinStructure η X f)
    (hΛ : ∀ x, (SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) Λ).val x =
      RoughForm.interior X η.val x)
    (hnd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ f ⁻¹' Iic c'', (SmoothTwoForm.flat (mextDerivₗ 𝓘(ℝ, E) 1
      (SmoothForm.mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) Λ)) x).IsInvertible)
    (hY : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ f ⁻¹' Iic c'',
      IsGradientLikeAt f (moserField (mextDerivₗ _ 1 Λ) (-Λ) 1 s) x)
    (hcrit : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Icc c' c'' = ∅)
    (hC : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ f ⁻¹' Icc c' c'',
      |mvfderiv 𝓘(ℝ, E) f x (moserField (mextDerivₗ _ 1 Λ) (-Λ.timeDeriv) 1 s x)| ≤
        C * mvfderiv 𝓘(ℝ, E) f x (moserField (mextDerivₗ _ 1 Λ) (-Λ) 1 s x))
    (hχ : Antitone χ) (hχ₁ : ∀ r ≤ c', χ r = 1) (hχ₀ : ∀ r, c'' ≤ r → χ r = 0)
    (t : unitInterval) : IsWeinsteinStructure
      (mextDerivₗ 𝓘(ℝ, E) 1 (collarForm Λ f χ C t)) (collarField Λ f χ C t) f := by
  have hn := hW.isNondegenerate_mextDeriv_collarForm Λ hΛ hnd hC hχ hχ₁ hχ₀ t
  exact ⟨⟨SmoothForm.isClosed_mextDerivₗ _, hn⟩, contMDiff_collarField Λ f χ C t hn,
    isLiouvilleVectorField_collarField Λ f χ C t hn,
    hW.isCompleteVectorField_collarField Λ hΛ hχ₁ hχ₀ t hn, hW.isProperMap, hW.bddBelow,
    hW.isGeneralizedMorse, hW.isGradientLike_collarField Λ hΛ hnd hY hcrit hC hχ hχ₁ hχ₀ t⟩

/-- **Interpolating Liouville forms on a regular collar.** Let `(η, X, f)` be a Weinstein
structure on a Hausdorff manifold `M` and `Λ` a one-form on `ℝ × M`, with slices `λ s`,
`Ω s = d (λ s)`, and with `Y s` and `Z s` the Moser fields of `dΛ` with `-Λ` and `-Λ.timeDeriv`
(cut-off `1`). Assume that `λ 0 = ι_X η`; that on `{f ≤ c''}`, for `s ∈ [0, 1]`, each `Ω s` is
nondegenerate and each `Y s` is gradient-like for `f`; that the collar `{c' ≤ f ≤ c''}` holds no
critical point of `f`, and that `|df (Z s)| ≤ C df (Y s)` on it for `s ∈ [0, 1]`. For an
antitone smooth `χ` equal to `1` on `(-∞, c']` and to `0` on `[c'', ∞)`, the exterior
derivatives of the forms `SymplecticGeometry.collarForm Λ f χ C t`, their Liouville fields
`SymplecticGeometry.collarField Λ f χ C t` and the function `f` form a Weinstein homotopy over
`t ∈ [0, 1]`. It starts at `(η, X, f)`; on `{f ≤ c'}` the form, its exterior derivative and the
field are `λ t`, `Ω t` and `Y t`, and on `{f ≥ c''}` they are `exp (C t) • ι_X η`,
`exp (C t) • η` and `X`. -/
theorem IsWeinsteinStructure.isWeinsteinHomotopy_collarForm [T2Space M]
    (hW : IsWeinsteinStructure η X f)
    (hΛ : ∀ x, (SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) Λ).val x =
      RoughForm.interior X η.val x)
    (hnd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ f ⁻¹' Iic c'', (SmoothTwoForm.flat (mextDerivₗ 𝓘(ℝ, E) 1
      (SmoothForm.mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) Λ)) x).IsInvertible)
    (hY : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ f ⁻¹' Iic c'',
      IsGradientLikeAt f (moserField (mextDerivₗ _ 1 Λ) (-Λ) 1 s) x)
    (hcrit : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Icc c' c'' = ∅)
    (hC : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ f ⁻¹' Icc c' c'',
      |mvfderiv 𝓘(ℝ, E) f x (moserField (mextDerivₗ _ 1 Λ) (-Λ.timeDeriv) 1 s x)| ≤
        C * mvfderiv 𝓘(ℝ, E) f x (moserField (mextDerivₗ _ 1 Λ) (-Λ) 1 s x))
    (hχ : Antitone χ) (hχ₁ : ∀ r ≤ c', χ r = 1) (hχ₀ : ∀ r, c'' ≤ r → χ r = 0) :
    IsWeinsteinHomotopy (fun t ↦ mextDerivₗ 𝓘(ℝ, E) 1 (collarForm Λ f χ C t))
        (fun t ↦ collarField Λ f χ C t) (fun _ ↦ f) ∧
      mextDerivₗ 𝓘(ℝ, E) 1 (collarForm Λ f χ C 0) = η ∧ collarField Λ f χ C 0 = X ∧
      (∀ t : unitInterval, ∀ x, f x ≤ c' →
        (collarForm Λ f χ C t).val x =
          (SmoothForm.mpullback (Prod.mk (t : ℝ)) (contMDiff_const.prodMk contMDiff_id) Λ).val x ∧
        (mextDerivₗ 𝓘(ℝ, E) 1 (collarForm Λ f χ C t)).val x = (mextDerivₗ 𝓘(ℝ, E) 1
          (SmoothForm.mpullback (Prod.mk (t : ℝ)) (contMDiff_const.prodMk contMDiff_id) Λ)).val x ∧
        collarField Λ f χ C t x = moserField (mextDerivₗ _ 1 Λ) (-Λ) 1 t x) ∧
      ∀ t : unitInterval, ∀ x, c'' ≤ f x →
        (collarForm Λ f χ C t).val x = Real.exp (C * t) • RoughForm.interior X η.val x ∧
        (mextDerivₗ 𝓘(ℝ, E) 1 (collarForm Λ f χ C t)).val x = Real.exp (C * t) • η.val x ∧
        collarField Λ f χ C t x = X x := by
  have hΩ₀ := hW.mextDerivₗ_eq_of_val_eq_interior hΛ
  have hc : c' ≤ c'' := not_lt.1 fun h ↦ zero_ne_one ((hχ₀ c' h.le).symm.trans (hχ₁ c' le_rfl))
  have hdχ : ∀ r ∉ Ioo c' c'', deriv χ r = 0 :=
    deriv_eq_zero_of_not_mem_Ioo (fun r hr ↦ by rw [hχ₁ r hr, hχ₁ c' le_rfl]) hχ₀
  refine ⟨⟨(isSmoothFamily_mextDeriv_collarForm Λ f χ C).comp _ contMDiff_subtypeVal_Icc,
      contMDiff_unitInterval_collarField Λ f χ C fun t ↦
        (hW.isNondegenerate_mextDeriv_collarForm Λ hΛ hnd hC hχ hχ₁ hχ₀ t).isInvertible_flat,
      hW.isGeneralizedMorse.contMDiff.comp contMDiff_snd,
      hW.isWeinsteinStructure_collarForm Λ hΛ hnd hY hcrit hC hχ hχ₁ hχ₀,
      (IsWeinsteinHomotopy.refl hW).exists_isRegularBarrier⟩, by rw [collarForm_zero, hΩ₀],
    collarField_zero Λ f χ C (fun x ↦ by
      rw [hΩ₀]; exact hW.isSymplectic.isNondegenerate.isInvertible_flat x) hΩ₀ hΛ,
    fun t x hx ↦ ⟨collarForm_apply_of_eq_one Λ f χ C t (hχ₁ _ hx),
      mextDeriv_collarForm_apply_of_eq_one Λ f χ C t (hχ₁ _ hx) (hdχ _ fun h ↦ not_lt.2 hx h.1),
      collarField_apply_of_eq_one Λ f χ C t (hχ₁ _ hx) (hdχ _ fun h ↦ not_lt.2 hx h.1)
        (hnd _ t.property x (hx.trans hc))⟩,
    fun t x hx ↦ ⟨by rw [collarForm_apply_of_eq_zero Λ f χ C t (hχ₀ _ hx), hΛ], ?_,
      hW.collarField_apply_of_le Λ hΛ hχ₁ hχ₀ t hx⟩⟩
  rw [mextDeriv_collarForm_apply_of_eq_zero Λ f χ C t (hχ₀ _ hx) (hdχ _ fun h ↦ not_lt.2 hx h.2),
    hΩ₀]

variable {ωt : unitInterval → SmoothTwoForm 𝓘(ℝ, E) M}
  {Xt : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x} {Ft : unitInterval → M → ℝ}
  {e : unitInterval → ℝ} {V : Set M}

open scoped Topology in
/-- **Interpolating on a regular collar above a Weinstein homotopy.** Let
`(ωt t, Xt t, Ft t)` be a Weinstein homotopy on a Hausdorff manifold `M` with `Ft 0 = f`, and `Λ`
a one-form on `ℝ × M` whose slices are its Liouville forms, `λ s = ι_{Xt s} ωt s` for
`s ∈ [0, 1]`; write `Y s` and `Z s` for the Moser fields of `dΛ` with `-Λ` and `-Λ.timeDeriv`
(cut-off `1`). Assume that the collar `{c' ≤ f ≤ c''}` holds no critical point of `f`, that
`|df (Z s)| ≤ C df (Y s)` on it for `s ∈ [0, 1]`, and that on an open `V` around it the functions
move by a constant, `Ft t = f + e t`, for a smooth `e ≤ 0`; and that `Ft t ≤ c'` on `{f ≤ c'}`.
For an antitone smooth `χ` equal to `1` on `(-∞, c']` and to `0` on `[c'', ∞)`, the exterior
derivatives of the forms `SymplecticGeometry.collarForm Λ f χ C t`, their Liouville fields
`SymplecticGeometry.collarField Λ f χ C t` and the functions equal to `Ft t` on `{f ≤ c'}` and
to `f + e t * χ ∘ f` elsewhere form a Weinstein homotopy over `t ∈ [0, 1]`. Its form and field
at `t = 0` are `ωt 0` and `Xt 0`; on `{f ≤ c'}` the form, its exterior derivative and the field
are `ι_{Xt t} ωt t`, `ωt t` and `Xt t`, and on `{f ≥ c''}` they are `exp (C t) • ι_{Xt 0} ωt 0`,
`exp (C t) • ωt 0` and `Xt 0`. -/
theorem IsWeinsteinHomotopy.isWeinsteinHomotopy_collarForm [T2Space M]
    (hH : IsWeinsteinHomotopy ωt Xt Ft) (hF₀ : Ft 0 = f)
    (hΛ : ∀ (s : unitInterval) (x : M), (SmoothForm.mpullback (Prod.mk (s : ℝ))
      (contMDiff_const.prodMk contMDiff_id) Λ).val x = RoughForm.interior (Xt s) (ωt s).val x)
    (hcrit : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Icc c' c'' = ∅)
    (hC : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ f ⁻¹' Icc c' c'',
      |mvfderiv 𝓘(ℝ, E) f x (moserField (mextDerivₗ _ 1 Λ) (-Λ.timeDeriv) 1 s x)| ≤
        C * mvfderiv 𝓘(ℝ, E) f x (moserField (mextDerivₗ _ 1 Λ) (-Λ) 1 s x))
    (hχ : Antitone χ) (hχ₁ : ∀ r ≤ c', χ r = 1) (hχ₀ : ∀ r, c'' ≤ r → χ r = 0)
    (he : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ e) (he₀ : ∀ t, e t ≤ 0) (hV : IsOpen V)
    (hfV : f ⁻¹' Icc c' c'' ⊆ V) (hFV : ∀ t, ∀ x ∈ V, Ft t x = f x + e t)
    (hFc' : ∀ t x, f x ≤ c' → Ft t x ≤ c') :
    IsWeinsteinHomotopy (fun t ↦ mextDerivₗ 𝓘(ℝ, E) 1 (collarForm Λ f χ C t))
        (fun t ↦ collarField Λ f χ C t)
        (fun t x ↦ if f x ≤ c' then Ft t x else f x + e t * χ (f x)) ∧
      mextDerivₗ 𝓘(ℝ, E) 1 (collarForm Λ f χ C 0) = ωt 0 ∧ collarField Λ f χ C 0 = Xt 0 ∧
      (∀ t : unitInterval, ∀ x, f x ≤ c' →
        (collarForm Λ f χ C t).val x = RoughForm.interior (Xt t) (ωt t).val x ∧
        (mextDerivₗ 𝓘(ℝ, E) 1 (collarForm Λ f χ C t)).val x = (ωt t).val x ∧
        collarField Λ f χ C t x = Xt t x) ∧
      ∀ t : unitInterval, ∀ x, c'' ≤ f x →
        (collarForm Λ f χ C t).val x =
          Real.exp (C * t) • RoughForm.interior (Xt 0) (ωt 0).val x ∧
        (mextDerivₗ 𝓘(ℝ, E) 1 (collarForm Λ f χ C t)).val x = Real.exp (C * t) • (ωt 0).val x ∧
        collarField Λ f χ C t x = Xt 0 x := by
  set G : unitInterval → M → ℝ := fun t x ↦ if f x ≤ c' then Ft t x else f x + e t * χ (f x)
    with hG
  have hW : IsWeinsteinStructure (ωt 0) (Xt 0) f := hF₀ ▸ hH.isWeinsteinStructure 0
  have hΛ₀ : ∀ x, (SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) Λ).val x =
      RoughForm.interior (Xt 0) (ωt 0).val x := hΛ 0
  have hΩ₀ := hW.mextDerivₗ_eq_of_val_eq_interior hΛ₀
  -- Each slice `Ω s` is the form `ωt s` of the homotopy, and `Y s` its field `Xt s`.
  have hΩ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : mextDerivₗ 𝓘(ℝ, E) 1
      (SmoothForm.mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) Λ) = ωt ⟨s, hs⟩ :=
    (hH.isWeinsteinStructure ⟨s, hs⟩).mextDerivₗ_eq_of_val_eq_interior (hΛ ⟨s, hs⟩)
  have hinv (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (x : M) :
      (SmoothTwoForm.flat (mextDerivₗ 𝓘(ℝ, E) 1 (SmoothForm.mpullback (Prod.mk s)
        (contMDiff_const.prodMk contMDiff_id) Λ)) x).IsInvertible := by
    rw [hΩ s hs]
    exact (hH.isWeinsteinStructure _).isSymplectic.isNondegenerate.isInvertible_flat x
  have hnd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ f ⁻¹' Iic c'', (SmoothTwoForm.flat (mextDerivₗ 𝓘(ℝ, E) 1
      (SmoothForm.mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) Λ)) x).IsInvertible :=
    fun s hs x _ ↦ hinv s hs x
  have hY (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (x : M) :
      moserField (mextDerivₗ _ 1 Λ) (-Λ) 1 s x = Xt ⟨s, hs⟩ x :=
    moserField_neg_apply_of_val_eq_interior Λ Λ (hinv s hs x) (by rw [hΩ s hs]; exact hΛ ⟨s, hs⟩ x)
  have hc : c' ≤ c'' := not_lt.1 fun h ↦ zero_ne_one ((hχ₀ c' h.le).symm.trans (hχ₁ c' le_rfl))
  have hdχ : ∀ r ∉ Ioo c' c'', deriv χ r = 0 :=
    deriv_eq_zero_of_not_mem_Ioo (fun r hr ↦ by rw [hχ₁ r hr, hχ₁ c' le_rfl]) hχ₀
  have hn (t : unitInterval) := hW.isNondegenerate_mextDeriv_collarForm Λ hΛ₀ hnd hC hχ hχ₁ hχ₀ t
  have hlow (t : unitInterval) {x : M} (hx : f x ≤ c') : collarField Λ f χ C t x = Xt t x := by
    rw [collarField_apply_of_eq_one Λ f χ C t (hχ₁ _ hx) (hdχ _ fun h ↦ not_lt.2 hx h.1)
      (hinv _ t.property x)]
    exact hY _ t.property x
  -- Where `f ≥ c'`, and on `V`, the function is `f + e t * χ ∘ f`.
  set W := V ∪ {y | c' < f y}
  have hWo : IsOpen W := hV.union (isOpen_lt continuous_const f.contMDiff.continuous)
  have hmemW {x : M} (hx : c' ≤ f x) : x ∈ W := by
    rcases hx.lt_or_eq with hx | hx
    · exact Or.inr hx
    · exact Or.inl (hfV ⟨hx.le, hx ▸ hc⟩)
  have hGW (t : unitInterval) {x : M} (hx : x ∈ W) : G t x = f x + e t * χ (f x) := by
    rcases hx with hx | hx
    · simp only [hG]
      split_ifs with h
      · rw [hFV t x hx, hχ₁ _ h, mul_one]
      · rfl
    · simp only [hG, not_le.2 (show c' < f x from hx), ↓reduceIte]
  have hGlow (t : unitInterval) {x : M} (hx : f x < c') : G t =ᶠ[𝓝 x] Ft t := by
    filter_upwards [(isOpen_lt f.contMDiff.continuous continuous_const).mem_nhds hx] with y hy
    simp only [hG, (show f y < c' from hy).le, ↓reduceIte]
  have hGhigh (t : unitInterval) {x : M} (hx : c'' < f x) : G t =ᶠ[𝓝 x] f := by
    filter_upwards [(isOpen_lt continuous_const f.contMDiff.continuous).mem_nhds hx] with y hy
    rw [hGW t (Or.inr (hc.trans_lt hy)), hχ₀ _ (show c'' < f y from hy).le, mul_zero, add_zero]
  -- The functions are jointly smooth.
  have hGs : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ fun p : unitInterval × M ↦ G p.1 p.2 := by
    intro p
    rcases lt_or_ge (f p.2) c' with hp | hp
    · refine (hH.contMDiff_function p).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt (f.contMDiff.continuous.comp continuous_snd)
        continuous_const).mem_nhds hp] with q hq
      simp only [hG, (show f q.2 < c' from hq).le, ↓reduceIte]
    · refine ContMDiffAt.congr_of_eventuallyEq (((f.contMDiff.comp contMDiff_snd).add
        ((he.comp contMDiff_fst).mul (χ.contMDiff.comp (f.contMDiff.comp contMDiff_snd)))) p) ?_
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (hWo.mem_nhds (hmemW hp))]
        with q hq using hGW q.1 hq
  have hGt (t : unitInterval) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (G t) :=
    hGs.comp (contMDiff_const.prodMk contMDiff_id)
  -- On the collar, `d (G t)` is positive on the field.
  have hpos (t : unitInterval) {x : M} (hx : f x ∈ Icc c' c'') :
      0 < mvfderiv 𝓘(ℝ, E) (G t) x (collarField Λ f χ C t x) := by
    have hfac := one_le_one_add_mul_mvfderiv_moserField_sub_of_antitone Λ hC hχ hχ₁ hχ₀ t x
    have hρ := unitInterval.mul_mem t.property (hχ.mem_Icc_of_eqOn_Iic_of_eqOn_Ici hχ₁ hχ₀ (f x))
    have hxV := hfV hx
    have hχd : DifferentiableAt ℝ χ (f x) :=
      (contMDiff_iff_contDiff.1 χ.contMDiff).differentiable (by simp) _
    have hd : mvfderiv 𝓘(ℝ, E) (G t) x = (1 + e t * deriv χ (f x)) • mvfderiv 𝓘(ℝ, E) f x := by
      have hGx : G t =ᶠ[𝓝 x] (fun r ↦ r + e t * χ r) ∘ f := by
        filter_upwards [hWo.mem_nhds (Or.inl hxV)] with y hy using hGW t hy
      have hh : HasDerivAt (fun r ↦ r + e t * χ r) (1 + e t * deriv χ (f x)) (f x) :=
        (hasDerivAt_id' _).add (hχd.hasDerivAt.const_mul (e t))
      rw [hGx.mvfderiv_eq, mvfderiv_scalar_comp (f.contMDiff.mdifferentiableAt (by simp))
        hh.differentiableAt, hh.deriv]
    -- `df` is positive on `Xt ρ`, gradient-like for `Ft ρ = f + e ρ` near `x`.
    have hdF : mvfderiv 𝓘(ℝ, E) (Ft ⟨_, hρ⟩) x = mvfderiv 𝓘(ℝ, E) f x := by
      have hFx : Ft ⟨_, hρ⟩ =ᶠ[𝓝 x] fun y ↦ f y + e ⟨_, hρ⟩ := by
        filter_upwards [hV.mem_nhds hxV] with y hy using hFV _ y hy
      rw [hFx.mvfderiv_eq, mvfderiv_add_const]
    have hXpos : 0 < mvfderiv 𝓘(ℝ, E) f x (Xt ⟨_, hρ⟩ x) := by
      rw [← hdF]
      refine ((hH.isWeinsteinStructure _).isGradientLike.isGradientLikeAt x).mvfderiv_apply_pos
        fun h ↦ eq_empty_iff_forall_notMem.1 hcrit x ⟨?_, hx⟩
      rw [mem_criticalPoints, ← hdF]
      exact mem_criticalPoints.1 h
    rw [hd, smul_apply, smul_eq_mul,
      mvfderiv_collarField Λ f χ C t (hinv _ hρ x) (zero_lt_one.trans_le hfac).ne']
    rw [hY _ hρ] at hfac ⊢
    have : 0 ≤ e t * deriv χ (f x) := mul_nonneg_of_nonpos_of_nonpos (he₀ t) hχ.deriv_nonpos
    exact mul_pos (by linarith) (mul_pos (inv_pos.2 (zero_lt_one.trans_le hfac)) hXpos)
  have hgrad (t : unitInterval) : IsGradientLike (G t) (collarField Λ f χ C t) := by
    have : SigmaCompactSpace M := hW.isProperMap.sigmaCompactSpace
    refine isGradientLike_of_forall_isGradientLikeAt fun x ↦ ?_
    rcases lt_or_ge (f x) c' with hx | hx
    · -- Below `c'`, the field is `Xt t`, gradient-like for `Ft t = G t`.
      refine (((hH.isWeinsteinStructure t).isGradientLike.isGradientLikeAt x).congr_of_eventuallyEq
        (hGlow t hx)).congr_field ?_
      filter_upwards [(isOpen_lt f.contMDiff.continuous continuous_const).mem_nhds hx] with y hy
        using hlow t (show f y < c' from hy).le
    rcases le_or_gt (f x) c'' with hx' | hx'
    · exact isGradientLikeAt_of_mvfderiv_apply_pos ((hGt t).contMDiffAt.of_le (by simp))
        ((contMDiff_collarField Λ f χ C t (hn t)).contMDiffAt.of_le (by simp)) (hpos t ⟨hx, hx'⟩)
    · -- Above `c''`, the field is `Xt 0` and the function `f`.
      refine ((hW.isGradientLike.isGradientLikeAt x).congr_of_eventuallyEq
        (hGhigh t hx')).congr_field ?_
      filter_upwards [(isOpen_lt continuous_const f.contMDiff.continuous).mem_nhds hx'] with y hy
        using hW.collarField_apply_of_le Λ hΛ₀ hχ₁ hχ₀ t (show c'' < f y from hy).le
  have hmorse (t : unitInterval) : IsGeneralizedMorse E (G t) := by
    refine isGeneralizedMorse_iff.2 ⟨hGt t, fun x hx ↦ ?_⟩
    -- Near a critical point, `G t` is `Ft t` or `f`: the collar holds none.
    obtain ⟨g, hg, hgx⟩ : ∃ g : M → ℝ, IsGeneralizedMorse E g ∧ G t =ᶠ[𝓝 x] g := by
      rcases lt_or_ge (f x) c' with h₁ | h₁
      · exact ⟨_, (hH.isWeinsteinStructure t).isGeneralizedMorse, hGlow t h₁⟩
      rcases le_or_gt (f x) c'' with h₂ | h₂
      · have := hpos t ⟨h₁, h₂⟩
        simp [mem_criticalPoints.1 hx] at this
      · exact ⟨_, hW.isGeneralizedMorse, hGhigh t h₂⟩
    rcases (isGeneralizedMorse_iff.1 hg).2 x (hgx.mem_criticalPoints_iff.1 hx) with hnd | hbd
    · exact .inl (hnd.congr_of_eventuallyEq hgx.symm)
    · exact .inr (hbd.some.nonempty_of_eventuallyEq hgx.symm)
  have hK : IsCompact (f ⁻¹' Iic c'') := hW.isProperMap.isCompact_preimage_Iic hW.bddBelow c''
  have hWt (t : unitInterval) : IsWeinsteinStructure (mextDerivₗ 𝓘(ℝ, E) 1 (collarForm Λ f χ C t))
      (collarField Λ f χ C t) (G t) := by
    refine ⟨⟨SmoothForm.isClosed_mextDerivₗ _, hn t⟩, contMDiff_collarField Λ f χ C t (hn t),
      isLiouvilleVectorField_collarField Λ f χ C t (hn t),
      hW.isCompleteVectorField_collarField Λ hΛ₀ hχ₁ hχ₀ t (hn t),
      hW.isProperMap.congr_cocompact (hGt t).continuous (mem_cocompact.2 ⟨_, hK, fun y hy ↦
        (hGhigh t (not_le.1 hy)).eq_of_nhds⟩), ?_, hmorse t, hgrad t⟩
    -- `G t` is bounded below on the compact `{f ≤ c''}`, and is `f` off it.
    obtain ⟨m, hm⟩ := hW.bddBelow
    obtain ⟨m', hm'⟩ := (hK.image (hGt t).continuous).bddBelow
    refine ⟨min m m', ?_⟩
    rintro _ ⟨y, rfl⟩
    by_cases hy : f y ≤ c''
    · exact (min_le_right _ _).trans (hm' ⟨y, hy, rfl⟩)
    · rw [(hGhigh t (not_le.1 hy)).eq_of_nhds]
      exact (min_le_left _ _).trans (hm ⟨y, rfl⟩)
  -- The barrier: regular values of `f` above `c''`, where `G t = f`.
  obtain ⟨b, hb, hb', hbc, hreg⟩ :=
    hW.isGeneralizedMorse.exists_strictMono_isRegularValue_gt hW.isProperMap c''
  have hGle (t : unitInterval) {x : M} (hx : f x ≤ c'') : G t x ≤ c'' := by
    simp only [hG]
    split_ifs with h
    · exact (hFc' t x h).trans hc
    · have : 0 ≤ χ (f x) := hχ₀ c'' le_rfl ▸ hχ hx
      nlinarith [he₀ t]
  refine ⟨⟨(isSmoothFamily_mextDeriv_collarForm Λ f χ C).comp _ contMDiff_subtypeVal_Icc,
      contMDiff_unitInterval_collarField Λ f χ C fun t ↦ (hn t).isInvertible_flat, hGs, hWt,
      ⟨_, isRegularBarrier_const hb hb' fun k t ↦ isRegularValue_iff.2 fun y hy ↦ ?_⟩⟩,
    by rw [collarForm_zero, hΩ₀],
    collarField_zero Λ f χ C (fun x ↦ by
      rw [hΩ₀]; exact hW.isSymplectic.isNondegenerate.isInvertible_flat x) hΩ₀ hΛ₀,
    fun t x hx ↦ ⟨by rw [collarForm_apply_of_eq_one Λ f χ C t (hχ₁ _ hx), hΛ],
      by rw [mextDeriv_collarForm_apply_of_eq_one Λ f χ C t (hχ₁ _ hx)
        (hdχ _ fun h ↦ not_lt.2 hx h.1), hΩ _ t.property], hlow t hx⟩,
    fun t x hx ↦ ⟨by rw [collarForm_apply_of_eq_zero Λ f χ C t (hχ₀ _ hx), hΛ₀], ?_,
      hW.collarField_apply_of_le Λ hΛ₀ hχ₁ hχ₀ t hx⟩⟩
  · have hy' : c'' < f y := not_le.1 fun h ↦ (hbc k).not_ge (hy ▸ hGle t h)
    rw [isRegularPoint_iff_notMem_criticalPoints, (hGhigh t hy').mem_criticalPoints_iff,
      ← isRegularPoint_iff_notMem_criticalPoints]
    exact isRegularValue_iff.1 (hreg k) y (by rw [← (hGhigh t hy').eq_of_nhds]; exact hy)
  · rw [mextDeriv_collarForm_apply_of_eq_zero Λ f χ C t (hχ₀ _ hx)
      (hdχ _ fun h ↦ not_lt.2 hx h.2), hΩ₀]


end Weinstein

end SymplecticGeometry

end
