/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Normed.Operator.ComplexBilinearPart
public import TauCeti.Analysis.Complex.LeviForm.Basic
public import TauCeti.Analysis.Calculus.Taylor.Polynomial
import TauCeti.Analysis.Calculus.SecondOrderExpansion
import TauCeti.Analysis.Calculus.Taylor.Integral
import TauCeti.Analysis.Calculus.Taylor.UniformOnCompact

/-!
# The holomorphic part of a 2-jet

For a real function `f` on a complex normed space `V` and a point `x`,
`SymplecticGeometry.holomorphicTwoJet f x` is the holomorphic polynomial
`z ↦ f x + extendRCLike (Df(x)) (z - x) + complexBilinearPart (D²f(x)) (z - x) (z - x)`.
Its linear term is the complex-linear extension `StrongDual.extendRCLike` of the real
differential, which in coordinates is `2 ∂f(x)`, and its quadratic term is the complex-bilinear
part `ContinuousLinearMap.complexBilinearPart` of the second derivative on the diagonal. Its real
part (`SymplecticGeometry.re_holomorphicTwoJet`) is the constant, linear and `(2,0) + (0,2)`
part of the second-order Taylor polynomial of `f` at `x`: in coordinates, the polynomial is
`a + Σ aᵢ zᵢ + Σ aᵢⱼ zᵢ zⱼ` in Giroux–Pardon's notation.

By the splitting
`ContinuousLinearMap.re_complexBilinearPart_apply_self_add_re_leviForm_apply_self` of the
second-order Taylor term into this part and the Levi form, the real part of
`holomorphicTwoJet f x z` minus `f z` plus the Levi form of `f` at `x` on `z - x` is minus the
second-order Taylor remainder `f z - TauCeti.taylorPolynomial 2 f x z`
(`SymplecticGeometry.re_holomorphicTwoJet_sub_eq`). The estimates below are then Tau Ceti's
bounds for that remainder:

* the uniform bound is `IsCompact.exists_pos_forall_norm_sub_taylorPolynomial_le` at `n = 2`;
* the Peano bound is `ContDiffAt.isLittleO_sub_taylor_two`;
* the quantitative bound adapts the proof of `ContDiff.norm_taylorRemainder_fderiv_le`, from
  `TauCeti.norm_map_add_sub_sum_iteratedFDeriv_le_of_norm_sub_le`, with the same steps. That
  theorem asks for `f` of class `C²` on the whole space and for the bound on the segment from
  `x` to `z`; here `f` need only be `C²` at each point of a convex set containing `x` and `z`,
  with the bound on that set.

## Main results

* `SymplecticGeometry.differentiable_holomorphicTwoJet`: the polynomial is complex
  differentiable.
* `SymplecticGeometry.re_holomorphicTwoJet_sub_eq`: the error is minus the second-order Taylor
  remainder.
* `SymplecticGeometry.abs_re_holomorphicTwoJet_sub_le`: on a convex set `s` containing `x` where
  `f` is `C²` and `‖D²f - D²f(x)‖ ≤ C`, the error is at most `C ‖z - x‖² / 2`.
* `SymplecticGeometry.exists_pos_forall_abs_re_holomorphicTwoJet_sub_le`: for `f` of class `C²`
  at each point of a compact set `K` and `ε > 0`, one radius `r` gives the error bound
  `ε ‖z - x‖²` for every `x ∈ K` and every `z` with `‖z - x‖ ≤ r`.
* `SymplecticGeometry.isLittleO_re_holomorphicTwoJet_sub`: for `f` of class `C²` at `x`, the
  error is `o(‖z - x‖²)`.

These are the estimates behind Lemma 2.6 of Giroux–Pardon, whose one-chart form is
`SymplecticGeometry.exists_holomorphic_re_sub_le`.

## References

* [E. Giroux and J. Pardon, *Existence of Lefschetz fibrations on Stein and Weinstein
  domains*][GirouxPardon2017], Lemma 2.6.
-/

public section

open Asymptotics Complex ContinuousLinearMap TauCeti
open scoped Topology

namespace SymplecticGeometry

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The **holomorphic part of the 2-jet** of a real function `f` at `x`: the holomorphic
polynomial `z ↦ f x + extendRCLike (Df(x)) (z - x) + complexBilinearPart (D²f(x)) (z - x) (z - x)`.
Its linear term is the complex-linear extension of the real differential of `f` at `x` (in
coordinates, `2 ∂f(x)`), and its quadratic term is the complex-bilinear part of the second
derivative of `f` at `x` on the diagonal. -/
noncomputable def holomorphicTwoJet (f : V → ℝ) (x z : V) : ℂ :=
  f x + StrongDual.extendRCLike (fderiv ℝ f x) (z - x) +
    ContinuousLinearMap.complexBilinearPart (fderiv ℝ (fderiv ℝ f) x) (z - x) (z - x)

theorem holomorphicTwoJet_def (f : V → ℝ) (x z : V) :
    holomorphicTwoJet f x z = f x + StrongDual.extendRCLike (fderiv ℝ f x) (z - x) +
      ContinuousLinearMap.complexBilinearPart (fderiv ℝ (fderiv ℝ f) x) (z - x) (z - x) :=
  (rfl)

/-- The holomorphic part of the 2-jet of `f` at `x` takes the value `f x` at `x`. -/
@[simp]
theorem holomorphicTwoJet_self (f : V → ℝ) (x : V) : holomorphicTwoJet f x x = f x := by
  simp [holomorphicTwoJet_def]

/-- The holomorphic part of the 2-jet is complex differentiable. -/
theorem differentiable_holomorphicTwoJet (f : V → ℝ) (x : V) :
    Differentiable ℂ (holomorphicTwoJet f x) := by
  simp only [funext (holomorphicTwoJet_def f x)]
  fun_prop

/-- The real part of the holomorphic part of the 2-jet of `f` at `x`: the value and the
differential of `f` at `x`, and the part `(D²f(x) v v - D²f(x) (I v) (I v)) / 4` of its
second-order term, which changes sign under `v ↦ I • v`. -/
theorem re_holomorphicTwoJet (f : V → ℝ) (x z : V) :
    (holomorphicTwoJet f x z).re = f x + fderiv ℝ f x (z - x) +
      (fderiv ℝ (fderiv ℝ f) x (z - x) (z - x) -
        fderiv ℝ (fderiv ℝ f) x (I • (z - x)) (I • (z - x))) / 4 := by
  have h : (StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ f x) (z - x)).re = fderiv ℝ f x (z - x) :=
    StrongDual.re_extendRCLike_apply (𝕜 := ℂ) _ _
  rw [holomorphicTwoJet_def, add_re, add_re, ofReal_re, h,
    ContinuousLinearMap.re_complexBilinearPart_apply]


/-- The real part of the holomorphic part of the 2-jet of `f` at `x` differs from `f z` minus the
Levi form of `f` at `x` on `z - x` by minus the second-order Taylor remainder of `f` at `x`. -/
theorem re_holomorphicTwoJet_sub_eq (f : V → ℝ) (x z : V) :
    (holomorphicTwoJet f x z).re - (f z - (leviForm f x (z - x) (z - x)).re) =
      -(f z - taylorPolynomial 2 f x z) := by
  have h := ContinuousLinearMap.re_complexBilinearPart_apply_self_add_re_leviForm_apply_self
    (fderiv ℝ (fderiv ℝ f) x) (z - x)
  rw [← leviForm_def, ContinuousLinearMap.re_complexBilinearPart_apply] at h
  rw [re_holomorphicTwoJet, taylorPolynomial_two, smul_eq_mul]
  linarith

/-- **A quantitative bound for the holomorphic part of the 2-jet.** Let `s` be a convex set
containing `x`, and `f` be `C²` at each point of `s`, with `‖D²f(w) - D²f(x)‖ ≤ C` for `w ∈ s`.
Then for `z ∈ s` the real part of `holomorphicTwoJet f x z` differs from `f z` minus the Levi
form of `f` at `x` on `z - x` by at most `C ‖z - x‖² / 2`. -/
theorem abs_re_holomorphicTwoJet_sub_le {f : V → ℝ} {s : Set V} {x z : V} {C : ℝ}
    (hs : Convex ℝ s) (hf : ∀ w ∈ s, ContDiffAt ℝ 2 f w)
    (hC : ∀ w ∈ s, ‖fderiv ℝ (fderiv ℝ f) w - fderiv ℝ (fderiv ℝ f) x‖ ≤ C) (hx : x ∈ s)
    (hz : z ∈ s) :
    |(holomorphicTwoJet f x z).re - (f z - (leviForm f x (z - x) (z - x)).re)| ≤
      C * ‖z - x‖ ^ 2 / 2 := by
  have hT := TauCeti.norm_map_add_sub_sum_iteratedFDeriv_le_of_norm_sub_le (f := f) (x := x)
    (y := z - x) (n := 2) (B := C * ‖z - x‖ ^ 2)
    (fun t ht ↦ hf _ (hs.add_smul_sub_mem hx hz ht)) fun t ht ↦ by
      rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, ← sub_apply,
        ← sub_apply, pow_two, ← mul_assoc]
      refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
      gcongr
      exact hC _ (hs.add_smul_sub_mem hx hz ht)
  rw [add_sub_cancel, ← taylorPolynomial_apply, Real.norm_eq_abs, Nat.factorial_two,
    Nat.cast_ofNat] at hT
  rwa [re_holomorphicTwoJet_sub_eq, abs_neg]

/-- **A uniform radius for the holomorphic part of the 2-jet.** Let `f` be `C²` at each point of
a compact set `K`. For every `ε > 0` there is `r > 0` such that, for every `x ∈ K` and every `z`
with `‖z - x‖ ≤ r`, the real part of `holomorphicTwoJet f x z` differs from `f z` minus the Levi
form of `f` at `x` on `z - x` by at most `ε ‖z - x‖²`. -/
theorem exists_pos_forall_abs_re_holomorphicTwoJet_sub_le {f : V → ℝ} {K : Set V}
    (hK : IsCompact K) (hf : ∀ x ∈ K, ContDiffAt ℝ 2 f x) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ x ∈ K, ∀ z, ‖z - x‖ ≤ r →
      |(holomorphicTwoJet f x z).re - (f z - (leviForm f x (z - x) (z - x)).re)| ≤
        ε * ‖z - x‖ ^ 2 := by
  simpa only [re_holomorphicTwoJet_sub_eq, abs_neg, Real.norm_eq_abs] using
    hK.exists_pos_forall_norm_sub_taylorPolynomial_le hf hε

/-- For `f` of class `C²` at `x`, the real part of the holomorphic part of the 2-jet of `f` at
`x` agrees with `f` minus the Levi form of `f` at `x` on `z - x` up to `o(‖z - x‖²)`. -/
theorem isLittleO_re_holomorphicTwoJet_sub {f : V → ℝ} {x : V} (hf : ContDiffAt ℝ 2 f x) :
    (fun z ↦ (holomorphicTwoJet f x z).re - (f z - (leviForm f x (z - x) (z - x)).re))
      =o[𝓝 x] fun z ↦ ‖z - x‖ ^ 2 := by
  simpa only [re_holomorphicTwoJet_sub_eq, taylorPolynomial_two, smul_eq_mul, sub_sub] using
    hf.isLittleO_sub_taylor_two.neg_left

end SymplecticGeometry

end
