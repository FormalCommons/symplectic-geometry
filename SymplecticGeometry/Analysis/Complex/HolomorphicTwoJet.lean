/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Normed.Operator.ComplexBilinearPart
public import TauCeti.Analysis.Complex.LeviForm.Basic
import TauCeti.Analysis.Calculus.Taylor.Integral
import TauCeti.Topology.Compactness.Normed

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
second-order Taylor term into this part and the Levi form, `f` minus its Levi form at `x` on
`z - x` differs from the real part of `holomorphicTwoJet f x` by the second-order Taylor remainder
of `f` at `x`, which Tau Ceti's
`TauCeti.norm_map_add_sub_sum_iteratedFDeriv_le_of_norm_sub_le` bounds by the oscillation of the
second derivative.

## Main results

* `SymplecticGeometry.differentiable_holomorphicTwoJet`: the polynomial is complex
  differentiable.
* `SymplecticGeometry.abs_re_holomorphicTwoJet_sub_le`: on a convex set `s` containing `x` where
  `f` is `C²` and `‖D²f - D²f(x)‖ ≤ C`, the error is at most `C ‖z - x‖² / 2`.
* `SymplecticGeometry.exists_pos_forall_abs_re_holomorphicTwoJet_sub_le`: for `f` of class `C²`
  at each point of a compact set `K` and `ε > 0`, one radius `r` gives the error bound
  `ε ‖z - x‖²` on the ball of radius `r` about every `x ∈ K`.
* `SymplecticGeometry.isLittleO_re_holomorphicTwoJet_sub`: for `f` of class `C²` at `x`, the
  error is `o(‖z - x‖²)`.

These are the estimates behind Lemma 2.6 of Giroux–Pardon, whose one-chart form is
`SymplecticGeometry.exists_holomorphic_re_sub_le`.

## References

* [E. Giroux and J. Pardon, *Existence of Lefschetz fibrations on Stein and Weinstein
  domains*][GirouxPardon2017], Lemma 2.6.
-/

public section

open Asymptotics Complex Filter Metric TauCeti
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
  -- The error is minus the second-order Taylor remainder of `f` at `x`.
  have h := ContinuousLinearMap.re_complexBilinearPart_apply_self_add_re_leviForm_apply_self
    (fderiv ℝ (fderiv ℝ f) x) (z - x)
  rw [← leviForm_def, ContinuousLinearMap.re_complexBilinearPart_apply] at h
  have e : (holomorphicTwoJet f x z).re - (f z - (leviForm f x (z - x) (z - x)).re) =
      -(f z - (f x + fderiv ℝ f x (z - x) +
        fderiv ℝ (fderiv ℝ f) x (z - x) (z - x) / 2)) := by
    rw [re_holomorphicTwoJet]
    linarith
  -- Tau Ceti's Taylor bound by the oscillation of the second derivative on the segment.
  have hT := TauCeti.norm_map_add_sub_sum_iteratedFDeriv_le_of_norm_sub_le (f := f) (x := x)
    (y := z - x) (n := 2) (B := C * ‖z - x‖ ^ 2)
    (fun t ht ↦ hf _ (hs.add_smul_sub_mem hx hz ht)) fun t ht ↦ by
      have hw := hC _ (hs.add_smul_sub_mem hx hz ht)
      calc _ = ‖(fderiv ℝ (fderiv ℝ f) (x + t • (z - x)) - fderiv ℝ (fderiv ℝ f) x) (z - x)
              (z - x)‖ := by simp [iteratedFDeriv_two_apply]
        _ ≤ _ * ‖z - x‖ * ‖z - x‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
        _ ≤ C * ‖z - x‖ ^ 2 := by rw [mul_assoc, ← sq]; gcongr
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial, Nat.cast_one, inv_one, iteratedFDeriv_zero_apply,
    iteratedFDeriv_one_apply, iteratedFDeriv_two_apply, add_sub_cancel, Nat.succ_eq_add_one,
    mul_one, smul_eq_mul, Real.norm_eq_abs] at hT
  rw [e, abs_neg]
  convert hT using 3
  ring

/-- **A uniform radius for the holomorphic part of the 2-jet.** Let `f` be `C²` at each point of
a compact set `K`. For every `ε > 0` there is `r > 0` such that, for every `x ∈ K` and every `z`
in the ball of radius `r` about `x`, the real part of `holomorphicTwoJet f x z` differs from
`f z` minus the Levi form of `f` at `x` on `z - x` by at most `ε ‖z - x‖²`. -/
theorem exists_pos_forall_abs_re_holomorphicTwoJet_sub_le {f : V → ℝ} {K : Set V}
    (hK : IsCompact K) (hf : ∀ x ∈ K, ContDiffAt ℝ 2 f x) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ x ∈ K, ∀ z ∈ ball x r,
      |(holomorphicTwoJet f x z).re - (f z - (leviForm f x (z - x) (z - x)).re)| ≤
        ε * ‖z - x‖ ^ 2 := by
  -- `f` is `C²` on a thickening of `K`.
  have hU : IsOpen {y | ContDiffAt ℝ 2 f y} :=
    isOpen_iff_mem_nhds.2 fun y (hy : ContDiffAt ℝ 2 f y) ↦ hy.eventually (by simp)
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_thickening_subset_open hU hf
  -- `D²f` is uniformly continuous at `K`.
  obtain ⟨η, hη, hηK⟩ := hK.exists_pos_forall_norm_sub_le continuousOn_id
    (Φ := fun p : V × V ↦ fderiv ℝ (fderiv ℝ f) p.2) (fun p hp ↦
      ((((hf p hp).fderiv_right (m := 1) le_rfl).fderiv_right (m := 0) (by norm_num)).continuousAt
        ).comp continuousAt_snd) hε
  refine ⟨min δ η, lt_min hδ hη, fun x hx z hz ↦ ?_⟩
  have h := abs_re_holomorphicTwoJet_sub_le (x := x) (convex_ball x _)
    (fun w hw ↦ hδK (ball_subset_thickening hx δ (ball_subset_ball (min_le_left _ _) hw)))
    (fun w hw ↦ hηK x hx w (by
      rw [← dist_eq_norm]
      exact (mem_ball.1 hw).le.trans (min_le_right _ _)))
    (mem_ball_self (lt_min hδ hη)) hz
  exact h.trans (by nlinarith [mul_nonneg hε.le (sq_nonneg ‖z - x‖)])

/-- For `f` of class `C²` at `x`, the real part of the holomorphic part of the 2-jet of `f` at
`x` agrees with `f` minus the Levi form of `f` at `x` on `z - x` up to `o(‖z - x‖²)`. -/
theorem isLittleO_re_holomorphicTwoJet_sub {f : V → ℝ} {x : V} (hf : ContDiffAt ℝ 2 f x) :
    (fun z ↦ (holomorphicTwoJet f x z).re - (f z - (leviForm f x (z - x) (z - x)).re))
      =o[𝓝 x] fun z ↦ ‖z - x‖ ^ 2 := by
  refine isLittleO_iff.2 fun ε hε ↦ ?_
  obtain ⟨r, hr, h⟩ := exists_pos_forall_abs_re_holomorphicTwoJet_sub_le isCompact_singleton
    (by simpa using hf) hε
  refine eventually_nhds_iff_ball.2 ⟨r, hr, fun z hz ↦ ?_⟩
  simpa only [Real.norm_eq_abs, abs_pow, abs_norm] using h x rfl z hz

end SymplecticGeometry

end
