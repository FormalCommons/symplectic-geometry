/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import SymplecticGeometry.Analysis.Calculus.Deriv.EventuallyConst
public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax
import SymplecticGeometry.Analysis.SpecialFunctions.SmoothTransition.Basic
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# The slope profiles of the cylinder leaves

A step of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle.lean`): two smooth functions of
one real variable whose slopes rise monotonically between constant values, built from the slope
ramp `Real.exists_contDiff_eqOn_zero_Iic_deriv_deriv_le`.

* `SymplecticGeometry.exists_cylinderLeafProfile`: for `0 < R_q`, `3 R_q ≤ C_L + δ`, `0 < δ` and
  `1 / 2 ≤ M₀`, a smooth `Q` that vanishes on `(-∞, R_q]`, whose slope is monotone, `0` at `R_q`,
  `1 / 2` on `[3 R_q, C_L + δ]` and `M₀` on `[C_L + 2 δ, ∞)`, with `Q'' ≤ 1 / (2 R_q)` up to
  `C_L + δ`, `Q x ≤ (x - R_q) ^ 2 / (4 R_q)` up to `C_L + δ`, and `(x - 3 R_q) / 2 ≤ Q x` and
  `0 ≤ Q x` everywhere. It is the sum of two ramps, one of slope `1 / 2` on `[R_q, 3 R_q]` and one
  of slope `M₀ - 1 / 2` on `[C_L + δ, C_L + 2 δ]`.
* `SymplecticGeometry.exists_cylinderSlopeStep`: for `0 < δ` and `s₀ ≤ M₀`, a smooth nonnegative
  `S` that vanishes on `(-∞, 0]`, whose slope is monotone with values in `[0, M₀ - s₀]`, `0` on
  `(-∞, 0]` and `M₀ - s₀` on `[δ / 5, ∞)`.
* `SymplecticGeometry.exists_cylinderBendRadius`: for `R_q ≤ R_T` and `u_V < u_T`, a smooth
  nondecreasing `R₀` that is `R_q` on `(-∞, u_V]` and `R_T` on `[u_T, ∞)`, built from Tau Ceti's
  `TauCeti.exists_contDiff_antitone_cutoff`; and, for a smooth nondecreasing height `R_a` with
  `R_a ≤ R_q` on `(-∞, u_T]` and `0 < w ≤ a`, the radii `R_p u = smoothedMax w (R₀ u) (R_a u - a)`
  and `R_s u = smoothedMax w C (R_p u + d)` are smooth and nondecreasing, with `R_p = R₀` on
  `(-∞, u_T]`.

The nonincreasing step `V` of the construction, from a value `v ≥ 0` on `(-∞, u₀ + η]` down to `0`
on `[u_V, ∞)` with slope at most `τ` when `v < τ (u_V - (u₀ + η))`, is Tau Ceti's
`TauCeti.exists_contDiff_antitone_cutoff_abs_deriv_le`, used as it is.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.5 and §4.6.
-/

public section

namespace SymplecticGeometry

open Set Filter
open scoped ContDiff

/-- For `0 < R_q`, `3 R_q ≤ C_L + δ`, `0 < δ` and `1 / 2 ≤ M₀` there is a smooth function `Q`
that vanishes on `(-∞, R_q]`, whose slope is monotone, `0` at `R_q`, `1 / 2` on
`[3 R_q, C_L + δ]` and `M₀` on `[C_L + 2 δ, ∞)`, whose second derivative is at most `1 / (2 R_q)`
on `(-∞, C_L + δ]`, with `Q x ≤ (x - R_q) ^ 2 / (4 R_q)` for `x ≤ C_L + δ`, and with
`(x - 3 R_q) / 2 ≤ Q x` and `0 ≤ Q x` for every `x`. -/
theorem exists_cylinderLeafProfile {δ R_q C_L M₀ : ℝ} (hR : 0 < R_q) (hRC : 3 * R_q ≤ C_L + δ)
    (hδ : 0 < δ) (hM : 1 / 2 ≤ M₀) :
    ∃ Q : ℝ → ℝ, ContDiff ℝ ∞ Q ∧ EqOn Q (fun _ ↦ 0) (Iic R_q) ∧ Monotone (deriv Q) ∧
      deriv Q R_q = 0 ∧ EqOn (deriv Q) (fun _ ↦ 1 / 2) (Icc (3 * R_q) (C_L + δ)) ∧
      EqOn (deriv Q) (fun _ ↦ M₀) (Ici (C_L + 2 * δ)) ∧
      (∀ x ≤ C_L + δ, deriv (deriv Q) x ≤ 1 / (2 * R_q)) ∧
      (∀ x ≤ C_L + δ, Q x ≤ (x - R_q) ^ 2 / (4 * R_q)) ∧
      (∀ x, (x - 3 * R_q) / 2 ≤ Q x) ∧ ∀ x, 0 ≤ Q x := by
  obtain ⟨f, hf, hf0, hfm, hfa, hfb, hf'', hfnn, hfle, hfge, -⟩ :=
    Real.exists_contDiff_eqOn_zero_Iic_deriv_deriv_le (s := 1 / 2)
      (show R_q < 3 * R_q by linarith) (by norm_num)
  obtain ⟨g, hg, hg0, hgm, -, hgb, -, hgnn, -, -, -⟩ :=
    Real.exists_contDiff_eqOn_zero_Iic_deriv_deriv_le (s := M₀ - 1 / 2)
      (show C_L + δ < C_L + 2 * δ by linarith) (by linarith)
  have hg' := eqOn_deriv_zero_Iic_of_le hg0 hgnn
  have hg'' := eqOn_deriv_zero_Iic_of_le hg' fun x ↦
    (hg' (min_le_right x _)).symm.trans_le (hgm (min_le_left x _))
  have hf1 : Differentiable ℝ f := hf.differentiable (by simp)
  have hg1 : Differentiable ℝ g := hg.differentiable (by simp)
  have hd : deriv (fun x ↦ f x + g x) = fun x ↦ deriv f x + deriv g x :=
    funext fun x ↦ deriv_add (hf1 x) (hg1 x)
  have hdd : ∀ x, deriv (deriv (fun x ↦ f x + g x)) x = deriv (deriv f) x + deriv (deriv g) x :=
    fun x ↦ by
      rw [hd]
      exact deriv_add ((hf.of_le (by simp)).differentiable_deriv_two x)
        ((hg.of_le (by simp)).differentiable_deriv_two x)
  refine ⟨fun x ↦ f x + g x, hf.add hg, fun x hx ↦ ?_, ?_, ?_, fun x hx ↦ ?_, fun x hx ↦ ?_,
    fun x hx ↦ ?_, fun x hx ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · simp [hf0 hx, hg0 (show x ≤ C_L + δ by linarith [mem_Iic.1 hx])]
  · rw [hd]
    exact hfm.add hgm
  · simp [hd, hfa, hg' (show R_q ≤ C_L + δ by linarith)]
  · simp [hd, hfb (show 3 * R_q ≤ x from hx.1), hg' hx.2]
  · simp [hd, hfb (show 3 * R_q ≤ x by linarith [mem_Ici.1 hx]), hgb hx]
  · rw [hdd, hg'' hx, add_zero]
    convert hf'' x using 1
    field_simp
    ring
  · have := hfle x
    simp only [hg0 hx, add_zero]
    convert this using 1
    field_simp
    ring
  · linarith [hfge x, hgnn x]
  · linarith [hfnn x, hgnn x]

/-- For `0 < δ` and `s₀ ≤ M₀` there is a smooth nonnegative function `S` that vanishes on
`(-∞, 0]`, whose slope is monotone with values in `[0, M₀ - s₀]`, `0` on `(-∞, 0]` and `M₀ - s₀`
on `[δ / 5, ∞)`. -/
theorem exists_cylinderSlopeStep {δ M₀ s₀ : ℝ} (hδ : 0 < δ) (hs : s₀ ≤ M₀) :
    ∃ S : ℝ → ℝ, ContDiff ℝ ∞ S ∧ EqOn S (fun _ ↦ 0) (Iic 0) ∧ Monotone (deriv S) ∧
      EqOn (deriv S) (fun _ ↦ 0) (Iic 0) ∧ EqOn (deriv S) (fun _ ↦ M₀ - s₀) (Ici (δ / 5)) ∧
      (∀ x, deriv S x ∈ Icc 0 (M₀ - s₀)) ∧ ∀ x, 0 ≤ S x := by
  obtain ⟨S, hS, hS0, hSm, -, hSb, -, hSnn, -, -, -⟩ :=
    Real.exists_contDiff_eqOn_zero_Iic_deriv_deriv_le (s := M₀ - s₀)
      (show (0 : ℝ) < δ / 5 by positivity) (sub_nonneg.2 hs)
  have hS' := eqOn_deriv_zero_Iic_of_le hS0 hSnn
  refine ⟨S, hS, hS0, hSm, hS', hSb, fun x ↦
    ⟨(hS' (min_le_right x 0)).symm.trans_le (hSm (min_le_left x 0)), ?_⟩, hSnn⟩
  rcases le_total x (δ / 5) with hx | hx
  · simpa [hSb (le_refl (δ / 5))] using hSm hx
  · exact (hSb hx).le

open TauCeti in
/-- For `R_q ≤ R_T` and `u_V < u_T` there is a smooth nondecreasing function `R₀` that is `R_q`
on `(-∞, u_V]` and `R_T` on `[u_T, ∞)`. Given moreover a smooth nondecreasing `R_a` with
`R_a u ≤ R_q` for `u ≤ u_T`, and `0 < w ≤ a`, the function
`R_p u = smoothedMax w (R₀ u) (R_a u - a)` is smooth and nondecreasing and equal to `R₀` on
`(-∞, u_T]`, and for all `C` and `d` the function `R_s u = smoothedMax w C (R_p u + d)` is smooth
and nondecreasing. -/
theorem exists_cylinderBendRadius {R_q R_T u_V u_T w a C d : ℝ} {R_a : ℝ → ℝ}
    (hR : R_q ≤ R_T) (hu : u_V < u_T) (hw : 0 < w) (hwa : w ≤ a) (hRa : ContDiff ℝ ∞ R_a)
    (hRam : Monotone R_a) (hRaq : ∀ u ≤ u_T, R_a u ≤ R_q) :
    ∃ R₀ : ℝ → ℝ, ContDiff ℝ ∞ R₀ ∧ Monotone R₀ ∧ EqOn R₀ (fun _ ↦ R_q) (Iic u_V) ∧
      EqOn R₀ (fun _ ↦ R_T) (Ici u_T) ∧
      ContDiff ℝ ∞ (fun u ↦ smoothedMax w (R₀ u) (R_a u - a)) ∧
      Monotone (fun u ↦ smoothedMax w (R₀ u) (R_a u - a)) ∧
      EqOn (fun u ↦ smoothedMax w (R₀ u) (R_a u - a)) R₀ (Iic u_T) ∧
      ContDiff ℝ ∞ (fun u ↦ smoothedMax w C (smoothedMax w (R₀ u) (R_a u - a) + d)) ∧
      Monotone (fun u ↦ smoothedMax w C (smoothedMax w (R₀ u) (R_a u - a) + d)) := by
  obtain ⟨μ, hμ, hμm, -, hμ0, hμv, -⟩ := exists_contDiff_antitone_cutoff hu (sub_nonneg.2 hR)
  have hR₀ : ContDiff ℝ ∞ fun u ↦ R_T - μ u := contDiff_const.sub hμ
  have hR₀m : Monotone fun u ↦ R_T - μ u := fun u v huv ↦ sub_le_sub_left (hμm huv) R_T
  have hRp : ContDiff ℝ ∞ fun u ↦ smoothedMax w (R_T - μ u) (R_a u - a) :=
    (contDiff_smoothedMax w).comp (hR₀.prodMk (hRa.sub contDiff_const))
  have hRpm : Monotone fun u ↦ smoothedMax w (R_T - μ u) (R_a u - a) := fun u v huv ↦
    smoothedMax_le_smoothedMax (hR₀m huv) (sub_le_sub_right (hRam huv) a)
  refine ⟨fun u ↦ R_T - μ u, hR₀, hR₀m, fun u hu ↦ by simp [hμv u hu],
    fun u hu ↦ by simp [hμ0 u hu], hRp, hRpm, fun u hu ↦ smoothedMax_eq_left hw ?_,
    (contDiff_smoothedMax w).comp (contDiff_const.prodMk (hRp.add contDiff_const)),
    fun u v huv ↦ smoothedMax_le_smoothedMax le_rfl (add_le_add_left (hRpm huv) d)⟩
  -- `R₀ ≥ R_q` everywhere: it is `R_q` at `min u u_V` and nondecreasing.
  have hq : R_q ≤ R_T - μ u := by
    have := hR₀m (min_le_left u u_V)
    simp only [hμv _ (min_le_right u u_V), sub_sub_cancel] at this
    exact this
  linarith [hRaq u hu]

end SymplecticGeometry

end
