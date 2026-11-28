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
# The profiles and radii of the cylinder leaves

Steps of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle.lean`): the smooth functions of
one real variable from which the cylinder leaves are built. Two of them, `Q` and `S`, have slopes
that rise monotonically between constant values and come from the slope ramp
`Real.exists_contDiff_eqOn_zero_Iic_deriv_deriv_le`. The radius `R₀`, a smooth nondecreasing step
between two constants, comes from Tau Ceti's `TauCeti.exists_contDiff_antitone_cutoff`; the radii
`R_p` and `R_s` are smoothed maxima built from it. The nonincreasing step `V` is Tau Ceti's lemma
itself.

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
  nondecreasing `R₀` with values in `[R_q, R_T]` that is `R_q` on `(-∞, u_V]` and `R_T` on
  `[u_T, ∞)`.
* `SymplecticGeometry.smoothedMax_sub_eqOn_Iic`: for `R₀ ≥ R_q`, a height `R_a ≤ R_q` on
  `(-∞, u_T]` and `0 < w ≤ a`, the radius `R_p u = smoothedMax w (R₀ u) (R_a u - a)` is `R₀` on
  `(-∞, u_T]`. That `R_p` and `R_s u = smoothedMax w C (R_p u + d)` are smooth and nondecreasing
  when `R₀` and `R_a` are is `ContDiff.smoothedMax` and `Monotone.smoothedMax`.

The step `V`, from a value `v ≥ 0` on `(-∞, u₀ + η]` down to `0` on `[u_V, ∞)` with slope at most
`τ` when `v < τ (u_V - (u₀ + η))`, is `TauCeti.exists_contDiff_antitone_cutoff_abs_deriv_le`,
used as it is.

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
on `(-∞, u_V]` and `R_T` on `[u_T, ∞)`, with values in `[R_q, R_T]`. -/
theorem exists_cylinderBendRadius {R_q R_T u_V u_T : ℝ} (hR : R_q ≤ R_T) (hu : u_V < u_T) :
    ∃ R₀ : ℝ → ℝ, ContDiff ℝ ∞ R₀ ∧ Monotone R₀ ∧ EqOn R₀ (fun _ ↦ R_q) (Iic u_V) ∧
      EqOn R₀ (fun _ ↦ R_T) (Ici u_T) ∧ ∀ u, R₀ u ∈ Icc R_q R_T := by
  obtain ⟨μ, hμ, hμm, hμnn, hμ0, hμv, -⟩ := exists_contDiff_antitone_cutoff hu (sub_nonneg.2 hR)
  refine ⟨fun u ↦ R_T - μ u, contDiff_const.sub hμ, fun u v huv ↦ sub_le_sub_left (hμm huv) R_T,
    fun u hu ↦ by simp [hμv u hu], fun u hu ↦ by simp [hμ0 u hu], fun u ↦ ⟨?_, ?_⟩⟩
  · -- `μ` is at most its value `R_T - R_q` at `min u u_V`, since it is antitone.
    linarith [hμm (min_le_left u u_V), hμv _ (min_le_right u u_V)]
  · linarith [hμnn u]

/-- If `R_q ≤ R₀` everywhere and `R_a ≤ R_q` on `(-∞, u_T]`, then for `0 < w ≤ a` the smoothed
maximum `u ↦ smoothedMax w (R₀ u) (R_a u - a)` is equal to `R₀` on `(-∞, u_T]`. -/
theorem smoothedMax_sub_eqOn_Iic {R₀ R_a : ℝ → ℝ} {R_q u_T w a : ℝ} (hw : 0 < w) (hwa : w ≤ a)
    (hR₀ : ∀ u, R_q ≤ R₀ u) (hRa : ∀ u ≤ u_T, R_a u ≤ R_q) :
    EqOn (fun u ↦ smoothedMax w (R₀ u) (R_a u - a)) R₀ (Iic u_T) := fun u hu ↦
  smoothedMax_eq_left hw (by linarith [hR₀ u, hRa u hu])

end SymplecticGeometry

end
