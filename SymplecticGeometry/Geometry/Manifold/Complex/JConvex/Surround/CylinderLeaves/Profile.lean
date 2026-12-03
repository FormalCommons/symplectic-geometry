/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import SymplecticGeometry.Analysis.Calculus.Deriv.EventuallyConst
import SymplecticGeometry.Analysis.Calculus.Deriv.MeanValue
import SymplecticGeometry.Analysis.Calculus.IteratedDeriv.Defs
public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax.Basic
import SymplecticGeometry.Analysis.SpecialFunctions.SmoothTransition.Basic
import SymplecticGeometry.Order.Monotone.Basic
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# The profiles and radii of the cylinder leaves

Steps of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle/Basic.lean`): the smooth functions
of one real variable from which the cylinder leaves are built. Two of them, `Q` and `S`, have slopes
that rise monotonically between constant values and come from the ramp `Real.concaveTruncationRamp`.
The radius `R₀`, a smooth nondecreasing step between two constants, comes from Tau Ceti's
`TauCeti.exists_contDiff_antitone_cutoff`; the radii `R_p` and `R_s` are smoothed maxima built from
it. The radius `c` of the leaves and the nonincreasing shift `V` of the curve are built from the
same cutoff.

* `SymplecticGeometry.exists_cylinderLeafProfile`: for `0 < R_q`, `3 R_q ≤ C_L + δ`, `0 < δ` and
  `1 / 2 ≤ M₀`, a smooth `Q` that vanishes on `(-∞, R_q]`, whose slope is monotone, `0` on
  `(-∞, R_q]`, `1 / 2` on `[3 R_q, C_L + δ]` and `M₀` on `[C_L + 2 δ, ∞)`, with
  `Q'' ≤ 1 / (2 R_q)` up to `C_L + δ`, `Q x ≤ (x - R_q) ^ 2 / (4 R_q)` up to `C_L + δ`, and
  `(x - 3 R_q) / 2 ≤ Q x` and `0 ≤ Q x` everywhere. It is the sum of two ramps, one of slope
  `1 / 2` on `[R_q, 3 R_q]` and one of slope `M₀ - 1 / 2` on `[C_L + δ, C_L + 2 δ]`.
* `SymplecticGeometry.exists_cylinderSlopeStep`: for `0 < δ` and `s₀ ≤ M₀`, a smooth,
  nondecreasing and nonnegative `S` that vanishes on `(-∞, 0]`, whose slope is monotone with values
  in `[0, M₀ - s₀]`, `0` on `(-∞, 0]` and `M₀ - s₀` on `[δ / 5, ∞)`.
* `SymplecticGeometry.exists_cylinderBendRadius`: for `R_q ≤ R_T` and `u_V < u_T`, a smooth
  nondecreasing `R₀` with values in `[R_q, R_T]` that is `R_q` on `(-∞, u_V]` and `R_T` on
  `[u_T, ∞)`.
* `SymplecticGeometry.exists_cylinderRadius_shift`: for `x₁ < x₂`, `x₁ ≤ x₃ < x₄`, `x₂ < x₅`,
  `0 ≤ h`, `2 h < B ≤ A`, a smooth radius `c` with negative slope, at least `A` on `(-∞, x₁]`,
  at most `B` on `[x₂, ∞)` and positive on `(-∞, x₅]`, and a smooth nonincreasing shift `V` with
  values in `[0, h]`, `h` on `(-∞, x₃]` and `0` on `[x₄, ∞)`, with `|V'| ≤ -c' / 2`. The radius is
  `c u = μ u + 2 V u + k - ε u` for a cutoff `μ` from `A - B` to `0` on `[x₁, x₂]` and constants
  `k` and `ε > 0`: the term `2 V` makes `c` fall wherever `V` does, twice as fast.
* `SymplecticGeometry.smoothedMax_sub_eqOn_Iic`: for `R₀ ≥ R_q`, a height `R_a ≤ R_q` on
  `(-∞, u_T]` and `0 < w ≤ a`, the radius `R_p u = smoothedMax w (R₀ u) (R_a u - a)` is `R₀` on
  `(-∞, u_T]`. That `R_p` and `R_s u = smoothedMax w C (R_p u + d)` are smooth and nondecreasing
  when `R₀` and `R_a` are is `ContDiff.smoothedMax` and `Monotone.smoothedMax`.

The profile of the leaf of height `u` is `P_u R = P (R - R_p u) + S (R - R_s u)`, with `P` the
bend profile `SymplecticGeometry.exists_bendProfile`.

* `SymplecticGeometry.cylinderProfile`: the profile `(u, R) ↦ P_u R`, with
  `SymplecticGeometry.cylinderProfile_def`.
* `SymplecticGeometry.contDiff_cylinderProfile`: `P_u` is smooth in `(u, R)`.
* `SymplecticGeometry.antitone_cylinderProfile`, `SymplecticGeometry.monotone_cylinderProfile`:
  `P_u` is nonincreasing in `u` and nondecreasing in `R`, so `∂P_u/∂u ≤ 0` and `∂P_u/∂R ≥ 0`.
* `SymplecticGeometry.differentiableAt_cylinderProfile`: `P_u R` is differentiable in `u`.
* `SymplecticGeometry.cylinderProfile_eq_of_le`: below `R_s u`, `P_u R = P (R - R_p u)`, as `S`
  vanishes on `(-∞, 0]`; `SymplecticGeometry.cylinderProfile_eventuallyEq_of_lt`: the same near
  each `R < R_s u`, as derivatives of `P_u` need.
* `SymplecticGeometry.deriv_cylinderProfile_of_lt`,
  `SymplecticGeometry.iteratedDeriv_two_cylinderProfile_of_lt`: hence below `R_s u`, the first
  and second `R`-derivatives of `P_u` are those of `P` at `R - R_p u`.
* `SymplecticGeometry.cylinderProfile_le_of_le_add`: up to `R_p u + a`, and below `R_s u`, `P_u`
  is at most `P a`.
* `SymplecticGeometry.cylinderProfile_nonneg_of_le`: below `R_s u`, `P_u` is nonnegative when `P`
  is.
* `SymplecticGeometry.cylinderProfile_eq_zero_of_le`: when `P` vanishes on `(-∞, 0]`,
  `P_u R = 0` for `R ≤ R_p u` and `R ≤ R_s u`.
* `SymplecticGeometry.cylinderProfile_le_mul_sub`: when `P` also has slope at most `s`,
  `P_u R ≤ s (R - R_p u)` for `R_p u ≤ R ≤ R_s u`, by the mean value theorem
  `image_sub_le_mul_sub_of_deriv_le`.
* `SymplecticGeometry.cylinderProfile_le_of_le`: hence `P_u R ≤ Q R` up to a radius `R_x` with
  `s (R_x - R_p u) ≤ (R_x - 3 R_q) / 2`, when `(x - 3 R_q) / 2 ≤ Q x`, `0 ≤ Q x` and `1 / 2 ≤ s`:
  the difference of the two sides grows with `R`.
* `SymplecticGeometry.differentiable_cylinderProfile`, `SymplecticGeometry.cylinderProfile_nonneg`:
  `P_u` is differentiable in `R`, and nonnegative, when `P` and `S` are.
* `SymplecticGeometry.contDiff_cylinderProfile_right`: `P_u` is `C^n` in `R` when `P` and `S`
  are.
* `SymplecticGeometry.monotoneOn_cylinderProfile_sub`: `P_u - g` is monotone on a convex set
  where the slope of `g` is at most that of `P_u` (`monotoneOn_sub_of_deriv_le`).
* `SymplecticGeometry.deriv_le_deriv_cylinderProfile`: past `R_p u + a`, the slope of `P_u` is at
  least that of `Q`, as `S` reaches its full slope before `C_L + δ`.
* `SymplecticGeometry.sub_le_cylinderProfile`: `P_u ≥ Q - ε` everywhere, for
  `ε ≥ a ^ 2 / (4 R_q)`: up to `R_q + a` as `Q ≤ ε` there, and beyond by the slope comparison.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.5 and §4.6.
-/

public section

namespace SymplecticGeometry

open Set Filter Topology
open scoped ContDiff

/-- For `0 < R_q`, `3 R_q ≤ C_L + δ`, `0 < δ` and `1 / 2 ≤ M₀` there is a smooth function `Q`
that vanishes on `(-∞, R_q]`, whose slope is monotone, `0` on `(-∞, R_q]`, `1 / 2` on
`[3 R_q, C_L + δ]` and `M₀` on `[C_L + 2 δ, ∞)`, whose second derivative is at most `1 / (2 R_q)`
on `(-∞, C_L + δ]`, with `Q x ≤ (x - R_q) ^ 2 / (4 R_q)` for `x ≤ C_L + δ`, and with
`(x - 3 R_q) / 2 ≤ Q x` and `0 ≤ Q x` for every `x`. -/
theorem exists_cylinderLeafProfile {δ R_q C_L M₀ : ℝ} (hR : 0 < R_q) (hRC : 3 * R_q ≤ C_L + δ)
    (hδ : 0 < δ) (hM : 1 / 2 ≤ M₀) :
    ∃ Q : ℝ → ℝ, ContDiff ℝ ∞ Q ∧ EqOn Q (fun _ ↦ 0) (Iic R_q) ∧ Monotone (deriv Q) ∧
      EqOn (deriv Q) (fun _ ↦ 0) (Iic R_q) ∧
      EqOn (deriv Q) (fun _ ↦ 1 / 2) (Icc (3 * R_q) (C_L + δ)) ∧
      EqOn (deriv Q) (fun _ ↦ M₀) (Ici (C_L + 2 * δ)) ∧
      (∀ x ≤ C_L + δ, deriv (deriv Q) x ≤ 1 / (2 * R_q)) ∧
      (∀ x ≤ C_L + δ, Q x ≤ (x - R_q) ^ 2 / (4 * R_q)) ∧
      (∀ x, (x - 3 * R_q) / 2 ≤ Q x) ∧ ∀ x, 0 ≤ Q x := by
  have hRq : R_q < 3 * R_q := by linarith
  have hCL : C_L + δ < C_L + 2 * δ := by linarith
  have hs : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hM' : (0 : ℝ) ≤ M₀ - 1 / 2 := by linarith
  set f := Real.concaveTruncationRamp R_q (3 * R_q) (1 / 2)
  set g := Real.concaveTruncationRamp (C_L + δ) (C_L + 2 * δ) (M₀ - 1 / 2)
  have hf : ContDiff ℝ ∞ f := Real.contDiff_concaveTruncationRamp _ _ _
  have hg : ContDiff ℝ ∞ g := Real.contDiff_concaveTruncationRamp _ _ _
  have hf0 : EqOn f (fun _ ↦ 0) (Iic R_q) := fun x hx ↦
    Real.concaveTruncationRamp_of_le_left hRq.le hx
  have hg0 : EqOn g (fun _ ↦ 0) (Iic (C_L + δ)) := fun x hx ↦
    Real.concaveTruncationRamp_of_le_left hCL.le hx
  have hfm : Monotone (deriv f) := Real.monotone_deriv_concaveTruncationRamp hRq.le hs
  have hgm : Monotone (deriv g) := Real.monotone_deriv_concaveTruncationRamp hCL.le hM'
  have hf' : EqOn (deriv f) (fun _ ↦ 0) (Iic R_q) := fun x hx ↦
    Real.deriv_concaveTruncationRamp_of_le_left hRq.le hx
  have hg' : EqOn (deriv g) (fun _ ↦ 0) (Iic (C_L + δ)) := fun x hx ↦
    Real.deriv_concaveTruncationRamp_of_le_left hCL.le hx
  have hfb : EqOn (deriv f) (fun _ ↦ 1 / 2) (Ici (3 * R_q)) := fun x hx ↦
    Real.deriv_concaveTruncationRamp_of_right_le hRq hx
  have hgb : EqOn (deriv g) (fun _ ↦ M₀ - 1 / 2) (Ici (C_L + 2 * δ)) := fun x hx ↦
    Real.deriv_concaveTruncationRamp_of_right_le hCL hx
  have hgI (x : ℝ) : deriv g x ∈ Icc 0 (M₀ - 1 / 2) :=
    Real.deriv_concaveTruncationRamp_mem_Icc hM' _ _ x
  have hf'' (x : ℝ) : deriv (deriv f) x ≤ 2 * (1 / 2) / (3 * R_q - R_q) :=
    Real.deriv_deriv_concaveTruncationRamp_le hRq.le hs x
  have hfnn (x : ℝ) : 0 ≤ f x := Real.concaveTruncationRamp_nonneg hRq.le hs x
  have hgnn (x : ℝ) : 0 ≤ g x := Real.concaveTruncationRamp_nonneg hCL.le hM' x
  have hfle (x : ℝ) : f x ≤ 1 / 2 * (x - R_q) ^ 2 / (3 * R_q - R_q) :=
    Real.concaveTruncationRamp_le_mul_sub_sq_div hRq.le hs x
  have hfge (x : ℝ) : 1 / 2 * (x - 3 * R_q) ≤ f x := Real.mul_sub_le_concaveTruncationRamp hRq hs x
  have hg'' := eqOn_deriv_zero_Iic_of_le hg' fun x ↦ (hgI x).1
  have hf1 : Differentiable ℝ f := Real.differentiable_concaveTruncationRamp _ _ _
  have hg1 : Differentiable ℝ g := Real.differentiable_concaveTruncationRamp _ _ _
  have hd : deriv (fun x ↦ f x + g x) = fun x ↦ deriv f x + deriv g x :=
    funext fun x ↦ deriv_add (hf1 x) (hg1 x)
  have hdd : ∀ x, deriv (deriv (fun x ↦ f x + g x)) x = deriv (deriv f) x + deriv (deriv g) x :=
    fun x ↦ by
      rw [hd]
      exact deriv_add ((hf.of_le (by simp)).differentiable_deriv_two x)
        ((hg.of_le (by simp)).differentiable_deriv_two x)
  refine ⟨fun x ↦ f x + g x, hf.add hg, fun x hx ↦ ?_, ?_, fun x hx ↦ ?_, fun x hx ↦ ?_,
    fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · simp [hf0 hx, hg0 (show x ≤ C_L + δ by linarith [mem_Iic.1 hx])]
  · rw [hd]
    exact hfm.add hgm
  · simp [hd, hf' hx, hg' (show x ≤ C_L + δ by linarith [mem_Iic.1 hx])]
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

/-- For `0 < δ` and `s₀ ≤ M₀` there is a smooth, nondecreasing and nonnegative function `S` that
vanishes on `(-∞, 0]`, whose slope is monotone with values in `[0, M₀ - s₀]`, `0` on `(-∞, 0]`
and `M₀ - s₀` on `[δ / 5, ∞)`. It is the ramp `Real.concaveTruncationRamp 0 (δ / 5) (M₀ - s₀)`. -/
theorem exists_cylinderSlopeStep {δ M₀ s₀ : ℝ} (hδ : 0 < δ) (hs : s₀ ≤ M₀) :
    ∃ S : ℝ → ℝ, ContDiff ℝ ∞ S ∧ EqOn S (fun _ ↦ 0) (Iic 0) ∧ Monotone (deriv S) ∧
      EqOn (deriv S) (fun _ ↦ 0) (Iic 0) ∧ EqOn (deriv S) (fun _ ↦ M₀ - s₀) (Ici (δ / 5)) ∧
      (∀ x, deriv S x ∈ Icc 0 (M₀ - s₀)) ∧ Monotone S ∧ ∀ x, 0 ≤ S x := by
  have hδ5 : (0 : ℝ) < δ / 5 := by positivity
  have hs' : 0 ≤ M₀ - s₀ := sub_nonneg.2 hs
  have hSI (x : ℝ) := Real.deriv_concaveTruncationRamp_mem_Icc hs' 0 (δ / 5) x
  exact ⟨Real.concaveTruncationRamp 0 (δ / 5) (M₀ - s₀), Real.contDiff_concaveTruncationRamp _ _ _,
    fun x hx ↦ Real.concaveTruncationRamp_of_le_left hδ5.le hx,
    Real.monotone_deriv_concaveTruncationRamp hδ5.le hs',
    fun x hx ↦ Real.deriv_concaveTruncationRamp_of_le_left hδ5.le hx,
    fun x hx ↦ Real.deriv_concaveTruncationRamp_of_right_le hδ5 hx, hSI,
    monotone_of_deriv_nonneg (Real.differentiable_concaveTruncationRamp _ _ _) fun x ↦ (hSI x).1,
    Real.concaveTruncationRamp_nonneg hδ5.le hs'⟩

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

open TauCeti in
/-- For `x₁ < x₂`, `x₁ ≤ x₃ < x₄`, `x₂ < x₅`, `0 ≤ h` and `2 h < B ≤ A` there are smooth functions
`c` and `V` such that `c` has negative derivative everywhere, `A ≤ c` on `(-∞, x₁]`, `c ≤ B` on
`[x₂, ∞)` and `0 < c` on `(-∞, x₅]`, while `V` is nonincreasing with values in `[0, h]`, `h` on
`(-∞, x₃]` and `0` on `[x₄, ∞)`, with `|V'| ≤ -c' / 2` everywhere. -/
theorem exists_cylinderRadius_shift {x₁ x₂ x₃ x₄ x₅ h A B : ℝ} (h₁₂ : x₁ < x₂) (h₁₃ : x₁ ≤ x₃)
    (h₃₄ : x₃ < x₄) (h₂₅ : x₂ < x₅) (hh : 0 ≤ h) (hhB : 2 * h < B) (hBA : B ≤ A) :
    ∃ c V : ℝ → ℝ, ContDiff ℝ ∞ c ∧ ContDiff ℝ ∞ V ∧ (∀ u, deriv c u < 0) ∧
      (∀ u ≤ x₁, A ≤ c u) ∧ (∀ u, x₂ ≤ u → c u ≤ B) ∧ (∀ u ≤ x₅, 0 < c u) ∧
      Antitone V ∧ (∀ u, V u ∈ Icc 0 h) ∧ (∀ u ≤ x₃, V u = h) ∧ (∀ u, x₄ ≤ u → V u = 0) ∧
      ∀ u, |deriv V u| ≤ -deriv c u / 2 := by
  obtain ⟨μ, hμ, hμm, hμnn, hμ0, hμv, -⟩ := exists_contDiff_antitone_cutoff h₁₂ (sub_nonneg.2 hBA)
  obtain ⟨V, hV, hVm, hVnn, hV0, hVv, -⟩ := exists_contDiff_antitone_cutoff h₃₄ hh
  -- The slope `ε` is small enough that `c` stays positive up to `x₅`.
  set ε := (B - 2 * h) / (2 * (x₅ - x₂)) with hε
  have hε0 : 0 < ε := div_pos (by linarith) (by linarith)
  have hεx : ε * (x₅ - x₂) = (B - 2 * h) / 2 := by
    rw [hε]
    field_simp [(sub_pos.2 h₂₅).ne']
  set k := B - 2 * h + ε * x₂
  have hd u :
      HasDerivAt (fun u ↦ μ u + 2 * V u + (k - ε * u)) (deriv μ u + 2 * deriv V u - ε) u := by
    have := (((hμ.differentiable (by simp)) u).hasDerivAt.add
      (((hV.differentiable (by simp)) u).hasDerivAt.const_mul 2)).add
      (((hasDerivAt_id' u).const_mul ε).const_sub k)
    exact this.congr_deriv (by ring)
  have hμd u : deriv μ u ≤ 0 := hμm.deriv_nonpos
  have hVd u : deriv V u ≤ 0 := hVm.deriv_nonpos
  -- `V` is at most its value `h` at `min u x₃`, since it is antitone.
  have hVle u : V u ≤ h := by linarith [hVm (min_le_left u x₃), hVv _ (min_le_right u x₃)]
  refine ⟨fun u ↦ μ u + 2 * V u + (k - ε * u), V,
    (hμ.add (contDiff_const.mul hV)).add (contDiff_const.sub (contDiff_const.mul contDiff_id)),
    hV, fun u ↦ ?_, fun u hu ↦ ?_, fun u hu ↦ ?_, fun u hu ↦ ?_, hVm, fun u ↦ ⟨hVnn u, hVle u⟩, hVv,
    hV0, fun u ↦ ?_⟩
  · rw [(hd u).deriv]
    linarith [hμd u, hVd u]
  · simp only [hμv u hu, hVv u (hu.trans h₁₃)]
    linarith [mul_le_mul_of_nonneg_left (hu.trans h₁₂.le) hε0.le]
  · simp only [hμ0 u hu]
    linarith [hVle u, mul_le_mul_of_nonneg_left hu hε0.le]
  · linarith [hμnn u, hVnn u, mul_le_mul_of_nonneg_left hu hε0.le]
  · rw [(hd u).deriv, abs_of_nonpos (hVd u)]
    linarith [hμd u]

/-- If `R_q ≤ R₀` everywhere and `R_a ≤ R_q` on `(-∞, u_T]`, then for `0 < w ≤ a` the smoothed
maximum `u ↦ smoothedMax w (R₀ u) (R_a u - a)` is equal to `R₀` on `(-∞, u_T]`. -/
theorem smoothedMax_sub_eqOn_Iic {R₀ R_a : ℝ → ℝ} {R_q u_T w a : ℝ} (hw : 0 < w) (hwa : w ≤ a)
    (hR₀ : ∀ u, R_q ≤ R₀ u) (hRa : ∀ u ≤ u_T, R_a u ≤ R_q) :
    EqOn (fun u ↦ smoothedMax w (R₀ u) (R_a u - a)) R₀ (Iic u_T) := fun u hu ↦
  smoothedMax_eq_left hw (by linarith [hR₀ u, hRa u hu])

/-! ### The profile `P_u`

For radii `R_p u` and `R_s u`, the profile of the leaf of height `u` is
`P_u R = P (R - R_p u) + S (R - R_s u)`, with `P` the bend profile of `exists_bendProfile` and `S`
the slope step of `exists_cylinderSlopeStep`. -/

/-- The profile of the cylinder leaves: for radii `R_p u` and `R_s u`, the leaf of height `u` has
the profile `R ↦ P (R - R_p u) + S (R - R_s u)`. -/
def cylinderProfile (P S R_p R_s : ℝ → ℝ) (u R : ℝ) : ℝ :=
  P (R - R_p u) + S (R - R_s u)

theorem cylinderProfile_def (P S R_p R_s : ℝ → ℝ) :
    cylinderProfile P S R_p R_s = fun u R ↦ P (R - R_p u) + S (R - R_s u) := (rfl)

/-- The profile `cylinderProfile P S R_p R_s` is smooth in `(u, R)` when `P`, `S`, `R_p` and `R_s`
are smooth. -/
theorem contDiff_cylinderProfile {n : WithTop ℕ∞} {P S R_p R_s : ℝ → ℝ} (hP : ContDiff ℝ n P)
    (hS : ContDiff ℝ n S) (hRp : ContDiff ℝ n R_p) (hRs : ContDiff ℝ n R_s) :
    ContDiff ℝ n fun p : ℝ × ℝ ↦ cylinderProfile P S R_p R_s p.1 p.2 := by
  rw [cylinderProfile_def]
  exact (hP.comp (contDiff_snd.sub (hRp.comp contDiff_fst))).add
    (hS.comp (contDiff_snd.sub (hRs.comp contDiff_fst)))

/-- For nondecreasing `P`, `S`, `R_p` and `R_s`, the profile `cylinderProfile P S R_p R_s · R` is
nonincreasing in `u`; so its `u`-derivative is nonpositive (`Antitone.deriv_nonpos`). -/
theorem antitone_cylinderProfile {P S R_p R_s : ℝ → ℝ} (hP : Monotone P) (hS : Monotone S)
    (hRp : Monotone R_p) (hRs : Monotone R_s) (R : ℝ) :
    Antitone fun u ↦ cylinderProfile P S R_p R_s u R := by
  rw [cylinderProfile_def]
  exact (hP.comp_antitone fun _ _ h ↦ sub_le_sub_left (hRp h) R).add
    (hS.comp_antitone fun _ _ h ↦ sub_le_sub_left (hRs h) R)

/-- If `R_p` and `R_s` are differentiable at `u`, and `P` and `S` at `R - R_p u` and
`R - R_s u`, then the profile `cylinderProfile P S R_p R_s · R` is differentiable at `u`. -/
theorem differentiableAt_cylinderProfile {P S R_p R_s : ℝ → ℝ} {R u : ℝ}
    (hP : DifferentiableAt ℝ P (R - R_p u)) (hS : DifferentiableAt ℝ S (R - R_s u))
    (hRp : DifferentiableAt ℝ R_p u) (hRs : DifferentiableAt ℝ R_s u) :
    DifferentiableAt ℝ (fun u ↦ cylinderProfile P S R_p R_s u R) u := by
  rw [cylinderProfile_def]
  exact (hP.comp u ((differentiableAt_const R).sub hRp)).add
    (hS.comp u ((differentiableAt_const R).sub hRs))

/-- For nondecreasing `P` and `S`, the profile `cylinderProfile P S R_p R_s u` is nondecreasing in
`R`; so its `R`-derivative is nonnegative (`Monotone.deriv_nonneg`). -/
theorem monotone_cylinderProfile {P S R_p R_s : ℝ → ℝ} (hP : Monotone P) (hS : Monotone S)
    (u : ℝ) : Monotone (cylinderProfile P S R_p R_s u) := by
  rw [cylinderProfile_def]
  exact (hP.comp fun _ _ h ↦ sub_le_sub_right h (R_p u)).add
    (hS.comp fun _ _ h ↦ sub_le_sub_right h (R_s u))

/-- Where `S` vanishes on `(-∞, 0]`, the profile `cylinderProfile P S R_p R_s u` is
`R ↦ P (R - R_p u)` for `R ≤ R_s u`. -/
theorem cylinderProfile_eq_of_le {P S R_p R_s : ℝ → ℝ} {u R : ℝ} (hS : EqOn S 0 (Iic 0))
    (hRs : R ≤ R_s u) : cylinderProfile P S R_p R_s u R = P (R - R_p u) := by
  simp only [cylinderProfile_def]
  rw [hS (mem_Iic.2 (by linarith)), Pi.zero_apply, add_zero]

/-- Where `S` vanishes on `(-∞, 0]`, the profile `cylinderProfile P S R_p R_s u` agrees with
`R' ↦ P (R' - R_p u)` near each `R < R_s u`. -/
theorem cylinderProfile_eventuallyEq_of_lt {P S R_p R_s : ℝ → ℝ} {u R : ℝ}
    (hS : EqOn S 0 (Iic 0)) (hRs : R < R_s u) :
    cylinderProfile P S R_p R_s u =ᶠ[𝓝 R] fun R' ↦ P (R' - R_p u) := by
  filter_upwards [Iio_mem_nhds hRs] with R' hR'
  exact cylinderProfile_eq_of_le hS (mem_Iio.1 hR').le

/-- Where `S` vanishes on `(-∞, 0]`, the `R`-derivative of the profile
`cylinderProfile P S R_p R_s u` at `R < R_s u` is `P' (R - R_p u)`. -/
theorem deriv_cylinderProfile_of_lt {P S R_p R_s : ℝ → ℝ} {u R : ℝ} (hS : EqOn S 0 (Iic 0))
    (hRs : R < R_s u) : deriv (cylinderProfile P S R_p R_s u) R = deriv P (R - R_p u) := by
  rw [(cylinderProfile_eventuallyEq_of_lt hS hRs).deriv_eq, deriv_comp_sub_const]

/-- Where `S` vanishes on `(-∞, 0]`, the second `R`-derivative of the profile
`cylinderProfile P S R_p R_s u` at `R < R_s u` is `P'' (R - R_p u)`. -/
theorem iteratedDeriv_two_cylinderProfile_of_lt {P S R_p R_s : ℝ → ℝ} {u R : ℝ}
    (hS : EqOn S 0 (Iic 0)) (hRs : R < R_s u) :
    iteratedDeriv 2 (cylinderProfile P S R_p R_s u) R = deriv (deriv P) (R - R_p u) := by
  rw [(cylinderProfile_eventuallyEq_of_lt hS hRs).iteratedDeriv_eq, iteratedDeriv_comp_sub_const,
    iteratedDeriv_two]

/-- For `P` nondecreasing and `S` vanishing on `(-∞, 0]`, the profile
`cylinderProfile P S R_p R_s u R` is at most `P a` when `R ≤ R_p u + a` and `R ≤ R_s u`. -/
theorem cylinderProfile_le_of_le_add {P S R_p R_s : ℝ → ℝ} {a u R : ℝ} (hP : Monotone P)
    (hS : EqOn S 0 (Iic 0)) (hR : R ≤ R_p u + a) (hRs : R ≤ R_s u) :
    cylinderProfile P S R_p R_s u R ≤ P a := by
  rw [cylinderProfile_eq_of_le hS hRs]
  exact hP (by linarith)

/-- For `P` nonnegative and `S` vanishing on `(-∞, 0]`, the profile
`cylinderProfile P S R_p R_s u R` is nonnegative when `R ≤ R_s u`. -/
theorem cylinderProfile_nonneg_of_le {P S R_p R_s : ℝ → ℝ} {u R : ℝ} (hP : ∀ x, 0 ≤ P x)
    (hS : EqOn S 0 (Iic 0)) (hRs : R ≤ R_s u) : 0 ≤ cylinderProfile P S R_p R_s u R := by
  rw [cylinderProfile_eq_of_le hS hRs]
  exact hP _

/-- Where `P` and `S` vanish on `(-∞, 0]`, the profile `cylinderProfile P S R_p R_s u R` vanishes
for `R ≤ R_p u` and `R ≤ R_s u`. -/
theorem cylinderProfile_eq_zero_of_le {P S R_p R_s : ℝ → ℝ} {u R : ℝ} (hP0 : EqOn P 0 (Iic 0))
    (hS : EqOn S 0 (Iic 0)) (hR : R ≤ R_p u) (hRs : R ≤ R_s u) :
    cylinderProfile P S R_p R_s u R = 0 := by
  rw [cylinderProfile_eq_of_le hS hRs, hP0 (mem_Iic.2 (by linarith)), Pi.zero_apply]

/-- If `P` is differentiable, vanishes on `(-∞, 0]` and has slope at most `s`, and `S` vanishes on
`(-∞, 0]`, then for `R_p u ≤ R ≤ R_s u` the profile `cylinderProfile P S R_p R_s u R` is at most
`s (R - R_p u)`. -/
theorem cylinderProfile_le_mul_sub {P S R_p R_s : ℝ → ℝ} {s u R : ℝ} (hP : Differentiable ℝ P)
    (hP0 : EqOn P 0 (Iic 0)) (hP' : ∀ x, deriv P x ≤ s) (hS : EqOn S 0 (Iic 0)) (hR : R_p u ≤ R)
    (hRs : R ≤ R_s u) : cylinderProfile P S R_p R_s u R ≤ s * (R - R_p u) := by
  have h := image_sub_le_mul_sub_of_deriv_le hP hP' (show (0 : ℝ) ≤ R - R_p u by linarith)
  rw [hP0 (mem_Iic.2 le_rfl), Pi.zero_apply, sub_zero, sub_zero] at h
  rw [cylinderProfile_eq_of_le hS hRs]
  exact h

/-- **The profile below `Q`.** Let `P` be differentiable, vanish on `(-∞, 0]` and have slope at
most `s ≥ 1 / 2`, let `S` vanish on `(-∞, 0]`, and let `Q` be nonnegative with
`(x - 3 R_q) / 2 ≤ Q x`. If `s (R_x - R_p u) ≤ (R_x - 3 R_q) / 2`, then
`cylinderProfile P S R_p R_s u R ≤ Q R` for `R ≤ R_x` and `R ≤ R_s u`. -/
theorem cylinderProfile_le_of_le {P S Q R_p R_s : ℝ → ℝ} {s R_q R_x u R : ℝ}
    (hP : Differentiable ℝ P)
    (hP0 : EqOn P 0 (Iic 0)) (hP' : ∀ x, deriv P x ≤ s) (hs : 1 / 2 ≤ s) (hS : EqOn S 0 (Iic 0))
    (hQ : ∀ x, (x - 3 * R_q) / 2 ≤ Q x) (hQ0 : ∀ x, 0 ≤ Q x)
    (hx : s * (R_x - R_p u) ≤ (R_x - 3 * R_q) / 2) (hR : R ≤ R_x) (hRs : R ≤ R_s u) :
    cylinderProfile P S R_p R_s u R ≤ Q R := by
  rcases le_total R (R_p u) with h | h
  · rw [cylinderProfile_eq_zero_of_le hP0 hS h hRs]
    exact hQ0 R
  · refine (cylinderProfile_le_mul_sub hP hP0 hP' hS h hRs).trans (le_trans ?_ (hQ R))
    -- `s (R - R_p u) - (R - 3 R_q) / 2` is nondecreasing in `R`, as `s ≥ 1 / 2`.
    nlinarith [mul_nonneg (sub_nonneg.2 hs) (sub_nonneg.2 hR)]

/-- The `R`-derivative of the profile `cylinderProfile P S R_p R_s u`. -/
theorem hasDerivAt_cylinderProfile {P S R_p R_s : ℝ → ℝ} {u R : ℝ}
    (hP : DifferentiableAt ℝ P (R - R_p u)) (hS : DifferentiableAt ℝ S (R - R_s u)) :
    HasDerivAt (cylinderProfile P S R_p R_s u) (deriv P (R - R_p u) + deriv S (R - R_s u)) R := by
  rw [cylinderProfile_def]
  exact (hP.hasDerivAt.comp_sub_const R (R_p u)).add (hS.hasDerivAt.comp_sub_const R (R_s u))

/-- The profile `cylinderProfile P S R_p R_s u` is differentiable when `P` and `S` are. -/
theorem differentiable_cylinderProfile {P S R_p R_s : ℝ → ℝ} (hP : Differentiable ℝ P)
    (hS : Differentiable ℝ S) (u : ℝ) : Differentiable ℝ (cylinderProfile P S R_p R_s u) :=
  fun _ ↦ (hasDerivAt_cylinderProfile (hP _) (hS _)).differentiableAt

/-- The profile `cylinderProfile P S R_p R_s u` is `C^n` in `R` when `P` and `S` are; unlike
`contDiff_cylinderProfile`, this asks nothing of `R_p` and `R_s`. -/
@[fun_prop]
theorem contDiff_cylinderProfile_right {n : WithTop ℕ∞} {P S R_p R_s : ℝ → ℝ}
    (hP : ContDiff ℝ n P) (hS : ContDiff ℝ n S) (u : ℝ) :
    ContDiff ℝ n (cylinderProfile P S R_p R_s u) := by
  rw [cylinderProfile_def]
  fun_prop

/-- The profile `cylinderProfile P S R_p R_s` is nonnegative when `P` and `S` are. -/
theorem cylinderProfile_nonneg {P S R_p R_s : ℝ → ℝ} (hP : ∀ x, 0 ≤ P x) (hS : ∀ x, 0 ≤ S x)
    (u R : ℝ) : 0 ≤ cylinderProfile P S R_p R_s u R := by
  rw [cylinderProfile_def]
  exact add_nonneg (hP _) (hS _)

/-- The profile `cylinderProfile P S R_p R_s u` minus a curve `g` is monotone on a convex set `D`
on which `g` is continuous, and on whose interior `g` is differentiable with slope at most that
of the profile. -/
theorem monotoneOn_cylinderProfile_sub {P S g R_p R_s : ℝ → ℝ} {u : ℝ} {D : Set ℝ}
    (hP : Differentiable ℝ P) (hS : Differentiable ℝ S) (hD : Convex ℝ D)
    (hg : ContinuousOn g D) (hg' : DifferentiableOn ℝ g (interior D))
    (hdg : ∀ x ∈ interior D, deriv g x ≤ deriv (cylinderProfile P S R_p R_s u) x) :
    MonotoneOn (fun R ↦ cylinderProfile P S R_p R_s u R - g R) D :=
  have hf := differentiable_cylinderProfile (R_p := R_p) (R_s := R_s) hP hS u
  monotoneOn_sub_of_deriv_le hD hf.continuous.continuousOn hf.differentiableOn hg hg' hdg

/-- Past `R_p u + a`, the slope of the profile `cylinderProfile P S R_p R_s u` is at least that of
`Q`, when `P` has slope `s₀` on `[a, ∞)`, `S` has nonnegative slope that is `M₀ - s₀` on
`[δ / 5, ∞)`, the slope of `Q` is monotone, at most `s₀` at `C_L + δ` and `M₀` on
`[C_L + 2 δ, ∞)`, and `R_s u + δ / 5 ≤ C_L + δ`. -/
theorem deriv_le_deriv_cylinderProfile {P S Q R_p R_s : ℝ → ℝ} {a δ C_L M₀ s₀ u R : ℝ}
    (hP : Differentiable ℝ P) (hS : Differentiable ℝ S) (hP' : EqOn (deriv P) (fun _ ↦ s₀) (Ici a))
    (hS0 : ∀ x, 0 ≤ deriv S x) (hS' : EqOn (deriv S) (fun _ ↦ M₀ - s₀) (Ici (δ / 5)))
    (hQm : Monotone (deriv Q)) (hQ1 : deriv Q (C_L + δ) ≤ s₀)
    (hQM : EqOn (deriv Q) (fun _ ↦ M₀) (Ici (C_L + 2 * δ))) (hRs : R_s u + δ / 5 ≤ C_L + δ)
    (hR : R_p u + a ≤ R) :
    deriv Q R ≤ deriv (cylinderProfile P S R_p R_s u) R := by
  rw [(hasDerivAt_cylinderProfile (hP _) (hS _)).deriv, hP' (show a ≤ R - R_p u by linarith)]
  rcases le_total R (C_L + δ) with hRC | hRC
  · linarith [hQm hRC, hS0 (R - R_s u)]
  · rw [hS' (show δ / 5 ≤ R - R_s u by linarith)]
    linarith [hQm.ge_of_eqOn_Ici hQM R]

/-- If `P` and `S` are nonnegative, `Q` vanishes on `(-∞, R_q]`, `Q x ≤ (x - R_q) ^ 2 / (4 R_q)`
on `[R_q, R_q + a]` with `a ^ 2 / (4 R_q) ≤ ε`, and the slope of `Q` is at most
that of the profile `cylinderProfile P S R_p R_s u` on `[R_q + a, ∞)`, then that profile is at
least `Q - ε` everywhere. -/
theorem sub_le_cylinderProfile {P S Q R_p R_s : ℝ → ℝ} {a ε R_q u : ℝ} (hP : Differentiable ℝ P)
    (hS : Differentiable ℝ S) (hQ : Differentiable ℝ Q) (hP0 : ∀ x, 0 ≤ P x) (hS0 : ∀ x, 0 ≤ S x)
    (hRq : 0 < R_q) (haε : a ^ 2 / (4 * R_q) ≤ ε)
    (hQ0 : EqOn Q (fun _ ↦ 0) (Iic R_q))
    (hQq : ∀ x ∈ Icc R_q (R_q + a), Q x ≤ (x - R_q) ^ 2 / (4 * R_q))
    (hQ' : ∀ x, R_q + a ≤ x → deriv Q x ≤ deriv (cylinderProfile P S R_p R_s u) x) (R : ℝ) :
    Q R - ε ≤ cylinderProfile P S R_p R_s u R := by
  have hε : 0 ≤ ε := (by positivity : 0 ≤ a ^ 2 / (4 * R_q)).trans haε
  have hf0 := cylinderProfile_nonneg (R_p := R_p) (R_s := R_s) hP0 hS0 u
  -- Up to `R_q + a`, `Q` is at most `ε` and the profile is nonnegative.
  have hle : ∀ x ≤ R_q + a, Q x ≤ ε := fun x hx ↦ by
    rcases le_total x R_q with hxq | hxq
    · rw [hQ0 hxq]; exact hε
    · refine (hQq x ⟨hxq, hx⟩).trans (le_trans ?_ haε)
      gcongr
      nlinarith
  rcases le_total R (R_q + a) with hR | hR
  · linarith [hle R hR, hf0 R]
  -- Beyond `R_q + a`, the profile minus `Q` is nondecreasing.
  have hg : MonotoneOn (fun x ↦ cylinderProfile P S R_p R_s u x - Q x) (Ici (R_q + a)) :=
    monotoneOn_cylinderProfile_sub hP hS (convex_Ici _) hQ.continuous.continuousOn
      hQ.differentiableOn fun x hx ↦ hQ' x (by rw [interior_Ici] at hx; exact hx.le)
  have := hg (mem_Ici.2 le_rfl) hR hR
  linarith [hle (R_q + a) le_rfl, hf0 (R_q + a)]

end SymplecticGeometry

end
