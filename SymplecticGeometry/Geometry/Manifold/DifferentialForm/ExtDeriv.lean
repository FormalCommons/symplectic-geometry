/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.DifferentialForm.Opens.ModelSpace
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import TauCeti.Geometry.Manifold.DifferentialForm.Support
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Opens

/-!
# The exterior derivative of functions, and in a chart

Facts about the exterior derivative `df` of the `0`-form of a function `f` that Tau Ceti does
not state, and the coordinate formula for the exterior derivative of a form.

At a point where `f` and `g` are differentiable, `d(f + g) = df + dg` and `d(f - g) = df - dg`
(`TauCeti.mextDeriv_ofFunction_add_apply`, `TauCeti.mextDeriv_ofFunction_sub_apply`). So for
differentiable functions `d(f - g) = df - dg` (`TauCeti.mextDeriv_ofFunction_sub`), as Tau
Ceti's `TauCeti.mextDeriv_ofFunction_add` says for sums; the pointwise proofs are those of
`TauCeti.mextDeriv_ofFunction_add`, at one point. Negating a function negates its
exterior derivative (`TauCeti.mextDeriv_ofFunction_neg`, `TauCeti.mextDeriv_ofFunction_fun_neg`),
by Tau Ceti's `TauCeti.mextDeriv_neg` and `TauCeti.RoughForm.ofFunction_neg`
(`DifferentialForm/Basic.lean`). As for Mathlib's
`fderiv_fun_neg` and `fderiv_neg`, the form for `fun x ↦ -f x` is a simp lemma and the form for
`-f` is not.

For forms of any degree, `dφ` vanishes at a point near which `φ` vanishes
(`TauCeti.mextDeriv_apply_eq_zero_of_eventuallyEq_zero`), by Tau Ceti's
`TauCeti.mextDeriv_congr_of_eventuallyEq` and `TauCeti.mextDeriv_zero`.

For forms of any degree, `d(φ - η) = dφ - dη` at a point where the coordinate expressions of `φ`
and `η` in the chart there are differentiable (`TauCeti.mextDeriv_sub`): Tau Ceti's
`TauCeti.mextDerivWithin_sub` on the whole space, as Tau Ceti's `TauCeti.mextDeriv_add` follows
from `TauCeti.mextDerivWithin_add`.

On a real normed space `E`, regarded as a manifold with the model `𝓘(ℝ, E)`, `df` at `x` takes
on a single vector `v 0` the value of the Fréchet derivative, `fderiv ℝ f x (v 0)`
(`TauCeti.mextDeriv_ofFunction_modelSpace_apply`). It is Tau Ceti's
`TauCeti.mextDeriv_ofFunction_apply` together with `TauCeti.mvfderiv_eq_fderiv_apply`, stated
for every `v : Fin 1 → E` rather than for `![v]`.

In the chart at `x`, `dφ` at `x` on `V₀, …, Vₖ` is the alternating sum of the derivatives of the
coordinate expression of `φ` in the directions `Vₚ`, evaluated on the other vectors
(`TauCeti.mextDeriv_apply_eq_sum_fderivWithin`): Tau Ceti's `TauCeti.mextDeriv_def` followed by
Mathlib's `extDerivWithin_apply`.

If a form `φ` with values in any normed space vanishes at `x` and its coordinate expression in the
chart at `x` has derivative `0` there, then `d(χ • φ)` vanishes at `x` for every function `χ`
differentiable at `x` (`TauCeti.mextDeriv_fun_smul_apply_eq_zero`). Tau Ceti's Leibniz rule
`TauCeti.mextDeriv_fun_smul` is stated for real-valued forms only; here the chart expression of
`χ • φ` is a product by Tau Ceti's `TauCeti.RoughForm.inChartAt_fun_smul`, whose derivative at
the chart point is `0` by the product rule `HasFDerivWithinAt.smul`.

On an open set `s`, the exterior derivative of a `C^(n+1)` section is a `C^n` section
(`TauCeti.contMDiffOn_mextDeriv_of_isOpen`), and the exterior derivative of `dφ` vanishes at
every point of `s` when `φ` is a `C²` section on `s` (`TauCeti.mextDeriv_mextDeriv_of_isOpen`).
These are Tau Ceti's `TauCeti.contMDiffOn_mextDerivWithin` and
`TauCeti.mextDerivWithin_mextDerivWithin`, read through `TauCeti.mextDerivWithin_of_isOpen`.

A form `b` with `db = θ` on an open set `W₂` can be made zero on an open set `O'` where `θ`
vanishes, if on `W₂ ∩ O'` it is the derivative of a form `c` smooth on `W₂`: the form that is
`b - dc` on `W₂` and `0` on `O'` is smooth on `W₂ ∪ O'` with derivative `θ` there
(`TauCeti.RoughForm.exists_eq_sub_mextDeriv_and_eq_zero`). It is the indicator of `O'ᶜ` applied
to `b - dc`, and `d(b - dc) = θ` on `W₂` by `TauCeti.mextDeriv_sub` and
`TauCeti.mextDeriv_mextDeriv_of_isOpen`.

On an open subset `U` of a normed space `E`, with the model `𝓘(ℝ, E)`, the exterior derivative of
a form `ω` differentiable at `b`, at `b` on `v₀, …, vₖ ∈ E`, is the alternating sum of the
derivatives at `b`, in the directions `vᵢ`, of the functions `b' ↦ ω b' (v without vᵢ)` on `U`
(`TauCeti.mextDeriv_opens_apply`). It is Tau Ceti's `TauCeti.mextDeriv_opens_eq_extDeriv`,
applied to the extension of `ω` by zero to `E`, followed by Mathlib's `extDeriv_apply`. Its
hypothesis holds at every point of `U` when `ω` is of class `Cⁿ` with `n ≠ 0`
(`TauCeti.IsSmoothForm.mdifferentiableAt_opens`), by Tau Ceti's
`TauCeti.IsSmoothForm.exists_contDiffOn_opens` and Mathlib's `ContDiffOn.differentiableOn`.

## Main results

* `TauCeti.mextDeriv_ofFunction_add_apply`, `TauCeti.mextDeriv_ofFunction_sub_apply`:
  `d(f + g) = df + dg` and `d(f - g) = df - dg` at a point where `f` and `g` are differentiable.
* `TauCeti.mextDeriv_ofFunction_sub`: `d(f - g) = df - dg` for differentiable functions.
* `TauCeti.mextDeriv_ofFunction_neg`, `TauCeti.mextDeriv_ofFunction_fun_neg`: `d(-f) = -df`.
* `TauCeti.mextDeriv_apply_eq_zero_of_eventuallyEq_zero`: `dφ` vanishes at a point near which
  `φ` vanishes.
* `TauCeti.mextDeriv_sub`: `d(φ - η) = dφ - dη` at a point where both forms are differentiable
  in the chart.
* `TauCeti.mextDeriv_ofFunction_modelSpace_apply`: `df(x)(v) = fderiv ℝ f x (v 0)` on a normed
  space.
* `TauCeti.mextDeriv_apply_eq_sum_fderivWithin`: the coordinate formula for `dφ` in the chart at
  `x`.
* `TauCeti.mextDeriv_fun_smul_apply_eq_zero`: `d(χ • φ)` vanishes at a point where `φ` has a
  zero first jet in the chart.
* `TauCeti.contMDiffOn_mextDeriv_of_isOpen`: on an open set, `dφ` of a `C^(n+1)` section is a
  `C^n` section.
* `TauCeti.mextDeriv_mextDeriv_of_isOpen`: on an open set, `d(dφ) = 0` for a `C²` section.
* `TauCeti.RoughForm.exists_eq_sub_mextDeriv_and_eq_zero`: correcting a form by an exact form on
  an open set and gluing it with zero on another.
* `TauCeti.IsSmoothForm.mdifferentiableAt_opens`: a `Cⁿ` form, `n ≠ 0`, on an open subset of a
  normed space is differentiable at every point.
* `TauCeti.mextDeriv_opens_apply`: the formula for `dω` on an open subset of a normed space.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 11 (the differential of a function).
-/

public section

open scoped Manifold Topology

namespace TauCeti

section Manifold

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- At a point where two functions are differentiable, the exterior derivative of the `0`-form
of their sum is the sum of their exterior derivatives. -/
theorem mextDeriv_ofFunction_add_apply {f g : M → F} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f x) (hg : MDifferentiableAt I 𝓘(ℝ, F) g x) :
    mextDeriv (RoughForm.ofFunction I (f + g)) x =
      mextDeriv (RoughForm.ofFunction I f) x + mextDeriv (RoughForm.ofFunction I g) x := by
  ext v
  simp [mextDeriv_ofFunction, mvfderiv_add hf hg]

/-- At a point where two functions are differentiable, the exterior derivative of the `0`-form
of their difference is the difference of their exterior derivatives. -/
theorem mextDeriv_ofFunction_sub_apply {f g : M → F} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f x) (hg : MDifferentiableAt I 𝓘(ℝ, F) g x) :
    mextDeriv (RoughForm.ofFunction I (f - g)) x =
      mextDeriv (RoughForm.ofFunction I f) x - mextDeriv (RoughForm.ofFunction I g) x := by
  ext v
  simp [mextDeriv_ofFunction, mvfderiv_sub hf hg]

/-- The exterior derivative of the `0`-form of a difference of differentiable functions is the
difference of their exterior derivatives. -/
theorem mextDeriv_ofFunction_sub {f g : M → F} (hf : MDifferentiable I 𝓘(ℝ, F) f)
    (hg : MDifferentiable I 𝓘(ℝ, F) g) :
    mextDeriv (RoughForm.ofFunction I (f - g)) =
      mextDeriv (RoughForm.ofFunction I f) - mextDeriv (RoughForm.ofFunction I g) :=
  funext fun x ↦ mextDeriv_ofFunction_sub_apply (hf x) (hg x)

/-- The exterior derivative of the `0`-form of `-f` is minus that of `f`. -/
theorem mextDeriv_ofFunction_neg (f : M → F) :
    mextDeriv (RoughForm.ofFunction I (-f)) = -mextDeriv (RoughForm.ofFunction I f) := by
  rw [RoughForm.ofFunction_neg, mextDeriv_neg]

/-- The exterior derivative of the `0`-form of `fun x ↦ -f x` is minus that of `f`. -/
@[simp]
theorem mextDeriv_ofFunction_fun_neg (f : M → F) :
    mextDeriv (RoughForm.ofFunction I fun x ↦ -f x) = -mextDeriv (RoughForm.ofFunction I f) :=
  mextDeriv_ofFunction_neg f

/-- The exterior derivative of a form vanishes at a point near which the form vanishes. -/
theorem mextDeriv_apply_eq_zero_of_eventuallyEq_zero {k : ℕ} {φ : RoughForm I M F k} {x : M}
    (h : ∀ᶠ y in 𝓝 x, φ y = 0) : mextDeriv φ x = 0 := by
  rw [mextDeriv_congr_of_eventuallyEq (η := 0) h, mextDeriv_zero, Pi.zero_apply]

/-- The exterior derivative is subtractive on forms whose coordinate expressions in the chart at
the point are differentiable within `range I` there. -/
theorem mextDeriv_sub {k : ℕ} {φ η : RoughForm I M F k} {x : M}
    (hφ : DifferentiableWithinAt ℝ (φ.inChartAt x) (Set.range I) (extChartAt I x x))
    (hη : DifferentiableWithinAt ℝ (η.inChartAt x) (Set.range I) (extChartAt I x x)) :
    mextDeriv (φ - η) x = mextDeriv φ x - mextDeriv η x := by
  simp only [← mextDerivWithin_univ]
  exact mextDerivWithin_sub (uniqueMDiffWithinAt_univ I) (by simpa using hφ) (by simpa using hη)

/-- **The exterior derivative in a chart.** If the coordinate expression of `φ` in the chart at
`x` is differentiable within the model range at the chart image of `x`, then `dφ` at `x` on
`V₀, …, Vₖ` is the alternating sum, over `p`, of the derivatives in the direction `Vₚ` of the
coordinate expression of `φ` evaluated on the other vectors. -/
theorem mextDeriv_apply_eq_sum_fderivWithin {k : ℕ} {φ : RoughForm I M F k} {x : M}
    (hφ : DifferentiableWithinAt ℝ (φ.inChartAt x) (Set.range I) (extChartAt I x x))
    (V : Fin (k + 1) → E) :
    mextDeriv φ x V = ∑ p, (-1) ^ p.val •
      fderivWithin ℝ (fun z ↦ φ.inChartAt x z (p.removeNth V)) (Set.range I)
        (extChartAt I x x) (V p) := by
  rw [mextDeriv_def]
  exact extDerivWithin_apply hφ
    (I.uniqueDiffOn _ (extChartAt_target_subset_range x (mem_extChartAt_target x))) V

/-- **The exterior derivative of `χ • φ` where `φ` has a zero first jet.** Let `φ` be a form with
values in a normed space `F` that vanishes at `x`, and whose coordinate expression in the chart
at `x` has derivative `0` within `range I` at the chart image of `x`. Then for every function
`χ : M → ℝ` differentiable at `x`, the exterior derivative of `fun y ↦ χ y • φ y` vanishes at
`x`. -/
theorem mextDeriv_fun_smul_apply_eq_zero {k : ℕ} {φ : RoughForm I M F k} {χ : M → ℝ} {x : M}
    (hφx : φ x = 0)
    (hφ : HasFDerivWithinAt (φ.inChartAt x) (0 : E →L[ℝ] E [⋀^Fin k]→L[ℝ] F)
      (Set.range I) (extChartAt I x x))
    (hχ : MDifferentiableAt I 𝓘(ℝ) χ x) :
    mextDeriv (fun y ↦ χ y • φ y) x = 0 := by
  have h₀ : φ.inChartAt x (extChartAt I x x) = 0 := by
    ext v
    rw [RoughForm.inChartAt_apply, extChartAt_to_inv, hφx, ContinuousAlternatingMap.coe_zero,
      Pi.zero_apply, ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  have hχ' : DifferentiableWithinAt ℝ (χ ∘ (extChartAt I x).symm) (Set.range I)
      (extChartAt I x x) := by
    simpa using
      (hχ.mdifferentiableWithinAt (s := Set.univ)).differentiableWithinAt_comp_extChartAt_symm
  have hd : HasFDerivWithinAt (RoughForm.inChartAt (I := I) (fun y ↦ χ y • φ y) x)
      (0 : E →L[ℝ] E [⋀^Fin k]→L[ℝ] F) (Set.range I) (extChartAt I x x) := by
    rw [show RoughForm.inChartAt (I := I) (fun y ↦ χ y • φ y) x =
      fun z ↦ (χ ∘ (extChartAt I x).symm) z • φ.inChartAt x z from
        funext (RoughForm.inChartAt_fun_smul χ φ x)]
    convert hχ'.hasFDerivWithinAt.smul hφ using 1
    rw [h₀, smul_zero, ContinuousLinearMap.smulRight_zero, add_zero]
  rw [mextDeriv_def, extDerivWithin, hd.fderivWithin
    (I.uniqueDiffOn _ (extChartAt_target_subset_range x (mem_extChartAt_target x))),
    ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply]
  exact map_zero _

/-- On an open set, the exterior derivative costs one derivative: if `φ` is a `C^(n+1)` section
on an open set `s`, then `dφ` is a `C^n` section on `s`. -/
theorem contMDiffOn_mextDeriv_of_isOpen [IsManifold I 2 M] {k : ℕ} {φ : RoughForm I M F k}
    {s : Set M} (hs : IsOpen s) {n : WithTop ℕ∞}
    (hφ : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) (n + 1)
      (fun y ↦ Bundle.TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (φ y)) s) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin (k + 1)]→L[ℝ] F)) n
      (fun y ↦ Bundle.TotalSpace.mk' (E [⋀^Fin (k + 1)]→L[ℝ] F) y (mextDeriv φ y)) s :=
  (contMDiffOn_mextDerivWithin φ hφ hs.uniqueMDiffOn
    (hs.interior_eq.symm ▸ subset_closure)).congr fun y hy ↦ by
      rw [mextDerivWithin_of_isOpen hs hy]

/-- On an open set, the exterior derivative squares to zero: if `φ` is a `C²` section on an open
set `s`, then `d(dφ)` vanishes at every point of `s`. -/
theorem mextDeriv_mextDeriv_of_isOpen [IsManifold I 2 M] {k : ℕ} {φ : RoughForm I M F k}
    {s : Set M} (hs : IsOpen s)
    (hφ : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) 2
      (fun y ↦ Bundle.TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (φ y)) s)
    {x : M} (hx : x ∈ s) : mextDeriv (mextDeriv φ) x = 0 := by
  rw [← mextDerivWithin_of_isOpen hs hx, ← mextDerivWithin_congr (s := s)
    (fun y hy ↦ mextDerivWithin_of_isOpen hs hy) (mextDerivWithin_of_isOpen hs hx)]
  exact mextDerivWithin_mextDerivWithin φ hφ hs.uniqueMDiffOn
    (hs.interior_eq.symm ▸ subset_closure) hx

open Bundle Filter Set in
open scoped ContDiff in
/-- **Correcting a form by an exact form and gluing it with zero.** Let `W₂` and `O'` be open
sets of `M`, `b` a `(k + 1)`-form smooth on `W₂` with `db = θ` there, and `c` a `k`-form smooth on
`W₂` with `dc = b` at the points of `W₂ ∩ O'`, where `θ` vanishes on `O'`. Then there is a form
`B` that is `b - dc` at the points of `W₂` and zero at those of `O'`; it is smooth at the points
of `W₂ ∪ O'`, with `dB = θ` there. -/
theorem RoughForm.exists_eq_sub_mextDeriv_and_eq_zero [IsManifold I ∞ M] {k : ℕ}
    {b : RoughForm I M F (k + 1)} {c : RoughForm I M F k} {θ : RoughForm I M F (k + 2)}
    {W₂ O' : Set M} (hW₂ : IsOpen W₂) (hO' : IsOpen O')
    (hb : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin (k + 1)]→L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (k + 1)]→L[ℝ] F) y (b y)) W₂)
    (hc : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (c y)) W₂)
    (hcb : ∀ x ∈ W₂ ∩ O', mextDeriv c x = b x) (hdb : ∀ x ∈ W₂, mextDeriv b x = θ x)
    (hθ : ∀ x ∈ O', θ x = 0) :
    ∃ B : RoughForm I M F (k + 1), (∀ x ∈ W₂, B x = b x - mextDeriv c x) ∧ (∀ x ∈ O', B x = 0) ∧
      ∀ x ∈ W₂ ∪ O', ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin (k + 1)]→L[ℝ] F)) ∞
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin (k + 1)]→L[ℝ] F) y (B y)) x ∧ mextDeriv B x = θ x := by
  obtain ⟨B, hBdef⟩ : ∃ B : RoughForm I M F (k + 1), B = (b - mextDeriv c).indicator O'ᶜ :=
    ⟨_, rfl⟩
  have hB (z : M) (hz : z ∈ W₂) : B z = b z - mextDeriv c z := by
    by_cases hzO : z ∈ O'
    · rw [hBdef, RoughForm.indicator_apply_of_notMem _ (show z ∉ O'ᶜ from not_not.2 hzO),
        hcb z ⟨hz, hzO⟩, sub_self]
    · rw [hBdef, RoughForm.indicator_apply_of_mem _ (show z ∈ O'ᶜ from hzO), Pi.sub_apply]
  have hBO' (z : M) (hz : z ∈ O') : B z = 0 := by
    rw [hBdef, RoughForm.indicator_apply_of_notMem _ (show z ∉ O'ᶜ from not_not.2 hz)]
  have hBW₂ (x : M) (hx : x ∈ W₂) : ∀ᶠ z in 𝓝 x, B z = (b - mextDeriv c) z := by
    filter_upwards [hW₂.mem_nhds hx] with z hz
    exact (hB z hz).trans (Pi.sub_apply _ _ _).symm
  have hBO'ev (x : M) (hx : x ∈ O') : ∀ᶠ z in 𝓝 x, B z = 0 := by
    filter_upwards [hO'.mem_nhds hx] with z hz
    exact hBO' z hz
  have hdc : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin (k + 1)]→L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (k + 1)]→L[ℝ] F) y (mextDeriv c y)) W₂ :=
    contMDiffOn_mextDeriv_of_isOpen hW₂ (n := ∞) (hc.of_le (by simp))
  refine ⟨B, hB, hBO', fun x hx ↦ ?_⟩
  rcases hx with hx | hx
  · have hbx := hb.contMDiffAt (hW₂.mem_nhds hx)
    have hs := hbx.sub_section (hdc.contMDiffAt (hW₂.mem_nhds hx))
    have hd₁ := b.differentiableWithinAt_inChartAt (s := univ)
      (hbx.mdifferentiableAt (by simp)).mdifferentiableWithinAt
    have hd₂ := (mextDeriv c).differentiableWithinAt_inChartAt (s := univ)
      ((hdc.contMDiffAt (hW₂.mem_nhds hx)).mdifferentiableAt (by simp)).mdifferentiableWithinAt
    rw [preimage_univ, univ_inter] at hd₁ hd₂
    refine ⟨hs.congr_of_eventuallyEq ?_, ?_⟩
    · filter_upwards [hBW₂ x hx] with z hz
      rw [hz]
    · rw [mextDeriv_congr_of_eventuallyEq (hBW₂ x hx), mextDeriv_sub hd₁ hd₂,
        mextDeriv_mextDeriv_of_isOpen hW₂ (hc.of_le (by simp)) hx, sub_zero, hdb x hx]
  · refine ⟨((IsSmoothForm.zero (I := I) (M := M) (F := F) (k := k + 1) ∞).contMDiff x)
        |>.congr_of_eventuallyEq ?_, ?_⟩
    · filter_upwards [hBO'ev x hx] with z hz
      rw [hz, Pi.zero_apply]
    · rw [mextDeriv_apply_eq_zero_of_eventuallyEq_zero (hBO'ev x hx), hθ x hx]

end Manifold

section NormedSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- On a normed space `E`, the exterior derivative of the `0`-form of `f : E → F` at `x` takes
on `v : Fin 1 → E` the value `fderiv ℝ f x (v 0)`. -/
theorem mextDeriv_ofFunction_modelSpace_apply (f : E → F) (x : E)
    (v : Fin 1 → TangentSpace 𝓘(ℝ, E) x) :
    mextDeriv (RoughForm.ofFunction 𝓘(ℝ, E) f) x v = fderiv ℝ f x (v 0) := by
  rw [mextDeriv_ofFunction, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
    mvfderiv_eq_fderiv_apply]

/-- On an open subset `U` of a normed space `E`, with the model `𝓘(ℝ, E)`, a form of class
`Cⁿ` with `n ≠ 0`, read as a map from `U` to `E [⋀^Fin k]→L[ℝ] F`, is differentiable at every
point of `U`. -/
theorem IsSmoothForm.mdifferentiableAt_opens {U : TopologicalSpace.Opens E} {k : ℕ}
    {n : WithTop ℕ∞} {ω : RoughForm 𝓘(ℝ, E) U F k} (hω : IsSmoothForm 𝓘(ℝ, E) n ω)
    (hn : n ≠ 0) (b : U) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)
      (fun b' : U ↦ show E [⋀^Fin k]→L[ℝ] F from ω b') b := by
  obtain ⟨ω₀, h₀, hω₀⟩ := hω.exists_contDiffOn_opens
  rw [show (fun b' : U ↦ show E [⋀^Fin k]→L[ℝ] F from ω b') = ω₀ ∘ Subtype.val from
    funext hω₀, Manifold.mdifferentiableAt_comp_subtype_val_iff,
    mdifferentiableAt_iff_differentiableAt]
  exact (h₀.differentiableOn hn).differentiableAt (U.isOpen.mem_nhds b.property)

/-- **The exterior derivative on an open subset of a normed space.** Let `U` be an open subset of
`E`, with the model `𝓘(ℝ, E)`, and `ω` a form of degree `k` on `U` that is differentiable at
`b ∈ U`. On `v₀, …, vₖ ∈ E`, `dω` at `b` is the alternating sum over `i` of the derivatives at
`b`, in the direction `vᵢ`, of `b' ↦ ω b' (Fin.removeNth i v)`. -/
theorem mextDeriv_opens_apply {U : TopologicalSpace.Opens E} {k : ℕ}
    {ω : RoughForm 𝓘(ℝ, E) U F k} {b : U}
    (hω : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)
      (fun b' : U ↦ show E [⋀^Fin k]→L[ℝ] F from ω b') b)
    (v : Fin (k + 1) → E) :
    mextDeriv ω b v = ∑ i, (-1) ^ i.val •
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (fun b' : U ↦ ω b' (i.removeNth v)) b (v i) := by
  set ω₀ : E → E [⋀^Fin k]→L[ℝ] F :=
    Function.extend Subtype.val (fun b' : U ↦ show E [⋀^Fin k]→L[ℝ] F from ω b') 0
  have hω₀ (b' : U) : ω b' = ω₀ b' := (Subtype.val_injective.extend_apply _ _ b').symm
  have hd : DifferentiableAt ℝ ω₀ b := by
    rw [show (fun b' : U ↦ show E [⋀^Fin k]→L[ℝ] F from ω b') = ω₀ ∘ Subtype.val from
      funext hω₀] at hω
    exact mdifferentiableAt_iff_differentiableAt.mp
      (Manifold.mdifferentiableAt_comp_subtype_val_iff.mp hω)
  refine (congrArg (fun φ : E [⋀^Fin (k + 1)]→L[ℝ] F ↦ φ v)
    (mextDeriv_opens_eq_extDeriv hω₀ b)).trans ?_
  rw [extDeriv_apply hd]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
  have h : (fun b' : U ↦ ω b' (i.removeNth v)) = (fun e ↦ ω₀ e (i.removeNth v)) ∘ Subtype.val :=
    funext fun b' ↦ congrArg (fun φ : E [⋀^Fin k]→L[ℝ] F ↦ φ (i.removeNth v)) (hω₀ b')
  rw [h]
  exact (mfderiv_modelSpace_comp_subtypeVal_apply (v i)).symm

end NormedSpace

end TauCeti

end
