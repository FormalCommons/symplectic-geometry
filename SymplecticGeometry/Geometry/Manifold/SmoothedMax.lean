/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax.Basic
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import SymplecticGeometry.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The smoothed maximum of real functions on a manifold

For real functions `f` and `g` on a charted space, the smoothed maximum
`y ↦ SymplecticGeometry.smoothedMax δ (f y) (g y)` is as smooth as `f` and `g`, and its
differential is a convex combination of theirs, with the weight
`(1 + smoothedSign δ (f x - g x)) / 2`. These are the manifold forms of the results of
`SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax.Basic`; nothing here uses a complex
structure.

## Main declarations

* `ContMDiffAt.smoothedMax`, `ContMDiff.smoothedMax`: the smoothed maximum of two `C^n`
  functions is `C^n`.
* `HasMFDerivAt.smoothedMax`, `MDifferentiableAt.mfderiv_smoothedMax`: the differential of the
  smoothed maximum is `w • df + (1 - w) • dg` with `w = (1 + smoothedSign δ (f x - g x)) / 2` in
  `[0, 1]`, the manifold form of `SymplecticGeometry.hasFDerivAt_smoothedMax_weighted`.
* `MDifferentiableAt.mvfderiv_smoothedMax`: the same formula for `mvfderiv`. It gives `df` where
  `g + δ ≤ f` and `dg` where `f + δ ≤ g` (`SymplecticGeometry.mvfderiv_smoothedMax_eq_left`,
  `SymplecticGeometry.mvfderiv_smoothedMax_eq_right`), and it is positive on a vector where both
  `df` and `dg` are (`MDifferentiableAt.mvfderiv_smoothedMax_apply_pos`).
* `SymplecticGeometry.mem_criticalPoints_or_of_mem_criticalPoints_smoothedMax`: a critical point
  of the smoothed maximum is one of `f` where `g + δ ≤ f`, one of `g` where `f + δ ≤ g`, or a
  point with `|f - g| < δ` at which `dg = -μ • df` for some `μ > 0`.
* `SymplecticGeometry.contMDiff_piecewise_smoothedMax`: the function equal to `smoothedMax δ φ S`
  on an open set `D'` and to `S` off it, where `φ` is only `C^n` near the closure of `D'` and
  `φ + δ < S` on the frontier of `D'`, is `C^n`.
* `SymplecticGeometry.mem_criticalPoints_or_of_mem_criticalPoints_piecewise_smoothedMax`: a
  critical point of that function lies off `D'` and is one of `S`, near which the function is
  `S`, or lies in `D'` and is of one of the three kinds above.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]:
  the case split for the critical points of a smoothed maximum follows the proof of Theorem 8.5.
-/

public section

open Set Filter Topology
open scoped Manifold ContDiff

open SymplecticGeometry


variable {H : Type*} [TopologicalSpace H]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {I : ModelWithCorners ℝ F H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞} {f g : M → ℝ} {x : M}

/-- The smoothed maximum of two functions that are `C^n` at `x` is `C^n` at `x`. -/
theorem ContMDiffAt.smoothedMax (hf : ContMDiffAt I 𝓘(ℝ) n f x) (hg : ContMDiffAt I 𝓘(ℝ) n g x)
    (δ : ℝ) : ContMDiffAt I 𝓘(ℝ) n (fun y ↦ smoothedMax δ (f y) (g y)) x :=
  (contDiff_smoothedMax δ).comp_contMDiffAt (f := fun y ↦ (f y, g y)) (hf.prodMk_space hg)

/-- The smoothed maximum of two `C^n` functions is `C^n`. -/
theorem ContMDiff.smoothedMax (hf : ContMDiff I 𝓘(ℝ) n f) (hg : ContMDiff I 𝓘(ℝ) n g)
    (δ : ℝ) : ContMDiff I 𝓘(ℝ) n fun y ↦ smoothedMax δ (f y) (g y) :=
  fun x ↦ (hf x).smoothedMax (hg x) δ

/-- The manifold derivative of the smoothed maximum of two real functions, as a weighted average:
with `w = (1 + smoothedSign δ (f x - g x)) / 2`, which lies in `[0, 1]`
(`one_add_smoothedSign_div_two_mem_Icc`), it is `w • f' + (1 - w) • g'`. -/
theorem HasMFDerivAt.smoothedMax {f' g' : TangentSpace I x →L[ℝ] ℝ}
    (hf : HasMFDerivAt I 𝓘(ℝ) f x f') (hg : HasMFDerivAt I 𝓘(ℝ) g x g') (δ : ℝ) :
    HasMFDerivAt I 𝓘(ℝ) (fun y ↦ SymplecticGeometry.smoothedMax δ (f y) (g y)) x
      (((1 + smoothedSign δ (f x - g x)) / 2) • f' +
        (1 - (1 + smoothedSign δ (f x - g x)) / 2) • g') := by
  have hF := (hasFDerivAt_smoothedMax_weighted (δ := δ)
    (hasFDerivAt_fst (p := (f x, g x))) hasFDerivAt_snd).hasMFDerivAt
  rw [modelWithCornersSelf_prod] at hF
  refine (hF.comp x (hf.prodMk hg)).congr_mfderiv ?_
  -- The composite is typed through the tangent space of `ℝ × ℝ` at `(f x, g x)`, which is
  -- `ℝ × ℝ` only by definition, so no rewriting lemma applies to it; the two sides agree by
  -- unfolding.
  ext v
  rfl

/-- The manifold derivative of the smoothed maximum of two real functions differentiable at `x`:
with `w = (1 + smoothedSign δ (f x - g x)) / 2 ∈ [0, 1]`, it is
`w • mfderiv I 𝓘(ℝ) f x + (1 - w) • mfderiv I 𝓘(ℝ) g x`. -/
theorem MDifferentiableAt.mfderiv_smoothedMax (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ) g x) (δ : ℝ) :
    (mfderiv I 𝓘(ℝ) (fun y ↦ SymplecticGeometry.smoothedMax δ (f y) (g y)) x :
      TangentSpace I x →L[ℝ] ℝ) =
      ((1 + smoothedSign δ (f x - g x)) / 2) • (by exact mfderiv I 𝓘(ℝ) f x) +
        (1 - (1 + smoothedSign δ (f x - g x)) / 2) • (by exact mfderiv I 𝓘(ℝ) g x) :=
  (hf.hasMFDerivAt.smoothedMax hg.hasMFDerivAt δ).mfderiv

/-- The derivative of the smoothed maximum of two real functions differentiable at `x`, read in
`ℝ`: with `w = (1 + smoothedSign δ (f x - g x)) / 2 ∈ [0, 1]`, it is
`w • mvfderiv I f x + (1 - w) • mvfderiv I g x`. -/
theorem MDifferentiableAt.mvfderiv_smoothedMax (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ) g x) (δ : ℝ) :
    mvfderiv I (fun y ↦ SymplecticGeometry.smoothedMax δ (f y) (g y)) x =
      ((1 + smoothedSign δ (f x - g x)) / 2) • mvfderiv I f x +
        (1 - (1 + smoothedSign δ (f x - g x)) / 2) • mvfderiv I g x := by
  rw [mvfderiv_eq_mfderiv, mvfderiv_eq_mfderiv, mvfderiv_eq_mfderiv]
  -- `MDifferentiableAt.mfderiv_smoothedMax` types the differentials of `f` and `g` with targets the
  -- tangent spaces of `ℝ`, which are `ℝ` by definition.
  exact hf.mfderiv_smoothedMax hg δ

/-- If `f` and `g` are differentiable at `x` and their differentials are positive at a tangent
vector `u`, so is the differential of their smoothed maximum; the manifold form of
`SymplecticGeometry.fderiv_smoothedMax_apply_pos`. -/
theorem MDifferentiableAt.mvfderiv_smoothedMax_apply_pos (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ) g x) (δ : ℝ) {u : TangentSpace I x}
    (hfu : 0 < mvfderiv I f x u) (hgu : 0 < mvfderiv I g x u) :
    0 < mvfderiv I (fun y ↦ SymplecticGeometry.smoothedMax δ (f y) (g y)) x u := by
  have hw := one_add_smoothedSign_div_two_mem_Icc δ (f x - g x)
  rw [hf.mvfderiv_smoothedMax hg δ, add_apply, smul_apply, smul_apply]
  exact (lt_min hfu hgu).trans_le
    (Convex.min_le_combo _ _ hw.1 (sub_nonneg.2 hw.2) (add_sub_cancel _ _))

namespace SymplecticGeometry

open TauCeti

variable {δ : ℝ}

/-- For `δ > 0`, where `g x + δ ≤ f x` the derivative of the smoothed maximum of `f` and `g` is
that of `f`. -/
theorem mvfderiv_smoothedMax_eq_left (hδ : 0 < δ) (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ) g x) (h : g x + δ ≤ f x) :
    mvfderiv I (fun y ↦ smoothedMax δ (f y) (g y)) x = mvfderiv I f x := by
  rw [hf.mvfderiv_smoothedMax hg δ, smoothedSign_of_le hδ (by linarith)]
  norm_num

/-- For `δ > 0`, where `f x + δ ≤ g x` the derivative of the smoothed maximum of `f` and `g` is
that of `g`. -/
theorem mvfderiv_smoothedMax_eq_right (hδ : 0 < δ) (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ) g x) (h : f x + δ ≤ g x) :
    mvfderiv I (fun y ↦ smoothedMax δ (f y) (g y)) x = mvfderiv I g x := by
  rw [hf.mvfderiv_smoothedMax hg δ, smoothedSign_of_le_neg hδ (by linarith)]
  norm_num

/-- **Critical points of a smoothed maximum.** Let `δ > 0` and `f`, `g` be differentiable at a
critical point `x` of `y ↦ smoothedMax δ (f y) (g y)`. Then either `g x + δ ≤ f x` and `x` is a
critical point of `f`, or `f x + δ ≤ g x` and `x` is a critical point of `g`, or
`|f x - g x| < δ` and the differential of `g` at `x` is `-μ` times that of `f` for some `μ > 0`.
The last case includes the one where both differentials vanish. -/
theorem mem_criticalPoints_or_of_mem_criticalPoints_smoothedMax (hδ : 0 < δ)
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hg : MDifferentiableAt I 𝓘(ℝ) g x)
    (hx : x ∈ criticalPoints I fun y ↦ smoothedMax δ (f y) (g y)) :
    (x ∈ criticalPoints I f ∧ g x + δ ≤ f x) ∨ (x ∈ criticalPoints I g ∧ f x + δ ≤ g x) ∨
      (|f x - g x| < δ ∧ ∃ μ : ℝ, 0 < μ ∧ mvfderiv I g x = -μ • mvfderiv I f x) := by
  rw [mem_criticalPoints] at hx
  by_cases h₁ : g x + δ ≤ f x
  · exact Or.inl ⟨mem_criticalPoints.2 ((mvfderiv_smoothedMax_eq_left hδ hf hg h₁).symm.trans hx),
      h₁⟩
  by_cases h₂ : f x + δ ≤ g x
  · exact Or.inr (Or.inl ⟨mem_criticalPoints.2
      ((mvfderiv_smoothedMax_eq_right hδ hf hg h₂).symm.trans hx), h₂⟩)
  have hfg : |f x - g x| < δ := abs_lt.2 ⟨by linarith, by linarith⟩
  have hs := abs_lt.1 (abs_smoothedSign_lt_one hfg)
  rw [hf.mvfderiv_smoothedMax hg δ] at hx
  set s := smoothedSign δ (f x - g x)
  refine Or.inr (Or.inr ⟨hfg, (1 + s) / (1 - s), div_pos (by linarith) (by linarith), ?_⟩)
  ext v
  have hv := DFunLike.congr_fun hx v
  simp only [add_apply, smul_apply, smul_eq_mul, zero_apply] at hv ⊢
  have hs' : 1 - s ≠ 0 := by linarith
  field_simp
  linarith

/-- Let `φ` be `C^n` on an open set `D` and `S` be `C^n`, let `D'` be open with closure in
`D`, and suppose that `φ + δ < S` on the frontier of `D'`, with `δ > 0`. Then the function
equal to `smoothedMax δ φ S` on `D'` and to `S` off `D'` is `C^n`. -/
theorem contMDiff_piecewise_smoothedMax {φ S : M → ℝ} {D D' : Set M}
    [∀ y, Decidable (y ∈ D')] (hδ : 0 < δ) (hD : IsOpen D) (hD' : IsOpen D')
    (hDD' : closure D' ⊆ D) (hφ : ContMDiffOn I 𝓘(ℝ) n φ D) (hS : ContMDiff I 𝓘(ℝ) n S)
    (hfr : ∀ x ∈ frontier D', φ x + δ < S x) :
    ContMDiff I 𝓘(ℝ) n (D'.piecewise (fun y ↦ smoothedMax δ (φ y) (S y)) S) := by
  intro x
  by_cases hx : x ∈ D'
  · exact ((hφ.contMDiffAt (hD.mem_nhds (hDD' (subset_closure hx)))).smoothedMax (hS x)
      δ).congr_of_eventuallyEq ((piecewise_eqOn _ _ _).eventuallyEq_of_mem (hD'.mem_nhds hx))
  · exact (hS x).congr_of_eventuallyEq (piecewise_smoothedMax_eventuallyEq_right hδ
      (fun y hy ↦ (hφ.continuousOn.continuousAt (hD.mem_nhds (hDD' hy.1))))
      (fun y _ ↦ (hS y).continuousAt) hfr hx)

/-- **Critical points of a piecewise smoothed maximum.** Let `φ` be differentiable on an open set
`D` and `S` be differentiable, let `D'` be open with closure in `D`, and suppose that
`φ + δ < S` on the frontier of `D'`, with `δ > 0`. Let `x` be a critical point of the function
equal to `smoothedMax δ φ S` on `D'` and to `S` off `D'`. Then either `x ∉ D'`, that function
equals `S` near `x`, and `x` is a critical point of `S`; or `x ∈ D'` and `x` is a critical point
of `φ` with `S x + δ ≤ φ x`, or one of `S` with `φ x + δ ≤ S x`, or a point with
`|φ x - S x| < δ` at which `dS = -μ • dφ` for some `μ > 0`. -/
theorem mem_criticalPoints_or_of_mem_criticalPoints_piecewise_smoothedMax {φ S : M → ℝ}
    {D D' : Set M} [∀ y, Decidable (y ∈ D')] (hδ : 0 < δ) (hD : IsOpen D) (hD' : IsOpen D')
    (hDD' : closure D' ⊆ D) (hφ : MDifferentiableOn I 𝓘(ℝ) φ D)
    (hS : MDifferentiable I 𝓘(ℝ) S) (hfr : ∀ x ∈ frontier D', φ x + δ < S x)
    (hx : x ∈ criticalPoints I (D'.piecewise (fun y ↦ smoothedMax δ (φ y) (S y)) S)) :
    (x ∉ D' ∧ D'.piecewise (fun y ↦ smoothedMax δ (φ y) (S y)) S =ᶠ[𝓝 x] S ∧
        x ∈ criticalPoints I S) ∨
      (x ∈ D' ∧ ((x ∈ criticalPoints I φ ∧ S x + δ ≤ φ x) ∨
        (x ∈ criticalPoints I S ∧ φ x + δ ≤ S x) ∨
        (|φ x - S x| < δ ∧ ∃ μ : ℝ, 0 < μ ∧ mvfderiv I S x = -μ • mvfderiv I φ x))) := by
  by_cases hxD' : x ∈ D'
  · have hxD := hD.mem_nhds (hDD' (subset_closure hxD'))
    refine Or.inr ⟨hxD', mem_criticalPoints_or_of_mem_criticalPoints_smoothedMax hδ
      ((hφ x (mem_of_mem_nhds hxD)).mdifferentiableAt hxD) (hS x) ?_⟩
    exact ((piecewise_eqOn _ _ _).eventuallyEq_of_mem
      (hD'.mem_nhds hxD')).mem_criticalPoints_iff.1 hx
  · have h := piecewise_smoothedMax_eventuallyEq_right hδ
      (fun y hy ↦ (hφ.continuousOn.continuousAt (hD.mem_nhds (hDD' hy.1))))
      (fun y _ ↦ (hS y).continuousAt) hfr hxD'
    exact Or.inl ⟨hxD', h, h.mem_criticalPoints_iff.1 hx⟩

end SymplecticGeometry

end
