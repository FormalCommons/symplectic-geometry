/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.Convex
import SymplecticGeometry.Analysis.Calculus.FDeriv.Congr

/-!
# The derivative of the segment between two maps

For maps `f g : E → F` and a scalar function `c : E → 𝕜`, this file studies the map
`y ↦ AffineMap.lineMap (f y) (g y) (c y)`, that is `y ↦ f y + c y • (g y - f y)`, which equals
`f` where `c = 0` and `g` where `c = 1`. Such maps glue two local solutions by a cutoff, as in
the proof of holonomic approximation in [EliashbergMishachev2002], Chapter 3.

## Main results

* `HasFDerivAt.lineMap`: over any nontrivially normed field, the derivative of the blend is
  `lineMap f' g' (c x) + c'.smulRight (g x - f x)`; `fderiv_lineMap` is its form
  for `fderiv`, and `DifferentiableAt.lineMap`, `Differentiable.lineMap` give differentiability.
* `HasFDerivAt.lineMap_of_eq`: if `f` and `g` have the same value and the same derivative at a
  point, the blend has that derivative there, whatever `c` is.
* `HasFDerivAt.lineMap_of_eventuallyEq_zero`: where `c` vanishes nearby, the blend has the
  derivative of `f`, whatever `g` is.
* `DifferentiableAt.lineMap_of_mem_tsupport`: the blend is differentiable at `x` if `f` and `c`
  are, and `g` is when `x` lies in the closed support of `c`.
* `ContDiff.lineMap_sub_of_tsupport_subset`: the difference between the blend and `f` is `C^n`
  when `c` is, and `g - f` is on an open set containing the closed support of `c`.
* `Filter.EventuallyEq.lineMap_eventuallyEq_right`: where `f` and `g` agree, the blend is `g`.
* `SymplecticGeometry.fderiv_lineMap_of_eventuallyEq_nhdsWithin`: if `f` and `g` agree near `x`
  within a set with unique derivatives at `x`, the blend has the differential of `g` at `x`.
* `SymplecticGeometry.norm_lineMap_sub_le_max`: for `0 ≤ t ≤ 1`, the point `lineMap u v t` is
  at most as far from `w` as the farther of `u` and `v`.
* `SymplecticGeometry.norm_fderiv_lineMap_sub_le`: over `ℝ`, where `0 ≤ c x ≤ 1` and
  `‖fderiv ℝ c x‖ ≤ L`, the derivative of the blend is as close to a given `A` as the farther of
  the derivatives of `f` and `g`, up to `L * ‖g x - f x‖`.
* `SymplecticGeometry.norm_fderiv_lineMap_sub_apply_le`: the same bound on each vector `w`, with
  the error `L * ‖w‖ * ‖g x - f x‖`.
* `SymplecticGeometry.norm_lineMap_sub_le_of_mem_tsupport`,
  `SymplecticGeometry.norm_fderiv_lineMap_sub_le_of_mem_tsupport`: if `g` is close to `f`, in
  value and in derivative, wherever `x` lies in the closed support of `c`, then so is the blend,
  with the loss of a factor `1 + L` in the derivative.
* `SymplecticGeometry.norm_fderiv_lineMap_comp_sub_le`: the case `c = χ ∘ ℓ` of a cutoff
  `χ : ℝ → ℝ` in a linear coordinate `ℓ`, with the error `L * ‖ℓ‖ * ‖g x - f x‖`.

## References

* [Y. Eliashberg and N. Mishachev, *Introduction to the h-Principle*][EliashbergMishachev2002]
-/

public section

open AffineMap (lineMap)
open Filter Topology

section Field

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f g : E → F} {f' g' D : E →L[𝕜] F} {c : E → 𝕜}
  {c' : E →L[𝕜] 𝕜} {x : E}

/-- The derivative of the map `y ↦ lineMap (f y) (g y) (c y)` that blends `f` and `g` by the
scalar function `c`: it is `lineMap f' g' (c x) + c'.smulRight (g x - f x)`. -/
theorem HasFDerivAt.lineMap (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x)
    (hc : HasFDerivAt c c' x) :
    HasFDerivAt (fun y ↦ AffineMap.lineMap (f y) (g y) (c y))
      (AffineMap.lineMap f' g' (c x) + c'.smulRight (g x - f x)) x := by
  simp only [AffineMap.lineMap_apply_module']
  exact ((hc.smul (hg.sub hf)).add hf).congr_fderiv (by simp only [Pi.sub_apply]; abel)

/-- The blend `y ↦ lineMap (f y) (g y) (c y)` of maps differentiable at `x` by a scalar
function differentiable at `x` is differentiable at `x`. -/
@[fun_prop]
theorem DifferentiableAt.lineMap (hf : DifferentiableAt 𝕜 f x) (hg : DifferentiableAt 𝕜 g x)
    (hc : DifferentiableAt 𝕜 c x) :
    DifferentiableAt 𝕜 (fun y ↦ AffineMap.lineMap (f y) (g y) (c y)) x :=
  (hf.hasFDerivAt.lineMap hg.hasFDerivAt hc.hasFDerivAt).differentiableAt

/-- The blend `y ↦ lineMap (f y) (g y) (c y)` of differentiable maps by a differentiable scalar
function is differentiable. -/
@[fun_prop]
theorem Differentiable.lineMap (hf : Differentiable 𝕜 f) (hg : Differentiable 𝕜 g)
    (hc : Differentiable 𝕜 c) :
    Differentiable 𝕜 (fun y ↦ AffineMap.lineMap (f y) (g y) (c y)) :=
  fun x ↦ (hf x).lineMap (hg x) (hc x)

/-- The differential at `x` of the blend `y ↦ lineMap (f y) (g y) (c y)`, for `f`, `g` and `c`
differentiable at `x`, is `lineMap (fderiv 𝕜 f x) (fderiv 𝕜 g x) (c x)` plus
`(fderiv 𝕜 c x).smulRight (g x - f x)`. -/
theorem fderiv_lineMap (hf : DifferentiableAt 𝕜 f x) (hg : DifferentiableAt 𝕜 g x)
    (hc : DifferentiableAt 𝕜 c x) :
    fderiv 𝕜 (fun y ↦ AffineMap.lineMap (f y) (g y) (c y)) x =
      AffineMap.lineMap (fderiv 𝕜 f x) (fderiv 𝕜 g x) (c x) +
        (fderiv 𝕜 c x).smulRight (g x - f x) :=
  (hf.hasFDerivAt.lineMap hg.hasFDerivAt hc.hasFDerivAt).fderiv

/-- If `f` and `g` have the same value and the same derivative `D` at `x`, then the blend
`y ↦ lineMap (f y) (g y) (c y)` has derivative `D` at `x`, for any `c` differentiable at `x`. -/
theorem HasFDerivAt.lineMap_of_eq (hf : HasFDerivAt f D x) (hg : HasFDerivAt g D x)
    (hfg : f x = g x) (hc : DifferentiableAt 𝕜 c x) :
    HasFDerivAt (fun y ↦ AffineMap.lineMap (f y) (g y) (c y)) D x :=
  (hf.lineMap hg hc.hasFDerivAt).congr_fderiv (by simp [hfg])

/-- If `c` vanishes near `x`, the blend `y ↦ lineMap (f y) (g y) (c y)` has at `x` the
derivative of `f`, whatever `g` is. -/
theorem HasFDerivAt.lineMap_of_eventuallyEq_zero (hf : HasFDerivAt f D x) (hc : c =ᶠ[𝓝 x] 0) :
    HasFDerivAt (fun y ↦ AffineMap.lineMap (f y) (g y) (c y)) D x :=
  hf.congr_of_eventuallyEq (hc.mono fun y hy ↦ by simp [hy])

/-- The blend `y ↦ lineMap (f y) (g y) (c y)` is differentiable at `x` if `f` and `c` are, and
`g` is differentiable at `x` when `x` lies in the closed support of `c`. -/
theorem DifferentiableAt.lineMap_of_mem_tsupport (hf : DifferentiableAt 𝕜 f x)
    (hg : x ∈ tsupport c → DifferentiableAt 𝕜 g x) (hc : DifferentiableAt 𝕜 c x) :
    DifferentiableAt 𝕜 (fun y ↦ AffineMap.lineMap (f y) (g y) (c y)) x := by
  by_cases hx : x ∈ tsupport c
  · exact hf.lineMap (hg hx) hc
  · exact (hf.hasFDerivAt.lineMap_of_eventuallyEq_zero
      (notMem_tsupport_iff_eventuallyEq.1 hx)).differentiableAt

/-- If `c` is `C^n` and `g - f` is `C^n` on an open set containing the closed support of `c`,
then `y ↦ lineMap (f y) (g y) (c y) - f y`, that is `y ↦ c y • (g y - f y)`, is `C^n`. -/
theorem ContDiff.lineMap_sub_of_tsupport_subset {n : WithTop ℕ∞} {s : Set E}
    (hc : ContDiff 𝕜 n c) (hs : IsOpen s) (hcs : tsupport c ⊆ s)
    (hfg : ContDiffOn 𝕜 n (fun y ↦ g y - f y) s) :
    ContDiff 𝕜 n (fun y ↦ AffineMap.lineMap (f y) (g y) (c y) - f y) := by
  simp only [AffineMap.lineMap_apply_module', add_sub_cancel_right]
  refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
  by_cases hx : x ∈ tsupport c
  · exact hc.contDiffAt.smul (hfg.contDiffAt (hs.mem_nhds (hcs hx)))
  · exact (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
      ((notMem_tsupport_iff_eventuallyEq.1 hx).mono fun y hy ↦ by simp [hy])

end Field

/-- Where `H` and `L` agree, a blend `z ↦ lineMap (H z) (L z) (w z)` of them is `L`. -/
theorem Filter.EventuallyEq.lineMap_eventuallyEq_right {α k V P : Type*} [Ring k]
    [AddCommGroup V] [Module k V] [AddTorsor V P] {l : Filter α} {H L : α → P}
    (h : H =ᶠ[l] L) (w : α → k) :
    (fun z ↦ AffineMap.lineMap (H z) (L z) (w z)) =ᶠ[l] L := by
  filter_upwards [h] with z hz
  rw [hz, AffineMap.lineMap_same_apply]

namespace SymplecticGeometry

/-- If `H` and `L` agree near `q` within a set `s` with unique derivatives at `q`, a blend
`z ↦ lineMap (H z) (L z) (w z)` of them by a weight `w` differentiable at `q` has the
differential of `L` at `q`. -/
theorem fderiv_lineMap_of_eventuallyEq_nhdsWithin {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {s : Set E} {q : E} {H L : E → F} {w : E → 𝕜} (hH : DifferentiableAt 𝕜 H q)
    (hL : DifferentiableAt 𝕜 L q) (hw : DifferentiableAt 𝕜 w q) (h : H =ᶠ[𝓝[s] q] L)
    (hs : UniqueDiffWithinAt 𝕜 s q) :
    fderiv 𝕜 (fun z ↦ AffineMap.lineMap (H z) (L z) (w z)) q = fderiv 𝕜 L q :=
  (h.lineMap_eventuallyEq_right w).fderiv_eq_of_nhdsWithin hs (hH.lineMap hL hw) hL

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- For `0 ≤ t ≤ 1`, the point `lineMap u v t` of the segment from `u` to `v` is at most as far
from `w` as the farther of `u` and `v`. -/
theorem norm_lineMap_sub_le_max (u v w : F) {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    ‖lineMap u v t - w‖ ≤ max ‖u - w‖ ‖v - w‖ := by
  have h := (convexOn_norm (convex_univ (𝕜 := ℝ) (E := F))).le_on_segment' trivial trivial
    (sub_nonneg.2 h₁) h₀ (sub_add_cancel 1 t) (x := u - w) (y := v - w)
  convert h using 2
  simp only [AffineMap.lineMap_apply_module, sub_smul, one_smul, smul_sub]
  abel

/-- If `0 ≤ c x ≤ 1` and `‖fderiv ℝ c x‖ ≤ L`, then the derivative at `x` of
`y ↦ lineMap (f y) (g y) (c y)` is at distance from `A` at most the larger of the distances of
`fderiv ℝ f x` and `fderiv ℝ g x` from `A`, plus `L * ‖g x - f x‖`. -/
theorem norm_fderiv_lineMap_sub_le {f g : E → F} {c : E → ℝ} (A : E →L[ℝ] F) {x : E}
    {L : ℝ} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hc : DifferentiableAt ℝ c x) (hc₀ : 0 ≤ c x) (hc₁ : c x ≤ 1) (hL : ‖fderiv ℝ c x‖ ≤ L) :
    ‖fderiv ℝ (fun y ↦ lineMap (f y) (g y) (c y)) x - A‖ ≤
      max ‖fderiv ℝ f x - A‖ ‖fderiv ℝ g x - A‖ + L * ‖g x - f x‖ := by
  rw [fderiv_lineMap hf hg hc, add_sub_right_comm]
  refine (norm_add_le _ _).trans (add_le_add (norm_lineMap_sub_le_max _ _ _ hc₀ hc₁) ?_)
  rw [ContinuousLinearMap.norm_smulRight_apply]
  gcongr

/-- If `0 ≤ c x ≤ 1`, the blend `lineMap (f x) (g x) (c x)` is within `ε` of `f x` when `g x`
is, this being asked only when `x` lies in the closed support of `c`. -/
theorem norm_lineMap_sub_le_of_mem_tsupport {X : Type*} [TopologicalSpace X] {f g : X → F}
    {c : X → ℝ} {x : X} {ε : ℝ} (hε : 0 ≤ ε) (hc₀ : 0 ≤ c x) (hc₁ : c x ≤ 1)
    (hg : x ∈ tsupport c → ‖g x - f x‖ ≤ ε) :
    ‖lineMap (f x) (g x) (c x) - f x‖ ≤ ε := by
  by_cases hx : x ∈ tsupport c
  · refine (norm_lineMap_sub_le_max _ _ _ hc₀ hc₁).trans ?_
    simpa [hε] using hg hx
  · rw [image_eq_zero_of_notMem_tsupport hx, AffineMap.lineMap_apply_zero, sub_self, norm_zero]
    exact hε

/-- Let `f` have derivative `A` at `x`, and let `0 ≤ c x ≤ 1` and `‖fderiv ℝ c x‖ ≤ L`. If,
when `x` lies in the closed support of `c`, `g` is differentiable at `x` with derivative within
`ε` of `A` and value within `ε` of `f x`, then the derivative at `x` of
`y ↦ lineMap (f y) (g y) (c y)` is within `(1 + L) * ε` of `A`. -/
theorem norm_fderiv_lineMap_sub_le_of_mem_tsupport {f g : E → F} {c : E → ℝ} {A : E →L[ℝ] F}
    {x : E} {ε L : ℝ} (hε : 0 ≤ ε) (hf : HasFDerivAt f A x) (hc : DifferentiableAt ℝ c x)
    (hc₀ : 0 ≤ c x) (hc₁ : c x ≤ 1) (hL : ‖fderiv ℝ c x‖ ≤ L)
    (hg : x ∈ tsupport c →
      DifferentiableAt ℝ g x ∧ ‖fderiv ℝ g x - A‖ ≤ ε ∧ ‖g x - f x‖ ≤ ε) :
    ‖fderiv ℝ (fun y ↦ lineMap (f y) (g y) (c y)) x - A‖ ≤ (1 + L) * ε := by
  have hL₀ : 0 ≤ L := (norm_nonneg _).trans hL
  by_cases hx : x ∈ tsupport c
  · obtain ⟨hgd, hg', hgv⟩ := hg hx
    refine (norm_fderiv_lineMap_sub_le A hf.differentiableAt hgd hc hc₀ hc₁ hL).trans ?_
    rw [hf.fderiv, sub_self, norm_zero, max_eq_right (norm_nonneg _)]
    nlinarith [mul_le_mul_of_nonneg_left hgv hL₀]
  · rw [(hf.lineMap_of_eventuallyEq_zero (notMem_tsupport_iff_eventuallyEq.1 hx)).fderiv,
      sub_self, norm_zero]
    exact mul_nonneg (add_nonneg zero_le_one hL₀) hε

/-- The value on a vector `w` of `norm_fderiv_lineMap_sub_le`: if `0 ≤ c x ≤ 1` and
`‖fderiv ℝ c x‖ ≤ L`, then the derivative at `x` of `y ↦ lineMap (f y) (g y) (c y)`, minus `A`,
has norm on `w` at most the larger of the norms on `w` of `fderiv ℝ f x - A` and
`fderiv ℝ g x - A`, plus `L * ‖w‖ * ‖g x - f x‖`. -/
theorem norm_fderiv_lineMap_sub_apply_le {f g : E → F} {c : E → ℝ} (A : E →L[ℝ] F)
    {x : E} {L : ℝ} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hc : DifferentiableAt ℝ c x) (hc₀ : 0 ≤ c x) (hc₁ : c x ≤ 1) (hL : ‖fderiv ℝ c x‖ ≤ L)
    (w : E) :
    ‖(fderiv ℝ (fun y ↦ lineMap (f y) (g y) (c y)) x - A) w‖ ≤
      max ‖(fderiv ℝ f x - A) w‖ ‖(fderiv ℝ g x - A) w‖ + L * ‖w‖ * ‖g x - f x‖ := by
  rw [fderiv_lineMap hf hg hc]
  have h : (lineMap (fderiv ℝ f x) (fderiv ℝ g x) (c x) - A) w =
      lineMap ((fderiv ℝ f x - A) w) ((fderiv ℝ g x - A) w) (c x) := by
    simp only [AffineMap.lineMap_apply_module', sub_apply, add_apply, smul_apply,
      smul_sub]
    abel
  rw [sub_apply, add_apply, add_sub_right_comm,
    ← sub_apply, h, ContinuousLinearMap.smulRight_apply]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa using norm_lineMap_sub_le_max ((fderiv ℝ f x - A) w) ((fderiv ℝ g x - A) w) 0 hc₀ hc₁
  · rw [norm_smul]
    gcongr
    exact (fderiv ℝ c x).le_of_opNorm_le hL w

/-- The case of `norm_fderiv_lineMap_sub_le` where the scalar function is a cutoff `χ` in a
linear coordinate `ℓ`: if `0 ≤ χ (ℓ x) ≤ 1` and `|deriv χ (ℓ x)| ≤ L`, then the derivative at `x`
of `y ↦ lineMap (f y) (g y) (χ (ℓ y))` is at distance from `A` at most the larger of the
distances of `fderiv ℝ f x` and `fderiv ℝ g x` from `A`, plus `L * ‖ℓ‖ * ‖g x - f x‖`. -/
theorem norm_fderiv_lineMap_comp_sub_le {f g : E → F} {χ : ℝ → ℝ} (ℓ : E →L[ℝ] ℝ)
    (A : E →L[ℝ] F) {x : E} {L : ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (hχ : DifferentiableAt ℝ χ (ℓ x)) (hχ₀ : 0 ≤ χ (ℓ x))
    (hχ₁ : χ (ℓ x) ≤ 1) (hL : |deriv χ (ℓ x)| ≤ L) :
    ‖fderiv ℝ (fun y ↦ lineMap (f y) (g y) (χ (ℓ y))) x - A‖ ≤
      max ‖fderiv ℝ f x - A‖ ‖fderiv ℝ g x - A‖ + L * ‖ℓ‖ * ‖g x - f x‖ := by
  have hc : HasFDerivAt (fun y ↦ χ (ℓ y)) (deriv χ (ℓ x) • ℓ) x :=
    hχ.hasDerivAt.comp_hasFDerivAt x ℓ.hasFDerivAt
  refine norm_fderiv_lineMap_sub_le A hf hg hc.differentiableAt hχ₀ hχ₁ ?_
  rw [hc.fderiv, norm_smul, Real.norm_eq_abs]
  gcongr

end SymplecticGeometry

end
