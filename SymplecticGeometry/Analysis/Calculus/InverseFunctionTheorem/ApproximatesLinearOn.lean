/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
import TauCeti.Analysis.Calculus.ApproximatesLinearOn.Basic
import TauCeti.Analysis.Normed.Operator.Basic

/-!
# Moving an `ApproximatesLinearOn` estimate to another map

Mathlib's predicate `ApproximatesLinearOn f f' s c` says that
`‖f x - f y - f' (x - y)‖ ≤ c * ‖x - y‖` for all `x, y ∈ s`. This file gives ways to move such
an estimate to another map.

Three of them keep the constant `c`:

* `ApproximatesLinearOn.congr`: replace `f` by a map that agrees with it on `s`;
* `ApproximatesLinearOn.linearIsometry_comp`: compose on the left with a linear isometry `e'`,
  which replaces `f'` by `e' ∘ f'`;
* `ApproximatesLinearOn.comp_linearIsometry`: compose on the right with a linear isometry `e`,
  which replaces `f'` by `f' ∘ e` and `s` by its preimage under `e`.

So conjugating by linear isometry equivalences, such as `LinearIsometryEquiv.prodComm` for
`Prod.swap`, keeps the estimate.

A fourth, `ApproximatesLinearOn.comp`, composes two maps that both approximate linear maps, with
a constant made of the two constants and the norms of the linear maps.

The last one reads a map on a product. Let `j : X × Y ≃L[ℝ] W` be a continuous linear
equivalence and `L` an operator of `W` that `j` turns into a product `S × T` on the two axes. A
map of `W` whose derivative stays within `δ` of `L` on the image of a convex set `s`, read on
`X × Y` through `j`, approximates `S × T` on `s`, with a constant that is `δ` times the norms of
`j` and `j⁻¹`. This is the form in which the box estimates of the λ-lemma,
`SymplecticGeometry.exists_boxEstimates_of_approximatesLinearOn_prodMap`, take a map of a space
split into two complementary subspaces, `j` being `(x, y) ↦ x + y`. The proof conjugates by `j`
and applies Tau Ceti's `Convex.approximatesLinearOn_of_nnnorm_fderiv_sub_le`.

## Main results

* `ApproximatesLinearOn.congr`, `ApproximatesLinearOn.linearIsometry_comp`,
  `ApproximatesLinearOn.comp_linearIsometry`: the estimate for a map that agrees on `s`, and for
  compositions with linear isometries, with the same constant.
* `ApproximatesLinearOn.comp`: the estimate for `f ∘ g`, when `f` and `g` both approximate
  linear maps.
* `Convex.approximatesLinearOn_prodMap_of_nnnorm_fderiv_sub_le`: on a convex set of `X × Y`, a map
  of `W` whose derivative is within `δ` of an operator `L`, read through an equivalence
  `j : X × Y ≃L[ℝ] W`, approximates the product of the restrictions of `L` with constant
  `‖j⁻¹‖₊ * ‖j‖₊ * δ`.
-/

public section

open Set

namespace ApproximatesLinearOn

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H]
  {f g : E → F} {f' : E →L[𝕜] F} {s : Set E} {c : NNReal}

/-- A map that agrees on `s` with a map approximating `f'` on `s` approximates `f'` on `s`, with
the same constant. -/
theorem congr (hf : ApproximatesLinearOn f f' s c) (h : EqOn f g s) :
    ApproximatesLinearOn g f' s c := fun x hx y hy ↦ by
  rw [← h hx, ← h hy]
  exact hf _ hx _ hy

/-- Composing on the left with a linear isometry `e'` keeps the estimate: `e' ∘ f` approximates
`e' ∘ f'` on `s`, with the same constant. -/
theorem linearIsometry_comp (hf : ApproximatesLinearOn f f' s c) (e' : F →ₗᵢ[𝕜] H) :
    ApproximatesLinearOn (e' ∘ f) (e'.toContinuousLinearMap.comp f') s c := fun x hx y hy ↦ by
  simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, ← map_sub, e'.norm_map] using hf _ hx _ hy

/-- Composing on the right with a linear isometry `e` keeps the estimate: `f ∘ e` approximates
`f' ∘ e` on the preimage of `s` under `e`, with the same constant. -/
theorem comp_linearIsometry (hf : ApproximatesLinearOn f f' s c) (e : G →ₗᵢ[𝕜] E) :
    ApproximatesLinearOn (f ∘ e) (f'.comp e.toContinuousLinearMap) (e ⁻¹' s) c :=
  fun x hx y hy ↦ by
    have h := hf _ hx _ hy
    rw [← map_sub, e.norm_map] at h
    simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, map_sub] using h

/-- **Composition.** If `f` approximates `f'` on `s` with constant `c`, and `g` approximates `g'`
on `t` with constant `d` and maps `t` into `s`, then `f ∘ g` approximates `f' ∘ g'` on `t`, with
constant `c * (‖g'‖₊ + d) + ‖f'‖₊ * d`. -/
theorem comp {g : G → E} {g' : G →L[𝕜] E} {t : Set G} {d : NNReal}
    (hf : ApproximatesLinearOn f f' s c) (hg : ApproximatesLinearOn g g' t d)
    (hgt : MapsTo g t s) :
    ApproximatesLinearOn (f ∘ g) (f'.comp g') t (c * (‖g'‖₊ + d) + ‖f'‖₊ * d) :=
  fun x hx y hy ↦ by
    have h₁ := hf _ (hgt hx) _ (hgt hy)
    have h₂ := hg _ hx _ hy
    have h₃ : ‖g x - g y‖ ≤ (‖g'‖ + d) * ‖x - y‖ :=
      calc ‖g x - g y‖ = ‖(g x - g y - g' (x - y)) + g' (x - y)‖ := by rw [sub_add_cancel]
        _ ≤ d * ‖x - y‖ + ‖g'‖ * ‖x - y‖ := norm_add_le_of_le h₂ (g'.le_opNorm _)
        _ = (‖g'‖ + d) * ‖x - y‖ := by ring
    calc ‖(f ∘ g) x - (f ∘ g) y - f'.comp g' (x - y)‖
        = ‖(f (g x) - f (g y) - f' (g x - g y)) + f' (g x - g y - g' (x - y))‖ := by
          rw [map_sub f' (g x - g y), Function.comp_apply, Function.comp_apply,
            ContinuousLinearMap.comp_apply]
          congr 1
          abel
      _ ≤ c * ‖g x - g y‖ + ‖f'‖ * (d * ‖x - y‖) :=
          norm_add_le_of_le h₁ ((f'.le_opNorm _).trans (by gcongr))
      _ ≤ c * ((‖g'‖ + d) * ‖x - y‖) + ‖f'‖ * (d * ‖x - y‖) := by gcongr
      _ = (c * (‖g'‖₊ + d) + ‖f'‖₊ * d : NNReal) * ‖x - y‖ := by push_cast; ring

end ApproximatesLinearOn

open scoped NNReal

/-- **A map close to an operator, read on a product.** Let `j : X × Y ≃L[ℝ] W` be a continuous
linear equivalence, `L` an operator of `W`, and `S` and `T` operators of `X` and `Y` that `j`
intertwines with `L` on the two axes. Let `s` be a convex set of `X × Y` and `G : W → W` a map
that is differentiable at `j p`, with `‖fderiv ℝ G (j p) - L‖₊ ≤ δ`, for every `p ∈ s`. Then
every `F : X × Y → X × Y` with `j (F p) = G (j p)` on `s` approximates `S × T` on `s` with
constant `‖j⁻¹‖₊ * ‖j‖₊ * δ`. For complementary subspaces `X` and `Y` of `W`, `j` is the splitting
`(x, y) ↦ x + y`. -/
theorem Convex.approximatesLinearOn_prodMap_of_nnnorm_fderiv_sub_le {X Y W : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (j : (X × Y) ≃L[ℝ] W) {L : W →L[ℝ] W}
    {S : X →L[ℝ] X} {T : Y →L[ℝ] Y} (hS : ∀ x, j (S x, 0) = L (j (x, 0)))
    (hT : ∀ y, j (0, T y) = L (j (0, y))) {s : Set (X × Y)} (hs : Convex ℝ s) {G : W → W}
    {δ : ℝ≥0} (hG : ∀ p ∈ s, DifferentiableAt ℝ G (j p) ∧ ‖fderiv ℝ G (j p) - L‖₊ ≤ δ)
    {F : X × Y → X × Y} (hF : ∀ p ∈ s, j (F p) = G (j p)) :
    ApproximatesLinearOn F (S.prodMap T) s
      (‖(j.symm : W →L[ℝ] X × Y)‖₊ * ‖(j : X × Y →L[ℝ] W)‖₊ * δ) := by
  -- On `s`, `F` is `j⁻¹ ∘ G ∘ j`, and `S × T` is `j⁻¹ ∘ L ∘ j`.
  have hFj : ∀ p ∈ s, F p = j.symm (G (j p)) := fun p hp ↦ by rw [j.eq_symm_apply, hF p hp]
  have hL : S.prodMap T = (j.symm : W →L[ℝ] X × Y).comp (L.comp (j : X × Y →L[ℝ] W)) :=
    ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ by
      have hp (a : X) (b : Y) : ((a, b) : X × Y) = (a, 0) + (0, b) := by simp
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe, j.eq_symm_apply,
        ContinuousLinearMap.coe_prodMap', Prod.map_apply, hp, hp a, map_add, map_add, map_add,
        hS, hT]
  have hd : ∀ p ∈ s, HasFDerivAt (fun p ↦ j.symm (G (j p)))
      ((j.symm : W →L[ℝ] X × Y).comp ((fderiv ℝ G (j p)).comp (j : X × Y →L[ℝ] W))) p :=
    fun p hp ↦ j.symm.hasFDerivAt.comp p ((hG p hp).1.hasFDerivAt.comp p j.hasFDerivAt)
  have hb : ∀ p ∈ s, ‖fderiv ℝ (fun p ↦ j.symm (G (j p))) p - S.prodMap T‖₊ ≤
      ‖(j.symm : W →L[ℝ] X × Y)‖₊ * ‖(j : X × Y →L[ℝ] W)‖₊ * δ := fun p hp ↦ by
    rw [(hd p hp).fderiv, hL, ← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp,
      ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_mul, NNReal.coe_mul, coe_nnNorm, coe_nnNorm]
    calc _ ≤ ‖(j.symm : W →L[ℝ] X × Y)‖ * ‖fderiv ℝ G (j p) - L‖ * ‖(j : X × Y →L[ℝ] W)‖ :=
          ContinuousLinearMap.opNorm_comp_comp_le _ _ _
      _ ≤ ‖(j.symm : W →L[ℝ] X × Y)‖ * δ * ‖(j : X × Y →L[ℝ] W)‖ := by
          gcongr
          exact NNReal.coe_le_coe.2 (hG p hp).2
      _ = _ := by ring
  exact (hs.approximatesLinearOn_of_nnnorm_fderiv_sub_le
    (fun p hp ↦ (hd p hp).differentiableAt) hb).congr fun p hp ↦ (hFj p hp).symm

end
