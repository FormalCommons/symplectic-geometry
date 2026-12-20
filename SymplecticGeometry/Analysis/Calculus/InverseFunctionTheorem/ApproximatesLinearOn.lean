/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import TauCeti.Analysis.Calculus.ApproximatesLinearOn.Basic
import TauCeti.Analysis.Normed.Operator.Basic

/-!
# Maps close to an operator, read on a product

Let `j : X × Y ≃L[ℝ] W` be a continuous linear equivalence and `L` an operator of `W` that `j`
turns into a product `S × T` on the two axes. A map of `W` whose derivative stays within `δ` of
`L` on the image of a convex set `s`, read on `X × Y` through `j`, approximates `S × T` on `s`,
with a constant that is `δ` times the norms of `j` and `j⁻¹`. This is the form in which the box
estimates of the λ-lemma, `SymplecticGeometry.exists_boxEstimates_of_approximatesLinearOn_prodMap`,
take a map of a space split into two complementary subspaces, `j` being `(x, y) ↦ x + y`.

The proof conjugates by `j` and applies Tau Ceti's
`Convex.approximatesLinearOn_of_nnnorm_fderiv_sub_le`.

## Main results

* `Convex.approximatesLinearOn_prodMap_of_nnnorm_fderiv_sub_le`: on a convex set of `X × Y`, a map
  of `W` whose derivative is within `δ` of an operator `L`, read through an equivalence
  `j : X × Y ≃L[ℝ] W`, approximates the product of the restrictions of `L` with constant
  `‖j⁻¹‖₊ * ‖j‖₊ * δ`.
-/

public section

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
  have happ := hs.approximatesLinearOn_of_nnnorm_fderiv_sub_le
    (fun p hp ↦ (hd p hp).differentiableAt) hb
  exact fun x hx y hy ↦ by
    rw [hFj x hx, hFj y hy]
    exact happ x hx y hy

end
