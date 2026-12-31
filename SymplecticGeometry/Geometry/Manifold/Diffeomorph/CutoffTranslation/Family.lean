/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Diffeomorph.CutoffTranslation
import TauCeti.Analysis.Calculus.InverseFunctionTheorem.Parametric

/-!
# The cut-off translation as a family in the displacements

For a bump `χ : ContDiffBump (0 : E)` and centres `a : ι → E`, the cut-off translation
`z ↦ z + Σ i, χ (z - a i) • d i` of `SymplecticGeometry.cutoffTranslation` depends on the
displacements `d : ι → E`. This file shows that it and its inverse depend smoothly on `d` and the
point together.

The forward map `(d, z) ↦ z + cutoffDisplacement χ a d z` is `C^n` on `(ι → E) × E`. On the open
set of displacements with `L * Σ i, ‖d i‖ < 1 / 2`, where `L` is a Lipschitz constant of `χ`,
every displacement field is `2⁻¹`-Lipschitz, so the inverses are jointly continuous by Tau Ceti's
`LipschitzWith.continuous_idAddHomeomorph_symm`. They are jointly `C^n` by Tau Ceti's parametric
inverse function theorem `ContDiffOn.parametric_invFun`, applied to
`(d, z) ↦ z + cutoffDisplacement χ a d z` as in the proof of Tau Ceti's
`LipschitzWith.contDiffAt_idAddSmulHomeomorph_symm`, whose perturbations `w p • u` do not cover
this family. The smoothness is stated for the function
`(d, y) ↦ invFun (fun x ↦ x + cutoffDisplacement χ a d x) y`, defined for every `d`, which is the
inverse of the cut-off translation for small `d` (`cutoffTranslation_symm_apply_eq_invFun`).

## Main results

* `SymplecticGeometry.contDiff_cutoffDisplacement_uncurry`,
  `SymplecticGeometry.contDiff_add_cutoffDisplacement_uncurry`: the displacement field and the
  forward map are jointly `C^n` in `(d, z)`.
* `SymplecticGeometry.continuous_cutoffTranslation_symm`: the inverse is jointly continuous on
  the small displacements times `E`.
* `SymplecticGeometry.contDiffOn_invFun_add_cutoffDisplacement`: the inverse is jointly `C^n` on
  the open set of small displacements times `E`.
-/

public section

open Set Function
open scoped Manifold ContDiff NNReal

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
  {ι : Type*} [Fintype ι] (χ : ContDiffBump (0 : E)) (a : ι → E)

/-- The displacement field `(d, z) ↦ Σ i, χ (z - a i) • d i` is jointly `C^n` in the
displacements and the point. -/
theorem contDiff_cutoffDisplacement_uncurry {n : ℕ∞} :
    ContDiff ℝ n fun q : (ι → E) × E ↦ cutoffDisplacement χ a q.1 q.2 := by
  simp_rw [cutoffDisplacement_apply]
  refine ContDiff.sum fun i _ ↦ ContDiff.smul ?_ ?_
  · exact χ.contDiff.comp ((contDiff_snd (E := ι → E)).sub contDiff_const)
  · exact (contDiff_pi.1 contDiff_id i).comp contDiff_fst

/-- The forward map `(d, z) ↦ z + Σ i, χ (z - a i) • d i` of the cut-off translations is jointly
`C^n` in the displacements and the point. -/
theorem contDiff_add_cutoffDisplacement_uncurry {n : ℕ∞} :
    ContDiff ℝ n fun q : (ι → E) × E ↦ q.2 + cutoffDisplacement χ a q.1 q.2 :=
  contDiff_snd.add (contDiff_cutoffDisplacement_uncurry χ a)

variable [CompleteSpace E] {χ a} {L : ℝ≥0} {n : ℕ∞}

/-- For small displacements, the inverse of the cut-off translation is the inverse
`Function.invFun` of the map `x ↦ x + cutoffDisplacement χ a d x`. -/
theorem cutoffTranslation_symm_apply_eq_invFun (hL : LipschitzWith L χ)
    {d : ι → E} (hd : L * ∑ i, ‖d i‖ < 1 / 2) (hn : 1 ≤ n) (y : E) :
    (cutoffTranslation χ a d hL hd hn).symm y =
      invFun (fun x ↦ x + cutoffDisplacement χ a d x) y := by
  have hf : Injective fun x ↦ x + cutoffDisplacement χ a d x := by
    simpa only [Diffeomorph.coe_toHomeomorph, coe_cutoffTranslation] using
      (cutoffTranslation χ a d hL hd hn).toHomeomorph.injective
  refine congrFun (invFun_eq_of_injective_of_rightInverse hf fun z ↦ ?_).symm y
  rw [← cutoffTranslation_apply hL hd hn, Diffeomorph.apply_symm_apply]

variable (hL : LipschitzWith L χ) (hn : 1 ≤ n)
include hL hn

/-- The inverses of the cut-off translations are jointly continuous in the small displacements
and the point. -/
theorem continuous_cutoffTranslation_symm :
    Continuous fun q : {d : ι → E // L * ∑ i, ‖d i‖ < 1 / 2} × E ↦
      (cutoffTranslation χ a q.1 hL q.1.property hn).symm q.2 := by
  have hv : Continuous fun q : {d : ι → E // L * ∑ i, ‖d i‖ < 1 / 2} × E ↦
      cutoffDisplacement χ a q.1 q.2 :=
    (contDiff_cutoffDisplacement_uncurry χ a (n := 0)).continuous.comp
      (continuous_subtypeVal.prodMap continuous_id)
  refine (LipschitzWith.continuous_idAddHomeomorph_symm (𝕜 := ℝ)
    (fun d : {d : ι → E // L * ∑ i, ‖d i‖ < 1 / 2} ↦
      lipschitzWith_inv_two_cutoffDisplacement χ a d hL d.property) (by norm_num) hv).congr
    fun q ↦ ?_
  rw [cutoffTranslation_def, LipschitzWith.idAddDiffeomorph_symm_apply]

/-- The inverses of the cut-off translations are jointly `C^n` in the displacements and the
point on the open set of small displacements times `E`. They are written there with
`Function.invFun`, which is the inverse of the cut-off translation by
`cutoffTranslation_symm_apply_eq_invFun`. -/
theorem contDiffOn_invFun_add_cutoffDisplacement :
    ContDiffOn ℝ n (fun q : (ι → E) × E ↦ invFun (fun x ↦ x + cutoffDisplacement χ a q.1 x) q.2)
      ({d : ι → E | L * ∑ i, ‖d i‖ < 1 / 2} ×ˢ univ) := by
  have hn' : (1 : WithTop ℕ∞) ≤ n := by exact_mod_cast hn
  refine (contDiff_add_cutoffDisplacement_uncurry χ a).contDiffOn.parametric_invFun
    (isOpen_setOf_mul_sum_norm_lt (L : ℝ)) hn' (fun d hd ↦ ?_) fun d hd x ↦ ?_
  · have h := (cutoffTranslation χ a d hL hd hn).toHomeomorph.bijective
    rwa [Diffeomorph.coe_toHomeomorph, coe_cutoffTranslation] at h
  · have hlip := lipschitzWith_inv_two_cutoffDisplacement χ a d hL hd
    rw [(hlip.hasFDerivAt_id_add (𝕜 := ℝ) (by norm_num)
      ((contDiff_cutoffDisplacement χ a d (n := 1)).differentiable one_ne_zero x)).fderiv]
    exact ⟨_, rfl⟩

end SymplecticGeometry

end
