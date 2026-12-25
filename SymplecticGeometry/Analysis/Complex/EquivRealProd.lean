/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.Complex.ClosedAnnulus
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Complex.EquivRealProd

/-!
# Annuli of `ℂ` read in real coordinates

An annulus of `ℂ`, read in the real coordinates `Complex.equivRealProdCLM`, is compared with
balls of `ℝ × ℝ`, which are balls for the sup norm. Since the norm of `ℂ` lies between the sup
norm and twice it (Tau Ceti's `TauCeti.norm_equivRealProdCLM_sub_le` and
`TauCeti.norm_sub_equivRealProdCLM_symm_le_two_mul`), the annulus `a ≤ |w - σ| ≤ b` lies in the
square of radius `b + d` about any point `c` with `‖σ - c‖ < d`, and outside the square of radius
`a / 2` about `σ`. In the other direction, the square of radius `b` about `c` minus the square of
radius `a` about `σ` lies in the annulus `a ≤ |w - σ| ≤ 2 (b + d)`. For `κ > 0`, the annulus of
radii `κ a` and `κ b` about `σ` is also the image of the annulus `Complex.closedAnnulus a b`
about `0` under `y ↦ σ + κ y`. Finally, if centres `sₖ` tend to `z`, radii `Rₖ` tend to `0` and
`U` is a neighbourhood of `z`, then the discs `|w - sₖ| ≤ Rₖ` eventually lie in `U`, by Tau Ceti's
`TauCeti.eventually_forall_equivRealProdCLM_mem_closedBall`; hence for all small enough `ρ > 0`
the discs `|w - sₖ| ≤ ρ` eventually lie in `U`. The homothety `w ↦ k w` of `ℂ`, `k ≠ 0`, read in
the real coordinates, is a proper map. A bounded set of `ℝ × ℝ` lies in the real coordinates of
a disc about `0`.

## Main results

* `Complex.preimage_equivRealProdCLM_symm_setOf_le_norm_sub_le_subset`: that containment;
* `Complex.ball_sdiff_ball_subset_preimage_equivRealProdCLM_symm_setOf_le_norm_sub_le`: the
  containment in the other direction;
* `Complex.preimage_equivRealProdCLM_symm_setOf_le_norm_sub_le_eq_image`: that image;
* `Complex.eventually_forall_norm_sub_le_mem`: discs about converging centres, of radii tending
  to `0`, eventually lie in a neighbourhood of the limit;
* `Complex.eventually_nhdsGT_eventually_forall_norm_sub_le_mem`: the same for discs of each small
  enough fixed radius;
* `Complex.tendsto_equivRealProdCLM_smul_cocompact`: the homothety `w ↦ k w`, `k ≠ 0`, read in
  the real coordinates, tends to infinity at infinity;
* `Complex.exists_subset_preimage_equivRealProdCLM_symm_ball`: a bounded set of `ℝ × ℝ` lies in
  the real coordinates of a disc of `ℂ` about `0`;
* `Complex.fderiv_comp_im_prod`, `Complex.norm_fderiv_comp_im_prod_le` and
  `Complex.norm_fderiv_comp_im_prod_le_of_norm_fderiv_apply_le`: the chain rule for
  `z ↦ g (z.im, w z)`, a map on `ℝ × V` read on `ℂ` along its first coordinate, and two bounds
  on its derivative.
-/

public section

open Filter Metric Topology

namespace Complex

/-- The annulus `a ≤ |w - σ| ≤ b` of `ℂ`, read in the real coordinates, lies in the sup-norm
ball of radius `b + d` about any point `c` with `‖σ - c‖ < d`, and outside the sup-norm ball of
radius `a / 2` about `σ`. -/
theorem preimage_equivRealProdCLM_symm_setOf_le_norm_sub_le_subset {σ c : ℝ × ℝ} {a b d : ℝ}
    (h : ‖σ - c‖ < d) :
    equivRealProdCLM.symm ⁻¹'
        {w : ℂ | a ≤ ‖w - equivRealProdCLM.symm σ‖ ∧ ‖w - equivRealProdCLM.symm σ‖ ≤ b} ⊆
      ball c (b + d) \ ball σ (a / 2) := by
  rintro y ⟨hw₁, hw₂⟩
  have hy₁ := (TauCeti.norm_equivRealProdCLM_sub_le _ σ).trans hw₂
  have hy₂ := hw₁.trans (TauCeti.norm_sub_equivRealProdCLM_symm_le_two_mul _ σ)
  simp only [ContinuousLinearEquiv.apply_symm_apply] at hy₁ hy₂
  have h₁ := norm_sub_le_norm_sub_add_norm_sub y σ c
  simp only [Set.mem_sdiff, mem_ball, dist_eq_norm, not_lt]
  constructor <;> linarith

/-- The sup-norm ball of radius `b` about `c` minus the sup-norm ball of radius `a` about `σ`,
for `‖σ - c‖ ≤ d`, lies in the annulus `a ≤ |w - σ| ≤ 2 (b + d)` of `ℂ`, read in the real
coordinates. -/
theorem ball_sdiff_ball_subset_preimage_equivRealProdCLM_symm_setOf_le_norm_sub_le
    {σ c : ℝ × ℝ} {a b d : ℝ} (h : ‖σ - c‖ ≤ d) :
    ball c b \ ball σ a ⊆ equivRealProdCLM.symm ⁻¹'
      {w : ℂ | a ≤ ‖w - equivRealProdCLM.symm σ‖ ∧
        ‖w - equivRealProdCLM.symm σ‖ ≤ 2 * (b + d)} := by
  rintro y ⟨hy₁, hy₂⟩
  simp only [mem_ball, dist_eq_norm, not_lt] at hy₁ hy₂
  have h₁ := TauCeti.norm_le_norm_equivRealProdCLM_symm (y - σ)
  have h₂ := TauCeti.norm_equivRealProdCLM_symm_le_two_mul (y - σ)
  have h₃ := norm_sub_le_norm_sub_add_norm_sub y c σ
  rw [map_sub] at h₁ h₂
  rw [norm_sub_rev c σ] at h₃
  exact ⟨by linarith, by linarith⟩

/-- For `κ > 0`, the annulus `κ a ≤ |w - σ| ≤ κ b` of `ℂ`, read in the real coordinates, is the
image of the annulus `closedAnnulus a b`, where `a ≤ |w| ≤ b`, under the homothety
`y ↦ σ + κ y` of `ℝ × ℝ`. -/
theorem preimage_equivRealProdCLM_symm_setOf_le_norm_sub_le_eq_image (σ : ℝ × ℝ) {κ : ℝ}
    (hκ : 0 < κ) (a b : ℝ) :
    equivRealProdCLM.symm ⁻¹'
        {w : ℂ | κ * a ≤ ‖w - equivRealProdCLM.symm σ‖ ∧
          ‖w - equivRealProdCLM.symm σ‖ ≤ κ * b} =
      (fun y ↦ σ + κ • y) '' (equivRealProdCLM.symm ⁻¹' closedAnnulus a b) := by
  ext y
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_image, mem_closedAnnulus]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨κ⁻¹ • (y - σ), ?_, by rw [smul_inv_smul₀ hκ.ne', add_sub_cancel]⟩
    rw [map_smul, map_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hκ.le),
      le_inv_mul_iff₀ hκ, inv_mul_le_iff₀ hκ]
    exact ⟨h₁, h₂⟩
  · rintro ⟨x, ⟨h₁, h₂⟩, rfl⟩
    rw [map_add, add_sub_cancel_left, map_smul, norm_smul, Real.norm_of_nonneg hκ.le]
    exact ⟨mul_le_mul_of_nonneg_left h₁ hκ.le, mul_le_mul_of_nonneg_left h₂ hκ.le⟩

/-- If the centres `s k` tend to `z` along `l`, the radii `R k` tend to `0` and `U` is a
neighbourhood of `z`, then eventually along `l` the closed disc `|w - s k| ≤ R k` of `ℂ`, read in
the real coordinates, lies in `U`. This is Tau Ceti's
`TauCeti.eventually_forall_equivRealProdCLM_mem_closedBall`, with a neighbourhood of `z` in place
of a closed ball about it. -/
theorem eventually_forall_norm_sub_le_mem {ι : Type*} {l : Filter ι} {s : ι → ℝ × ℝ}
    {R : ι → ℝ} {z : ℝ × ℝ} {U : Set (ℝ × ℝ)} (hs : Tendsto s l (𝓝 z)) (hR : Tendsto R l (𝓝 0))
    (hU : U ∈ 𝓝 z) :
    ∀ᶠ k in l, ∀ w : ℂ, ‖w - equivRealProdCLM.symm (s k)‖ ≤ R k → equivRealProdCLM w ∈ U := by
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1 hU
  refine (TauCeti.eventually_forall_equivRealProdCLM_mem_closedBall
    (p := fun k ↦ equivRealProdCLM.symm (s k)) ?_ hR hr).mono fun _ hk w hw ↦ hrU (hk w hw)
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using hs

/-- If the centres `s k` tend to `z` along `l` and `U` is a neighbourhood of `z`, then for every
small enough `ρ > 0`, eventually along `l` the closed disc `|w - s k| ≤ ρ` of `ℂ`, read in the
real coordinates, lies in `U`. This is `Complex.eventually_forall_norm_sub_le_mem` along
`𝓝[>] 0 ×ˢ l`, with the radius as the first coordinate. -/
theorem eventually_nhdsGT_eventually_forall_norm_sub_le_mem {ι : Type*} {l : Filter ι}
    {s : ι → ℝ × ℝ} {z : ℝ × ℝ} {U : Set (ℝ × ℝ)} (hs : Tendsto s l (𝓝 z)) (hU : U ∈ 𝓝 z) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ k in l, ∀ w : ℂ,
      ‖w - equivRealProdCLM.symm (s k)‖ ≤ ρ → equivRealProdCLM w ∈ U :=
  (eventually_forall_norm_sub_le_mem (l := 𝓝[>] (0 : ℝ) ×ˢ l) (s := fun x ↦ s x.2)
    (R := Prod.fst) (hs.comp tendsto_snd) (tendsto_fst.mono_right nhdsWithin_le_nhds) hU).curry

/-- For `k ≠ 0`, the homothety `w ↦ k w` of `ℂ` followed by the real coordinates is proper: it
tends to infinity at infinity. -/
theorem tendsto_equivRealProdCLM_smul_cocompact {k : ℝ} (hk : k ≠ 0) :
    Tendsto (fun w : ℂ ↦ equivRealProdCLM (k • w)) (cocompact ℂ) (cocompact (ℝ × ℝ)) :=
  equivRealProdCLM.toHomeomorph.isClosedEmbedding.tendsto_cocompact.comp
    (Homeomorph.smulOfNeZero k hk).isClosedEmbedding.tendsto_cocompact

/-- A bounded set of `ℝ × ℝ`, such as a finite one, lies in the real coordinates of a disc of
`ℂ` about `0`: some radius `R` has an open disc whose preimage under the real coordinates holds
it. -/
theorem exists_subset_preimage_equivRealProdCLM_symm_ball {s : Set (ℝ × ℝ)}
    (hs : Bornology.IsBounded s) : ∃ R, s ⊆ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) R := by
  obtain ⟨R, hR⟩ := (equivRealProdCLM.symm.lipschitzWith.isBounded_image hs).subset_ball 0
  exact ⟨R, Set.image_subset_iff.1 hR⟩

section CompImProd

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- The chain rule for `z ↦ g (z.im, w z)`, a map on `ℝ × V` read on `ℂ` along its first
coordinate. -/
theorem fderiv_comp_im_prod {g : ℝ × V → E} {w : ℂ → V} {z : ℂ}
    (hg : DifferentiableAt ℝ g (z.im, w z)) (hw : DifferentiableAt ℝ w z) :
    fderiv ℝ (fun z ↦ g (z.im, w z)) z = fderiv ℝ g (z.im, w z) ∘L (imCLM.prod (fderiv ℝ w z)) :=
  (hg.hasFDerivAt.comp z (imCLM.hasFDerivAt.prodMk hw.hasFDerivAt)).fderiv

/-- The derivative of `z ↦ g (z.im, w z)` is at most `‖Dg‖ (1 + ‖Dw‖)`. -/
theorem norm_fderiv_comp_im_prod_le {g : ℝ × V → E} {w : ℂ → V} {z : ℂ}
    (hg : DifferentiableAt ℝ g (z.im, w z)) (hw : DifferentiableAt ℝ w z) :
    ‖fderiv ℝ (fun z ↦ g (z.im, w z)) z‖ ≤ ‖fderiv ℝ g (z.im, w z)‖ * (1 + ‖fderiv ℝ w z‖) := by
  rw [fderiv_comp_im_prod hg hw]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [ContinuousLinearMap.opNorm_prod, Prod.norm_def, imCLM_norm]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left zero_le_one)

/-- The derivative of `z ↦ g (z.im, w z)` is at most `B + ‖Dg‖ ‖Dw‖`, where `B` bounds the
derivative `∂ₜ g = Dg (1, 0)` of `g` in its first variable at `(z.im, w z)`. This is sharper
than `norm_fderiv_comp_im_prod_le` where `∂ₜ g` is small, as near `ℝ × {0}` for a `g` that
vanishes there. -/
theorem norm_fderiv_comp_im_prod_le_of_norm_fderiv_apply_le {g : ℝ × V → E} {w : ℂ → V}
    {z : ℂ} {B : ℝ} (hg : DifferentiableAt ℝ g (z.im, w z)) (hw : DifferentiableAt ℝ w z)
    (hB : ‖fderiv ℝ g (z.im, w z) (1, 0)‖ ≤ B) :
    ‖fderiv ℝ (fun z ↦ g (z.im, w z)) z‖ ≤ B + ‖fderiv ℝ g (z.im, w z)‖ * ‖fderiv ℝ w z‖ := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  rw [fderiv_comp_im_prod hg hw]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  have hsplit : (imCLM.prod (fderiv ℝ w z)) h =
      h.im • ((1 : ℝ), (0 : V)) + (0, fderiv ℝ w z h) := by
    ext <;> simp
  rw [ContinuousLinearMap.comp_apply, hsplit, map_add, map_smul, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul hB (abs_im_le_norm h) (abs_nonneg _) hB0
  · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), mul_assoc]
    exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)

end CompImProd

end Complex

end
