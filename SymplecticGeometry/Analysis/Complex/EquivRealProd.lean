/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.Complex.ClosedAnnulus
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Normed.Operator.Prod
import SymplecticGeometry.Analysis.Calculus.FDeriv.Prod.Basic
import TauCeti.Analysis.Calculus.SecondDerivative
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
the discs `|w - sₖ| ≤ ρ` eventually lie in `U`. A bounded set of `ℝ × ℝ` lies in the real
coordinates of a disc about `0`, and the open disc of radius `R` about `0` lies in the closed
square of radius `R`. The real coordinates, as a continuous linear map, have norm one.

## Main results

* `Complex.preimage_equivRealProdCLM_symm_setOf_le_norm_sub_le_subset`: that containment;
* `Complex.ball_sdiff_ball_subset_preimage_equivRealProdCLM_symm_setOf_le_norm_sub_le`: the
  containment in the other direction;
* `Complex.preimage_equivRealProdCLM_symm_setOf_le_norm_sub_le_eq_image`: that image;
* `Complex.eventually_forall_norm_sub_le_mem`: discs about converging centres, of radii tending
  to `0`, eventually lie in a neighbourhood of the limit;
* `Complex.eventually_nhdsGT_eventually_forall_norm_sub_le_mem`: the same for discs of each small
  enough fixed radius;
* `Complex.exists_subset_preimage_equivRealProdCLM_symm_ball`: a bounded set of `ℝ × ℝ` lies in
  the real coordinates of a disc of `ℂ` about `0`;
* `Complex.preimage_equivRealProdCLM_symm_ball_subset_closedBall`: the open disc of radius `R`
  about `0`, read in the real coordinates, lies in the closed square of radius `R`;
* `Complex.equivRealProdCLM_norm`: the real coordinates have operator norm one;
* `Complex.tendsto_norm_inv_sub_div_atTop_iff`: near a point `W ≠ 0`, inversion changes
  distances, measured in the real coordinates, by a factor that stays between two positive
  constants, so the distances of two sequences, divided by the same positive scales, tend to
  infinity together with those of their inverses;
* `Complex.fderiv_comp_im_prod`, `Complex.norm_fderiv_comp_im_prod_le` and
  `Complex.norm_fderiv_comp_im_prod_le_of_norm_fderiv_apply_le`: the chain rule for
  `z ↦ g (z.im, w z)`, a map on `ℝ × V` read on `ℂ` along its first coordinate, and two bounds
  on its derivative.
* `Complex.fderiv_fderiv_comp_im_prod_apply`, `Complex.norm_fderiv_fderiv_comp_im_prod_le` and
  `Complex.norm_fderiv_fderiv_comp_im_prod_le_of_norm_fderiv_fderiv_apply_le`: the second-order
  chain rule for the same maps, from Tau Ceti's `TauCeti.fderiv_fderiv_comp_apply`, and two
  bounds on their second derivative.
* `DifferentiableOn.differentiableAt_apply_re_im` and `ContDiffOn.contDiffAt_apply_re_im`: a map
  that is differentiable, or `Cⁿ`, on an open set `s` of `ℝ × ℝ` is so, read on `ℂ`, at each `z`
  with `(z.re, z.im) ∈ s`.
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
  have h₁ := TauCeti.norm_sub_le_norm_equivRealProdCLM_symm_sub y σ
  have h₂ := TauCeti.norm_equivRealProdCLM_symm_sub_le_two_mul y σ
  have h₃ := norm_sub_le_norm_sub_add_norm_sub y c σ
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

/-- A bounded set of `ℝ × ℝ`, such as a finite one, lies in the real coordinates of a disc of
`ℂ` about `0`: some radius `R` has an open disc whose preimage under the real coordinates holds
it. -/
theorem exists_subset_preimage_equivRealProdCLM_symm_ball {s : Set (ℝ × ℝ)}
    (hs : Bornology.IsBounded s) : ∃ R, s ⊆ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) R := by
  obtain ⟨R, hR⟩ := (equivRealProdCLM.symm.lipschitzWith.isBounded_image hs).subset_ball 0
  exact ⟨R, Set.image_subset_iff.1 hR⟩

/-- The open disc of radius `R` about `0` of `ℂ`, read in the real coordinates, lies in the
closed ball of radius `R` about `0` of `ℝ × ℝ`, a square for the sup norm. This is Tau Ceti's
`TauCeti.setOf_norm_equivRealProdCLM_symm_le_subset_closedBall`, for the open disc. -/
theorem preimage_equivRealProdCLM_symm_ball_subset_closedBall (R : ℝ) :
    equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) R ⊆ closedBall 0 R := fun _ hy ↦
  TauCeti.setOf_norm_equivRealProdCLM_symm_le_subset_closedBall R (mem_ball_zero_iff.1 hy).le

/-- The real coordinates `Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ` have operator norm one, for
the sup norm of `ℝ × ℝ`. The bound by one is Mathlib's pointwise `Complex.equivRealProd_apply_le`,
and the norm is attained at `1`. -/
@[simp]
theorem equivRealProdCLM_norm : ‖(equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
    simpa using equivRealProd_apply_le z) ?_
  simpa using (equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).le_opNorm 1

/-- **Inversion near a nonzero point changes distances by a bounded factor.** Let `W ≠ 0`, and let
`p ν` tend to `W⁻¹` and `M ν` tend to `W` along `l`. For eventually positive `δ ν`, the distances
`‖(p ν)⁻¹ - M ν‖` in `ℝ × ℝ`, divided by `δ ν`, tend to infinity along `l` if and only if the
distances `‖p ν - (M ν)⁻¹‖` between the inverses, divided by `δ ν`, do: eventually their ratio
stays between two positive constants, since `(p ν)⁻¹ - M ν = (p ν - (M ν)⁻¹) * -(M ν / p ν)`. -/
theorem tendsto_norm_inv_sub_div_atTop_iff {α : Type*} {l : Filter α} {p M : α → ℂ} {W : ℂ}
    (hW : W ≠ 0) (hp : Tendsto p l (𝓝 W⁻¹)) (hM : Tendsto M l (𝓝 W)) {δ : α → ℝ}
    (hδ : ∀ᶠ ν in l, 0 < δ ν) :
    Tendsto (fun ν ↦ ‖equivRealProdCLM ((p ν)⁻¹ - M ν)‖ / δ ν) l atTop ↔
      Tendsto (fun ν ↦ ‖equivRealProdCLM (p ν - (M ν)⁻¹)‖ / δ ν) l atTop := by
  set K := ‖(equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)‖ * ‖(equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)‖
  have hK : 0 ≤ K := by positivity
  -- Multiplication by `k` changes the norm in `ℝ × ℝ` by a factor of at most `K * ‖k‖`.
  have hmul (y k : ℂ) : ‖equivRealProdCLM (y * k)‖ ≤ K * ‖k‖ * ‖equivRealProdCLM y‖ := by
    have h₁ := (equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).le_opNorm (y * k)
    have h₂ := (equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).le_opNorm (equivRealProdCLM y)
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
      norm_mul] at h₁ h₂
    calc _ ≤ _ := h₁
      _ ≤ ‖(equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)‖ *
          (‖(equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)‖ * ‖equivRealProdCLM y‖ * ‖k‖) := by
        gcongr
      _ = _ := by ring
  -- The ratio `M ν / p ν` tends to `W / W⁻¹ ≠ 0`, so it and its inverse stay bounded by `B`.
  have hW' : W / W⁻¹ ≠ 0 := div_ne_zero hW (inv_ne_zero hW)
  have hk := hM.div hp (inv_ne_zero hW)
  set B := ‖W / W⁻¹‖ + ‖(W / W⁻¹)⁻¹‖ + 1
  have hB₁ : ∀ᶠ ν in l, ‖M ν / p ν‖ ≤ B :=
    hk.norm.eventually (ge_mem_nhds (by linarith [norm_nonneg (W / W⁻¹)⁻¹]))
  have hB₂ : ∀ᶠ ν in l, ‖(M ν / p ν)⁻¹‖ ≤ B :=
    (hk.inv₀ hW').norm.eventually (ge_mem_nhds (by linarith [norm_nonneg (W / W⁻¹)]))
  have hC : 0 < K * B + 1 := by positivity
  -- If `a = b * k` with `‖k‖ ≤ B`, then `‖a‖ / δ ≤ (K * B + 1) * (‖b‖ / δ)`.
  have hle {a b k : ℂ} {d : ℝ} (hd : 0 < d) (hab : a = b * k) (hk : ‖k‖ ≤ B) :
      ‖equivRealProdCLM a‖ / d ≤ (K * B + 1) * (‖equivRealProdCLM b‖ / d) := by
    rw [hab, ← mul_div_assoc]
    gcongr
    exact (hmul b k).trans (by gcongr; linarith [mul_le_mul_of_nonneg_left hk hK])
  have hp₀ := hp.eventually_ne (inv_ne_zero hW)
  have hM₀ := hM.eventually_ne hW
  have h₁ : ∀ᶠ ν in l, ‖equivRealProdCLM ((p ν)⁻¹ - M ν)‖ / δ ν ≤
      (K * B + 1) * (‖equivRealProdCLM (p ν - (M ν)⁻¹)‖ / δ ν) := by
    filter_upwards [hδ, hB₁, hp₀, hM₀] with ν hδν hν hpν hMν
    exact hle hδν (k := -(M ν / p ν)) (by field_simp; ring) (by rwa [norm_neg])
  have h₂ : ∀ᶠ ν in l, ‖equivRealProdCLM (p ν - (M ν)⁻¹)‖ / δ ν ≤
      (K * B + 1) * (‖equivRealProdCLM ((p ν)⁻¹ - M ν)‖ / δ ν) := by
    filter_upwards [hδ, hB₂, hp₀, hM₀] with ν hδν hν hpν hMν
    exact hle hδν (k := -(M ν / p ν)⁻¹) (by field_simp; ring) (by rwa [norm_neg])
  exact ⟨fun h ↦ tendsto_atTop_mono' l (h₁.mono fun _ hν ↦ (inv_mul_le_iff₀ hC).2 hν)
      (h.const_mul_atTop (inv_pos.2 hC)),
    fun h ↦ tendsto_atTop_mono' l (h₂.mono fun _ hν ↦ (inv_mul_le_iff₀ hC).2 hν)
      (h.const_mul_atTop (inv_pos.2 hC))⟩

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

/-- **The second-order chain rule for `z ↦ g (z.im, w z)`.** For `g` and `w` of class `C²`, the
second derivative of `z ↦ g (z.im, w z)` at `z` in the directions `h` and `k` is
`D²g (h.im, Dw h) (k.im, Dw k) + Dg (0, D²w (h, k))`. -/
theorem fderiv_fderiv_comp_im_prod_apply {g : ℝ × V → E} {w : ℂ → V} {z : ℂ}
    (hg : ContDiffAt ℝ 2 g (z.im, w z)) (hw : ContDiffAt ℝ 2 w z) (h k : ℂ) :
    fderiv ℝ (fderiv ℝ fun y ↦ g (y.im, w y)) z h k =
      fderiv ℝ (fderiv ℝ g) (z.im, w z) (h.im, fderiv ℝ w z h) (k.im, fderiv ℝ w z k) +
        fderiv ℝ g (z.im, w z) (0, fderiv ℝ (fderiv ℝ w) z h k) := by
  have him : ContDiffAt ℝ 2 (fun y : ℂ ↦ y.im) z := imCLM.contDiff.contDiffAt
  have h1 : fderiv ℝ (fun y : ℂ ↦ (y.im, w y)) z = imCLM.prod (fderiv ℝ w z) :=
    (imCLM.hasFDerivAt.prodMk (hw.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have h2 := imCLM.fderiv_fderiv
  rw [show ⇑imCLM = fun y : ℂ ↦ y.im from funext imCLM_apply] at h2
  have := TauCeti.fderiv_fderiv_comp_apply (φ := fun y : ℂ ↦ (y.im, w y)) hg (him.prodMk hw) h k
  rw [SymplecticGeometry.fderiv_fderiv_prodMk_apply him hw, h1, h2] at this
  simpa [Function.comp_def] using this

/-- The second derivative of `z ↦ g (z.im, w z)` is at most
`B + ‖D²g‖ (2 ‖Dw‖ + ‖Dw‖²) + ‖Dg‖ ‖D²w‖`, where `B` bounds the second derivative
`∂ₜ∂ₜ g = D²g (1, 0) (1, 0)` of `g` in its first variable at `(z.im, w z)`. This is sharper than
`Complex.norm_fderiv_fderiv_comp_im_prod_le` where `∂ₜ∂ₜ g` is small, as near `ℝ × {0}` for a `g`
that vanishes there. -/
theorem norm_fderiv_fderiv_comp_im_prod_le_of_norm_fderiv_fderiv_apply_le {g : ℝ × V → E}
    {w : ℂ → V} {z : ℂ} {B : ℝ} (hg : ContDiffAt ℝ 2 g (z.im, w z)) (hw : ContDiffAt ℝ 2 w z)
    (hB : ‖fderiv ℝ (fderiv ℝ g) (z.im, w z) (1, 0) (1, 0)‖ ≤ B) :
    ‖fderiv ℝ (fderiv ℝ fun y ↦ g (y.im, w y)) z‖ ≤
      B + ‖fderiv ℝ (fderiv ℝ g) (z.im, w z)‖ * (2 * ‖fderiv ℝ w z‖ + ‖fderiv ℝ w z‖ ^ 2) +
        ‖fderiv ℝ g (z.im, w z)‖ * ‖fderiv ℝ (fderiv ℝ w) z‖ := by
  set Q := fderiv ℝ (fderiv ℝ g) (z.im, w z)
  set L := fderiv ℝ w z
  set e : ℝ × V := (1, 0)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun h k ↦ ?_
  have hp (u : ℂ) : ‖((0 : ℝ), L u)‖ ≤ ‖L‖ * ‖u‖ := by
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    exact L.le_opNorm u
  -- The part of the bound that comes from `D²g`: split `(u.im, L u)` as `u.im • e + (0, L u)`.
  have hQ : ‖Q (h.im, L h) (k.im, L k)‖ ≤ (B + ‖Q‖ * (2 * ‖L‖ + ‖L‖ ^ 2)) * ‖h‖ * ‖k‖ := by
    have hsplit (u : ℂ) : ((u.im, L u) : ℝ × V) = u.im • e + (0, L u) := by
      ext <;> simp [e]
    have he : ‖e‖ = 1 := by simp [e, Prod.norm_def]
    have hh := abs_im_le_norm h
    have hk := abs_im_le_norm k
    have t1 := Q.le_opNorm₂ e (0, L k)
    have t2 := Q.le_opNorm₂ (0, L h) e
    have t3 := Q.le_opNorm₂ (0, L h) (0, L k)
    rw [he] at t1 t2
    have := hp h
    have := hp k
    rw [hsplit h, hsplit k]
    simp only [map_add, map_smul, add_apply, smul_apply]
    have a1 : ‖h.im • Q e e + Q (0, L h) e‖ ≤ ‖h‖ * B + ‖Q‖ * (‖L‖ * ‖h‖) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs]; gcongr
      · refine t2.trans ?_; rw [mul_one]; gcongr
    have a2 : ‖h.im • Q e (0, L k)‖ ≤ ‖h‖ * (‖Q‖ * (‖L‖ * ‖k‖)) := by
      rw [norm_smul, Real.norm_eq_abs]; gcongr; refine t1.trans ?_; rw [mul_one]; gcongr
    have a3 : ‖Q (0, L h) (0, L k)‖ ≤ ‖Q‖ * (‖L‖ * ‖h‖) * (‖L‖ * ‖k‖) := t3.trans (by gcongr)
    refine (norm_add_le _ _).trans ((add_le_add (norm_smul_le _ _)
      ((norm_add_le _ _).trans (add_le_add a2 a3))).trans ?_)
    rw [Real.norm_eq_abs]
    have := mul_le_mul hk a1 (norm_nonneg _) (norm_nonneg _)
    have : 0 ≤ ‖Q‖ := norm_nonneg Q
    have : 0 ≤ ‖L‖ := norm_nonneg L
    nlinarith [norm_nonneg h, norm_nonneg k, mul_nonneg (norm_nonneg h) (norm_nonneg k)]
  have t4 := (fderiv ℝ g (z.im, w z)).le_opNorm ((0 : ℝ), fderiv ℝ (fderiv ℝ w) z h k)
  have t5 := (fderiv ℝ (fderiv ℝ w) z).le_opNorm₂ h k
  have t6 : ‖((0 : ℝ), fderiv ℝ (fderiv ℝ w) z h k)‖ = ‖fderiv ℝ (fderiv ℝ w) z h k‖ := by
    simp [Prod.norm_def]
  rw [t6] at t4
  rw [fderiv_fderiv_comp_im_prod_apply hg hw]
  refine (norm_add_le _ _).trans ?_
  have := norm_nonneg (fderiv ℝ g (z.im, w z))
  nlinarith [mul_le_mul_of_nonneg_left t5 this]

/-- The second derivative of `z ↦ g (z.im, w z)` is at most
`‖D²g‖ (1 + ‖Dw‖)² + ‖Dg‖ ‖D²w‖`. -/
theorem norm_fderiv_fderiv_comp_im_prod_le {g : ℝ × V → E} {w : ℂ → V} {z : ℂ}
    (hg : ContDiffAt ℝ 2 g (z.im, w z)) (hw : ContDiffAt ℝ 2 w z) :
    ‖fderiv ℝ (fderiv ℝ fun y ↦ g (y.im, w y)) z‖ ≤
      ‖fderiv ℝ (fderiv ℝ g) (z.im, w z)‖ * (1 + ‖fderiv ℝ w z‖) ^ 2 +
        ‖fderiv ℝ g (z.im, w z)‖ * ‖fderiv ℝ (fderiv ℝ w) z‖ := by
  have hB := (fderiv ℝ (fderiv ℝ g) (z.im, w z)).le_opNorm₂ ((1 : ℝ), (0 : V)) (1, 0)
  have he : ‖((1 : ℝ), (0 : V))‖ = 1 := by simp [Prod.norm_def]
  rw [he, mul_one, mul_one] at hB
  refine (norm_fderiv_fderiv_comp_im_prod_le_of_norm_fderiv_fderiv_apply_le hg hw hB).trans_eq ?_
  ring

end CompImProd

section ReIm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℝ × ℝ → E}
  {s : Set (ℝ × ℝ)} {z : ℂ}

/-- A map that is differentiable on an open set `s` of `ℝ × ℝ`, read on `ℂ`, is differentiable
at each `z` with `(z.re, z.im) ∈ s`. -/
theorem _root_.DifferentiableOn.differentiableAt_apply_re_im
    (hu : DifferentiableOn ℝ u s) (hs : IsOpen s) (hz : (z.re, z.im) ∈ s) :
    DifferentiableAt ℝ (fun y : ℂ ↦ u (y.re, y.im)) z := by
  have h : DifferentiableAt ℝ u (equivRealProdCLM z) := by
    simpa using hu.differentiableAt (hs.mem_nhds hz)
  simpa [Function.comp_def] using h.comp z equivRealProdCLM.differentiableAt

/-- A map that is `Cⁿ` on an open set `s` of `ℝ × ℝ`, read on `ℂ`, is `Cⁿ` at each `z` with
`(z.re, z.im) ∈ s`. -/
theorem _root_.ContDiffOn.contDiffAt_apply_re_im {n : WithTop ℕ∞}
    (hu : ContDiffOn ℝ n u s) (hs : IsOpen s) (hz : (z.re, z.im) ∈ s) :
    ContDiffAt ℝ n (fun y : ℂ ↦ u (y.re, y.im)) z := by
  have h : ContDiffAt ℝ n u (equivRealProdCLM z) := by
    simpa using hu.contDiffAt (hs.mem_nhds hz)
  simpa [Function.comp_def] using h.comp z equivRealProdCLM.contDiff.contDiffAt

end ReIm

end Complex

end
