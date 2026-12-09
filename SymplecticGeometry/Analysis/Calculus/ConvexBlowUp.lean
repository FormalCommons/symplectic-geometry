/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import SymplecticGeometry.Analysis.Calculus.ConvexProfile
import TauCeti.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Topology.Algebra.Order.Field

/-!
# A convex reparametrization that blows up at a level

For reals `l < c`, this file constructs `κ : ℝ → ℝ`, smooth on `(-∞, c)`, equal to the identity
on `(-∞, l]`, with `κ' ≥ 1`, `κ'` nondecreasing and `κ'' ≥ 0` on `(-∞, c)`, and with both `κ` and
`κ'` tending to `+∞` as `t → c⁻`. Smoothness, `κ' > 0` and `κ'' ≥ 0` on `(-∞, c)` are what
`SymplecticGeometry.IsSteinStructureOn.rescale_comp` asks of a reparametrization on `U = (-∞, c)`,
and `κ ∘ f` blows up at the boundary of the sublevel `{f < c}`.

## Main results

* `SymplecticGeometry.exists_contDiffOn_Iio_tendsto_atTop`: the function `κ`.
* `SymplecticGeometry.deriv_eq_one_of_forall_le_eq_self`,
  `SymplecticGeometry.one_le_deriv_of_monotoneOn_deriv`,
  `SymplecticGeometry.le_apply_of_monotoneOn_deriv`, `SymplecticGeometry.monotoneOn_log_deriv`:
  for a reparametrization that is the identity on `(-∞, l]` with `κ'` nondecreasing on
  `(-∞, c)`, `κ' = 1` on `(-∞, l]`, and `κ' ≥ 1`, `t ≤ κ t` and `log ∘ κ'` nondecreasing on
  `(-∞, c)`.
* `SymplecticGeometry.lt_of_forall_le_eq_self_of_tendsto_deriv`: a `κ` differentiable on
  `(-∞, c)` and the identity on `(-∞, l]`, with `κ' → ∞` at `c` from the left, has `l < c`.

## Construction

Let `Λ` be the flat convex profile of `SymplecticGeometry.exists_isConvexProfile` at `0`, with
`Λ' ≥ 1` on `[1, ∞)`, and `y t = (c - t)⁻¹ - (c - l)⁻¹`, which is increasing and convex on
`(-∞, c)`, nonpositive on `(-∞, l]`, and tends to `+∞` at `c`. Then `κ t = t + Λ (y t)`, with
`κ' t = 1 + Λ' (y t) * ((c - t)⁻¹) ^ 2` and
`κ'' t = Λ'' (y t) * ((c - t)⁻¹) ^ 4 + 2 * Λ' (y t) * ((c - t)⁻¹) ^ 3`.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Remark 11.16, for reparametrizations of this kind. Their use at the end of a Weinstein
  manifold follows the maintainer's addendum to the proposal on issue #14209 of this repository,
  <https://github.com/FormalCommons/symplectic-geometry/issues/14209#issuecomment-7413654225>.
-/

public section

open Set Filter
open scoped Topology ContDiff

namespace SymplecticGeometry

/-- For reals `l < c` there is a function `κ : ℝ → ℝ` that is smooth on `(-∞, c)`, the identity
on `(-∞, l]`, has `κ' ≥ 1`, `κ'` nondecreasing and `κ'' ≥ 0` on `(-∞, c)`, and such that `κ` and
`κ'` tend to `+∞` as `t` tends to `c` from the left. -/
theorem exists_contDiffOn_Iio_tendsto_atTop {l c : ℝ} (hlc : l < c) :
    ∃ κ : ℝ → ℝ, ContDiffOn ℝ ∞ κ (Iio c) ∧ (∀ t ≤ l, κ t = t) ∧
      (∀ t < c, 1 ≤ deriv κ t) ∧ (∀ t < c, 0 < deriv κ t) ∧
      MonotoneOn (deriv κ) (Iio c) ∧ (∀ t < c, 0 ≤ iteratedDeriv 2 κ t) ∧
      Tendsto κ (𝓝[<] c) atTop ∧ Tendsto (deriv κ) (𝓝[<] c) atTop := by
  obtain ⟨Λ, hP⟩ :=
    exists_isConvexProfile (t₀ := 0) (b := 1) (A := 1) one_pos (L := 0)
      fun _ _ ↦ ⟨0, by rintro _ ⟨_, _, rfl⟩; rfl⟩
  have hΛd : Differentiable ℝ Λ := hP.contDiff.differentiable (by simp)
  have hΛ'd : Differentiable ℝ (deriv Λ) :=
    (hP.contDiff.iterate_deriv 1).differentiable (by simp)
  set y : ℝ → ℝ := fun t ↦ (c - t)⁻¹ - (c - l)⁻¹ with hy_def
  set D : ℝ → ℝ := fun t ↦ 1 + deriv Λ (y t) * (c - t)⁻¹ ^ 2
  have hg : ∀ t < c, HasDerivAt (fun x ↦ (c - x)⁻¹) ((c - t)⁻¹ ^ 2) t := fun t ht ↦ by
    convert ((hasDerivAt_id t).const_sub c).fun_inv (sub_ne_zero.2 (ne_of_gt ht)) using 1 <;>
      simp [inv_pow]
  have hy : ∀ t < c, HasDerivAt y ((c - t)⁻¹ ^ 2) t := fun t ht ↦ (hg t ht).sub_const _
  have hκ : ∀ t < c, HasDerivAt (fun t ↦ t + Λ (y t)) (D t) t := fun t ht ↦
    (hasDerivAt_id t).add ((hΛd (y t)).hasDerivAt.comp t (hy t ht))
  have hD : ∀ t < c, HasDerivAt D (deriv (deriv Λ) (y t) * (c - t)⁻¹ ^ 2 * (c - t)⁻¹ ^ 2 +
      deriv Λ (y t) * ((2 : ℕ) * (c - t)⁻¹ ^ (2 - 1) * (c - t)⁻¹ ^ 2)) t := fun t ht ↦
    (((hΛ'd (y t)).hasDerivAt.comp t (hy t ht)).mul ((hg t ht).pow 2)).const_add 1
  have hD'nn : ∀ t < c, 0 ≤ deriv D t := fun t ht ↦ by
    have hpos : 0 < (c - t)⁻¹ := inv_pos.2 (sub_pos.2 ht)
    rw [(hD t ht).deriv]
    exact add_nonneg
      (mul_nonneg (mul_nonneg (hP.deriv_deriv_nonneg _) (sq_nonneg _)) (sq_nonneg _))
      (mul_nonneg (hP.deriv_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hpos.le _)) (sq_nonneg _)))
  have hderiv : EqOn (deriv fun t ↦ t + Λ (y t)) D (Iio c) := fun t ht ↦ (hκ t ht).deriv
  have hD1 : ∀ t < c, 1 ≤ D t := fun t _ ↦
    le_add_of_nonneg_right (mul_nonneg (hP.deriv_nonneg _) (sq_nonneg _))
  have hinv : Tendsto (fun t ↦ (c - t)⁻¹) (𝓝[<] c) atTop := by
    simpa using (TauCeti.tendsto_inv_pow_sub_nhdsLT_iff (a := c)).2 one_ne_zero
  have hyT : Tendsto y (𝓝[<] c) atTop := by
    simpa [hy_def, sub_eq_add_neg] using hinv.atTop_add (tendsto_const_nhds (x := -(c - l)⁻¹))
  have hy1 : ∀ᶠ t in 𝓝[<] c, 1 ≤ y t := hyT.eventually_ge_atTop 1
  refine ⟨fun t ↦ t + Λ (y t), contDiffOn_id.add (hP.contDiff.comp_contDiffOn
    (((contDiffOn_const.sub contDiffOn_id).inv fun t ht ↦ sub_ne_zero.2 (ne_of_gt ht)).sub
      contDiffOn_const)), fun t ht ↦ ?_, fun t ht ↦ hderiv ht ▸ hD1 t ht,
    fun t ht ↦ hderiv ht ▸ zero_lt_one.trans_le (hD1 t ht), ?_, fun t ht ↦ ?_, ?_, ?_⟩
  · have : y t ≤ 0 := sub_nonpos.2 (inv_anti₀ (sub_pos.2 hlc) (by linarith))
    simp [hP.eqOn_zero (mem_Iic.2 this)]
  · refine MonotoneOn.congr ?_ hderiv.symm
    exact TauCeti.monotoneOn_of_hasDerivAt_nonneg (convex_Iio c) hD fun t ht ↦
      (hD t (interior_subset ht)).deriv ▸ hD'nn t (interior_subset ht)
  · have : (deriv fun t ↦ t + Λ (y t)) =ᶠ[𝓝 t] D :=
      eventually_of_mem (Iio_mem_nhds ht) hderiv
    rw [iteratedDeriv_succ, iteratedDeriv_one, this.deriv_eq]
    exact hD'nn t ht
  · have hlow : Tendsto (fun t ↦ t + (y t + -1)) (𝓝[<] c) atTop :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).add_atTop
        (hyT.atTop_add (tendsto_const_nhds (x := -1)))
    exact tendsto_atTop_mono' _
      (hy1.mono fun t ht ↦ by dsimp only; linarith [hP.mul_sub_le ht]) hlow
  · refine tendsto_atTop_mono' _ ((hy1.and self_mem_nhdsWithin).mono fun t ⟨ht, htc⟩ ↦ ?_)
      ((tendsto_pow_atTop two_ne_zero).comp hinv)
    rw [hderiv htc]
    exact le_add_of_nonneg_of_le zero_le_one
      (le_mul_of_one_le_left (sq_nonneg _) (hP.le_deriv ht))

/-! ### Reparametrizations that are the identity below a level -/

/-- If `κ` is the identity on `(-∞, l]` and differentiable at some `t ≤ l`, then `κ' t = 1`. -/
theorem deriv_eq_one_of_forall_le_eq_self {κ : ℝ → ℝ} {l t : ℝ} (hκ : DifferentiableAt ℝ κ t)
    (hκl : ∀ s ≤ l, κ s = s) (ht : t ≤ l) : deriv κ t = 1 :=
  (uniqueDiffWithinAt_Iic t).eq_deriv _ hκ.hasDerivAt.hasDerivWithinAt <|
    (hasDerivWithinAt_id t _).congr (fun s hs ↦ hκl s (hs.trans ht)) (hκl t ht)

/-- If `κ` is differentiable on `(-∞, c)` and the identity on `(-∞, l]`, and `κ' → ∞` at `c` from
the left, then `l < c`. -/
theorem lt_of_forall_le_eq_self_of_tendsto_deriv {κ : ℝ → ℝ} {l c : ℝ}
    (hκ : DifferentiableOn ℝ κ (Iio c)) (hκl : ∀ s ≤ l, κ s = s)
    (hκc : Tendsto (deriv κ) (𝓝[<] c) atTop) : l < c := by
  by_contra! hcl
  obtain ⟨t, ht, ht'⟩ := ((hκc.eventually_gt_atTop 1).and self_mem_nhdsWithin).exists
  exact ht.ne' (deriv_eq_one_of_forall_le_eq_self (hκ.differentiableAt (Iio_mem_nhds ht')) hκl
    (ht'.le.trans hcl))

/-- If `κ` is differentiable on `(-∞, c)`, the identity on `(-∞, l]`, and `κ'` is nondecreasing
on `(-∞, c)`, then `κ' ≥ 1` on `(-∞, c)`. -/
theorem one_le_deriv_of_monotoneOn_deriv {κ : ℝ → ℝ} {l c t : ℝ}
    (hκ : DifferentiableOn ℝ κ (Iio c)) (hκl : ∀ s ≤ l, κ s = s)
    (hmono : MonotoneOn (deriv κ) (Iio c)) (ht : t < c) : 1 ≤ deriv κ t := by
  have hmin : min t l < c := (min_le_left t l).trans_lt ht
  rw [← deriv_eq_one_of_forall_le_eq_self (hκ.differentiableAt (Iio_mem_nhds hmin)) hκl
    (min_le_right t l)]
  exact hmono hmin ht (min_le_left t l)

/-- If `κ` is differentiable on `(-∞, c)`, the identity on `(-∞, l]`, and `κ'` is nondecreasing
on `(-∞, c)`, then `t ≤ κ t` on `(-∞, c)`. -/
theorem le_apply_of_monotoneOn_deriv {κ : ℝ → ℝ} {l c t : ℝ}
    (hκ : DifferentiableOn ℝ κ (Iio c)) (hκl : ∀ s ≤ l, κ s = s)
    (hmono : MonotoneOn (deriv κ) (Iio c)) (ht : t < c) : t ≤ κ t := by
  have hmin : min t l < c := (min_le_left t l).trans_lt ht
  -- `κ' ≥ 1` on `(-∞, c)`, so `κ t - κ (min t l) ≥ t - min t l`, and `κ (min t l) = min t l`.
  have := (convex_Iio c).mul_sub_le_image_sub_of_le_deriv hκ.continuousOn
    (by rwa [interior_Iio]) (C := 1)
    (fun s hs ↦ one_le_deriv_of_monotoneOn_deriv hκ hκl hmono (by rwa [interior_Iio] at hs))
    _ hmin _ ht (min_le_left t l)
  rw [hκl _ (min_le_right t l)] at this
  linarith

/-- If `κ` is differentiable on `(-∞, c)`, the identity on `(-∞, l]`, and `κ'` is nondecreasing
on `(-∞, c)`, then `log ∘ κ'` is nondecreasing on `(-∞, c)`. -/
theorem monotoneOn_log_deriv {κ : ℝ → ℝ} {l c : ℝ} (hκ : DifferentiableOn ℝ κ (Iio c))
    (hκl : ∀ s ≤ l, κ s = s) (hmono : MonotoneOn (deriv κ) (Iio c)) :
    MonotoneOn (fun t ↦ Real.log (deriv κ t)) (Iio c) := fun _ hs _ ht hst ↦
  Real.log_le_log (zero_lt_one.trans_le (one_le_deriv_of_monotoneOn_deriv hκ hκl hmono hs))
    (hmono hs ht hst)

end SymplecticGeometry

end
