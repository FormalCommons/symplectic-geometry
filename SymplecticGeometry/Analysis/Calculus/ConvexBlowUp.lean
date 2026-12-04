/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import SymplecticGeometry.Analysis.Calculus.ConvexProfile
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

## Construction

Let `Λ` be the flat convex profile of `SymplecticGeometry.exists_contDiff_profile` at `0`, with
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

/-- The profile of `SymplecticGeometry.exists_contDiff_profile` at `0` with `L = 0`: a smooth
convex `Λ`, zero on `(-∞, 0]`, with `Λ' ≥ 0` everywhere, `Λ' ≥ 1` on `[1, ∞)` and so
`Λ s ≥ s - 1` there. -/
private lemma exists_contDiff_convex_profile :
    ∃ Λ : ℝ → ℝ, ContDiff ℝ ∞ Λ ∧ EqOn Λ 0 (Iic 0) ∧ (∀ s, 0 ≤ deriv Λ s) ∧
      (∀ s, 0 ≤ deriv (deriv Λ) s) ∧ (∀ s, 1 ≤ s → 1 ≤ deriv Λ s) ∧
      ∀ s, 1 ≤ s → s - 1 ≤ Λ s := by
  obtain ⟨Λ, hΛ, hΛ0, hΛ'0, hΛnn, hΛ'nn, -, hΛ'', hΛ'1, -⟩ :=
    exists_contDiff_profile (t₀ := 0) (b := 1) (A := 1) one_pos (L := 0)
      fun _ _ ↦ ⟨0, by rintro _ ⟨_, _, rfl⟩; rfl⟩
  have hΛd : Differentiable ℝ Λ := hΛ.differentiable (by simp)
  refine ⟨Λ, hΛ, hΛ0, hΛ'nn, fun s ↦ ?_, hΛ'1, fun s hs ↦ ?_⟩
  -- `Λ'' ≥ 0`: on `(0, ∞)` by the profile, and so on `[0, ∞)` by continuity; on `(-∞, 0)` it
  -- vanishes, as `Λ'` does near each point there.
  · rcases lt_or_ge s 0 with hs | hs
    · have : deriv Λ =ᶠ[𝓝 s] fun _ ↦ 0 :=
        eventually_of_mem (Iio_mem_nhds hs) fun u hu ↦ hΛ'0 (le_of_lt hu)
      rw [this.deriv_eq, deriv_const]
    · have hcl : IsClosed {u | 0 ≤ deriv (deriv Λ) u} :=
        isClosed_le continuous_const ((hΛ.iterate_deriv 2).continuous)
      have hsub : Ioi (0 : ℝ) ⊆ {u | 0 ≤ deriv (deriv Λ) u} := fun u hu ↦
        le_of_eq_of_le (by simp) (hΛ'' u hu)
      exact hcl.closure_subset_iff.2 hsub (by rwa [closure_Ioi])
  -- `Λ s - s` is monotone on `[1, ∞)`, as `Λ' ≥ 1` there.
  · have hmono : MonotoneOn (fun s ↦ Λ s - s) (Ici 1) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 1)
        (hΛ.continuous.sub continuous_id).continuousOn
        (hΛd.sub differentiable_id).differentiableOn fun s hs ↦ by
          rw [interior_Ici] at hs
          rw [deriv_fun_sub (hΛd s) differentiableAt_fun_id, deriv_id'', sub_nonneg]
          exact hΛ'1 s (le_of_lt hs)
    have := hmono self_mem_Ici hs hs
    linarith [hΛnn 1]

/-- For reals `l < c` there is a function `κ : ℝ → ℝ` that is smooth on `(-∞, c)`, the identity
on `(-∞, l]`, has `κ' ≥ 1`, `κ'` nondecreasing and `κ'' ≥ 0` on `(-∞, c)`, and such that `κ` and
`κ'` tend to `+∞` as `t` tends to `c` from the left. -/
theorem exists_contDiffOn_Iio_tendsto_atTop {l c : ℝ} (hlc : l < c) :
    ∃ κ : ℝ → ℝ, ContDiffOn ℝ ∞ κ (Iio c) ∧ (∀ t ≤ l, κ t = t) ∧
      (∀ t < c, 1 ≤ deriv κ t) ∧ (∀ t < c, 0 < deriv κ t) ∧
      MonotoneOn (deriv κ) (Iio c) ∧ (∀ t < c, 0 ≤ iteratedDeriv 2 κ t) ∧
      Tendsto κ (𝓝[<] c) atTop ∧ Tendsto (deriv κ) (𝓝[<] c) atTop := by
  obtain ⟨Λ, hΛ, hΛ0, hΛ'nn, hΛ''nn, hΛ'1, hΛge⟩ := exists_contDiff_convex_profile
  have hΛd : Differentiable ℝ Λ := hΛ.differentiable (by simp)
  have hΛ'd : Differentiable ℝ (deriv Λ) := (hΛ.iterate_deriv 1).differentiable (by simp)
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
    exact add_nonneg (mul_nonneg (mul_nonneg (hΛ''nn _) (sq_nonneg _)) (sq_nonneg _))
      (mul_nonneg (hΛ'nn _) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hpos.le _))
        (sq_nonneg _)))
  have hderiv : EqOn (deriv fun t ↦ t + Λ (y t)) D (Iio c) := fun t ht ↦ (hκ t ht).deriv
  have hD1 : ∀ t < c, 1 ≤ D t := fun t _ ↦
    le_add_of_nonneg_right (mul_nonneg (hΛ'nn _) (sq_nonneg _))
  have hinv : Tendsto (fun t ↦ (c - t)⁻¹) (𝓝[<] c) atTop := by
    simpa using TauCeti.tendsto_inv_pow_sub_nhdsLT (a := c) one_ne_zero
  have hyT : Tendsto y (𝓝[<] c) atTop := by
    simpa [hy_def, sub_eq_add_neg] using hinv.atTop_add (tendsto_const_nhds (x := -(c - l)⁻¹))
  have hy1 : ∀ᶠ t in 𝓝[<] c, 1 ≤ y t := hyT.eventually_ge_atTop 1
  refine ⟨fun t ↦ t + Λ (y t), contDiffOn_id.add (hΛ.comp_contDiffOn
    (((contDiffOn_const.sub contDiffOn_id).inv fun t ht ↦ sub_ne_zero.2 (ne_of_gt ht)).sub
      contDiffOn_const)), fun t ht ↦ ?_, fun t ht ↦ hderiv ht ▸ hD1 t ht,
    fun t ht ↦ hderiv ht ▸ zero_lt_one.trans_le (hD1 t ht), ?_, fun t ht ↦ ?_, ?_, ?_⟩
  · have : y t ≤ 0 := sub_nonpos.2 (inv_anti₀ (sub_pos.2 hlc) (by linarith))
    simp [hΛ0 (mem_Iic.2 this)]
  · refine MonotoneOn.congr ?_ hderiv.symm
    exact monotoneOn_of_deriv_nonneg (convex_Iio c)
      (fun t ht ↦ (hD t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hD t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ hD'nn t (interior_subset ht)
  · have : (deriv fun t ↦ t + Λ (y t)) =ᶠ[𝓝 t] D :=
      eventually_of_mem (Iio_mem_nhds ht) hderiv
    rw [iteratedDeriv_succ, iteratedDeriv_one, this.deriv_eq]
    exact hD'nn t ht
  · have hlow : Tendsto (fun t ↦ t + (y t + -1)) (𝓝[<] c) atTop :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).add_atTop
        (hyT.atTop_add (tendsto_const_nhds (x := -1)))
    exact tendsto_atTop_mono' _ (hy1.mono fun t ht ↦ by dsimp only; linarith [hΛge _ ht]) hlow
  · refine tendsto_atTop_mono' _ ((hy1.and self_mem_nhdsWithin).mono fun t ⟨ht, htc⟩ ↦ ?_)
      ((tendsto_pow_atTop two_ne_zero).comp hinv)
    rw [hderiv htc]
    exact le_add_of_nonneg_of_le zero_le_one
      (le_mul_of_one_le_left (sq_nonneg _) (hΛ'1 _ ht))

end SymplecticGeometry

end
