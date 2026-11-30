/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.Deriv.Inverse
import TauCeti.Topology.Order.IntermediateValue
import SymplecticGeometry.Analysis.Calculus.BumpFunction.FiniteDimension
import SymplecticGeometry.Analysis.Calculus.BumpFunction.Thickening
import SymplecticGeometry.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Smooth functions with positive derivative extending a given one

`ContDiffOn.exists_contDiff_deriv_pos_eventuallyEq_nhdsSet_Icc`: a real function that is smooth
with positive derivative on an open set containing `Icc a b` agrees near `Icc a b` with a smooth
function on `ℝ` whose derivative is positive everywhere, hence which is strictly increasing.

The function is `F x = g a + ∫ t in a..x, (ρ t * g' t + (1 - ρ t))`, where `g` is a smooth
function on `ℝ` agreeing with `f` near a closed interval `K` around `Icc a b` inside the open
set, and `ρ` is a smooth cut-off with values in `[0, 1]`, equal to `1` near `Icc a b` and
supported in `K`, from `SymplecticGeometry.exists_contDiff_cutoff_cthickening`. The
integrand is a convex combination of `g' > 0` and `1` where `ρ ≠ 0`, and is `1` elsewhere, so it
is positive; near `Icc a b` it is `g'`, so there `F = g` by the fundamental theorem of calculus.

`ContDiffOn.exists_contDiff_deriv_pos_comp_eq`: if `h` and `k` are smooth with positive
derivative on `Ioo c d`, then on each `Icc a b` inside it `k = F ∘ h` for a smooth `F : ℝ → ℝ`
with positive derivative everywhere. Near `h x` the function `k ∘ h⁻¹`, with `h⁻¹` the inverse
`Function.invFunOn h (Ioo c d)`, has derivative `k' x / h' x > 0` by Tau Ceti's
`StrictMonoOn.hasDerivAt_invFunOn`, and is smooth by
`ContDiffAt.of_local_left_inverse_of_finrank_eq`; by the intermediate value theorem it is so on
an open interval around `Icc (h a) (h b)`, and the first result extends it.

## References

* [M. W. Hirsch, *Differential Topology*][Hirsch1976], Chapter 2, §2, for smooth bump
  functions.
-/

public section

open Set Filter MeasureTheory
open scoped Topology ContDiff

/-- A real function `f` that is smooth on an open set `U ⊇ Icc a b`, with positive derivative
on `U`, agrees on a neighbourhood of `Icc a b` with a smooth function `F : ℝ → ℝ` whose
derivative is positive everywhere. In particular `F` is strictly increasing and
`EqOn F f (Icc a b)`. -/
theorem ContDiffOn.exists_contDiff_deriv_pos_eventuallyEq_nhdsSet_Icc {f : ℝ → ℝ} {U : Set ℝ}
    {a b : ℝ} (hU : IsOpen U) (habU : Icc a b ⊆ U) (hf : ContDiffOn ℝ ∞ f U)
    (hf' : ∀ x ∈ U, 0 < deriv f x) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ (∀ x, 0 < deriv F x) ∧ F =ᶠ[𝓝ˢ (Icc a b)] f := by
  rcases lt_or_ge b a with hba | hab
  · exact ⟨id, contDiff_id, fun x ↦ by simp, by simp [Icc_eq_empty_of_lt hba, EventuallyEq]⟩
  obtain ⟨δ, hδ, hδU⟩ := isCompact_Icc.exists_cthickening_subset_open hU habU
  set K := Icc (a - δ) (b + δ)
  replace hδU : K ⊆ U := fun x hx ↦ hδU <| Metric.mem_cthickening_of_dist_le x (max a (min x b))
    δ _ ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩ <| by
      rw [Real.dist_eq, abs_le]
      constructor <;> cases max_cases a (min x b) <;> cases min_cases x b <;> linarith [hx.1, hx.2]
  obtain ⟨g, hg, hgf⟩ :=
    hf.exists_contDiff_eventuallyEq_nhdsSet isCompact_Icc (hU.mem_nhdsSet.2 hδU)
  have hgK : ∀ x ∈ K, 0 < deriv g x := fun x hx ↦
    (EventuallyEq.deriv_eq (eventually_nhdsSet_iff_forall.1 hgf x hx)).symm ▸ hf' x (hδU hx)
  obtain ⟨hg₁, hg'⟩ := contDiff_infty_iff_deriv.1 hg
  -- A cut-off `ρ` with values in `[0, 1]`, equal to `1` on `Icc (a - δ / 6) (b + δ / 6)` and
  -- `0` outside `K`.
  obtain ⟨ρ, hρ, hρ01, hρ1, hρs, -⟩ :=
    SymplecticGeometry.exists_contDiff_cutoff_cthickening (Icc a b) (by positivity : 0 < δ / 6)
  rw [Real.Icc_eq_closedBall, cthickening_closedBall (by positivity) (by linarith),
    Real.closedBall_eq_Icc] at hρ1 hρs
  have hρ₁ : ∀ x ∈ Icc (a - δ / 6) (b + δ / 6), ρ x = 1 := fun x hx ↦
    hρ1 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hρ₀ : ∀ x ∉ K, ρ x = 0 := fun x hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦
    hx ⟨by linarith [(hρs h).1], by linarith [(hρs h).2]⟩
  set h : ℝ → ℝ := fun x ↦ ρ x * deriv g x + (1 - ρ x) with h_def
  have hh : ContDiff ℝ ∞ h := (hρ.mul hg').add (contDiff_const.sub hρ)
  have hh_pos (x : ℝ) : 0 < h x := by
    by_cases hx : x ∈ K
    · rcases (hρ01 x).1.eq_or_lt with h0 | h0
      · simp [h_def, ← h0]
      · have := mul_pos h0 (hgK x hx)
        have := (hρ01 x).2
        simp only [h_def]
        linarith
    · simp [h_def, hρ₀ x hx]
  set F : ℝ → ℝ := fun x ↦ g a + ∫ t in a..x, h t with hF
  have hFd (x : ℝ) : HasDerivAt F (h x) x :=
    ((hh.continuous.integral_hasStrictDerivAt a x).hasDerivAt).const_add (g a)
  have hFd' : deriv F = h := funext fun x ↦ (hFd x).deriv
  refine ⟨F, contDiff_infty_iff_deriv.2 ⟨fun x ↦ (hFd x).differentiableAt, hFd' ▸ hh⟩,
    fun x ↦ hFd' ▸ hh_pos x, ?_⟩
  have hFg : ∀ x ∈ Ioo (a - δ / 6) (b + δ / 6), F x = g x := fun x hx ↦ by
    have hsub : uIcc a x ⊆ Icc (a - δ / 6) (b + δ / 6) :=
      uIcc_subset_Icc ⟨by linarith, by linarith⟩ (Ioo_subset_Icc_self hx)
    have : ∫ t in a..x, h t = ∫ t in a..x, deriv g t :=
      intervalIntegral.integral_congr fun t ht ↦ by simp [h_def, hρ₁ t (hsub ht)]
    simp only [hF, this, intervalIntegral.integral_deriv_eq_sub (fun t _ ↦ hg₁ t)
      (hg'.continuous.intervalIntegrable _ _)]
    ring
  have hIoo : Ioo (a - δ / 6) (b + δ / 6) ∈ 𝓝ˢ (Icc a b) :=
    isOpen_Ioo.mem_nhdsSet.2 fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hK : Icc a b ⊆ K := Icc_subset_Icc (by linarith) (by linarith)
  exact EventuallyEq.trans (eventually_of_mem hIoo hFg) (hgf.filter_mono (nhdsSet_mono hK))

/-- Let `h` and `k` be real functions that are smooth with positive derivative on `Ioo c d`, and
let `c < a` and `b < d`. Then `k` is a smooth increasing function of `h` on `Icc a b`: there is
a smooth `F : ℝ → ℝ` whose derivative is positive everywhere such that `F (h x) = k x` for
`x ∈ Icc a b`. -/
theorem ContDiffOn.exists_contDiff_deriv_pos_comp_eq {h k : ℝ → ℝ} {c d a b : ℝ}
    (hh : ContDiffOn ℝ ∞ h (Ioo c d)) (hh' : ∀ x ∈ Ioo c d, 0 < deriv h x)
    (hk : ContDiffOn ℝ ∞ k (Ioo c d)) (hk' : ∀ x ∈ Ioo c d, 0 < deriv k x)
    (hca : c < a) (hbd : b < d) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ (∀ x, 0 < deriv F x) ∧ ∀ x ∈ Icc a b, F (h x) = k x := by
  rcases lt_or_ge b a with hba | hab
  · exact ⟨id, contDiff_id, fun x ↦ by simp, fun x hx ↦ absurd (hx.1.trans hx.2) hba.not_ge⟩
  set D := Ioo c d
  have hmono : StrictMonoOn h D :=
    strictMonoOn_of_deriv_pos (convex_Ioo c d) hh.continuousOn (by rwa [interior_Ioo])
  set g := Function.invFunOn h D
  have hgh : ∀ x ∈ D, g (h x) = x := fun x hx ↦ hmono.injOn.leftInvOn_invFunOn hx
  -- At each `h x`, `k ∘ g` is smooth with derivative `k' x / h' x > 0`.
  have hloc : ∀ x ∈ D, ContDiffAt ℝ ∞ (k ∘ g) (h x) ∧ 0 < deriv (k ∘ g) (h x) := fun x hx ↦ by
    have hD : D ∈ 𝓝 x := isOpen_Ioo.mem_nhds hx
    have hhx := hh.contDiffAt hD
    have hgd : HasDerivAt g (deriv h x)⁻¹ (h x) := hmono.hasDerivAt_invFunOn hh.continuousOn hD
      (hhx.differentiableAt (by simp)).hasDerivAt (hh' x hx).ne'
    have hhg : ∀ᶠ y in 𝓝 (h x), h (g y) = y := by
      filter_upwards [hmono.image_mem_nhds hh.continuousOn hD] with y ⟨z, hz, hzy⟩
      rw [← hzy, hgh z hz]
    have hgc : ContDiffAt ℝ ∞ g (h x) :=
      ContDiffAt.of_local_left_inverse_of_finrank_eq (by rwa [hgh x hx]) hgd.differentiableAt
        hhg (by simp) rfl
    have hkx := hk.contDiffAt (isOpen_Ioo.mem_nhds hx)
    rw [← hgh x hx] at hkx
    refine ⟨hkx.comp _ hgc, ?_⟩
    rw [((hkx.differentiableAt (by simp)).hasDerivAt.comp (h x) hgd).deriv, hgh x hx]
    exact mul_pos (hk' x hx) (inv_pos.2 (hh' x hx))
  -- `k ∘ g` is smooth with positive derivative on `Ioo (h a') (h b')`, around `Icc (h a) (h b)`.
  obtain ⟨a', hca', ha'a⟩ := exists_between hca
  obtain ⟨b', hbb', hb'd⟩ := exists_between hbd
  have ha' : a' ∈ D := ⟨hca', by linarith⟩
  have hb' : b' ∈ D := ⟨by linarith, hb'd⟩
  have hsub : ∀ y ∈ Ioo (h a') (h b'), ∃ x ∈ D, h x = y := fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Ioo (by linarith) (hh.continuousOn.mono
      (Icc_subset_Ioo ha'.1 hb'.2)) hy
    exact ⟨x, ⟨ha'.1.trans hx.1, hx.2.trans hb'.2⟩, rfl⟩
  have hD' : ∀ x ∈ Icc a b, x ∈ D := fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨F, hF, hF', hFk⟩ := ContDiffOn.exists_contDiff_deriv_pos_eventuallyEq_nhdsSet_Icc
    (f := k ∘ g) isOpen_Ioo (a := h a) (b := h b)
    (Icc_subset_Ioo (hmono ha' (hD' a ⟨le_rfl, hab⟩) (by linarith))
      (hmono (hD' b ⟨hab, le_rfl⟩) hb' (by linarith)))
    (fun y hy ↦ by
      obtain ⟨x, hx, rfl⟩ := hsub y hy
      exact (hloc x hx).1.contDiffWithinAt)
    (fun y hy ↦ by
      obtain ⟨x, hx, rfl⟩ := hsub y hy
      exact (hloc x hx).2)
  refine ⟨F, hF, hF', fun x hx ↦ ?_⟩
  have hx' : h x ∈ Icc (h a) (h b) :=
    ⟨hmono.monotoneOn (hD' a ⟨le_rfl, hx.1.trans hx.2⟩) (hD' x hx) hx.1,
      hmono.monotoneOn (hD' x hx) (hD' b ⟨hx.1.trans hx.2, le_rfl⟩) hx.2⟩
  rw [(eventually_nhdsSet_iff_forall.1 hFk _ hx').self_of_nhds, Function.comp_apply,
    hgh x (hD' x hx)]
