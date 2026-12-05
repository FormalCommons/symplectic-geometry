/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.ExhaustionWeight
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Indicator
import SymplecticGeometry.Topology.Order.Sublevel
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Cut-offs from the exhaustion `-log (c - ρ)`

Let `Ω` be an open set with compact closure in a manifold with a continuous Riemannian metric,
and `ρ` a smooth function near `closure Ω` with `ρ < c` on `Ω` and `ρ = c` on `frontier Ω`, so
that `s = -log (c - ρ)` is an exhaustion of `Ω`. This file builds smooth functions `η ν` with
compact support in `Ω`, values in `[0, 1]`, tending to `1` at every point of `Ω`, whose
differentials are bounded by a weight `e^{σ / 2}` that grows at least like `e^{s}`. In
Hörmander's proof of the existence theorem for `∂̄` on `Ω`, these cut-offs show that compactly
supported forms are dense in the domain of the adjoint of `∂̄`.

## Main results

* `SymplecticGeometry.exists_cutoff_neg_log_sub`: there is a constant `B` such that for every
  `σ` and `R` with `2 s + B ≤ σ` on `{x ∈ Ω | R ≤ s x}` there are such cut-offs `η ν` with
  `‖dη ν (x)‖² ≤ e^{σ x}` on `Ω`, the norm taken with respect to the Riemannian metric.

The cut-off is `η ν = θ (s - (R + ν))` on `Ω` and `0` off `Ω`, with
`θ t = 1 - Real.smoothTransition t`, which is `1` for `t ≤ 0` and `0` for `t ≥ 1`. Its support
lies in `closure Ω ∩ {ρ ≤ c - e^{-(R + ν + 1)}}` (`setOf_neg_log_sub_le_subset`), a closed set
contained in `Ω` (`closure_inter_preimage_Iic_subset`), so `η ν` is smooth by
`ContMDiffOn.contMDiff_indicator_of_isClosed`. On `Ω`,
`‖d(θ ∘ (s - a))‖ ≤ |θ'| K e^{s}` by `exists_forall_norm_mvfderiv_comp_neg_log_sub_le`, and
`θ'(s - a)` vanishes unless `a < s < a + 1`.

## References

* L. Hörmander, *An introduction to complex analysis in several variables*, 3rd ed.,
  North-Holland, 1990, §5.2.
-/

public section

open Bundle Filter Set Topology
open scoped Manifold ContDiff

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {ρ : M → ℝ} {c : ℝ}
/-- The pointwise step of the derivative bound: a number `N ≥ 0` bounded by
`|θ'(t)| K e^t`, for the profile `θ = 1 - smoothTransition (· - a)`, satisfies
`N² ≤ e^σ` as soon as `2 t + 2 log (1 + D K) ≤ σ` whenever `a < t`, where `D` bounds
`|smoothTransition'|`. -/
private theorem sq_le_exp_of_le_abs_deriv_mul {N K D a t σ : ℝ} (hN : 0 ≤ N) (hK : 0 ≤ K)
    (hD : ∀ τ, ‖deriv Real.smoothTransition τ‖ ≤ D)
    (hd : N ≤ |deriv (fun t ↦ 1 - Real.smoothTransition (t - a)) t| * K * Real.exp t)
    (hσ : a < t → 2 * t + 2 * Real.log (1 + D * K) ≤ σ) : N ^ 2 ≤ Real.exp σ := by
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  rw [deriv_const_sub, abs_neg] at hd
  by_cases ht : t ∈ Ioo a (a + 1)
  · have h1 : N ≤ (1 + D * K) * Real.exp t := by
      have hd' := Real.smoothTransition.abs_deriv_comp_sub_const_le hD a t
      refine hd.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      nlinarith [mul_le_mul_of_nonneg_right hd' hK]
    calc N ^ 2 ≤ ((1 + D * K) * Real.exp t) ^ 2 := by gcongr
      _ = Real.exp (2 * t + 2 * Real.log (1 + D * K)) := by
          rw [two_mul, two_mul, Real.exp_add, Real.exp_add, Real.exp_add,
            Real.exp_log (by positivity)]
          ring
      _ ≤ Real.exp σ := Real.exp_le_exp.2 (hσ ht.1)
  · rw [Real.smoothTransition.deriv_comp_sub_const_of_notMem_Ioo ht, abs_zero, zero_mul,
      zero_mul] at hd
    rw [le_antisymm hd hN]
    exact (zero_pow two_ne_zero).trans_le (Real.exp_pos _).le


/-- **Cut-offs from the exhaustion `s = -log (c - ρ)`.** Let `Ω` be open with compact closure in
a manifold with a continuous Riemannian metric, and `ρ` smooth on an open set `W ⊇ closure Ω`,
with `ρ < c` on `Ω` and `ρ = c` on `frontier Ω`. There is `B` such that, for every `σ : M → ℝ`
and `R : ℝ` with `2 s x + B ≤ σ x` at every `x ∈ Ω` with `R ≤ s x`, there are functions
`η ν : M → ℝ`, smooth on `M`, with compact support contained in `Ω` and values in `[0, 1]`, with
`‖dη ν (x)‖² ≤ e^{σ x}` for `x ∈ Ω`, and with `η ν x → 1` as `ν → ∞` for every `x ∈ Ω`. -/
theorem exists_cutoff_neg_log_sub {Ω W : Set M} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hW : IsOpen W) (hΩW : closure Ω ⊆ W) (hρ : ContMDiffOn I 𝓘(ℝ) ∞ ρ W)
    (hρc : ∀ x ∈ Ω, ρ x < c) (hfr : ∀ x ∈ frontier Ω, ρ x = c) :
    ∃ B : ℝ, ∀ (σ : M → ℝ) (R : ℝ),
      (∀ x ∈ Ω, R ≤ -Real.log (c - ρ x) → 2 * -Real.log (c - ρ x) + B ≤ σ x) →
      ∃ η : ℕ → M → ℝ,
        (∀ ν, ContMDiff I 𝓘(ℝ) ∞ (η ν) ∧ HasCompactSupport (η ν) ∧ tsupport (η ν) ⊆ Ω ∧
          (∀ x, η ν x ∈ Icc 0 1) ∧
          ∀ x ∈ Ω, ‖mvfderiv I (η ν) x‖ ^ 2 ≤ Real.exp (σ x)) ∧
        ∀ x ∈ Ω, Tendsto (fun ν ↦ η ν x) atTop (𝓝 1) := by
  obtain ⟨K, hK, hKΩ⟩ := exists_forall_norm_mvfderiv_comp_neg_log_sub_le (c := c) hΩc hW hΩW
    (hρ.of_le (by norm_num))
  obtain ⟨D, hD⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  refine ⟨2 * Real.log (1 + D * K), fun σ R hσ ↦ ?_⟩
  set s : M → ℝ := fun y ↦ -Real.log (c - ρ y)
  -- the profile `θ (t - a)` with `θ = 1 - smoothTransition`
  set θ : ℝ → ℝ → ℝ := fun a t ↦ 1 - Real.smoothTransition (t - a)
  have hθ (a : ℝ) : ContDiff ℝ ∞ (θ a) :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
  refine ⟨fun ν ↦ Ω.indicator (θ (R + ν) ∘ s), fun ν ↦ ?_, fun x hx ↦ ?_⟩
  · set a : ℝ := R + ν
    have hρΩ : ContinuousOn ρ (closure Ω) := (hρ.continuousOn).mono hΩW
    have hη (x : M) (hx : x ∈ Ω) : Ω.indicator (θ a ∘ s) =ᶠ[𝓝 x] θ a ∘ s :=
      eventually_of_mem (hΩ.mem_nhds hx) fun y hy ↦ indicator_of_mem hy _
    -- off `{s < a + 1}` the profile vanishes, so the support lies in a closed subset of `Ω`
    set L := closure Ω ∩ ρ ⁻¹' Iic (c - Real.exp (-(a + 1)))
    have hLc : IsClosed L := hρΩ.preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic
    have hLΩ : L ⊆ Ω := closure_inter_preimage_Iic_subset (sub_lt_self _ (Real.exp_pos _))
      fun x hx ↦ (hfr x hx).ge
    have hsuppL : Ω ∩ Function.support (θ a ∘ s) ⊆ L := fun x ⟨hxΩ, hx⟩ ↦
      setOf_neg_log_sub_le_subset hρc (a + 1) ⟨hxΩ, not_lt.1 fun h ↦
        hx (by simp [θ, Real.smoothTransition.one_of_one_le
          (show 1 ≤ s x - a by simp only [s]; linarith)])⟩
    have hsupp : tsupport (Ω.indicator (θ a ∘ s)) ⊆ L := closure_minimal (fun x hx ↦ by
      have hxΩ : x ∈ Ω := by_contra fun h ↦ hx (indicator_of_notMem h _)
      rw [Function.mem_support, indicator_of_mem hxΩ] at hx
      exact hsuppL ⟨hxΩ, hx⟩) hLc
    have hsmooth : ContMDiffOn I 𝓘(ℝ) ∞ (θ a ∘ s) Ω :=
      contMDiffOn_comp_neg_log_sub (hθ a) (hρ.mono (subset_closure.trans hΩW)) hρc
    refine ⟨hsmooth.contMDiff_indicator_of_isClosed hΩ hLc hLΩ hsuppL,
      (hρΩ.lowerSemicontinuousOn.isCompact_inter_preimage_Iic hΩc _).of_isClosed_subset
        (isClosed_tsupport _) hsupp, hsupp.trans hLΩ, fun x ↦ ?_, fun x hx ↦ ?_⟩
    · dsimp only
      by_cases hxΩ : x ∈ Ω
      · rw [indicator_of_mem hxΩ]
        exact ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
          sub_le_self _ (Real.smoothTransition.nonneg _)⟩
      · rw [indicator_of_notMem hxΩ]
        exact ⟨le_rfl, zero_le_one⟩
    · rw [(hη x hx).mvfderiv_eq]
      refine sq_le_exp_of_le_abs_deriv_mul (ContinuousLinearMap.opNorm_nonneg _) hK hD
        (hKΩ (θ a) x (subset_closure hx) (hρc x hx) ((hθ a).differentiable (by simp) _))
        fun hs ↦ hσ x hx (by linarith [ν.cast_nonneg (α := ℝ)])
  · obtain ⟨N, hN⟩ := exists_nat_ge (s x - R)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with ν hν
    have : s x - (R + ν) ≤ 0 := by
      have : (N : ℝ) ≤ ν := by exact_mod_cast hν
      linarith
    simp [indicator_of_mem hx, θ, Real.smoothTransition.zero_of_nonpos this]

end SymplecticGeometry

end
