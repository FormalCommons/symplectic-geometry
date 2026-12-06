/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.AEMeasurable
public import Mathlib.Topology.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.Complex.LeviForm
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.MeasureTheory.Integral.IntegrableOn
import SymplecticGeometry.Analysis.SpecialFunctions.ExhaustionWeightProfile
import SymplecticGeometry.Analysis.SpecialFunctions.Log.Deriv
import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.ExhaustionWeight
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Indicator
import SymplecticGeometry.Topology.Order.Sublevel
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Cut-offs and weights from the exhaustion `-log (c - ρ)`

Let `Ω` be an open set with compact closure in a manifold with a continuous Riemannian metric,
and `ρ` a smooth function near `closure Ω` with `ρ < c` on `Ω` and `ρ = c` on `frontier Ω`, so
that `s = -log (c - ρ)` is an exhaustion of `Ω`. This file builds smooth functions `η ν` with
compact support in `Ω`, values in `[0, 1]`, equal to `1` near any given point of `Ω` for all
large `ν` (so that they tend to `1` there and their differentials eventually vanish), whose
differentials are bounded by a weight `e^{σ / 2}` that grows at least like `e^{s}`. In
Hörmander's proof of the existence theorem for `∂̄` on `Ω`, these cut-offs show that compactly
supported forms are dense in the domain of the adjoint of `∂̄`.

On a complex manifold, with `ρ` strictly plurisubharmonic on `closure Ω`, the file then puts
these cut-offs together with the weights `σ = σ₀ ∘ s` and `χ = χ₀ ∘ s` of one level `N` of the
exhaustion, which the basic estimate for `∂̄` (`Dbar/BasicEstimate.lean`) takes.

## Main results

* `SymplecticGeometry.exists_cutoff_neg_log_sub`: there is a constant `B` such that for every
  `σ` and `R` with `2 s + B ≤ σ` on `{x ∈ Ω | R ≤ s x}` there are such cut-offs `η ν` with
  `‖dη ν (x)‖² ≤ e^{σ x}` on `Ω`, the norm taken with respect to the Riemannian metric.
* `SymplecticGeometry.exists_weight_cutoff_neg_log_sub`: for `a > 0`, a constant `C` and a level
  `N`, weights `σ`, `χ` smooth on `Ω` that vanish where `s ≤ N`, with `0 ≤ σ` and `2 σ ≤ χ`, a
  function `l ≥ 0` below the Levi form of `χ` with `C ‖dσ‖² ≤ a l`, and cut-offs as above for
  this `σ`.

The cut-off is `η ν = θ (s - (R + ν))` on `Ω` and `0` off `Ω`, with
`θ t = 1 - Real.smoothTransition t`, which is `1` for `t ≤ 0` and `0` for `t ≥ 1`. Its support
lies in `closure Ω ∩ {ρ ≤ c - e^{-(R + ν + 1)}}` (`Real.neg_log_sub_le_iff`), a closed set
contained in `Ω` (`closure_inter_preimage_Iic_subset`), so `η ν` is smooth by
`ContMDiffOn.contMDiff_indicator_of_isClosed`. On `Ω`,
`‖d(θ ∘ (s - a))‖ ≤ |θ'| K e^{s}` by `exists_forall_norm_mvfderiv_comp_neg_log_sub_le`, and
`θ'(s - a)` vanishes unless `a < s < a + 1`. Since `s` is continuous on `Ω` and `η ν = 1` where
`s ≤ R + ν`, each point `x` of `Ω` has a neighbourhood on which `η ν = 1` once
`s x + 1 ≤ R + ν`.

For the weights, take `m > 0` with `m h'(s) eˢ ⟪v, v⟫ ≤ Re L_{h ∘ s}(v, v)` for monotone convex
`h` (`exists_pos_forall_mul_le_re_manifoldLeviForm_comp_neg_log_sub`), `K` with
`‖d(h ∘ s)‖ ≤ |h'(s)| K eˢ` (`exists_forall_norm_mvfderiv_comp_neg_log_sub_le`), and the
profiles `σ₀`, `χ₀` of `exists_contDiff_mul_deriv_sq_mul_exp_le_deriv` with
`max C 0 K² / (a m) σ₀'² eˢ ≤ χ₀'` and `σ₀ ≥ 2 s + B` for large `s`, `B` being the constant of
the cut-offs. Then `l = m χ₀'(s) eˢ` satisfies
`C ‖dσ‖² ≤ max C 0 K² σ₀'(s)² e^{2s} ≤ a m χ₀'(s) eˢ = a l`.

## References

* L. Hörmander, *An introduction to complex analysis in several variables*, 3rd ed.,
  North-Holland, 1990, §5.2.
-/

public section

open Bundle Filter Set Topology
open scoped Manifold ContDiff InnerProductSpace

namespace SymplecticGeometry

section Cutoff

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
`‖dη ν (x)‖² ≤ e^{σ x}` for `x ∈ Ω`. Moreover, for every `x ∈ Ω`, for all large `ν` the
function `η ν` equals `1` on a neighbourhood of `x`; in particular `η ν x → 1` as `ν → ∞`. -/
theorem exists_cutoff_neg_log_sub {Ω W : Set M} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hW : IsOpen W) (hΩW : closure Ω ⊆ W) (hρ : ContMDiffOn I 𝓘(ℝ) ∞ ρ W)
    (hρc : ∀ x ∈ Ω, ρ x < c) (hfr : ∀ x ∈ frontier Ω, ρ x = c) :
    ∃ B : ℝ, ∀ (σ : M → ℝ) (R : ℝ),
      (∀ x ∈ Ω, R ≤ -Real.log (c - ρ x) → 2 * -Real.log (c - ρ x) + B ≤ σ x) →
      ∃ η : ℕ → M → ℝ,
        (∀ ν, ContMDiff I 𝓘(ℝ) ∞ (η ν) ∧ HasCompactSupport (η ν) ∧ tsupport (η ν) ⊆ Ω ∧
          (∀ x, η ν x ∈ Icc 0 1) ∧
          ∀ x ∈ Ω, ‖mvfderiv I (η ν) x‖ ^ 2 ≤ Real.exp (σ x)) ∧
        (∀ x ∈ Ω, ∀ᶠ ν in atTop, η ν =ᶠ[𝓝 x] 1) ∧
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
  -- near `x ∈ Ω`, `s < s x + 1`, so `η ν = 1` there as soon as `s x + 1 ≤ R + ν`
  have hflat (x : M) (hx : x ∈ Ω) :
      ∀ᶠ ν : ℕ in atTop, Ω.indicator (θ (R + ν) ∘ s) =ᶠ[𝓝 x] 1 := by
    have hsx : ContinuousAt s x :=
      ((continuousAt_const.sub ((hρ.continuousOn).continuousAt
        (hW.mem_nhds (hΩW (subset_closure hx))))).log (sub_pos.2 (hρc x hx)).ne').neg
    obtain ⟨N, hN⟩ := exists_nat_ge (s x + 1 - R)
    filter_upwards [eventually_ge_atTop N] with ν hν
    filter_upwards [hΩ.mem_nhds hx, hsx.eventually (gt_mem_nhds (lt_add_one (s x)))]
      with y hy hsy
    have : (N : ℝ) ≤ ν := by exact_mod_cast hν
    simp [indicator_of_mem hy, θ, Real.smoothTransition.zero_of_nonpos
      (show s y - (R + ν) ≤ 0 by linarith)]
  refine ⟨fun ν ↦ Ω.indicator (θ (R + ν) ∘ s), fun ν ↦ ?_, hflat, fun x hx ↦
    tendsto_nhds_of_eventually_eq ((hflat x hx).mono fun ν h ↦ h.eq_of_nhds)⟩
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
      ⟨subset_closure hxΩ, (Real.neg_log_sub_le_iff (hρc x hxΩ)).1 <| not_lt.1 fun h ↦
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

end Cutoff

section Weight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 2 M]
  [IsManifold 𝓘(ℝ, E) 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [MeasurableSpace M] [OpensMeasurableSpace M] {ρ : M → ℝ} {c : ℝ}

open TauCeti

/-- **Weights and cut-offs from the exhaustion `s = -log (c - ρ)`.** On a complex manifold with a
continuous Riemannian metric, let `Ω` be open with compact closure, and `ρ` smooth on an open set
`W ⊇ closure Ω`, strictly plurisubharmonic at every point of `closure Ω`, with `ρ < c` on `Ω` and
`ρ = c` on `frontier Ω`. For every `a > 0`, every `C` and every level `N` there are functions
`σ χ l : M → ℝ` and `η : ℕ → M → ℝ` such that
* `σ` and `χ` are smooth on `Ω`, `σ ≥ 0` on `Ω`, and `σ = χ = 0` at the points of `Ω` where
  `s ≤ N`;
* `2 σ ≤ χ` on `Ω`, so that `e^{2σ - χ} ≤ 1` on `Ω`, with equality where `s ≤ N`;
* `l` is almost everywhere measurable on `Ω` for every measure, nonnegative on `Ω`, bounded by the
  Levi form of `χ` (`l x ⟪v, v⟫ ≤ Re L_χ(x)(v, v)`), and `C ‖dσ(x)‖² ≤ a l x` on `Ω`;
* the `η ν` are smooth, with compact support in `Ω`, values in `[0, 1]` and
  `‖dη ν (x)‖² ≤ e^{σ x}` on `Ω`; for every `x ∈ Ω`, `η ν` equals `1` near `x` for all
  large `ν`, so that `η ν x → 1`.

Norms of differentials and the inner product are those of the Riemannian metric. -/
theorem exists_weight_cutoff_neg_log_sub {Ω W : Set M} (hΩ : IsOpen Ω)
    (hΩc : IsCompact (closure Ω)) (hW : IsOpen W) (hΩW : closure Ω ⊆ W)
    (hρ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ρ W)
    (hsp : ∀ p ∈ closure Ω, IsManifoldStrictlyPlurisubharmonicAt E ρ p)
    (hρc : ∀ x ∈ Ω, ρ x < c) (hfr : ∀ x ∈ frontier Ω, ρ x = c) {a : ℝ} (ha : 0 < a) (C N : ℝ) :
    ∃ (σ χ l : M → ℝ) (η : ℕ → M → ℝ),
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ σ Ω ∧ ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ χ Ω ∧
      (∀ x ∈ Ω, 0 ≤ σ x) ∧
      (∀ x ∈ Ω, -Real.log (c - ρ x) ≤ N → σ x = 0 ∧ χ x = 0) ∧
      (∀ x ∈ Ω, 2 * σ x ≤ χ x) ∧
      (∀ x ∈ Ω, Real.exp (2 * σ x - χ x) ≤ 1) ∧
      (∀ x ∈ Ω, -Real.log (c - ρ x) ≤ N → Real.exp (2 * σ x - χ x) = 1) ∧
      (∀ μ : MeasureTheory.Measure M, AEMeasurable l (μ.restrict Ω)) ∧
      (∀ x ∈ Ω, 0 ≤ l x) ∧
      (∀ x ∈ Ω, ∀ v : TangentSpace 𝓘(ℝ, E) x,
        l x * ⟪v, v⟫_ℝ ≤ (manifoldLeviForm E χ x v v).re) ∧
      (∀ x ∈ Ω, C * ‖mvfderiv 𝓘(ℝ, E) σ x‖ ^ 2 ≤ a * l x) ∧
      (∀ ν, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (η ν) ∧ HasCompactSupport (η ν) ∧ tsupport (η ν) ⊆ Ω ∧
        (∀ x, η ν x ∈ Icc 0 1) ∧
        ∀ x ∈ Ω, ‖mvfderiv 𝓘(ℝ, E) (η ν) x‖ ^ 2 ≤ Real.exp (σ x)) ∧
      (∀ x ∈ Ω, ∀ᶠ ν in atTop, η ν =ᶠ[𝓝 x] 1) ∧
      ∀ x ∈ Ω, Tendsto (fun ν ↦ η ν x) atTop (𝓝 1) := by
  obtain ⟨B, hB⟩ := exists_cutoff_neg_log_sub hΩ hΩc hW hΩW hρ hρc hfr
  obtain ⟨m, hm, hmL⟩ := exists_pos_forall_mul_le_re_manifoldLeviForm_comp_neg_log_sub (c := c)
    hΩc hW hΩW (hρ.of_le (by norm_num)) hsp
  obtain ⟨K, -, hKL⟩ := exists_forall_norm_mvfderiv_comp_neg_log_sub_le (c := c) hΩc hW hΩW
    (hρ.of_le (by norm_num))
  set C' := max C 0
  obtain ⟨σ₀, χ₀, R, hσ₀, hχ₀, hσ₀N, hχ₀N, hσ₀0, -, hσ₀R, hχ₀mono, hχ₀conv, hσχ, hσ'χ'⟩ :=
    exists_contDiff_mul_deriv_sq_mul_exp_le_deriv N (C' * K ^ 2 / (a * m)) B
  set s : M → ℝ := fun y ↦ -Real.log (c - ρ y)
  set l : M → ℝ := fun x ↦ m * deriv χ₀ (s x) * Real.exp (s x)
  obtain ⟨η, hη, hηflat, hη1⟩ := hB (σ₀ ∘ s) R fun x _ hx ↦ hσ₀R _ hx
  have hρΩ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ρ Ω := hρ.mono (subset_closure.trans hΩW)
  have hχ'0 (t : ℝ) : 0 ≤ deriv χ₀ t := hχ₀mono.deriv_nonneg
  have hsc : ContinuousOn s Ω :=
    (contMDiffOn_comp_neg_log_sub contDiff_id hρΩ hρc).continuousOn
  refine ⟨σ₀ ∘ s, χ₀ ∘ s, l, η, contMDiffOn_comp_neg_log_sub hσ₀ hρΩ hρc,
    contMDiffOn_comp_neg_log_sub hχ₀ hρΩ hρc, fun x _ ↦ hσ₀0 _,
    fun x _ hx ↦ ⟨hσ₀N _ hx, hχ₀N _ hx⟩, fun x _ ↦ hσχ _,
    fun x _ ↦ Real.exp_le_one_iff.2 (sub_nonpos.2 (hσχ (s x))),
    fun x _ hx ↦ by
      simp [hσ₀N (s x) hx, hχ₀N (s x) hx],
    fun μ ↦ ?_, fun x _ ↦ mul_nonneg (mul_nonneg hm.le (hχ'0 _)) (Real.exp_pos _).le,
    fun x hx v ↦ ?_, fun x hx ↦ ?_, hη, hηflat, hη1⟩
  · refine ContinuousOn.aemeasurable ?_ hΩ.measurableSet
    exact (continuousOn_const.mul ((hχ₀.continuous_deriv (by simp)).comp_continuousOn hsc)).mul
      (Real.continuous_exp.comp_continuousOn hsc)
  · exact hmL χ₀ (hχ₀.of_le (by simp)) hχ₀mono hχ₀conv x (subset_closure hx) (hρc x hx) v
  · -- `C ‖dσ‖² ≤ C' K² σ₀'(s)² e^{2s} = a m (C' K² / (a m)) σ₀'(s)² eˢ eˢ ≤ a m χ₀'(s) eˢ`
    have hd := hKL σ₀ x (subset_closure hx) (hρc x hx) (hσ₀.differentiable (by simp) _)
    have hd' : ‖mvfderiv 𝓘(ℝ, E) (σ₀ ∘ s) x‖ ^ 2 ≤
        K ^ 2 * deriv σ₀ (s x) ^ 2 * Real.exp (s x) * Real.exp (s x) :=
      calc ‖mvfderiv 𝓘(ℝ, E) (σ₀ ∘ s) x‖ ^ 2
          ≤ (|deriv σ₀ (s x)| * K * Real.exp (s x)) ^ 2 := by gcongr
        _ = _ := by rw [mul_pow, mul_pow, sq_abs]; ring
    calc C * ‖mvfderiv 𝓘(ℝ, E) (σ₀ ∘ s) x‖ ^ 2
        ≤ C' * (K ^ 2 * deriv σ₀ (s x) ^ 2 * Real.exp (s x) * Real.exp (s x)) :=
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)).trans
            (mul_le_mul_of_nonneg_left hd' (le_max_right _ _))
      _ = a * m * (C' * K ^ 2 / (a * m) * deriv σ₀ (s x) ^ 2 * Real.exp (s x)) *
            Real.exp (s x) := by
          field_simp
      _ ≤ a * m * deriv χ₀ (s x) * Real.exp (s x) := by gcongr; exact hσ'χ' (s x)
      _ = a * l x := by simp only [l]; ring

end Weight

end SymplecticGeometry

end
