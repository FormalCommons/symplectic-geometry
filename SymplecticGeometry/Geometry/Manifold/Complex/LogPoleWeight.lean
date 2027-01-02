/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import TauCeti.Analysis.Complex.Euclidean.Space
public import SymplecticGeometry.Geometry.Manifold.CenteredExtChartAt
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Geometry.Manifold.ContMDiff.Chart.Cutoff
import TauCeti.Topology.OpenPartialHomeomorph.Support
import SymplecticGeometry.Analysis.Complex.LeviForm.LogNormSqAdd.Cutoff

/-!
# A smooth weight on a manifold with an approximate logarithmic pole at a point

Let `M` be a manifold modelled on a complex normed space `E` of dimension `n`, `p` a point of `M`,
and `z = centeredExtChartAt 𝓘(ℝ, E) p` the chart at `p` centred at `p`, so that
`z x = chartAt E p x - chartAt E p p`. For a complex linear equivalence `T : E ≃L[ℂ] (ι → ℂ)`
write `|w|² = ‖T w‖²`, the square of the Euclidean norm. For a cut-off `χ : E → ℝ` and `δ : ℝ`,
the weight `SymplecticGeometry.logPoleWeight p T χ δ` is

`ψ_δ(x) = χ(z x) · (n + 1) · log (|z x|² + δ²)`

on the source of `z`, and `0` off it. It is the cut-off function of
`Analysis/Complex/LeviForm/LogNormSqAdd/Cutoff.lean` read through `z`. As `δ → 0` these
smooth weights decrease to a weight with the logarithmic pole `(n + 1) log |z|²` at `p`, of the
kind that [Hormander1990], §5.2, uses to prescribe the values and differentials of holomorphic
functions at a point; they replace it where only smooth weights are allowed.

Write `L = z.source ∩ z ⁻¹' tsupport χ` for the points of the source of `z` that `z` sends into
the closed support of `χ`.

## Main results

* `exists_contDiff_isCompact_centeredExtChartAt_source_inter_preimage_tsupport_subset`:
  for each neighbourhood `U` of `p` there is a smooth `χ` with values in `[0, 1]`, equal to `1`
  near `0`, with compact support, for which `L` is compact and lies in `U`: a bump function of
  small radius at `0`.
* `SymplecticGeometry.support_logPoleWeight_subset`: the support of `ψ_δ` lies in `L`, which
  does not depend on `δ`.
* `SymplecticGeometry.contMDiff_logPoleWeight`: if `χ` is `C^k`, `L` is closed in `M` and
  `δ ≠ 0`, then `ψ_δ` is `C^k`.
* `SymplecticGeometry.logPoleWeight_eventuallyEq` and
  `SymplecticGeometry.exp_neg_logPoleWeight_eventuallyEq`: where `χ = 1` near `0`, near `p` the
  weight is `(n + 1) log (|z x|² + δ²)`, so that `e^{-ψ_δ} = (|z x|² + δ²)^{-(n + 1)}`.
* `SymplecticGeometry.monotoneOn_logPoleWeight`: for `0 ≤ χ`, `ψ_δ(x)` is monotone in `δ > 0`.
* `SymplecticGeometry.exists_abs_logPoleWeight_le`: outside each neighbourhood of `p`, `ψ_δ` is
  bounded uniformly in `δ ∈ (0, 1]`.

Each of these is the corresponding fact of `Cutoff.lean` carried through `z`. For smoothness,
the weight is a smooth function on `E` read in `z`, a chart of the maximal atlas
(`centeredExtChartAt_mem_maximalAtlas`), and extended by `0`; its closed support lies in the
closed set `L`, so in the source of `z`, and Tau Ceti's
`OpenPartialHomeomorph.contMDiff_indicator_comp_extend_of_tsupport_subset` applies. On a
Hausdorff manifold the compact `L` of the first result is closed.

## References

* [L. Hörmander, *An introduction to complex analysis in several variables*][Hormander1990],
  3rd ed., North-Holland, 1990, §5.2.
-/

public section

open Set Filter Topology TauCeti
open scoped Manifold ContDiff

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] {ι : Type*} [Fintype ι] {p : M} {T : E ≃L[ℂ] (ι → ℂ)} {χ : E → ℝ}
  {δ : ℝ} {x : M}

/-- The smooth weight with an approximate logarithmic pole at `p`: with `z` the centred chart at
`p`, `n` the complex dimension of `E` and `|w|² = ‖T w‖²`, it is
`χ(z x) · (n + 1) · log (|z x|² + δ²)` on the source of `z` and `0` off it. -/
noncomputable def logPoleWeight (p : M) (T : E ≃L[ℂ] (ι → ℂ)) (χ : E → ℝ) (δ : ℝ) : M → ℝ :=
  (centeredExtChartAt 𝓘(ℝ, E) p).source.indicator
    ((fun z ↦ χ z * (Module.finrank ℂ E + 1) *
      Real.log (‖complexToRealEuclidean ι (T z)‖ ^ 2 + δ ^ 2)) ∘ centeredExtChartAt 𝓘(ℝ, E) p)

theorem logPoleWeight_def (p : M) (T : E ≃L[ℂ] (ι → ℂ)) (χ : E → ℝ) (δ : ℝ) :
    logPoleWeight p T χ δ = (centeredExtChartAt 𝓘(ℝ, E) p).source.indicator
      ((fun z ↦ χ z * (Module.finrank ℂ E + 1) *
        Real.log (‖complexToRealEuclidean ι (T z)‖ ^ 2 + δ ^ 2)) ∘
          centeredExtChartAt 𝓘(ℝ, E) p) :=
  (rfl)

/-- On the source of the centred chart `z` at `p`, the weight is
`χ(z x) · (n + 1) · log (|z x|² + δ²)`. -/
theorem logPoleWeight_of_mem (hx : x ∈ (centeredExtChartAt 𝓘(ℝ, E) p).source) :
    logPoleWeight p T χ δ x =
      χ (centeredExtChartAt 𝓘(ℝ, E) p x) * (Module.finrank ℂ E + 1) *
        Real.log (‖complexToRealEuclidean ι (T (centeredExtChartAt 𝓘(ℝ, E) p x))‖ ^ 2 +
          δ ^ 2) := by
  rw [logPoleWeight_def, indicator_of_mem hx, Function.comp_apply]

/-- Off the source of the centred chart at `p`, the weight vanishes. -/
theorem logPoleWeight_of_notMem (hx : x ∉ (centeredExtChartAt 𝓘(ℝ, E) p).source) :
    logPoleWeight p T χ δ x = 0 := by
  rw [logPoleWeight_def, indicator_of_notMem hx]

/-- **The support does not depend on `δ`.** The support of the weight lies in the set of points
of the source of the centred chart `z` at `p` that `z` sends into `tsupport χ`. -/
theorem support_logPoleWeight_subset (p : M) (T : E ≃L[ℂ] (ι → ℂ)) (χ : E → ℝ) (δ : ℝ) :
    Function.support (logPoleWeight p T χ δ) ⊆
      (centeredExtChartAt 𝓘(ℝ, E) p).source ∩
        centeredExtChartAt 𝓘(ℝ, E) p ⁻¹' tsupport χ := by
  intro x hx
  have hxs : x ∈ (centeredExtChartAt 𝓘(ℝ, E) p).source := by
    by_contra h
    exact hx (logPoleWeight_of_notMem h)
  refine ⟨hxs, support_mul_log_norm_sq_complexToRealEuclidean_add_sq_subset T χ
    (Module.finrank ℂ E + 1) δ ?_⟩
  rwa [Function.mem_support, ← logPoleWeight_of_mem hxs]

/-- **Smoothness.** Let `χ` be `C^k`, and suppose that the set `L` of points of the source of the
centred chart `z` at `p` that `z` sends into `tsupport χ` is closed in `M`. If `δ ≠ 0`, the weight
is `C^k` on `M`. -/
theorem contMDiff_logPoleWeight {k : WithTop ℕ∞} [IsManifold 𝓘(ℝ, E) k M]
    (hχ : ContDiff ℝ k χ)
    (hL : IsClosed ((centeredExtChartAt 𝓘(ℝ, E) p).source ∩
      centeredExtChartAt 𝓘(ℝ, E) p ⁻¹' tsupport χ))
    (hδ : δ ≠ 0) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) k (logPoleWeight p T χ δ) := by
  -- The weight is a smooth function on `E` read in the centred chart and extended by `0`.
  have heq : logPoleWeight p T χ δ = (centeredExtChartAt 𝓘(ℝ, E) p).source.indicator
      ((fun z ↦ χ z * (Module.finrank ℂ E + 1) *
        Real.log (‖complexToRealEuclidean ι (T z)‖ ^ 2 + δ ^ 2)) ∘
          (centeredExtChartAt 𝓘(ℝ, E) p).extend 𝓘(ℝ, E)) := by
    rw [logPoleWeight_def, OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe,
      Function.id_comp]
  rw [heq]
  refine OpenPartialHomeomorph.contMDiff_indicator_comp_extend_of_tsupport_subset
    (centeredExtChartAt_mem_maximalAtlas p)
    (contDiff_mul_log_norm_sq_complexToRealEuclidean_add_sq T hχ (Module.finrank ℂ E + 1) hδ) ?_
  rw [← heq]
  exact fun x hx ↦ (closure_minimal (support_logPoleWeight_subset p T χ δ) hL hx).1

/-- **The weight near `p`.** If `χ = 1` near `0`, then near `p` the weight is
`(n + 1) log (|z x|² + δ²)`, with `z` the centred chart at `p`. -/
theorem logPoleWeight_eventuallyEq (hχ : χ =ᶠ[𝓝 0] 1) (δ : ℝ) :
    logPoleWeight p T χ δ =ᶠ[𝓝 p] fun x ↦ (Module.finrank ℂ E + 1) *
      Real.log (‖complexToRealEuclidean ι (T (centeredExtChartAt 𝓘(ℝ, E) p x))‖ ^ 2 +
        δ ^ 2) := by
  have hp := mem_centeredExtChartAt_source 𝓘(ℝ, E) p
  have hz : Tendsto (centeredExtChartAt 𝓘(ℝ, E) p) (𝓝 p) (𝓝 0) := by
    have := ((centeredExtChartAt 𝓘(ℝ, E) p).continuousAt hp).tendsto
    rwa [centeredExtChartAt_self] at this
  filter_upwards [(centeredExtChartAt 𝓘(ℝ, E) p).open_source.mem_nhds hp,
    (mul_log_norm_sq_complexToRealEuclidean_add_sq_eventuallyEq T hχ
      (Module.finrank ℂ E + 1) δ).comp_tendsto hz] with x hxs hx
  rw [logPoleWeight_of_mem hxs]
  exact hx

/-- **The density of the weight near `p`.** If `χ = 1` near `0` and `δ ≠ 0`, then near `p`,
`e^{-ψ_δ(x)} = (|z x|² + δ²)^{-(n + 1)}`, with `z` the centred chart at `p`. -/
theorem exp_neg_logPoleWeight_eventuallyEq (hχ : χ =ᶠ[𝓝 0] 1) (hδ : δ ≠ 0) :
    (fun x ↦ Real.exp (-logPoleWeight p T χ δ x)) =ᶠ[𝓝 p] fun x ↦
      (‖complexToRealEuclidean ι (T (centeredExtChartAt 𝓘(ℝ, E) p x))‖ ^ 2 + δ ^ 2) ^
        (-(Module.finrank ℂ E + 1 : ℝ)) := by
  filter_upwards [logPoleWeight_eventuallyEq (T := T) hχ δ] with x hx
  rw [hx, Real.rpow_def_of_pos (by positivity)]
  ring_nf

/-- **Monotonicity in `δ`.** If `0 ≤ χ`, the value of the weight at each point is monotone in
`δ > 0`. -/
theorem monotoneOn_logPoleWeight (hχ : ∀ w, 0 ≤ χ w) (x : M) :
    MonotoneOn (fun δ ↦ logPoleWeight p T χ δ x) (Ioi 0) := by
  by_cases hx : x ∈ (centeredExtChartAt 𝓘(ℝ, E) p).source
  · simp only [logPoleWeight_of_mem hx]
    exact monotoneOn_mul_log_norm_sq_complexToRealEuclidean_add_sq T (hχ _) (by positivity)
  · simp only [logPoleWeight_of_notMem hx]
    exact monotoneOn_const

/-- **Bounds away from `p`, uniform in `δ`.** If `χ` has compact support and `|χ| ≤ 1`, then for
every neighbourhood `V` of `p` there is `C` with `|ψ_δ(x)| ≤ C` for every `δ ∈ (0, 1]` and every
`x ∉ V`. -/
theorem exists_abs_logPoleWeight_le (hχc : HasCompactSupport χ) (hχ1 : ∀ w, |χ w| ≤ 1)
    {V : Set M} (hV : V ∈ 𝓝 p) :
    ∃ C, ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ x ∉ V, |logPoleWeight p T χ δ x| ≤ C := by
  have hp := mem_centeredExtChartAt_source 𝓘(ℝ, E) p
  have hU : (centeredExtChartAt 𝓘(ℝ, E) p).symm ⁻¹' V ∈ 𝓝 (0 : E) := by
    have := ((centeredExtChartAt 𝓘(ℝ, E) p).continuousAt_symm
      ((centeredExtChartAt 𝓘(ℝ, E) p).map_source hp)).preimage_mem_nhds
      (by rwa [(centeredExtChartAt 𝓘(ℝ, E) p).left_inv hp])
    rwa [centeredExtChartAt_self] at this
  obtain ⟨C, hC⟩ := exists_abs_mul_log_norm_sq_complexToRealEuclidean_add_sq_le T hχc hχ1
    (Module.finrank ℂ E + 1) hU
  refine ⟨max C 0, fun δ hδ x hx ↦ ?_⟩
  by_cases hxs : x ∈ (centeredExtChartAt 𝓘(ℝ, E) p).source
  · rw [logPoleWeight_of_mem hxs]
    refine (hC δ hδ _ fun h ↦ hx ?_).trans (le_max_left _ _)
    rwa [mem_preimage, (centeredExtChartAt 𝓘(ℝ, E) p).left_inv hxs] at h
  · rw [logPoleWeight_of_notMem hxs, abs_zero]
    exact le_max_right _ _

/-- **A cut-off for the weight.** For every neighbourhood `U` of `p` there is a smooth
`χ : E → ℝ` with values in `[0, 1]`, equal to `1` near `0` and with compact support, such that the
set of points of the source of the centred chart `z` at `p` that `z` sends into `tsupport χ` is
compact and lies in `U`. -/
theorem exists_contDiff_isCompact_centeredExtChartAt_source_inter_preimage_tsupport_subset
    [FiniteDimensional ℂ E] (p : M) {U : Set M} (hU : U ∈ 𝓝 p) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ (∀ w, 0 ≤ χ w ∧ χ w ≤ 1) ∧ χ =ᶠ[𝓝 0] 1 ∧
      HasCompactSupport χ ∧
      IsCompact ((centeredExtChartAt 𝓘(ℝ, E) p).source ∩
        centeredExtChartAt 𝓘(ℝ, E) p ⁻¹' tsupport χ) ∧
      (centeredExtChartAt 𝓘(ℝ, E) p).source ∩
        centeredExtChartAt 𝓘(ℝ, E) p ⁻¹' tsupport χ ⊆ U := by
  obtain ⟨ε, hε, hball, hmaps⟩ := exists_ball_mapsTo_centeredExtChartAt_symm 𝓘(ℝ, E) p hU
  let f : ContDiffBump (0 : E) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hsub : tsupport f ⊆ Metric.ball 0 ε := by
    rw [f.tsupport_eq]
    exact Metric.closedBall_subset_ball (by simp [f]; linarith)
  have hK : (centeredExtChartAt 𝓘(ℝ, E) p).source ∩
      centeredExtChartAt 𝓘(ℝ, E) p ⁻¹' tsupport f =
        (centeredExtChartAt 𝓘(ℝ, E) p).symm '' tsupport f :=
    ((centeredExtChartAt 𝓘(ℝ, E) p).symm_image_eq_source_inter_preimage (hsub.trans hball)).symm
  refine ⟨f, f.contDiff, fun w ↦ ⟨f.nonneg, f.le_one⟩, f.eventuallyEq_one, f.hasCompactSupport,
    ?_, ?_⟩
  · rw [hK]
    exact (centeredExtChartAt 𝓘(ℝ, E) p).isCompact_symm_image_tsupport_of_hasCompactSupport
      f.hasCompactSupport (hsub.trans hball)
  · rw [hK]
    exact (hmaps.mono_left hsub).image_subset

end SymplecticGeometry

end
