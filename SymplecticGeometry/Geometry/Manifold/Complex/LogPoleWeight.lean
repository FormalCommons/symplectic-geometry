/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.Topology.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.Complex.LeviForm
public import TauCeti.Analysis.Complex.Euclidean.Space
public import SymplecticGeometry.Geometry.Manifold.CenteredExtChartAt
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Geometry.Manifold.Algebra.Monoid
import TauCeti.Geometry.Manifold.ContMDiff.Chart.Cutoff
import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Tangent.CoordChange
import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
import SymplecticGeometry.Analysis.Complex.LeviForm.LogNormSqAdd.Cutoff
import SymplecticGeometry.Geometry.Manifold.Complex.LeviForm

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
* `SymplecticGeometry.exists_neg_mul_inner_le_re_manifoldLeviForm_logPoleWeight`: for a
  continuous Riemannian metric `⟪·, ·⟫` on the real tangent spaces, and `L` compact and closed,
  one `B ≥ 0` gives `-B ⟪v, v⟫ ≤ Re L_{ψ_δ}(x)(v, v)` for every `δ ∈ (0, 1]`, every `x` and every
  tangent vector `v` at `x`.
* For finitely many points `p i`, `i ∈ s`, each with its own `T i`, `χ i` and set `Lᵢ`, the sum
  `Ψ_δ = ∑ i ∈ s, ψᵢ_δ` of their weights has the same properties:
  `SymplecticGeometry.support_sum_logPoleWeight_subset` (support in `⋃ i ∈ s, Lᵢ`),
  `SymplecticGeometry.contMDiff_sum_logPoleWeight`,
  `SymplecticGeometry.sum_logPoleWeight_eventuallyEq` and
  `SymplecticGeometry.exp_neg_sum_logPoleWeight_eventuallyEq` (the local form near each `p i`,
  where the `Lᵢ` are closed and pairwise disjoint),
  `SymplecticGeometry.monotoneOn_sum_logPoleWeight`,
  `SymplecticGeometry.exists_abs_sum_logPoleWeight_le` (outside a neighbourhood of every `p i`)
  and `SymplecticGeometry.exists_neg_mul_inner_le_re_manifoldLeviForm_sum_logPoleWeight`.
* `exists_contDiff_pairwiseDisjoint_centeredExtChartAt_source_inter_preimage_tsupport`: on a
  Hausdorff manifold, for distinct points `p i`, `i ∈ s`, and a neighbourhood `V` of all of them,
  cut-offs `χ i` whose sets `Lᵢ` are compact, closed, pairwise disjoint and inside `V`, so that
  the results above on sums apply to them.

Each result for one point is the corresponding fact of `Cutoff.lean` carried through `z`. For
smoothness, the weight is a smooth function on `E` read in `z`, a chart of the maximal atlas
(`centeredExtChartAt_mem_maximalAtlas`), and extended by `0`; its closed support lies in the
closed set `L`, so in the source of `z`, and Tau Ceti's
`OpenPartialHomeomorph.contMDiff_indicator_comp_extend_of_tsupport_subset` applies. A cut-off `χ`
for which `L` is compact and lies in a given neighbourhood of `p` comes from
`exists_contDiff_isCompact_centeredExtChartAt_source_inter_preimage_tsupport_subset` in
`Geometry/Manifold/CenteredExtChartAt.lean`; on a Hausdorff manifold that compact `L` is closed.
For finitely many distinct points, separate them first by pairwise disjoint neighbourhoods
(`Set.PairwiseDisjoint.exists_mem_filter`) and take each `χ i` with `Lᵢ` inside its own one.

For the lower bound on the Levi form, at a point `x ∈ L` the Levi form is read in the chart at
`p`, with Tau Ceti's `TauCeti.manifoldLeviForm_tangentCoordChange`, as in
`Geometry/Manifold/Complex/UniformLeviBound.lean`. There the weight is the function of
`Cutoff.lean` translated by the coordinate of `p`, whose Levi form is at least `-B₀ ‖u‖²`
uniformly in `δ`
(`TauCeti.exists_neg_mul_sq_norm_le_re_leviForm_mul_log_norm_sq_complexToRealEuclidean_add_sq`).
On the compact `L` the coordinates `u` of a tangent vector `v` in the chart at `p` satisfy
`‖u‖ ≤ K ‖v‖` for one `K` (Tau Ceti's
`Bundle.Trivialization.exists_norm_continuousLinearMapAt_le_of_isCompact`). Off the closed `L`
the weight vanishes near `x`, so its Levi form at `x` is `0`.

The results on sums follow term by term from those for one point. Near `p i`, the weights at
the other points vanish, since `p i ∈ Lᵢ` lies outside the closed `Lⱼ`, `j ≠ i`. The Levi forms
add (`TauCeti.manifoldLeviForm_sum`), so the bounds `Bᵢ` add up to one for `Ψ_δ`; this needs no
disjointness.

## References

* [L. Hörmander, *An introduction to complex analysis in several variables*][Hormander1990],
  3rd ed., North-Holland, 1990, §5.2.
-/

public section

open Set Filter Topology TauCeti Bundle
open scoped Manifold InnerProductSpace ContDiff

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

section LeviForm

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) 2 M] [IsManifold 𝓘(ℝ, E) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- **A lower bound for the Levi form, uniform in `δ`.** Let `M` carry a continuous Riemannian
metric on its real tangent spaces. Let `χ` be `C²`, nonnegative, with compact support and equal to
`1` near `0`, and suppose that the set `L` of points of the source of the centred chart `z` at `p`
that `z` sends into `tsupport χ` is compact and closed in `M`. Then there is `B ≥ 0` such that
`-B ⟪v, v⟫ ≤ Re L_{ψ_δ}(x)(v, v)` for every `δ ∈ (0, 1]`, every `x : M` and every tangent vector
`v` at `x`, where `L_{ψ_δ}` is the Levi form of the weight. -/
theorem exists_neg_mul_inner_le_re_manifoldLeviForm_logPoleWeight
    (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ) (hχ0 : ∀ w, 0 ≤ χ w)
    (hχ1 : χ =ᶠ[𝓝 0] 1)
    (hL : IsCompact ((centeredExtChartAt 𝓘(ℝ, E) p).source ∩
      centeredExtChartAt 𝓘(ℝ, E) p ⁻¹' tsupport χ))
    (hLc : IsClosed ((centeredExtChartAt 𝓘(ℝ, E) p).source ∩
      centeredExtChartAt 𝓘(ℝ, E) p ⁻¹' tsupport χ)) :
    ∃ B, 0 ≤ B ∧ ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x),
      -(B * ⟪v, v⟫_ℝ) ≤ (manifoldLeviForm E (logPoleWeight p T χ δ) x v v).re := by
  have : FiniteDimensional ℝ E := .complexToReal E
  have : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.restrictScalars ℝ ‹_›
  set L := (centeredExtChartAt 𝓘(ℝ, E) p).source ∩ centeredExtChartAt 𝓘(ℝ, E) p ⁻¹' tsupport χ
  set c := chartAt E p
  set e := trivializationAt E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) p
  -- In the chart at `p`, the weight is the cut-off function of `Cutoff.lean`, translated.
  obtain ⟨B₀, hB₀, hlev⟩ :=
    exists_neg_mul_sq_norm_le_re_leviForm_mul_log_norm_sq_complexToRealEuclidean_add_sq T hχ hχc
      hχ0 hχ1 (c := Module.finrank ℂ E + 1) (by positivity)
  -- On `L`, the coordinates in the chart at `p` are bounded by the metric.
  obtain ⟨K, hK⟩ := e.exists_norm_continuousLinearMapAt_le_of_isCompact (𝕜 := ℝ) hL
    fun y hy ↦ by simpa [e, c] using hy.1
  refine ⟨B₀ * K ^ 2, by positivity, fun δ hδ x v ↦ ?_⟩
  by_cases hx : x ∈ L
  · have hxc : x ∈ c.source := by simpa [c] using hx.1
    have hψ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 (logPoleWeight p T χ δ) x :=
      (contMDiff_logPoleWeight hχ hLc hδ.1.ne').contMDiffAt
    -- Read `v` in the chart at `p`.
    set u : E := tangentCoordChange 𝓘(ℝ, E) x p x v
    have hu : e.continuousLinearMapAt ℝ x v = u := by
      rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hxc]
      -- `tangentCoordChange` is an abbreviation for this coordinate change of the tangent bundle.
      rfl
    have hwℂ : v = tangentCoordChange 𝓘(ℂ, E) p x x u := by
      rw [← tangentCoordChange_modelWithCornersSelf_restrictScalars_apply ℝ (𝕜' := ℂ) (x := p)
        ⟨hxc, mem_chart_source E x⟩ u]
      exact (tangentCoordChange_tangentCoordChange (I := 𝓘(ℝ, E)) (y := p)
        (mem_extChartAt_source x) (by simpa using hxc) v).symm
    have hnorm : ‖u‖ ≤ K * ‖v‖ := hu ▸ hK x hx v
    -- The weight read in the chart at `p` is the function of `Cutoff.lean` translated by `c p`.
    have heq : logPoleWeight p T χ δ ∘ c.symm =ᶠ[𝓝 (c x)] (fun y ↦ χ y * (Module.finrank ℂ E + 1) *
        Real.log (‖complexToRealEuclidean ι (T y)‖ ^ 2 + δ ^ 2)) ∘ fun y ↦ y - c p := by
      filter_upwards [c.open_target.mem_nhds (c.map_source hxc)] with y hy
      have hys : c.symm y ∈ (centeredExtChartAt 𝓘(ℝ, E) p).source := by
        simpa [c] using c.map_target hy
      have hz : extChartAt 𝓘(ℝ, E) p (c.symm y) - extChartAt 𝓘(ℝ, E) p p = y - c p := by
        simp [c, c.right_inv hy]
      rw [Function.comp_apply, Function.comp_apply, logPoleWeight_of_mem hys,
        centeredExtChartAt_apply, hz]
    have htr : leviForm (logPoleWeight p T χ δ ∘ c.symm) (c x) u u =
        leviForm (fun y ↦ χ y * (Module.finrank ℂ E + 1) *
          Real.log (‖complexToRealEuclidean ι (T y)‖ ^ 2 + δ ^ 2)) (c x - c p) u u := by
      rw [leviForm_congr_of_eventuallyEq heq, leviForm_comp_apply (g := fun y : E ↦ y - c p)
        ((contDiff_mul_log_norm_sq_complexToRealEuclidean_add_sq T hχ _ hδ.1.ne').contDiffAt)
        ((contDiff_id.sub contDiff_const).contDiffAt), fderiv_sub_const, fderiv_fun_id]
      simp
    have hL' : -(B₀ * ‖u‖ ^ 2) ≤ (manifoldLeviForm E (logPoleWeight p T χ δ) x v v).re := by
      rw [hwℂ, manifoldLeviForm_tangentCoordChange hxc hψ, htr]
      exact hlev δ hδ _ u
    rw [real_inner_self_eq_norm_sq]
    calc -(B₀ * K ^ 2 * ‖v‖ ^ 2) = -(B₀ * (K * ‖v‖) ^ 2) := by ring
      _ ≤ -(B₀ * ‖u‖ ^ 2) := by gcongr
      _ ≤ _ := hL'
  · -- Off the closed set `L`, the weight vanishes near `x`.
    have h0 : logPoleWeight p T χ δ =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [hLc.isOpen_compl.mem_nhds hx] with y hy
      exact Function.notMem_support.1 fun h ↦ hy (support_logPoleWeight_subset p T χ δ h)
    have hre (w : E) : (manifoldLeviForm E (logPoleWeight p T χ δ) x w w).re = 0 := by
      simp [manifoldLeviForm_congr_of_eventuallyEq h0]
    rw [hre v, neg_nonpos]
    exact mul_nonneg (by positivity) real_inner_self_nonneg

end LeviForm

/-! ### Sums of weights at finitely many points -/

section Sum

variable {κ : Type*}

/-- **The support of a sum of weights.** The support of `∑ i ∈ s, ψᵢ`, with `ψᵢ` the weight at
`p i`, lies in the union of the sets `Lᵢ` of points of the source of the centred chart `zᵢ` at
`p i` that `zᵢ` sends into `tsupport (χ i)`; none of them depends on `δ`. -/
theorem support_sum_logPoleWeight_subset (s : Finset κ) (p : κ → M) (T : κ → E ≃L[ℂ] (ι → ℂ))
    (χ : κ → E → ℝ) (δ : ℝ) :
    Function.support (∑ i ∈ s, logPoleWeight (p i) (T i) (χ i) δ) ⊆
      ⋃ i ∈ s, (centeredExtChartAt 𝓘(ℝ, E) (p i)).source ∩
        centeredExtChartAt 𝓘(ℝ, E) (p i) ⁻¹' tsupport (χ i) := by
  rw [Finset.sum_fn]
  exact (Finset.support_sum s _).trans
    (biUnion_mono subset_rfl fun i _ ↦ support_logPoleWeight_subset (p i) (T i) (χ i) δ)

/-- **Smoothness of a sum of weights.** If each `χ i`, `i ∈ s`, is `C^k`, each set `Lᵢ` of points
of the source of the centred chart `zᵢ` at `p i` that `zᵢ` sends into `tsupport (χ i)` is closed,
and `δ ≠ 0`, then `∑ i ∈ s, ψᵢ` is `C^k` on `M`. -/
theorem contMDiff_sum_logPoleWeight {k : WithTop ℕ∞} [IsManifold 𝓘(ℝ, E) k M] {s : Finset κ}
    {p : κ → M} {T : κ → E ≃L[ℂ] (ι → ℂ)} {χ : κ → E → ℝ}
    (hχ : ∀ i ∈ s, ContDiff ℝ k (χ i))
    (hL : ∀ i ∈ s, IsClosed ((centeredExtChartAt 𝓘(ℝ, E) (p i)).source ∩
      centeredExtChartAt 𝓘(ℝ, E) (p i) ⁻¹' tsupport (χ i)))
    (hδ : δ ≠ 0) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) k (∑ i ∈ s, logPoleWeight (p i) (T i) (χ i) δ) :=
  contMDiff_finsetSum' fun i hi ↦ contMDiff_logPoleWeight (hχ i hi) (hL i hi) hδ

/-- **A sum of weights near one of its points.** Let `i ∈ s` with `χ i = 1` near `0`, and let the
sets `Lⱼ`, `j ∈ s`, of points of the source of the centred chart `zⱼ` at `p j` that `zⱼ` sends
into `tsupport (χ j)` be closed and pairwise disjoint. Then near `p i`, `∑ j ∈ s, ψⱼ` is
`(n + 1) log (|zᵢ x|² + δ²)`. -/
theorem sum_logPoleWeight_eventuallyEq {s : Finset κ} {p : κ → M} {T : κ → E ≃L[ℂ] (ι → ℂ)}
    {χ : κ → E → ℝ} {i : κ} (hi : i ∈ s) (hχ : χ i =ᶠ[𝓝 0] 1)
    (hL : ∀ j ∈ s, IsClosed ((centeredExtChartAt 𝓘(ℝ, E) (p j)).source ∩
      centeredExtChartAt 𝓘(ℝ, E) (p j) ⁻¹' tsupport (χ j)))
    (hdisj : (s : Set κ).PairwiseDisjoint fun j ↦ (centeredExtChartAt 𝓘(ℝ, E) (p j)).source ∩
      centeredExtChartAt 𝓘(ℝ, E) (p j) ⁻¹' tsupport (χ j))
    (δ : ℝ) :
    (∑ j ∈ s, logPoleWeight (p j) (T j) (χ j) δ) =ᶠ[𝓝 (p i)] fun x ↦
      (Module.finrank ℂ E + 1) *
        Real.log (‖complexToRealEuclidean ι (T i (centeredExtChartAt 𝓘(ℝ, E) (p i) x))‖ ^ 2 +
          δ ^ 2) := by
  classical
  -- `p i` lies in `Lᵢ`, since `zᵢ (p i) = 0` and `χ i = 1` near `0`.
  have hpi : p i ∈ (centeredExtChartAt 𝓘(ℝ, E) (p i)).source ∩
      centeredExtChartAt 𝓘(ℝ, E) (p i) ⁻¹' tsupport (χ i) := by
    refine ⟨mem_centeredExtChartAt_source 𝓘(ℝ, E) (p i), ?_⟩
    rw [mem_preimage, centeredExtChartAt_self]
    exact subset_tsupport _ (by simp [hχ.eq_of_nhds])
  -- So `p i` lies outside the closed `Lⱼ` for `j ≠ i`, and there the weight at `p j` vanishes.
  have hvan : ∀ᶠ x in 𝓝 (p i), ∀ j ∈ s.erase i, logPoleWeight (p j) (T j) (χ j) δ x = 0 := by
    refine (s.erase i).eventually_all.2 fun j hj ↦ ?_
    obtain ⟨hji, hj⟩ := Finset.mem_erase.1 hj
    filter_upwards [(hL j hj).isOpen_compl.mem_nhds
      fun h ↦ (hdisj hj hi hji).ne_of_mem h hpi rfl] with x hx
    exact Function.notMem_support.1 fun h ↦ hx (support_logPoleWeight_subset _ _ _ _ h)
  filter_upwards [hvan, logPoleWeight_eventuallyEq (T := T i) hχ δ] with x hx hxi
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem i hi fun j hj hji ↦
    hx j (Finset.mem_erase.2 ⟨hji, hj⟩), hxi]

/-- **The density of a sum of weights near one of its points.** Under the hypotheses of
`sum_logPoleWeight_eventuallyEq`, and for `δ ≠ 0`, near `p i` one has
`e^{-∑ j ∈ s, ψⱼ(x)} = (|zᵢ x|² + δ²)^{-(n + 1)}`. -/
theorem exp_neg_sum_logPoleWeight_eventuallyEq {s : Finset κ} {p : κ → M}
    {T : κ → E ≃L[ℂ] (ι → ℂ)} {χ : κ → E → ℝ} {i : κ} (hi : i ∈ s) (hχ : χ i =ᶠ[𝓝 0] 1)
    (hL : ∀ j ∈ s, IsClosed ((centeredExtChartAt 𝓘(ℝ, E) (p j)).source ∩
      centeredExtChartAt 𝓘(ℝ, E) (p j) ⁻¹' tsupport (χ j)))
    (hdisj : (s : Set κ).PairwiseDisjoint fun j ↦ (centeredExtChartAt 𝓘(ℝ, E) (p j)).source ∩
      centeredExtChartAt 𝓘(ℝ, E) (p j) ⁻¹' tsupport (χ j))
    (hδ : δ ≠ 0) :
    (fun x ↦ Real.exp (-(∑ j ∈ s, logPoleWeight (p j) (T j) (χ j) δ) x)) =ᶠ[𝓝 (p i)] fun x ↦
      (‖complexToRealEuclidean ι (T i (centeredExtChartAt 𝓘(ℝ, E) (p i) x))‖ ^ 2 + δ ^ 2) ^
        (-(Module.finrank ℂ E + 1 : ℝ)) := by
  filter_upwards [sum_logPoleWeight_eventuallyEq (T := T) hi hχ hL hdisj δ,
    logPoleWeight_eventuallyEq (T := T i) hχ δ, exp_neg_logPoleWeight_eventuallyEq (T := T i) hχ hδ]
    with x hx hxi hexp
  rw [hx, ← hxi, hexp]

/-- **Monotonicity of a sum of weights in `δ`.** If each `χ i`, `i ∈ s`, is nonnegative, the
value of `∑ i ∈ s, ψᵢ` at each point is monotone in `δ > 0`. -/
theorem monotoneOn_sum_logPoleWeight {s : Finset κ} {p : κ → M} {T : κ → E ≃L[ℂ] (ι → ℂ)}
    {χ : κ → E → ℝ} (hχ : ∀ i ∈ s, ∀ w, 0 ≤ χ i w) (x : M) :
    MonotoneOn (fun δ ↦ (∑ i ∈ s, logPoleWeight (p i) (T i) (χ i) δ) x) (Ioi 0) := by
  simp only [Finset.sum_apply]
  exact .finsetSum fun i hi ↦ monotoneOn_logPoleWeight (hχ i hi) x

/-- **Bounds on a sum of weights away from its points, uniform in `δ`.** If each `χ i`, `i ∈ s`,
has compact support and `|χ i| ≤ 1`, then for every set `V` that is a neighbourhood of each
`p i`, `i ∈ s`, there is `C` with `|∑ i ∈ s, ψᵢ(x)| ≤ C` for every `δ ∈ (0, 1]` and every
`x ∉ V`. -/
theorem exists_abs_sum_logPoleWeight_le {s : Finset κ} {p : κ → M} {T : κ → E ≃L[ℂ] (ι → ℂ)}
    {χ : κ → E → ℝ} (hχc : ∀ i ∈ s, HasCompactSupport (χ i)) (hχ1 : ∀ i ∈ s, ∀ w, |χ i w| ≤ 1)
    {V : Set M} (hV : ∀ i ∈ s, V ∈ 𝓝 (p i)) :
    ∃ C, ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ x ∉ V,
      |(∑ i ∈ s, logPoleWeight (p i) (T i) (χ i) δ) x| ≤ C := by
  choose! C hC using fun i hi ↦ exists_abs_logPoleWeight_le (T := T i) (hχc i hi) (hχ1 i hi)
    (hV i hi)
  refine ⟨∑ i ∈ s, C i, fun δ hδ x hx ↦ ?_⟩
  rw [Finset.sum_apply]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ hC i hi δ hδ x hx)

/-- **Cut-offs at finitely many distinct points.** On a Hausdorff manifold modelled on a
finite-dimensional complex space, let the points `p i`, `i ∈ s`, be distinct and let `V` be a
neighbourhood of each of them. Then there are smooth `χ i : E → ℝ`, `i ∈ s`, with values in
`[0, 1]`, equal to `1` near `0` and with compact support, such that the sets `Lᵢ` of points of the
source of the centred chart `zᵢ` at `p i` that `zᵢ` sends into `tsupport (χ i)` are compact,
closed, contained in `V` and pairwise disjoint. These are the hypotheses on the `χ i` of the
results above on sums of weights. -/
theorem exists_contDiff_pairwiseDisjoint_centeredExtChartAt_source_inter_preimage_tsupport
    [FiniteDimensional ℂ E] [T2Space M] {s : Finset κ} {p : κ → M} (hp : Set.InjOn p s)
    {V : Set M} (hV : ∀ i ∈ s, V ∈ 𝓝 (p i)) :
    ∃ χ : κ → E → ℝ, (∀ i ∈ s, ContDiff ℝ ∞ (χ i) ∧ (∀ w, 0 ≤ χ i w ∧ χ i w ≤ 1) ∧
        χ i =ᶠ[𝓝 0] 1 ∧ HasCompactSupport (χ i) ∧
        IsCompact ((centeredExtChartAt 𝓘(ℝ, E) (p i)).source ∩
          centeredExtChartAt 𝓘(ℝ, E) (p i) ⁻¹' tsupport (χ i)) ∧
        IsClosed ((centeredExtChartAt 𝓘(ℝ, E) (p i)).source ∩
          centeredExtChartAt 𝓘(ℝ, E) (p i) ⁻¹' tsupport (χ i)) ∧
        (centeredExtChartAt 𝓘(ℝ, E) (p i)).source ∩
          centeredExtChartAt 𝓘(ℝ, E) (p i) ⁻¹' tsupport (χ i) ⊆ V) ∧
      (s : Set κ).PairwiseDisjoint fun i ↦ (centeredExtChartAt 𝓘(ℝ, E) (p i)).source ∩
        centeredExtChartAt 𝓘(ℝ, E) (p i) ⁻¹' tsupport (χ i) := by
  -- Separate the distinct points `p i` by pairwise disjoint neighbourhoods `U i`.
  obtain ⟨U, hU, hUd⟩ := Set.PairwiseDisjoint.exists_mem_filter (l := fun i ↦ 𝓝 (p i))
    (fun i hi j hj hij ↦ disjoint_nhds_nhds.2 (hp.ne hi hj hij)) s.finite_toSet
  -- Take at each `p i` a cut-off whose set `Lᵢ` is compact and lies in `U i ∩ V`.
  choose! χ hχ using fun i (hi : i ∈ s) ↦
    exists_contDiff_isCompact_centeredExtChartAt_source_inter_preimage_tsupport_subset
      𝓘(ℝ, E) (p i) (inter_mem (hU i) (hV i hi))
  refine ⟨χ, fun i hi ↦ ?_, hUd.mono_on fun i hi ↦ (hχ i hi).2.2.2.2.2.trans inter_subset_left⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hχ i hi
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₅.isClosed, h₆.trans inter_subset_right⟩

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) 2 M] [IsManifold 𝓘(ℝ, E) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- **A lower bound for the Levi form of a sum of weights, uniform in `δ`.** Let `M` carry a
continuous Riemannian metric on its real tangent spaces. For each `i ∈ s`, let `χ i` be `C²`,
nonnegative, with compact support and equal to `1` near `0`, and let the set `Lᵢ` of points of
the source of the centred chart `zᵢ` at `p i` that `zᵢ` sends into `tsupport (χ i)` be compact
and closed in `M`. Then there is `B ≥ 0` such that `-B ⟪v, v⟫ ≤ Re L_Ψ(x)(v, v)` for every
`δ ∈ (0, 1]`, every `x : M` and every tangent vector `v` at `x`, where `L_Ψ` is the Levi form of
`Ψ = ∑ i ∈ s, ψᵢ`. The sets `Lᵢ` need not be disjoint. -/
theorem exists_neg_mul_inner_le_re_manifoldLeviForm_sum_logPoleWeight {s : Finset κ}
    {p : κ → M} {T : κ → E ≃L[ℂ] (ι → ℂ)} {χ : κ → E → ℝ}
    (hχ : ∀ i ∈ s, ContDiff ℝ 2 (χ i)) (hχc : ∀ i ∈ s, HasCompactSupport (χ i))
    (hχ0 : ∀ i ∈ s, ∀ w, 0 ≤ χ i w) (hχ1 : ∀ i ∈ s, χ i =ᶠ[𝓝 0] 1)
    (hL : ∀ i ∈ s, IsCompact ((centeredExtChartAt 𝓘(ℝ, E) (p i)).source ∩
      centeredExtChartAt 𝓘(ℝ, E) (p i) ⁻¹' tsupport (χ i)))
    (hLc : ∀ i ∈ s, IsClosed ((centeredExtChartAt 𝓘(ℝ, E) (p i)).source ∩
      centeredExtChartAt 𝓘(ℝ, E) (p i) ⁻¹' tsupport (χ i))) :
    ∃ B, 0 ≤ B ∧ ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x),
      -(B * ⟪v, v⟫_ℝ) ≤
        (manifoldLeviForm E (∑ i ∈ s, logPoleWeight (p i) (T i) (χ i) δ) x v v).re := by
  have : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.restrictScalars ℝ ‹_›
  choose! B hB0 hB using fun i hi ↦ exists_neg_mul_inner_le_re_manifoldLeviForm_logPoleWeight
    (T := T i) (hχ i hi) (hχc i hi) (hχ0 i hi) (hχ1 i hi) (hL i hi) (hLc i hi)
  refine ⟨∑ i ∈ s, B i, Finset.sum_nonneg hB0, fun δ hδ x v ↦ ?_⟩
  -- Levi forms add.
  have hsum (w : E) :
      (manifoldLeviForm E (∑ i ∈ s, logPoleWeight (p i) (T i) (χ i) δ) x w w).re =
        ∑ i ∈ s, (manifoldLeviForm E (logPoleWeight (p i) (T i) (χ i) δ) x w w).re := by
    rw [manifoldLeviForm_sum s fun i hi ↦
      (contMDiff_logPoleWeight (hχ i hi) (hLc i hi) hδ.1.ne').contMDiffAt,
      LinearMap.sum_apply, LinearMap.sum_apply, Complex.re_sum]
  rw [hsum v, Finset.sum_mul, ← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum fun i hi ↦ hB i hi δ hδ x v

end Sum

end SymplecticGeometry

end
