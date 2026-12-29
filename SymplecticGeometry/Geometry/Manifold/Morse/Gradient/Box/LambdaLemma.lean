/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Dynamics.Flow.Chart
public import SymplecticGeometry.Dynamics.LambdaLemma.BoxFlow
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Basic
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.TimeMap
public import TauCeti.Geometry.Manifold.Morse.Index
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Flow
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.TimeOne
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.TimeS

/-!
# The continuous-time λ-lemma for the negative gradient flow in the box chart

Let `c` be a nondegenerate critical point of a `C²` function `f` on a compact manifold with a
Riemannian metric `g`, whose Morse index is neither `0` nor the dimension. Let `B` be a box chart
at `c` (`SymplecticGeometry.NegGradientBoxChart`): the chart derivative `A` of `-∇f` at `c`, a
projection `P` commuting with `A` that gives an exponential dichotomy of `A`, and a chart `q` of
the maximal `C²` atlas at `c` in which the local stable and unstable sets of `c` are the range and
the kernel of `P`. Let `Eₛ = B.stable` and `Eᵤ = B.unstable` be the images of the range and the
kernel of `P` in the tangent space at `c`, with the norm of the metric at `c`.

This file puts together what the files of `Box/` prove about the negative gradient flow read on
`Eₛ × Eᵤ`, and checks that it is everything the continuous-time λ-lemmas
`SymplecticGeometry.exists_forall_flow_lipschitzOnWith` and
`SymplecticGeometry.exists_forall_flow_neg_lipschitzOnWith`
(`SymplecticGeometry.Dynamics.LambdaLemma.Flow`) ask of a flow:

* the map `Φ`, on every small box the identity at time `0` with the group law across signs,
  continuous in time and point together for `|t| ≤ 1`, keeping both axes, of
  `SymplecticGeometry.NegGradientBoxChart.exists_isBoxRead` (`Box/Flow.lean`);
* the box estimates of its time-`s` maps, `0 < s ≤ 1`, and of its time-`(-s)` maps, of
  `SymplecticGeometry.exists_boxEstimates_comp_negGradientFlow_comp_symm` and
  `SymplecticGeometry.exists_boxEstimates_comp_negGradientFlow_neg_comp_symm` (`Box/TimeS.lean`);
* the box estimates with the slab estimate of the time-one and time-`(-1)` maps, and their
  constants, of `SymplecticGeometry.exists_box_estimates_comp_negGradientFlow_one_comp_symm` and
  `SymplecticGeometry.exists_box_estimates_comp_negGradientFlow_neg_one_comp_symm`
  (`Box/TimeOne.lean`). These are stated for maps `F` that agree with the time-`(±1)` maps
  read through `B.addL`; since `B.addL` is injective, `F` and `Φ (±1)` agree on the box,
  and `SymplecticGeometry.SlabBoxEstimates.congr` moves the estimates over.

## Main results

* `SymplecticGeometry.NegGradientBoxChart.eventually_flowBoxEstimates_of_isBoxRead` and
  `SymplecticGeometry.NegGradientBoxChart.eventually_flowBoxEstimates_neg_of_isBoxRead`: a map
  that reads the negative gradient flow on every small box has, for any slope bound, the box
  estimates of its time-`s` maps, and of those of the reversed flow, on every small box.
* `SymplecticGeometry.exists_flowBoxEstimates_comp_negGradientFlow_comp_symm`: the negative
  gradient flow in the box chart satisfies, on every small box, every hypothesis of the
  continuous-time λ-lemma, for the flow and for the reversed flow, with a slope bound as large as
  wanted and an error `ε` of the time-one map as small as wanted against the gap `m - k`. On
  every small box the flow is also a flow forward and backward in time
  (`SymplecticGeometry.IsBoxFlow`), as the gluing through the boxes of a broken trajectory asks.
* `SymplecticGeometry.exists_forall_flow_lipschitzOnWith_comp_negGradientFlow_comp_symm`: the
  continuous-time λ-lemma for the negative gradient flow in the box chart, uniform in the disc,
  for entrance discs that are graphs over `Eᵤ` under the forward flow and exit discs that are
  graphs over `Eₛ` under the backward flow.

## References

* [J. Palis and W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7 (the λ-lemma).
-/

public section

open Bundle Filter Function Metric NormedSpace Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff Manifold NNReal

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ}

/-- **A box read of the negative gradient flow has the box estimates with any slope bound on
small boxes.** Let `c` be a nondegenerate critical point of positive Morse index of a `C²`
function `f`, and `B` a box chart at `c` (`SymplecticGeometry.NegGradientBoxChart`). If `Φ` is
the negative gradient flow read through `B.tangentChart` on every small box (`Flow.IsBoxRead`),
as the map of `SymplecticGeometry.NegGradientBoxChart.exists_isBoxRead` is, then for every slope
bound `S > 0`, `Φ` satisfies `SymplecticGeometry.FlowBoxEstimates` with slope bound `S` on every
small box. How small the box must be depends on `S`. -/
theorem NegGradientBoxChart.eventually_flowBoxEstimates_of_isBoxRead
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c : M}
    (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c)
    (hind : 0 < manifoldMorseIndex 𝓘(ℝ, E) f c) (B : NegGradientBoxChart g hf c)
    {Φ : ℝ → B.stable × B.unstable → B.stable × B.unstable}
    (hΦ : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ∀ᶠ δ in 𝓝[>] 0, (negGradientFlow g hf).IsBoxRead B.tangentChart Φ δ)
    {S : ℝ≥0} (hS : 0 < S) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ᶠ δ in 𝓝[>] 0, FlowBoxEstimates Φ δ S := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨r₁, hr₁, hflow⟩ := exists_boxEstimates_comp_negGradientFlow_comp_symm g hf hc hind B S hS
  have hpos : ∀ s ∈ Ioc (0 : ℝ) 1, s ∈ Icc (-1 : ℝ) 1 := fun s hs ↦ ⟨by linarith [hs.1], hs.2⟩
  filter_upwards [hΦ, Ioo_mem_nhdsGT hr₁] with δ h hδ₁
  exact hflow δ hδ₁.2.le Φ (fun s hs ↦ B.addL_apply_of_isBoxRead h s (hpos s hs))
    (fun s hs ↦ h.fst_apply_zero_left s (hpos s hs))
    (fun s hs ↦ h.snd_apply_zero_right s (hpos s hs))

/-- **A box read of the negative gradient flow has the box estimates of the reversed flow with
any slope bound on small boxes.** Let `c` be a nondegenerate critical point of a `C²` function
`f` whose Morse index is less than the dimension, and `B` a box chart at `c`
(`SymplecticGeometry.NegGradientBoxChart`). If `Φ` is the negative gradient flow read through
`B.tangentChart` on every small box (`Flow.IsBoxRead`), then for every slope bound `S > 0`, the
reversed and swapped flow `t ↦ Prod.swap ∘ Φ (-t) ∘ Prod.swap` on `B.unstable × B.stable`
satisfies `SymplecticGeometry.FlowBoxEstimates` with slope bound `S` on every small box. -/
theorem NegGradientBoxChart.eventually_flowBoxEstimates_neg_of_isBoxRead
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c : M}
    (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f c < Module.finrank ℝ E)
    (B : NegGradientBoxChart g hf c) {Φ : ℝ → B.stable × B.unstable → B.stable × B.unstable}
    (hΦ : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ∀ᶠ δ in 𝓝[>] 0, (negGradientFlow g hf).IsBoxRead B.tangentChart Φ δ)
    {S : ℝ≥0} (hS : 0 < S) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ᶠ δ in 𝓝[>] 0,
      FlowBoxEstimates (fun t (p : B.unstable × B.stable) ↦ (Φ (-t) p.swap).swap) δ S := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨r₁, hr₁, hflow⟩ :=
    exists_boxEstimates_comp_negGradientFlow_neg_comp_symm g hf hc hind B S hS
  have hneg : ∀ s ∈ Ioc (0 : ℝ) 1, -s ∈ Icc (-1 : ℝ) 1 := fun s hs ↦
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  filter_upwards [hΦ, Ioo_mem_nhdsGT hr₁] with δ h hδ₁
  exact hflow δ hδ₁.2.le Φ (fun s hs ↦ B.addL_apply_of_isBoxRead h (-s) (hneg s hs))
    (fun s hs ↦ h.fst_apply_zero_left (-s) (hneg s hs))
    (fun s hs ↦ h.snd_apply_zero_right (-s) (hneg s hs))

/-- **The negative gradient flow in the box chart satisfies the hypotheses of the
continuous-time λ-lemma.** Let `c` be a nondegenerate critical point of a `C²` function `f` whose
Morse index is neither `0` nor `finrank ℝ E`, and `B` a box chart at `c`
(`SymplecticGeometry.NegGradientBoxChart`), with chart `q = B.q`, the chart derivative `A = B.A`
of `-∇f` at `c` and its exponential dichotomy `B.P`. Let
`ι = (tangentSpaceCastModel 𝓘(ℝ, E) c).symm` and `Eₛ = B.stable`, `Eᵤ = B.unstable` the images
under `ι` of the range and the kernel of `B.P`, with the norm of the metric at `c`.

Then there is `Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ` such that:

* for every small `δ > 0` and `s ∈ [-1, 1]`, `Φ s` is, on the box of radius `δ`, the time-`s`
  map `q ∘ φ s ∘ q.symm` read through `B.addL`: `B.addL (Φ s x) = q (φ s (B.read x))`;
* for every small `δ > 0`, every real `t` and every `x` in the box of radius `δ` with `Φ t x`
  in the box, `φ t` keeps `B.read x = q.symm (B.addL x)` in the source of `q`, and
  `B.addL (Φ t x) = q (φ t (B.read x))`;
* on every small box, `Φ` is a flow on the box forward and backward in time
  (`SymplecticGeometry.IsBoxFlow`);
* for every `σ > 0` and every `ε₀ > 0` there are a slope bound `L ≥ σ`, constants `k`, `m` and
  `ε ≤ ε₀` with `ε ≤ ε₀ (m - k)`, and `T`, the restriction of `ι ∘ exp A ∘ ι⁻¹` to `Eᵤ`, such
  that on every small box `Φ` satisfies `SymplecticGeometry.FlowSlabEstimates` with slope bound
  `L`, constants `k`, `m`, `ε` and `T`: `k < 1 < m`, `m + ε (1 + L) ≤ ‖T⁻¹‖₊⁻¹` and
  `k L + ε ≤ m L`, the box estimates of the time-`s` maps of `Φ` with slope bound `L`, and the
  slab estimates of `Φ 1` with `k`, `ε` and `T`. With `IsBoxLocalFlow.isBoxSemiflow` and
  `IsBoxLocalFlow.continuousOn_Icc_zero_one` on the small boxes of the clause above, these give
  the hypotheses of `SymplecticGeometry.exists_forall_flow_lipschitzOnWith`;
* likewise, for every `σ > 0` and every `ε₀ > 0` there are a slope bound `L ≥ σ` and constants
  `k`, `m` and `ε ≤ ε₀` with `ε ≤ ε₀ (m - k)`, chosen independently of those above, and the
  restriction `S` of `ι ∘ exp (-A) ∘ ι⁻¹` to `Eₛ`, such that on every small box the swapped
  reversed flow `t ↦ Prod.swap ∘ Φ (-t) ∘ Prod.swap` on `Eᵤ × Eₛ` satisfies
  `SymplecticGeometry.FlowSlabEstimates` with slope bound `L`, constants `k`, `m`, `ε` and `S`.
  With `IsBoxLocalFlow.isBoxSemiflow_neg` and `IsBoxLocalFlow.continuousOn_apply_neg` on the
  small boxes of the third clause above, these give the hypotheses of
  `exists_forall_flow_neg_lipschitzOnWith`. -/
theorem exists_flowBoxEstimates_comp_negGradientFlow_comp_symm
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c : M}
    (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c)
    (hind : 0 < manifoldMorseIndex 𝓘(ℝ, E) f c)
    (hind' : manifoldMorseIndex 𝓘(ℝ, E) f c < Module.finrank ℝ E)
    (B : NegGradientBoxChart g hf c) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∃ Φ : ℝ → B.stable × B.unstable → B.stable × B.unstable,
      (∀ᶠ δ in 𝓝[>] 0, ∀ s ∈ Icc (-1 : ℝ) 1,
        ∀ x ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ,
          B.addL (Φ s x) = B.q (negGradientFlow g hf s (B.read x))) ∧
      (∀ᶠ δ in 𝓝[>] 0, ∀ t : ℝ, ∀ x ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ,
        Φ t x ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ →
        negGradientFlow g hf t (B.read x) ∈ B.q.source ∧
          B.addL (Φ t x) = B.q (negGradientFlow g hf t (B.read x))) ∧
      (∀ᶠ δ in 𝓝[>] 0, IsBoxFlow Φ δ) ∧
      (∀ σ ε₀ : ℝ≥0, 0 < σ → 0 < ε₀ → ∃ (k m ε L : ℝ≥0) (T : B.unstable ≃L[ℝ] B.unstable),
        (∀ y : B.unstable, (T y : TangentSpace 𝓘(ℝ, E) c) =
          (tangentSpaceCastModel 𝓘(ℝ, E) c).symm (exp B.A (tangentSpaceCastModel 𝓘(ℝ, E) c y))) ∧
        σ ≤ L ∧ ε ≤ ε₀ ∧ ε ≤ ε₀ * (m - k) ∧ ∀ᶠ δ in 𝓝[>] 0, FlowSlabEstimates Φ δ L k m ε T) ∧
      ∀ σ ε₀ : ℝ≥0, 0 < σ → 0 < ε₀ → ∃ (k m ε L : ℝ≥0) (S : B.stable ≃L[ℝ] B.stable),
        (∀ x : B.stable, (S x : TangentSpace 𝓘(ℝ, E) c) =
          (tangentSpaceCastModel 𝓘(ℝ, E) c).symm
            (exp (-B.A) (tangentSpaceCastModel 𝓘(ℝ, E) c x))) ∧
        σ ≤ L ∧ ε ≤ ε₀ ∧ ε ≤ ε₀ * (m - k) ∧ ∀ᶠ δ in 𝓝[>] 0,
          FlowSlabEstimates (fun t (p : B.unstable × B.stable) ↦ (Φ (-t) p.swap).swap) δ L k m ε
            S := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨Φ, hΦ⟩ := B.exists_isBoxRead hc.mem_criticalPoints
  -- The time-one estimates hold for a map `F` of the whole product; the time maps of `Φ` agree
  -- with it on the box, since `B.addL` is injective.
  obtain ⟨F, hF, T, hTA, hest⟩ := exists_box_estimates_comp_negGradientFlow_one_comp_symm g hf hc
    hind B
  obtain ⟨F', hF', S, hSA, hest'⟩ := exists_box_estimates_comp_negGradientFlow_neg_one_comp_symm g
    hf hc hind' B
  refine ⟨Φ, hΦ.mono fun δ h ↦ B.addL_apply_of_isBoxRead h,
    hΦ.mono fun δ h ↦ B.mem_source_and_addL_apply_of_isBoxRead h, ?_,
    fun σ ε₀ hσ hε₀ ↦ ?_, fun σ ε₀ hσ hε₀ ↦ ?_⟩
  · -- Any slope bound does for the box estimates that `IsBoxFlow` asks for; take `1`.
    filter_upwards [hΦ, B.eventually_flowBoxEstimates_of_isBoxRead g hf hc hind hΦ one_pos]
      with δ h hflow
    exact ⟨h.toIsBoxLocalFlow, 1, hflow⟩
  · obtain ⟨k, m, ε, L, hk, hm, hσL, hεε₀, hεm, hmL, hL, r₀, hr₀, hslab⟩ := hest σ ε₀ hε₀
    refine ⟨k, m, ε, L, T, hTA, hσL, hεε₀, hεm, ?_⟩
    filter_upwards [hΦ, Ioo_mem_nhdsGT hr₀,
      B.eventually_flowBoxEstimates_of_isBoxRead g hf hc hind hΦ (hσ.trans_le hσL)]
      with δ h hδ₀ hflow
    refine ⟨hk, hm, hmL, hL, hflow, (hslab δ ⟨hδ₀.1, hδ₀.2.le⟩).congr fun p hp ↦ ?_⟩
    exact B.addL_injective
      ((hF p).trans (B.addL_apply_of_isBoxRead h 1 ⟨by norm_num, le_rfl⟩ p hp).symm)
  · obtain ⟨k, m, ε, L, hk, hm, hσL, hεε₀, hεm, hmL, hL, r₀, hr₀, hslab⟩ := hest' σ ε₀ hε₀
    refine ⟨k, m, ε, L, S, hSA, hσL, hεε₀, hεm, ?_⟩
    filter_upwards [hΦ, Ioo_mem_nhdsGT hr₀,
      B.eventually_flowBoxEstimates_neg_of_isBoxRead g hf hc hind' hΦ (hσ.trans_le hσL)]
      with δ h hδ₀ hflow
    refine ⟨hk, hm, hmL, hL, hflow, (hslab δ ⟨hδ₀.1, hδ₀.2.le⟩).congr fun p hp ↦ ?_⟩
    refine Prod.swap_injective (B.addL_injective ?_)
    rw [Prod.swap_swap]
    exact (hF' p).trans
      (B.addL_apply_of_isBoxRead h (-1) ⟨le_rfl, by norm_num⟩ p.swap ⟨hp.2, hp.1⟩).symm

/-- **The continuous-time λ-lemma for the negative gradient flow in the box chart.** With the
hypotheses and notation of `exists_flowBoxEstimates_comp_negGradientFlow_comp_symm`, there is
`Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ` whose time-`s` maps, `s ∈ [-1, 1]`, are on every small box the
time-`s` maps of the negative gradient flow `φ` read in the chart through `B.addL`,
`B.addL (Φ s x) = q (φ s (B.read x))`, such that:

* for every `σ > 0` there is a slope bound `L ≥ σ` such that on every small box of radius `δ`,
  for every `0 < ρ₀ ≤ δ` and `τ > 0`, there is a time `t₀` such that for every entrance disc that
  is the graph of an `L`-Lipschitz map `g₀ : Eᵤ → Eₛ` over the ball of radius `ρ₀`, with values in
  the ball of radius `δ`, and every `t ≥ t₀`, the image under `Φ t` of the points of the disc whose
  orbit segment over `[0, t]` stays in the box, the set `SymplecticGeometry.boxExits Φ δ ρ₀ t g₀`,
  contains the graph of a `τ`-Lipschitz map over the ball of radius `δ` of `Eᵤ` with sup norm at
  most `τ` (`SymplecticGeometry.exists_forall_flow_lipschitzOnWith`);
* the same for the reversed flow `t ↦ Φ (-t)` and exit discs that are graphs over the ball of
  radius `ρ₀` of `Eₛ` (`SymplecticGeometry.exists_forall_flow_neg_lipschitzOnWith`). -/
theorem exists_forall_flow_lipschitzOnWith_comp_negGradientFlow_comp_symm
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c : M}
    (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c)
    (hind : 0 < manifoldMorseIndex 𝓘(ℝ, E) f c)
    (hind' : manifoldMorseIndex 𝓘(ℝ, E) f c < Module.finrank ℝ E)
    (B : NegGradientBoxChart g hf c) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∃ Φ : ℝ → B.stable × B.unstable → B.stable × B.unstable,
      (∀ᶠ δ in 𝓝[>] 0, ∀ s ∈ Icc (-1 : ℝ) 1,
        ∀ x ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ,
          B.addL (Φ s x) = B.q (negGradientFlow g hf s (B.read x))) ∧
      (∀ σ : ℝ≥0, 0 < σ → ∃ L ≥ σ, ∀ᶠ δ in 𝓝[>] 0, ∀ ρ₀ : ℝ, 0 < ρ₀ → ρ₀ ≤ δ →
        ∀ τ : ℝ≥0, 0 < τ → ∃ t₀ : ℝ, ∀ g₀ : B.unstable → B.stable,
          LipschitzOnWith L g₀ (closedBall 0 ρ₀) →
          MapsTo g₀ (closedBall 0 ρ₀) (closedBall 0 δ) → ∀ t ≥ t₀, ∃ g' : B.unstable → B.stable,
            (∀ z ∈ closedBall (0 : B.unstable) δ, (g' z, z) ∈ boxExits Φ δ ρ₀ t g₀) ∧
            LipschitzOnWith τ g' (closedBall 0 δ) ∧
              ∀ z ∈ closedBall (0 : B.unstable) δ, ‖g' z‖ ≤ τ) ∧
      ∀ σ : ℝ≥0, 0 < σ → ∃ L ≥ σ, ∀ᶠ δ in 𝓝[>] 0, ∀ ρ₀ : ℝ, 0 < ρ₀ → ρ₀ ≤ δ →
        ∀ τ : ℝ≥0, 0 < τ → ∃ t₀ : ℝ, ∀ h₀ : B.stable → B.unstable,
          LipschitzOnWith L h₀ (closedBall 0 ρ₀) →
          MapsTo h₀ (closedBall 0 ρ₀) (closedBall 0 δ) → ∀ t ≥ t₀, ∃ g' : B.stable → B.unstable,
            (∀ z ∈ closedBall (0 : B.stable) δ, ∃ w ∈ closedBall (0 : B.stable) ρ₀,
              (∀ u ∈ Icc 0 t,
                Φ (-u) (w, h₀ w) ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ) ∧
              Φ (-t) (w, h₀ w) = (z, g' z)) ∧
            LipschitzOnWith τ g' (closedBall 0 δ) ∧
              ∀ z ∈ closedBall (0 : B.stable) δ, ‖g' z‖ ≤ τ := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨Φ, hsum, -, hflow, hfwd, hbwd⟩ := exists_flowBoxEstimates_comp_negGradientFlow_comp_symm g
    hf hc hind hind' B
  refine ⟨Φ, hsum, fun σ hσ ↦ ?_, fun σ hσ ↦ ?_⟩
  · obtain ⟨k, m, ε, L, T, -, hσL, -, -, hev⟩ := hfwd σ 1 hσ one_pos
    exact ⟨L, hσL, (hflow.and hev).mono fun δ ⟨hΦ, hest⟩ ρ₀ hρ₀ hρ₀δ τ hτ ↦
      exists_forall_flow_lipschitzOnWith hΦ.isBoxSemiflow
        (fun x hx ↦ hΦ.continuousOn_Icc_zero_one.uncurry_right (f := Φ) x hx) hest hρ₀ hρ₀δ hτ⟩
  · obtain ⟨k, m, ε, L, S, -, hσL, -, -, hev⟩ := hbwd σ 1 hσ one_pos
    exact ⟨L, hσL, (hflow.and hev).mono fun δ ⟨hΦ, hest⟩ ρ₀ hρ₀ hρ₀δ τ hτ ↦
      exists_forall_flow_neg_lipschitzOnWith hΦ.isBoxSemiflow_neg
        (fun _ ↦ hΦ.continuousOn_apply_neg) hest hρ₀ hρ₀δ hτ⟩

end SymplecticGeometry

end
