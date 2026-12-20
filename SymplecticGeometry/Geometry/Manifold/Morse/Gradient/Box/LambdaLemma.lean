/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Dynamics.LambdaLemma.Flow
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.TimeMap
public import TauCeti.Geometry.Manifold.Morse.Index
import SymplecticGeometry.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
import TauCeti.Algebra.Module.Equiv.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Flow
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.TimeOne
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.TimeS
import Mathlib.LinearAlgebra.Projection

/-!
# The continuous-time λ-lemma for the negative gradient flow in the box chart

Let `c` be a nondegenerate critical point of a `C²` function `f` on a compact manifold with a
Riemannian metric `g`, whose Morse index is neither `0` nor the dimension. Let `A` be the chart
derivative of `-∇f` at `c`, `P` a projection commuting with `A` that gives an exponential
dichotomy of `A`, and `q` a chart of the maximal `C²` atlas at `c` in which the local stable and
unstable sets of `c` are the range and the kernel of `P`, such as the box chart of
`SymplecticGeometry.exists_mem_maximalAtlas_negGradientFlow_mem_iff`. Let `Eₛ` and `Eᵤ` be the
images of the range and the kernel of `P` in the tangent space at `c`, with the norm of the metric
at `c`.

This file puts together what the files of `Box/` prove about the negative gradient flow read on
`Eₛ × Eᵤ`, and checks that it is everything the continuous-time λ-lemmas
`SymplecticGeometry.exists_forall_flow_lipschitzOnWith` and
`SymplecticGeometry.exists_forall_flow_neg_lipschitzOnWith`
(`SymplecticGeometry.Dynamics.LambdaLemma.Flow`) ask of a flow:

* the semiflow `Φ` on every small box, continuous in time and point together for `|t| ≤ 1`,
  keeping both axes, of
  `SymplecticGeometry.exists_semiflow_prod_comp_negGradientFlow_comp_symm` (`Box/Flow.lean`);
* the box estimates of its time-`s` maps, `0 < s ≤ 1`, and of its time-`(-s)` maps, of
  `SymplecticGeometry.exists_boxEstimates_comp_negGradientFlow_comp_symm` and
  `SymplecticGeometry.exists_boxEstimates_comp_negGradientFlow_neg_comp_symm` (`Box/TimeS.lean`);
* the box estimates with the slab estimate of the time-one and time-`(-1)` maps, and their
  constants, of `SymplecticGeometry.exists_box_estimates_comp_negGradientFlow_one_comp_symm` and
  `SymplecticGeometry.exists_box_estimates_comp_negGradientFlow_neg_one_comp_symm`
  (`Box/TimeOne.lean`). These are stated for maps `F` that agree with the time-`(±1)` maps
  read through `(x, y) ↦ x + y`; since `Eₛ` and `Eᵤ` are complements, `F` and `Φ (±1)` agree on
  the box, and `SymplecticGeometry.SlabBoxEstimates.congr` moves the estimates over.

## Main results

* `SymplecticGeometry.exists_flowBoxEstimates_comp_negGradientFlow_comp_symm`: the negative
  gradient flow in the box chart satisfies, on every small box, every hypothesis of the
  continuous-time λ-lemma, for the flow and for the reversed flow, with a slope bound as large as
  wanted.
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

/-- **The negative gradient flow in the box chart satisfies the hypotheses of the
continuous-time λ-lemma.** Let `c` be a nondegenerate critical point of a `C²` function `f` whose
Morse index is neither `0` nor `finrank ℝ E`, `A` the chart derivative of `-∇f` at `c`, `P` a
projection commuting with `A` that gives an exponential dichotomy of `A` with rate `α > 0`, and
`q` a chart of the maximal `C²` atlas with `c` in its source, `q c = 0`, derivative at `c` the
identity, and in which the forward orbits that stay near `c` start on the range of `P` and the
backward ones on its kernel. Let `ι = (tangentSpaceCastModel 𝓘(ℝ, E) c).symm` and `Eₛ`, `Eᵤ` the
images under `ι` of the range and the kernel of `P`, with the norm of the metric at `c`.

Then there is `Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ` such that:

* for every small `δ > 0` and `s ∈ [-1, 1]`, `Φ s` is, on the box of radius `δ`, the time-`s`
  map `ι ∘ q ∘ φ s ∘ q.symm ∘ ι⁻¹` read through `(x, y) ↦ x + y`;
* for every small `δ > 0`, every real `t` and every `x` in the box of radius `δ` with `Φ t x`
  in the box, `φ t` keeps `q.symm (ι⁻¹ (x.1 + x.2))` in the source of `q`, and `Φ t x` is the
  time-`t` map `ι ∘ q ∘ φ t ∘ q.symm ∘ ι⁻¹` read through `(x, y) ↦ x + y`;
* for every `σ > 0` there are a slope bound `L ≥ σ`, constants `k < 1 < m` and `ε`, and `T`, the
  restriction of `ι ∘ exp A ∘ ι⁻¹` to `Eᵤ`, with `m + ε (1 + L) ≤ ‖T⁻¹‖₊⁻¹` and
  `k L + ε ≤ m L`, such that on every small box `Φ` is a semiflow, `(t, x) ↦ Φ t x` is continuous
  on `[0, 1]` times the box, its time-`s` maps satisfy `SymplecticGeometry.FlowBoxEstimates` with
  slope bound `L`, and `Φ 1` satisfies `SymplecticGeometry.SlabBoxEstimates` with `k`, `ε` and
  `T`: these give the hypotheses of `SymplecticGeometry.exists_forall_flow_lipschitzOnWith`;
* the same for the reversed flow `t ↦ Φ (-t)`, with the factors exchanged and `T` replaced by the
  restriction `S` of `ι ∘ exp (-A) ∘ ι⁻¹` to `Eₛ`: these give the hypotheses of
  `SymplecticGeometry.exists_forall_flow_neg_lipschitzOnWith`. -/
theorem exists_flowBoxEstimates_comp_negGradientFlow_comp_symm
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c : M}
    (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c)
    (hind : 0 < manifoldMorseIndex 𝓘(ℝ, E) f c)
    (hind' : manifoldMorseIndex 𝓘(ℝ, E) f c < Module.finrank ℝ E) {A P : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) c)
    (hP : IsIdempotentElem P) (hAP : Commute A P) {K α : ℝ} (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    {q : OpenPartialHomeomorph M E} (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M)
    (hcq : c ∈ q.source) (hqc : q c = 0)
    (hqd : HasFDerivAt (q ∘ (extChartAt 𝓘(ℝ, E) c).symm) (ContinuousLinearMap.id ℝ E)
      (extChartAt 𝓘(ℝ, E) c c))
    {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r)
    (hPq : ∀ z ∈ closedBall (0 : E) ρ,
      ((∀ t, 0 ≤ t → negGradientFlow g hf t (q.symm z) ∈ q.symm '' closedBall 0 r) ↔
        z ∈ range P) ∧
      ((∀ t, t ≤ 0 → negGradientFlow g hf t (q.symm z) ∈ q.symm '' closedBall 0 r) ↔
        P z = 0)) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ (Eₛ Eᵤ : Submodule ℝ (TangentSpace 𝓘(ℝ, E) c)),
      Eₛ = P.range.map ((tangentSpaceCastModel 𝓘(ℝ, E) c).symm : E →ₗ[ℝ] _) →
      Eᵤ = P.ker.map ((tangentSpaceCastModel 𝓘(ℝ, E) c).symm : E →ₗ[ℝ] _) →
      ∃ Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ,
        (∀ᶠ δ in 𝓝[>] 0, ∀ s ∈ Icc (-1 : ℝ) 1,
          ∀ x ∈ closedBall (0 : Eₛ) δ ×ˢ closedBall (0 : Eᵤ) δ,
            ((Φ s x).1 : TangentSpace 𝓘(ℝ, E) c) + (Φ s x).2 =
              (tangentSpaceCastModel 𝓘(ℝ, E) c).symm ((q ∘ negGradientFlow g hf s ∘ q.symm)
                (tangentSpaceCastModel 𝓘(ℝ, E) c ((x.1 : TangentSpace 𝓘(ℝ, E) c) + x.2)))) ∧
        (∀ᶠ δ in 𝓝[>] 0, ∀ t : ℝ, ∀ x ∈ closedBall (0 : Eₛ) δ ×ˢ closedBall (0 : Eᵤ) δ,
          Φ t x ∈ closedBall (0 : Eₛ) δ ×ˢ closedBall (0 : Eᵤ) δ →
          negGradientFlow g hf t (q.symm (tangentSpaceCastModel 𝓘(ℝ, E) c
              ((x.1 : TangentSpace 𝓘(ℝ, E) c) + x.2))) ∈ q.source ∧
            ((Φ t x).1 : TangentSpace 𝓘(ℝ, E) c) + (Φ t x).2 =
              (tangentSpaceCastModel 𝓘(ℝ, E) c).symm ((q ∘ negGradientFlow g hf t ∘ q.symm)
                (tangentSpaceCastModel 𝓘(ℝ, E) c ((x.1 : TangentSpace 𝓘(ℝ, E) c) + x.2)))) ∧
        (∀ σ : ℝ≥0, 0 < σ → ∃ (k m ε L : ℝ≥0) (T : Eᵤ ≃L[ℝ] Eᵤ),
          (∀ y : Eᵤ, (T y : TangentSpace 𝓘(ℝ, E) c) =
            (tangentSpaceCastModel 𝓘(ℝ, E) c).symm (exp A (tangentSpaceCastModel 𝓘(ℝ, E) c y))) ∧
          k < 1 ∧ 1 < m ∧ σ ≤ L ∧
          m + ε * (1 + L) ≤ ‖(T.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹ ∧ k * L + ε ≤ m * L ∧
          ∀ᶠ δ in 𝓝[>] 0, IsBoxSemiflow Φ δ ∧
            ContinuousOn (fun p : ℝ × (Eₛ × Eᵤ) ↦ Φ p.1 p.2)
              (Icc 0 1 ×ˢ (closedBall (0 : Eₛ) δ ×ˢ closedBall (0 : Eᵤ) δ)) ∧
            FlowBoxEstimates Φ δ L ∧ SlabBoxEstimates (Φ 1) δ k ε T) ∧
        ∀ σ : ℝ≥0, 0 < σ → ∃ (k m ε L : ℝ≥0) (S : Eₛ ≃L[ℝ] Eₛ),
          (∀ x : Eₛ, (S x : TangentSpace 𝓘(ℝ, E) c) =
            (tangentSpaceCastModel 𝓘(ℝ, E) c).symm
              (exp (-A) (tangentSpaceCastModel 𝓘(ℝ, E) c x))) ∧
          k < 1 ∧ 1 < m ∧ σ ≤ L ∧
          m + ε * (1 + L) ≤ ‖(S.symm : Eₛ →L[ℝ] Eₛ)‖₊⁻¹ ∧ k * L + ε ≤ m * L ∧
          ∀ᶠ δ in 𝓝[>] 0, IsBoxSemiflow (fun t ↦ Φ (-t)) δ ∧
            ContinuousOn (fun p : ℝ × (Eₛ × Eᵤ) ↦ Φ (-p.1) p.2)
              (Icc 0 1 ×ˢ (closedBall (0 : Eₛ) δ ×ˢ closedBall (0 : Eᵤ) δ)) ∧
            FlowBoxEstimates (fun t (p : Eᵤ × Eₛ) ↦ (Φ (-t) p.swap).swap) δ L ∧
            SlabBoxEstimates (fun p : Eᵤ × Eₛ ↦ (Φ (-1) p.swap).swap) δ k ε S := by
  intro Eₛ Eᵤ hEₛ hEᵤ
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  -- `Eₛ` and `Eᵤ` are the range and the kernel of `P` read in the tangent space through `ι`,
  -- which are complements.
  let ι : E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) c := (tangentSpaceCastModel 𝓘(ℝ, E) c).symm
  have hE : IsCompl Eₛ Eᵤ := by
    rw [hEₛ.trans (LinearEquiv.range_conj ι.toLinearEquiv P).symm,
      hEᵤ.trans (LinearEquiv.ker_conj ι.toLinearEquiv P).symm]
    exact ContinuousLinearMap.IsIdempotentElem.isCompl (hP.map ι.conjContinuousAlgEquiv)
  obtain ⟨Φ, hΦ⟩ := exists_semiflow_prod_comp_negGradientFlow_comp_symm g hf hc.mem_criticalPoints
    hP hcq hqc hρ hr hPq Eₛ Eᵤ hEₛ hEᵤ
  have hsum := hΦ.mono fun δ h ↦ h.2.2.2.2.2.2.1
  -- The time-one estimates hold for a map `F` of the whole product; the time maps of `Φ` agree
  -- with it on the box, since `(x, y) ↦ x + y` is injective on `Eₛ × Eᵤ`.
  have hq₁ : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by norm_num) hq
  have hf₁ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ((1 : ℕ) + 1) f := hf.of_le (by norm_num)
  obtain ⟨F, hF, T, hTA, hest⟩ := exists_box_estimates_comp_negGradientFlow_one_comp_symm g hf
    le_rfl hf₁ hc hind hA hP hAP hα hs hu hq₁ hcq hqc hqd hρ hr hPq Eₛ Eᵤ hEₛ hEᵤ
  obtain ⟨F', hF', S, hSA, hest'⟩ := exists_box_estimates_comp_negGradientFlow_neg_one_comp_symm g
    hf le_rfl hf₁ hc hind' hA hP hAP hα hs hu hq₁ hcq hqc hqd hρ hr hPq Eₛ Eᵤ hEₛ hEᵤ
  have hneg : ∀ s ∈ Ioc (0 : ℝ) 1, -s ∈ Icc (-1 : ℝ) 1 := fun s hs ↦
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hpos : ∀ s ∈ Ioc (0 : ℝ) 1, s ∈ Icc (-1 : ℝ) 1 := fun s hs ↦
    ⟨by linarith [hs.1], hs.2⟩
  refine ⟨Φ, hsum, hΦ.mono fun δ h ↦ h.2.2.2.2.2.2.2, fun σ hσ ↦ ?_, fun σ hσ ↦ ?_⟩
  · obtain ⟨k, m, ε, L, hk, hm, hσL, hmL, hL, r₀, hr₀, hslab⟩ := hest σ
    obtain ⟨r₁, hr₁, hflow⟩ := exists_boxEstimates_comp_negGradientFlow_comp_symm g hf hc hA hP
      hAP hα hs hu hq hcq hqc hqd hind Eₛ Eᵤ hEₛ hEᵤ L (hσ.trans_le hσL)
    refine ⟨k, m, ε, L, T, hTA, hk, hm, hσL, hmL, hL, ?_⟩
    filter_upwards [hΦ, hsum, Ioo_mem_nhdsGT hr₀, Ioo_mem_nhdsGT hr₁] with δ
      ⟨hfwd, _, hcont, _, h₁, h₂, _, _⟩ hδ hδ₀ hδ₁
    refine ⟨hfwd, hcont, hflow δ hδ₁.2.le Φ (fun s hs ↦ hδ s (hpos s hs))
      (fun s hs ↦ h₁ s (hpos s hs)) (fun s hs ↦ h₂ s (hpos s hs)),
      (hslab δ ⟨hδ₀.1, hδ₀.2.le⟩).congr fun p hp ↦ ?_⟩
    apply (Submodule.prodEquivOfIsCompl Eₛ Eᵤ hE).injective
    rw [Submodule.coe_prodEquivOfIsCompl', Submodule.coe_prodEquivOfIsCompl']
    exact (hF p.1 p.2).trans (hδ 1 ⟨by norm_num, le_rfl⟩ p hp).symm
  · obtain ⟨k, m, ε, L, hk, hm, hσL, hmL, hL, r₀, hr₀, hslab⟩ := hest' σ
    obtain ⟨r₁, hr₁, hflow⟩ := exists_boxEstimates_comp_negGradientFlow_neg_comp_symm g hf hc hA
      hP hAP hα hs hu hq hcq hqc hqd hind' Eₛ Eᵤ hEₛ hEᵤ L (hσ.trans_le hσL)
    refine ⟨k, m, ε, L, S, hSA, hk, hm, hσL, hmL, hL, ?_⟩
    filter_upwards [hΦ, hsum, Ioo_mem_nhdsGT hr₀, Ioo_mem_nhdsGT hr₁] with δ
      ⟨_, hbwd, _, hcont, h₁, h₂, _, _⟩ hδ hδ₀ hδ₁
    refine ⟨hbwd, hcont, hflow δ hδ₁.2.le Φ (fun s hs ↦ hδ (-s) (hneg s hs))
      (fun s hs ↦ h₁ (-s) (hneg s hs)) (fun s hs ↦ h₂ (-s) (hneg s hs)),
      (hslab δ ⟨hδ₀.1, hδ₀.2.le⟩).congr fun p hp ↦ ?_⟩
    apply (Submodule.prodEquivOfIsCompl Eᵤ Eₛ hE.symm).injective
    rw [Submodule.coe_prodEquivOfIsCompl', Submodule.coe_prodEquivOfIsCompl', Prod.fst_swap,
      Prod.snd_swap, add_comm ((Φ (-1) p.swap).2 : TangentSpace 𝓘(ℝ, E) c)]
    exact (hF' p.2 p.1).trans ((hδ (-1) ⟨le_rfl, by norm_num⟩ p.swap ⟨hp.2, hp.1⟩).trans
      (by rw [Prod.fst_swap, Prod.snd_swap])).symm

/-- **The continuous-time λ-lemma for the negative gradient flow in the box chart.** With the
hypotheses and notation of `exists_flowBoxEstimates_comp_negGradientFlow_comp_symm`, there is
`Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ` whose time-`s` maps, `s ∈ [-1, 1]`, are on every small box the
time-`s` maps of the negative gradient flow `φ` read in the chart through `(x, y) ↦ x + y`, such
that:

* for every `σ > 0` there is a slope bound `L ≥ σ` such that on every small box of radius `δ`,
  for every `0 < ρ₀ ≤ δ` and `τ > 0`, there is a time `t₀` such that for every entrance disc that
  is the graph of an `L`-Lipschitz map `g₀ : Eᵤ → Eₛ` over the ball of radius `ρ₀`, with values in
  the ball of radius `δ`, and every `t ≥ t₀`, the image under `Φ t` of the points of the disc whose
  orbit segment over `[0, t]` stays in the box contains the graph of a `τ`-Lipschitz map over the
  ball of radius `δ` of `Eᵤ` with sup norm at most `τ`
  (`SymplecticGeometry.exists_forall_flow_lipschitzOnWith`);
* the same for the reversed flow `t ↦ Φ (-t)` and exit discs that are graphs over the ball of
  radius `ρ₀` of `Eₛ` (`SymplecticGeometry.exists_forall_flow_neg_lipschitzOnWith`). -/
theorem exists_forall_flow_lipschitzOnWith_comp_negGradientFlow_comp_symm
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c : M}
    (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c)
    (hind : 0 < manifoldMorseIndex 𝓘(ℝ, E) f c)
    (hind' : manifoldMorseIndex 𝓘(ℝ, E) f c < Module.finrank ℝ E) {A P : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) c)
    (hP : IsIdempotentElem P) (hAP : Commute A P) {K α : ℝ} (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    {q : OpenPartialHomeomorph M E} (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M)
    (hcq : c ∈ q.source) (hqc : q c = 0)
    (hqd : HasFDerivAt (q ∘ (extChartAt 𝓘(ℝ, E) c).symm) (ContinuousLinearMap.id ℝ E)
      (extChartAt 𝓘(ℝ, E) c c))
    {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r)
    (hPq : ∀ z ∈ closedBall (0 : E) ρ,
      ((∀ t, 0 ≤ t → negGradientFlow g hf t (q.symm z) ∈ q.symm '' closedBall 0 r) ↔
        z ∈ range P) ∧
      ((∀ t, t ≤ 0 → negGradientFlow g hf t (q.symm z) ∈ q.symm '' closedBall 0 r) ↔
        P z = 0)) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ (Eₛ Eᵤ : Submodule ℝ (TangentSpace 𝓘(ℝ, E) c)),
      Eₛ = P.range.map ((tangentSpaceCastModel 𝓘(ℝ, E) c).symm : E →ₗ[ℝ] _) →
      Eᵤ = P.ker.map ((tangentSpaceCastModel 𝓘(ℝ, E) c).symm : E →ₗ[ℝ] _) →
      ∃ Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ,
        (∀ᶠ δ in 𝓝[>] 0, ∀ s ∈ Icc (-1 : ℝ) 1,
          ∀ x ∈ closedBall (0 : Eₛ) δ ×ˢ closedBall (0 : Eᵤ) δ,
            ((Φ s x).1 : TangentSpace 𝓘(ℝ, E) c) + (Φ s x).2 =
              (tangentSpaceCastModel 𝓘(ℝ, E) c).symm ((q ∘ negGradientFlow g hf s ∘ q.symm)
                (tangentSpaceCastModel 𝓘(ℝ, E) c ((x.1 : TangentSpace 𝓘(ℝ, E) c) + x.2)))) ∧
        (∀ σ : ℝ≥0, 0 < σ → ∃ L ≥ σ, ∀ᶠ δ in 𝓝[>] 0, ∀ ρ₀ : ℝ, 0 < ρ₀ → ρ₀ ≤ δ →
          ∀ τ : ℝ≥0, 0 < τ → ∃ t₀ : ℝ, ∀ g₀ : Eᵤ → Eₛ, LipschitzOnWith L g₀ (closedBall 0 ρ₀) →
            MapsTo g₀ (closedBall 0 ρ₀) (closedBall 0 δ) → ∀ t ≥ t₀, ∃ g' : Eᵤ → Eₛ,
              (∀ z ∈ closedBall (0 : Eᵤ) δ, ∃ w ∈ closedBall (0 : Eᵤ) ρ₀,
                (∀ u ∈ Icc 0 t,
                  Φ u (g₀ w, w) ∈ closedBall (0 : Eₛ) δ ×ˢ closedBall (0 : Eᵤ) δ) ∧
                Φ t (g₀ w, w) = (g' z, z)) ∧
              LipschitzOnWith τ g' (closedBall 0 δ) ∧ ∀ z ∈ closedBall (0 : Eᵤ) δ, ‖g' z‖ ≤ τ) ∧
        ∀ σ : ℝ≥0, 0 < σ → ∃ L ≥ σ, ∀ᶠ δ in 𝓝[>] 0, ∀ ρ₀ : ℝ, 0 < ρ₀ → ρ₀ ≤ δ →
          ∀ τ : ℝ≥0, 0 < τ → ∃ t₀ : ℝ, ∀ h₀ : Eₛ → Eᵤ, LipschitzOnWith L h₀ (closedBall 0 ρ₀) →
            MapsTo h₀ (closedBall 0 ρ₀) (closedBall 0 δ) → ∀ t ≥ t₀, ∃ g' : Eₛ → Eᵤ,
              (∀ z ∈ closedBall (0 : Eₛ) δ, ∃ w ∈ closedBall (0 : Eₛ) ρ₀,
                (∀ u ∈ Icc 0 t,
                  Φ (-u) (w, h₀ w) ∈ closedBall (0 : Eₛ) δ ×ˢ closedBall (0 : Eᵤ) δ) ∧
                Φ (-t) (w, h₀ w) = (z, g' z)) ∧
              LipschitzOnWith τ g' (closedBall 0 δ) ∧ ∀ z ∈ closedBall (0 : Eₛ) δ, ‖g' z‖ ≤ τ := by
  intro Eₛ Eᵤ hEₛ hEᵤ
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨Φ, hsum, -, hfwd, hbwd⟩ := exists_flowBoxEstimates_comp_negGradientFlow_comp_symm g hf
    hc hind hind' hA hP hAP hα hs hu hq hcq hqc hqd hρ hr hPq Eₛ Eᵤ hEₛ hEᵤ
  refine ⟨Φ, hsum, fun σ hσ ↦ ?_, fun σ hσ ↦ ?_⟩
  · obtain ⟨k, m, ε, L, T, -, hk, hm, hσL, hmL, hL, hev⟩ := hfwd σ hσ
    exact ⟨L, hσL, hev.mono fun δ ⟨hΦ, hcont, hΦs, hΦ₁⟩ ρ₀ hρ₀ hρ₀δ τ hτ ↦
      exists_forall_flow_lipschitzOnWith hΦ (fun x hx ↦ hcont.uncurry_right (f := Φ) x hx) hΦs
        hΦ₁ hk hm hmL hL hρ₀ hρ₀δ hτ⟩
  · obtain ⟨k, m, ε, L, S, -, hk, hm, hσL, hmL, hL, hev⟩ := hbwd σ hσ
    exact ⟨L, hσL, hev.mono fun δ ⟨hΦ, hcont, hΦs, hΦ₁⟩ ρ₀ hρ₀ hρ₀δ τ hτ ↦
      exists_forall_flow_neg_lipschitzOnWith hΦ
        (fun x hx ↦ hcont.uncurry_right (f := fun t ↦ Φ (-t)) x hx) hΦs hΦ₁ hk hm hmL hL hρ₀
        hρ₀δ hτ⟩

end SymplecticGeometry

end
