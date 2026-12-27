/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.BoundaryData
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.CornerStep
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.LambdaLemma
import SymplecticGeometry.Geometry.Manifold.Morse.Linearization
import SymplecticGeometry.Topology.MetricSpace.Pseudo.Constructions

/-!
# The data of one box at a critical point of a negative gradient

Let `c` be a nondegenerate critical point of a `C²` function `f` on a compact manifold with a
Riemannian metric `g`. This file gathers, for one box chart at `c`
(`SymplecticGeometry.NegGradientBoxChart`), the data that the gluing through the boxes of a broken
trajectory asks of each of its boxes.

First, a box chart exists at `c` when `f` is `C³`, together with a closed ball of radius `R₀` in
the target of its chart on which the chart reads the stable and the unstable sets of `c` as the
range and the kernel of its projection (`NegGradientBoxChart.ReadsInvariantSets` of the chart with
itself). These are the last two clauses of
`SymplecticGeometry.exists_mem_maximalAtlas_negGradientFlow_mem_iff`.

Then, when the Morse index of `c` is neither `0` nor the dimension, the negative gradient flow read
in such a chart gives a map `Φ` and a radius `r₀ > 0` such that each box of radius `r ∈ (0, r₀]`
has the data of `NegGradientBoxChart.IsBoxSetup`, and `Φ` has box and slab estimates with one set
of constants on all these boxes. These come from
`SymplecticGeometry.exists_flowBoxEstimates_comp_negGradientFlow_comp_symm` (the map, its reading
of the flow, `IsBoxFlow` and the estimates), from the ball readings through
`NegGradientBoxChart.ReadsInvariantSets.stableSetOnFactor` and its three companions (the readings
of the invariant sets on the factors), and from
`NegGradientBoxChart.exists_hasEqualTimeEstimate` (the equal-time estimate).

The map of `exists_flowBoxEstimates_comp_negGradientFlow_comp_symm` reads the flow along orbits
that start in a small box. `NegGradientBoxChart.ReadsFlowOn` also asks it of points `y` outside
the box whose image `Φ 0 y` lies in it, so the map is replaced by the identity outside the box of
radius `r₀`. This changes none of its values on the boxes of radius at most `r₀`, and the
predicates on them only read those values (`SymplecticGeometry.IsBoxFlow.congr`,
`SymplecticGeometry.FlowBoxEstimates.congr`, `SymplecticGeometry.SlabBoxEstimates.congr`).

## Main definitions

* `SymplecticGeometry.NegGradientBoxChart.IsBoxSetup`: the data of a box chart, a map `Φ` and a
  radius `r` that the gluing through a broken trajectory asks of each box.

## Main results

* `SymplecticGeometry.exists_negGradientBoxChart_readsInvariantSets`: a box chart at a
  nondegenerate critical point of a `C³` function, with a ball on which it reads the stable and
  the unstable sets.
* `SymplecticGeometry.NegGradientBoxChart.exists_boxSetup`: for such a chart, a map `Φ` and a
  radius `r₀ > 0` with the data of `NegGradientBoxChart.IsBoxSetup` at every radius in `(0, r₀]`,
  box and slab estimates with one set of constants on these boxes, and the estimates for every
  slope bound on every small box.

## References

* [J. Palis and W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7.
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

open Bundle Filter Function Metric Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff Manifold NNReal

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ}

/-- **Box charts that read the invariant sets exist.** Let `c` be a nondegenerate critical point
of a `C³` function `f`. For the negative gradient flow of any smooth metric `g`, there are a box
chart `B` at `c` and a radius `R₀ > 0` such that the closed ball of radius `R₀` lies in the target
of `B.q`, and a point `w` of it is read by `B.q.symm` in the stable set of `c` exactly when `w` lies
in the range of `B.P`, and in the unstable set of `c` exactly when `B.P w = 0`
(`NegGradientBoxChart.ReadsInvariantSets` of `B` with itself). -/
theorem exists_negGradientBoxChart_readsInvariantSets (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    (hf₃ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 3 f) {c : M}
    (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c) :
    ∃ (B : NegGradientBoxChart g hf c) (R₀ : ℝ), 0 < R₀ ∧ B.ReadsInvariantSets B R₀ R₀ := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  let A : E →L[ℝ] E :=
    LinearMap.toContinuousLinearMap (vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) c)
  have hA : (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) c :=
    LinearMap.coe_toContinuousLinearMap _
  obtain ⟨P, hP, hAP, K, α, -, hα, hs, hu⟩ :=
    hc.exists_projection_exponential_bounds_neg_mgradient g hA
  obtain ⟨q, hq, hcq, hqc, hqd, ρ, hρ, r, hρr, hrq, hPq⟩ :=
    exists_mem_maximalAtlas_negGradientFlow_mem_iff g hf (n := 2) (by norm_num) hf₃ hc hA hP hAP
      hα hs hu
  have hρq : closedBall (0 : E) ρ ⊆ q.target := (closedBall_subset_closedBall hρr).trans hrq
  exact ⟨⟨A, P, q, hA, hP, hAP, ⟨K, α, hα, hs, hu⟩, hq, hcq, hqc, hqd,
    ⟨ρ, hρ, r, hρ.trans_le hρr, fun z hz ↦ ⟨(hPq z hz).1, (hPq z hz).2.1⟩⟩⟩, ρ, hρ,
    ⟨hρq, fun w hw ↦ (hPq w hw).2.2.2, hρq, fun w hw ↦ (hPq w hw).2.2.1⟩⟩

namespace NegGradientBoxChart

variable {g} [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {c : M} (B : NegGradientBoxChart g hf c)

/-- **The data of one box.** For a box chart `B` at `c`, a radius `R₀`, a map
`Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ` on the product of the factors `Eₛ = B.stable` and `Eᵤ = B.unstable`,
and a radius `r`:
* `B.addL` maps the box `‖x.1‖, ‖x.2‖ ≤ r` into the closed ball of radius `R₀`;
* `Φ` reads the negative gradient flow forward on the box (`NegGradientBoxChart.ReadsFlowOn`);
* `Φ` is a flow on the box forward and backward in time (`SymplecticGeometry.IsBoxFlow`);
* on the box, the chart reads the stable set of `c` on the stable factor and the unstable set on
  the unstable factor (`NegGradientBoxChart.StableSetOnFactor`,
  `NegGradientBoxChart.UnstableSetOnFactor`), and conversely reads the two factors into these sets
  (`NegGradientBoxChart.StableFactorInStableSet`,
  `NegGradientBoxChart.UnstableFactorInUnstableSet`);
* for every factor `θ > 0`, the box has the equal-time boundary estimate with factor `θ` from some
  time on (`NegGradientBoxChart.HasEqualTimeEstimate`).

The factors are normed by the `RiemannianBundle` instance. -/
structure IsBoxSetup (R₀ : ℝ) (Φ : ℝ → B.stable × B.unstable → B.stable × B.unstable) (r : ℝ) :
    Prop where
  mapsTo_closedBall : MapsTo B.addL (closedBall (0 : B.stable) r ×ˢ closedBall (0 : B.unstable) r)
    (closedBall (0 : E) R₀)
  readsFlowOn : B.ReadsFlowOn r Φ
  isBoxFlow : IsBoxFlow Φ r
  stableSetOnFactor : B.StableSetOnFactor r
  unstableSetOnFactor : B.UnstableSetOnFactor r
  stableFactorInStableSet : B.StableFactorInStableSet r
  unstableFactorInUnstableSet : B.UnstableFactorInUnstableSet r
  exists_hasEqualTimeEstimate : ∀ θ : ℝ≥0, 0 < θ → ∃ T₁ : ℝ, B.HasEqualTimeEstimate r θ T₁

end NegGradientBoxChart

variable {g} in
/-- **The data of one box at a critical point.** Let `c` be a nondegenerate critical point of a
`C²` function `f` whose Morse index is neither `0` nor `finrank ℝ E`, and `B` a box chart at `c`
that reads the stable and unstable sets of `c` on the closed ball of radius `R₀ > 0`
(`NegGradientBoxChart.ReadsInvariantSets` of `B` with itself), with factors `Eₛ = B.stable` and
`Eᵤ = B.unstable` normed by the metric at `c`. Then there are `Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ` and
`r₀ > 0` such that:
* every box of radius `r ∈ (0, r₀]` has the data of `NegGradientBoxChart.IsBoxSetup` with `R₀`
  and `Φ`;
* there are constants `σ`, `κ < 1`, `θ > 1`, `ε` and `L : Eᵤ ≃L[ℝ] Eᵤ` with
  `θ + ε (1 + σ) ≤ ‖L⁻¹‖₊⁻¹` and `κ σ + ε ≤ θ σ` such that on every box of radius `r ∈ (0, r₀]`
  the time maps of `Φ` have the box estimates with slope bound `σ`
  (`SymplecticGeometry.FlowBoxEstimates`) and `Φ 1` the slab estimates with `κ`, `ε` and `L`
  (`SymplecticGeometry.SlabBoxEstimates`);
* for every slope bound `σ > 0` there are constants `κ < 1 < θ`, `ε` and a slope bound `S₁ ≥ σ`,
  and `L : Eᵤ ≃L[ℝ] Eᵤ`, with `θ + ε (1 + S₁) ≤ ‖L⁻¹‖₊⁻¹` and `κ S₁ + ε ≤ θ S₁`, such that on
  every small box `Φ` has the box estimates with slope bound `S₁` and `Φ 1` the slab estimates
  with `κ`, `ε` and `L`. -/
theorem NegGradientBoxChart.exists_boxSetup {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {c : M}
    (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c)
    (hind : 0 < manifoldMorseIndex 𝓘(ℝ, E) f c)
    (hind' : manifoldMorseIndex 𝓘(ℝ, E) f c < Module.finrank ℝ E)
    (B : NegGradientBoxChart g hf c) {R₀ : ℝ} (hR₀ : 0 < R₀) (hB : B.ReadsInvariantSets B R₀ R₀) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∃ Φ : ℝ → B.stable × B.unstable → B.stable × B.unstable, ∃ r₀ > 0,
      (∀ r ∈ Ioc 0 r₀, B.IsBoxSetup R₀ Φ r) ∧
      (∃ (σ κ θ ε : ℝ≥0) (L : B.unstable ≃L[ℝ] B.unstable), κ < 1 ∧ 1 < θ ∧
        θ + ε * (1 + σ) ≤ ‖(L.symm : B.unstable →L[ℝ] B.unstable)‖₊⁻¹ ∧ κ * σ + ε ≤ θ * σ ∧
        ∀ r ∈ Ioc 0 r₀, FlowBoxEstimates Φ r σ ∧ SlabBoxEstimates (Φ 1) r κ ε L) ∧
      ∀ σ : ℝ≥0, 0 < σ → ∃ (κ θ ε S₁ : ℝ≥0) (L : B.unstable ≃L[ℝ] B.unstable),
        κ < 1 ∧ 1 < θ ∧ σ ≤ S₁ ∧
        θ + ε * (1 + S₁) ≤ ‖(L.symm : B.unstable →L[ℝ] B.unstable)‖₊⁻¹ ∧
        κ * S₁ + ε ≤ θ * S₁ ∧
        ∀ᶠ δ in 𝓝[>] 0, FlowBoxEstimates Φ δ S₁ ∧ SlabBoxEstimates (Φ 1) δ κ ε L := by
  classical
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨Φ, -, hread, hflow, hfwd, -⟩ :=
    exists_flowBoxEstimates_comp_negGradientFlow_comp_symm g hf hc hind hind' B
  obtain ⟨κ, θ, ε, σ, L, -, hκ, hθ, -, hθσ, hκσ, hev⟩ := hfwd 1 one_pos
  obtain ⟨δ₀, hδ₀, hest⟩ := B.exists_hasEqualTimeEstimate hc hind hind'
  -- One radius `r₁` below which the reading, the box flow, the estimates of `σ` and the map into
  -- the ball of radius `R₀` all hold.
  obtain ⟨r₁, hr₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    (((hread.and hflow).and hev).and (B.eventually_mapsTo_addL (closedBall_mem_nhds 0 hR₀)))
  set r₀ := min r₁ δ₀
  have hr₀ : 0 < r₀ := lt_min hr₁ hδ₀
  have hsub₀ : ∀ r ∈ Ioc 0 r₀, r ∈ Ioc 0 r₁ := fun r hr ↦ ⟨hr.1, hr.2.trans (min_le_left _ _)⟩
  -- `Φ`, replaced by the identity outside the box of radius `r₀`.
  let Ψ : ℝ → B.stable × B.unstable → B.stable × B.unstable := fun t y ↦
    if y ∈ closedBall (0 : B.stable) r₀ ×ˢ closedBall (0 : B.unstable) r₀ then Φ t y else y
  have hΨ : ∀ r ≤ r₀, ∀ t,
      EqOn (Φ t) (Ψ t) (closedBall (0 : B.stable) r ×ˢ closedBall (0 : B.unstable) r) :=
    fun r hr t y hy ↦ by
      simp only [Ψ, closedBall_prod_closedBall_subset_of_le hr hy, ↓reduceIte]
  have hΦ₀ : IsBoxFlow Φ r₀ := (hsub (hsub₀ r₀ ⟨hr₀, le_rfl⟩)).1.1.2
  refine ⟨Ψ, r₀, hr₀, fun r hr ↦ ?_, ⟨σ, κ, θ, ε, L, hκ, hθ, hθσ, hκσ, fun r hr ↦ ?_⟩,
    fun σ' hσ' ↦ ?_⟩
  · obtain ⟨⟨⟨hreadr, hflowr⟩, -⟩, hmaps⟩ := hsub (hsub₀ r hr)
    refine ⟨hmaps, (B.readsFlowOn_def r Ψ).2 fun t y ht hy ↦ ?_, hflowr.congr (hΨ r hr.2),
      hB.stableSetOnFactor hmaps, hB.unstableSetOnFactor hmaps,
      hB.stableFactorInStableSet hmaps, hB.unstableFactorInUnstableSet hmaps, fun θ' hθ' ↦ ?_⟩
    · -- A point whose orbit under `Ψ` stays in the box lies in the box of radius `r₀`, where
      -- `Ψ` is `Φ`; then `y = Φ 0 y` lies in the box of radius `r`.
      have hy₀ : y ∈ closedBall (0 : B.stable) r₀ ×ˢ closedBall (0 : B.unstable) r₀ := by
        by_contra h
        have := hy 0 ⟨le_rfl, ht⟩
        simp only [Ψ, h, ↓reduceIte] at this
        exact h (closedBall_prod_closedBall_subset_of_le hr.2 this)
      have hΨy : ∀ u, Ψ u y = Φ u y := fun u ↦ by simp only [Ψ, hy₀, ↓reduceIte]
      have hyr : y ∈ closedBall (0 : B.stable) r ×ˢ closedBall (0 : B.unstable) r := by
        have := hy 0 ⟨le_rfl, ht⟩
        rwa [hΨy, hΦ₀.map_zero y hy₀] at this
      have htr := hy t ⟨ht, le_rfl⟩
      rw [hΨy] at htr ⊢
      obtain ⟨hsrc, heq⟩ := hreadr t y hyr htr
      rw [B.read_def (Φ t y), heq, B.q.left_inv hsrc]
    · obtain ⟨T₁, hT₁⟩ := hest θ' hθ'
      exact ⟨T₁, hT₁ r ⟨hr.1, hr.2.trans (min_le_right _ _)⟩⟩
  · obtain ⟨⟨-, hσr⟩, -⟩ := hsub (hsub₀ r hr)
    exact ⟨hσr.1.congr (hΨ r hr.2), hσr.2.congr (hΨ r hr.2 1)⟩
  · obtain ⟨κ', θ', ε', S₁, L', -, hκ', hθ', hσS, hθS, hκS, hev'⟩ := hfwd σ' hσ'
    refine ⟨κ', θ', ε', S₁, L', hκ', hθ', hσS, hθS, hκS, ?_⟩
    filter_upwards [hev', Ioo_mem_nhdsGT hr₀] with δ h hδ
    exact ⟨h.1.congr (hΨ δ hδ.2.le), h.2.congr (hΨ δ hδ.2.le 1)⟩

end SymplecticGeometry

end
