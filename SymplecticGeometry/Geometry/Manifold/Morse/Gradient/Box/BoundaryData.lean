/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Dynamics.LambdaLemma.BoxFlow
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Basic
public import TauCeti.Geometry.Manifold.Morse.Index
import SymplecticGeometry.Algebra.Order.Archimedean.Basic
import SymplecticGeometry.Analysis.Calculus.Morse.Gluing.BoundaryData
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.LambdaLemma
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.LevelCrossing
import SymplecticGeometry.Topology.MetricSpace.Pseudo.Constructions

/-!
# The boundary estimate in a box chart of the negative gradient flow

Let `c` be a nondegenerate critical point of a `C²` function `f` on a compact manifold with a
Riemannian metric `g`, whose Morse index is neither `0` nor the dimension, and `B` a box chart at
`c` (`SymplecticGeometry.NegGradientBoxChart`), with the factors `Eₛ = B.stable` and
`Eᵤ = B.unstable` normed by the metric at `c`. Every box of a broken trajectory from a critical
point to another is of this kind.

This file reads the equal-time boundary estimate
`SymplecticGeometry.exists_forall_norm_snd_sub_add_norm_fst_flow_sub_le`
(`SymplecticGeometry.Analysis.Calculus.Morse.Gluing.BoundaryData`) in such a box: for two orbit
segments of the negative gradient flow that stay in a small box over the same long time `t`, the
stable coordinates at the entrance and the unstable ones at the exit control the unstable
coordinates at the entrance and the stable ones at the exit, with a factor as small as wanted.

The hypotheses of that estimate come from
`SymplecticGeometry.exists_flowBoxEstimates_comp_negGradientFlow_comp_symm`
(`Box/LambdaLemma.lean`): `SymplecticGeometry.IsBoxFlow` extends
`SymplecticGeometry.IsBoxLocalFlow`, `SymplecticGeometry.FlowBoxEstimates.flowConeEstimates` turns
the box estimates of the flow and of the reversed flow into cone estimates, and asking for slope
bounds at least `1` in both clauses gives slope bounds `L`, `L'` with `1 ≤ L L'`. The threshold
time is found on one fixed small box; it serves every smaller box, since an orbit segment in a
smaller box stays in the larger one. That box is chosen before the factor `θ`, so one radius
serves every `θ > 0`.

The estimate then carries over to every map `Ψ` that reads the flow forward on a small box, as
the maps of a chain of boxes do: along an orbit of `Ψ` that stays in the box, `Ψ` agrees with the
map `Φ` of the estimate, by induction on unit steps of time, since the box chart reads both to the
same orbit of the flow and the sum map `B.addL` is injective.

## Main results

* `SymplecticGeometry.exists_forall_norm_snd_sub_add_norm_fst_flow_sub_le_comp_negGradientFlow`:
  the equal-time boundary estimate for the negative gradient flow read in the box chart.
* `SymplecticGeometry.exists_forall_norm_snd_sub_add_norm_fst_sub_le_of_negGradientFlow_read_eq`:
  the same estimate for every map that reads the negative gradient flow forward on a small box.

## References

* [J. Palis and W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7.
-/

public section

open Bundle Filter Metric Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff Manifold NNReal

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ}

/-- **The equal-time boundary estimate in a box chart of the negative gradient flow.** Let `c` be
a nondegenerate critical point of a `C²` function `f` whose Morse index is neither `0` nor
`finrank ℝ E`, and `B` a box chart at `c` (`SymplecticGeometry.NegGradientBoxChart`), with chart
`q = B.q` and factors `Eₛ = B.stable`, `Eᵤ = B.unstable`, normed by the metric at `c`. Write `φ`
for the negative gradient flow.

Then there is `Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ` that reads `φ` on every small box, as in
`SymplecticGeometry.exists_flowBoxEstimates_comp_negGradientFlow_comp_symm`:

* for every small `δ > 0` and `s ∈ [-1, 1]`, `B.addL (Φ s x) = q (φ s (B.read x))` for `x` in
  the box of radius `δ`;
* for every small `δ > 0`, every real `t` and every `x` in the box of radius `δ` with `Φ t x` in
  the box, `φ t` keeps `B.read x` in the source of `q`, and
  `B.addL (Φ t x) = q (φ t (B.read x))`;
* on every small box, `Φ` is a flow forward and backward in time (`SymplecticGeometry.IsBoxFlow`);

and there is `δ₀ > 0` such that for every `θ > 0` there is `T₀` with the following property for
every `δ ∈ (0, δ₀]`: for every `t ≥ T₀` and all points `p`, `q` of the box of radius `δ` whose
orbit segments under `Φ` over `[0, t]` stay in that box,
`‖p.2 - q.2‖ + ‖(Φ t p).1 - (Φ t q).1‖ ≤ θ (‖p.1 - q.1‖ + ‖(Φ t p).2 - (Φ t q).2‖)`. By the
second clause, these are the box coordinates of the points `φ t (B.read p)` and
`φ t (B.read q)` of `M`. -/
theorem exists_forall_norm_snd_sub_add_norm_fst_flow_sub_le_comp_negGradientFlow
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
      ∃ δ₀ > 0, ∀ θ : ℝ≥0, 0 < θ → ∃ T₀ : ℝ, ∀ δ ∈ Ioc 0 δ₀, ∀ t ≥ T₀,
        ∀ p ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ,
        ∀ q ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ,
        (∀ u ∈ Icc 0 t, Φ u p ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ) →
        (∀ u ∈ Icc 0 t, Φ u q ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ) →
          ‖p.2 - q.2‖ + ‖(Φ t p).1 - (Φ t q).1‖ ≤
            θ * (‖p.1 - q.1‖ + ‖(Φ t p).2 - (Φ t q).2‖) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨Φ, hread₁, hread, hflow, hfwd, hbwd⟩ :=
    exists_flowBoxEstimates_comp_negGradientFlow_comp_symm g hf hc hind hind' B
  -- Slope bounds at least `1` for the flow and for the reversed flow, so that `1 ≤ L * L'`.
  obtain ⟨k, m, ε, L, T, -, hk, hm, hL, hmL, hkL, hev⟩ := hfwd 1 one_pos
  obtain ⟨k', m', ε', L', S, -, hk', hm', hL', hmL', hkL', hev'⟩ := hbwd 1 one_pos
  -- One small box `δ₀`, independent of `θ`, on which all the estimates hold.
  obtain ⟨δ₀, ⟨⟨hΦ, hΦs, hΦ₁⟩, hΨs, hΨ₁⟩, hδ₀⟩ :=
    (((hflow.and hev).and hev').and self_mem_nhdsWithin).exists
  refine ⟨Φ, hread₁, hread, hflow, δ₀, hδ₀, fun θ hθ ↦ ?_⟩
  obtain ⟨T₀, hT₀⟩ := exists_forall_norm_snd_sub_add_norm_fst_flow_sub_le hΦ.toIsBoxLocalFlow
    hΦs.flowConeEstimates hΦ₁ hk hm hmL hkL hΨs.flowConeEstimates hΨ₁ hk' hm' hmL' hkL'
    (one_le_mul_of_one_le_of_one_le hL hL') hθ
  -- An orbit segment in a box of radius `δ ≤ δ₀` stays in the box of radius `δ₀`.
  refine ⟨T₀, fun δ hδ t ht p hp q hq hpt hqt ↦ ?_⟩
  have hsub : closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ ⊆
      closedBall (0 : B.stable) δ₀ ×ˢ closedBall (0 : B.unstable) δ₀ :=
    closedBall_prod_closedBall_subset_of_le hδ.2
  exact hT₀ t ht p (hsub hp) q (hsub hq) (fun u hu ↦ hsub (hpt u hu)) fun u hu ↦ hsub (hqt u hu)

/-- **The equal-time boundary estimate for any map that reads the flow in a box.** Let `c` be a
nondegenerate critical point of a `C²` function `f` whose Morse index is neither `0` nor
`finrank ℝ E`, and `B` a box chart at `c` (`SymplecticGeometry.NegGradientBoxChart`), with factors
`Eₛ = B.stable`, `Eᵤ = B.unstable`, normed by the metric at `c`. Write `φ` for the negative
gradient flow.

There is `δ₀ > 0` such that for every `θ > 0` there is `T₀` with the following property for every
`δ ∈ (0, δ₀]`. Let
`Ψ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ` read `φ` forward on the box of radius `δ`: for `t ≥ 0` and `y` whose
orbit under `Ψ` stays in the box over `[0, t]`, `φ t (B.read y) = B.read (Ψ t y)`. Then for every
`t ≥ T₀` and all points `p`, `q` of the box whose orbit segments under `Ψ` over `[0, t]` stay in
the box, `‖p.2 - q.2‖ + ‖(Ψ t p).1 - (Ψ t q).1‖ ≤ θ (‖p.1 - q.1‖ + ‖(Ψ t p).2 - (Ψ t q).2‖)`.

The condition on `Ψ` is the one that `SymplecticGeometry.BoxChainData.ReadsFlow` asks of the map
of each box of a chain. The radius `δ₀` does not depend on `θ`, so a box of a fixed radius
`δ ≤ δ₀` has the estimate for every `θ > 0`. -/
theorem exists_forall_norm_snd_sub_add_norm_fst_sub_le_of_negGradientFlow_read_eq
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c : M}
    (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c)
    (hind : 0 < manifoldMorseIndex 𝓘(ℝ, E) f c)
    (hind' : manifoldMorseIndex 𝓘(ℝ, E) f c < Module.finrank ℝ E)
    (B : NegGradientBoxChart g hf c) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∃ δ₀ > 0, ∀ θ : ℝ≥0, 0 < θ → ∃ T₀ : ℝ, ∀ δ ∈ Ioc 0 δ₀,
      ∀ Ψ : ℝ → B.stable × B.unstable → B.stable × B.unstable,
      (∀ t y, 0 ≤ t →
        (∀ u ∈ Icc 0 t, Ψ u y ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ) →
          negGradientFlow g hf t (B.read y) = B.read (Ψ t y)) →
      ∀ t ≥ T₀,
        ∀ p ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ,
        ∀ q ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ,
        (∀ u ∈ Icc 0 t, Ψ u p ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ) →
        (∀ u ∈ Icc 0 t, Ψ u q ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ) →
          ‖p.2 - q.2‖ + ‖(Ψ t p).1 - (Ψ t q).1‖ ≤
            θ * (‖p.1 - q.1‖ + ‖(Ψ t p).2 - (Ψ t q).2‖) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨Φ, hread₁, -, hflow, δ₀, hδ₀, hest⟩ :=
    exists_forall_norm_snd_sub_add_norm_fst_flow_sub_le_comp_negGradientFlow g hf hc hind hind' B
  -- A radius `δ₁` below which `Φ` reads the flow, is a box flow, and the chart reads the box.
  obtain ⟨δ₁, hδ₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    ((hread₁.and hflow).and B.eventually_addL_mem_target)
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun θ hθ ↦ ?_⟩
  obtain ⟨T₀, hT₀⟩ := hest θ hθ
  refine ⟨max T₀ 0, fun δ hδ Ψ hΨ t ht p hp q hq hpt hqt ↦ ?_⟩
  obtain ⟨⟨hδ₁, hδΦ⟩, hδt⟩ := hsub ⟨hδ.1, hδ.2.trans (min_le_right _ _)⟩
  have hδT := hT₀ δ ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩
  -- Along an orbit of `Ψ` that stays in the box, `Φ` agrees with `Ψ`.
  have key : ∀ x ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ,
      (∀ u ∈ Icc 0 t, Ψ u x ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ) →
      ∀ u ∈ Icc 0 t, Φ u x = Ψ u x := by
    intro x hx hxt
    have hΨu : ∀ u ∈ Icc 0 t, negGradientFlow g hf u (B.read x) = B.read (Ψ u x) :=
      fun u hu ↦ hΨ u x hu.1 fun v hv ↦ hxt v ⟨hv.1, hv.2.trans hu.2⟩
    -- The box chart reads both sides to `φ u (B.read x)`; induction on steps of time at most `1`.
    refine forall_mem_Icc_of_step one_pos ?_ fun u hu0 v hv hut ih ↦ ?_
    · apply B.addL_injective
      have h0 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, (le_max_right _ _).trans ht⟩
      rw [hδ₁ 0 ⟨by norm_num, by norm_num⟩ x hx, hΨu 0 h0, B.apply_read (hδt (hxt 0 h0))]
    · have hu : u ∈ Icc 0 t := ⟨hu0, le_of_add_le_of_nonneg_left hut hv.1.le⟩
      have hvu : v + u ∈ Icc 0 t := ⟨add_nonneg hv.1.le hu0, by rwa [add_comm]⟩
      have hw := hxt u hu
      rw [← ih] at hw
      have hs : v ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hv.1], hv.2⟩
      apply B.addL_injective
      rw [hδΦ.map_add _ _ x hx hw, hδ₁ _ hs _ hw, ih, ← hΨu u hu, ← Flow.map_add, hΨu _ hvu,
        B.apply_read (hδt (hxt _ hvu))]
  have ht0 : t ∈ Icc 0 t := ⟨(le_max_right _ _).trans ht, le_rfl⟩
  have hpt' : ∀ u ∈ Icc 0 t,
      Φ u p ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ :=
    fun u hu ↦ key p hp hpt u hu ▸ hpt u hu
  have hqt' : ∀ u ∈ Icc 0 t,
      Φ u q ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ :=
    fun u hu ↦ key q hq hqt u hu ▸ hqt u hu
  rw [← key p hp hpt t ht0, ← key q hq hqt t ht0]
  exact hδT t ((le_max_left _ _).trans ht) p hp q hq hpt' hqt'

end SymplecticGeometry

end
