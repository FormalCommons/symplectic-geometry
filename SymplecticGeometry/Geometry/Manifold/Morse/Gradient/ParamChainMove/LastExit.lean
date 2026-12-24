/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainInduction
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainMove.Basic

/-!
# Moving the last exit point by a short time of either sign, near an exit vector

`ParamChainMove/Basic.lean` moves the last exit point of a value `P (τ, y, v)` of a
parametrization of chains along its orbit, one sign of the time and one case of the last box
parameter `τ k` at a time, and the forward moves ask that the orbit of the exit point stay in the
box. This file puts the four cases together for a chart with the properties of
`SymplecticGeometry.BoxChainData.IsGluingChart`, with bounds that do not depend on the chain:
near an exit vector `z₀` of box `k` with `‖z₀‖ < r k`, there are `η > 0`, `ε₀ > 0` and `δ > 0`
such that for `τ k < δ`, `‖v - z₀‖ < ε₀` and every time `|s| < η`, the chain `P (τ, y, v)` with
its last exit point moved by the flow for the time `s` is again a value of `P`, at the last box
parameter `τ k * Real.exp (-s)`.

The forward moves need the orbit of the exit point `(h (m (τ, y)) (τ k) v, v)` to stay in the box
of radius `r k` for the time `s`. All these exit points lie in the closed box of a radius
`ρ < r k`: `‖v‖ ≤ ρ` since `v` is near `z₀`, and the stable part has norm at most `ρ` for small
`τ k`, by the flatness of the exit graphs. One time bound for the orbits of all the points of that
compact box then comes from `SymplecticGeometry.eventually_forall_mem_forall_flow_mem_of_isCompact`.
This follows the proof of
`BoxChainData.IsSuccChart.exists_forall_snoc_negGradientFlow_mem_paramChains_of_nonneg`
(`ParamChainMove/Succ/Uniform.lean`), which does the same for the moves of the step's output.
The bound `δ` is chosen against `Real.exp η`, so that the moved parameter stays in `[0, a]` and
below `Real.exp (-T₀)`.

## Main results

* `SymplecticGeometry.BoxChainData.IsGluingChart.exists_forall_update_negGradientFlow_eq_of_abs_lt`:
  the move of the last exit point by a short time of either sign, uniformly near `z₀`.
* `SymplecticGeometry.BoxChainData.IsGluingTower.exists_forall_update_negGradientFlow_eq_of_abs_lt`:
  the same for a chart of the induction over the boxes
  (`SymplecticGeometry.BoxChainData.IsGluingTower`), such as the one that
  `SymplecticGeometry.BoxChainData.exists_isParamChart_of_brokenChain` returns.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

universe u

open Bundle Filter Metric Set Topology TauCeti
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

namespace BoxChainData

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {D : BoxChainData g hf}
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable}

/-- **Moving the last exit point by a short time of either sign, uniformly near an exit
vector.** Let each `Φ j` read the flow in box `j` (`BoxChainData.ReadsFlow`), and let `P` be a
chart through the first `k + 1` boxes with the properties of `BoxChainData.IsGluingChart`. Let
`z₀` be an unstable vector of box `k` with `‖z₀‖ < r k`.

Then there are `η > 0`, `ε₀ > 0` and `δ > 0` such that for every `τ ∈ [0, a] ^ (k + 1)` with
`τ k < δ`, `y ∈ S`, `v` with `‖v - z₀‖ < ε₀` and every time `|s| < η`, the new last box parameter
`τ k * Real.exp (-s)` lies in `[0, a]` and is at most `Real.exp (-T₀)`, and there is
`‖v''‖ ≤ r k` such that moving the last exit point of `P (τ, y, v)` by the flow for the time `s`
gives the chain `P (τ'', y, v'')`, where `τ''` is `τ` with that last parameter. -/
theorem IsGluingChart.exists_forall_update_negGradientFlow_eq_of_abs_lt (hΦ : D.ReadsFlow)
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ} {a : ℝ} {S : Set Y}
    {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
    {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (hgc : D.IsGluingChart Γ k a S G P A m μ γ h T₀) {z₀ : (D.B k).unstable}
    (hz₀ : ‖z₀‖ < D.r k) :
    ∃ η > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), τ (Fin.last k) < δ → ∀ y ∈ S,
      ∀ v : (D.B k).unstable, ‖v - z₀‖ < ε₀ → ∀ s : ℝ, |s| < η →
        τ (Fin.last k) * Real.exp (-s) ∈ Icc 0 a ∧
        τ (Fin.last k) * Real.exp (-s) ≤ Real.exp (-T₀) ∧
        ∃ v'' ∈ closedBall (0 : (D.B k).unstable) (D.r k),
          (P (τ, y, v)).flowMove (negGradientFlow g hf) (Pi.single (k + 1) s) =
            P (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-s)), y, v'') := by
  have hE := hgc.hasChainExitGraphs
  have hP := hgc.isParamChart
  have hΦk := hgc.isBoxFlow
  -- The exit points near `z₀` lie in the closed box of radius `ρ < r k`.
  set ρ := (‖z₀‖ + D.r k) / 2 with hρ_def
  have hρ0 : 0 < ρ := by linarith [norm_nonneg z₀]
  have hρr : ρ < D.r k := by linarith
  have hKbox : closedBall (0 : (D.B k).stable) ρ ×ˢ closedBall (0 : (D.B k).unstable) ρ ⊆
      closedBall 0 (D.r k) ×ˢ closedBall 0 (D.r k) :=
    prod_mono (closedBall_subset_closedBall hρr.le) (closedBall_subset_closedBall hρr.le)
  -- The stable part of the exit point is small for a small last box parameter.
  obtain ⟨a₂, ha₂, ha₂s⟩ := mem_nhdsGE_iff_exists_Ico_subset.1
    (hE.isBoxExitGraphs.eventuallyFlatOn.eventually_norm_le hρ0)
  -- One time bound for the orbits of all the points of the box of radius `ρ`.
  obtain ⟨η, hη, hηt⟩ := Metric.eventually_nhds_iff_ball.1
    (eventually_forall_mem_forall_flow_mem_of_isCompact (Φ := D.Φ k)
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
      (prod_mono (closedBall_subset_ball hρr) (closedBall_subset_ball hρr))
      (fun q hq ↦ hΦk.map_zero q (hKbox hq))
      (fun q hq ↦ (hΦk.continuousOn_Icc_zero_one _ ⟨⟨le_rfl, zero_le_one⟩, hKbox hq⟩).mono
        (prod_mono subset_rfl hKbox)))
  -- A bound on positive parameters that keeps them in `[0, a]` after a factor `Real.exp η`.
  obtain ⟨δ₁, hδ₁, hδ₁a⟩ : ∃ δ₁ > (0 : ℝ), ∀ b, 0 < b → b ≤ a → b < δ₁ →
      b * Real.exp η ≤ a := by
    rcases le_or_gt a 0 with ha | ha
    · exact ⟨1, one_pos, fun b hb hba _ ↦ absurd (hb.trans_le hba) ha.not_gt⟩
    · exact ⟨a / Real.exp η, by positivity, fun b _ _ hb ↦
        ((lt_div_iff₀ (Real.exp_pos η)).1 hb).le⟩
  refine ⟨η, hη, (D.r k - ‖z₀‖) / 2, by linarith,
    min a₂ (min δ₁ (Real.exp (-T₀) / Real.exp η)),
    lt_min ha₂ (lt_min hδ₁ (by positivity)), ?_⟩
  intro τ hτ hτδ y hy v hvz s hs
  have hτk : τ (Fin.last k) ∈ Icc 0 a := hτ _ trivial
  have hvρ : ‖v‖ ≤ ρ := by linarith [norm_sub_norm_le v z₀]
  have hvr : ‖v‖ < D.r k := hvρ.trans_lt hρr
  have hv : v ∈ closedBall (0 : (D.B k).unstable) (D.r k) := mem_closedBall_zero_iff.2 hvr.le
  have hexp : Real.exp (-s) ≤ Real.exp η :=
    Real.exp_le_exp.2 ((neg_le_abs s).trans hs.le)
  have hτη : τ (Fin.last k) * Real.exp η ≤ Real.exp (-T₀) :=
    ((lt_div_iff₀ (Real.exp_pos η)).1
      (hτδ.trans_le ((min_le_right _ _).trans (min_le_right _ _)))).le
  have hτT : τ (Fin.last k) * Real.exp (-s) ≤ Real.exp (-T₀) :=
    (mul_le_mul_of_nonneg_left hexp hτk.1).trans hτη
  have hτa : τ (Fin.last k) * Real.exp (-s) ≤ a := by
    rcases hτk.1.eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]
      exact hτk.1.trans hτk.2
    · exact (mul_le_mul_of_nonneg_left hexp hτk.1).trans (hδ₁a _ h0 hτk.2
        (hτδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
  refine ⟨⟨mul_nonneg hτk.1 (Real.exp_pos _).le, hτa⟩, hτT, ?_⟩
  have hseg := hηt s (mem_ball_zero_iff.2 (by rwa [Real.norm_eq_abs]))
  rcases hτk.1.eq_or_lt with h0 | h0
  · -- At a broken last box, the last box parameter stays `0` and only `v` moves.
    have hb : τ (Fin.last k) = 0 := h0.symm
    rw [hb, zero_mul, ← hb, Function.update_eq_self]
    rcases le_total 0 s with hs0 | hs0
    · obtain ⟨v'', hv'', -, hmove⟩ :=
        hgc.isIndependentOfExitAtBrokenLast.exists_update_negGradientFlow_eq_of_nonneg hΦ hE hP
          hΦk.isBoxSemiflow hΦk.fst_apply_eq_zero hτ hb hy hv hs0
          (hseg _ ⟨mem_closedBall_self hρ0.le, mem_closedBall_zero_iff.2 hvρ⟩)
      exact ⟨v'', hv'', hmove⟩
    · obtain ⟨v'', hv'', -, -, hmove⟩ :=
        hgc.isIndependentOfExitAtBrokenLast.exists_update_negGradientFlow_eq_of_nonpos hΦ hE hP
          hΦk hτ hb hy hvr hs0
      exact ⟨v'', mem_closedBall_zero_iff.2 (hv''.trans hvr.le), hmove⟩
  · rcases le_total 0 s with hs0 | hs0
    · -- Forward, the exit point lies in the box of radius `ρ`, whose orbits stay in the box.
      have hhρ : ‖h (m (τ, y)) (τ (Fin.last k)) v‖ ≤ ρ :=
        ha₂s ⟨hτk.1, hτδ.trans_le (min_le_left _ _)⟩ _ (hE.mapsTo ⟨hτ, hy⟩) v hv
      obtain ⟨v'', hv'', -, hmove⟩ :=
        hgc.isDeterminedByLastEntrance.exists_update_negGradientFlow_eq_of_nonneg hΦ hE hP
          hΦk.isBoxSemiflow hgc.ρ₀_le_r hgc.mapsTo_disc hgc.le_one hgc.update_last hτ h0
          ((le_mul_of_one_le_right hτk.1 (Real.one_le_exp hη.le)).trans hτη) hy hv hs0
          (hseg _ ⟨mem_closedBall_zero_iff.2 hhρ, mem_closedBall_zero_iff.2 hvρ⟩)
      exact ⟨v'', hv'', hmove⟩
    · obtain ⟨v'', hv'', -, -, hmove⟩ :=
        hgc.isDeterminedByLastEntrance.exists_update_negGradientFlow_eq_of_nonpos hΦ hE hP
          hΦk.isBoxSemiflow hgc.ρ₀_le_r hgc.mapsTo_disc hgc.le_one hgc.update_last hτ h0 hy hv
          hs0 hτa hτT
      exact ⟨v'', hv'', hmove⟩

/-- **Moving the last exit point by a short time of either sign, uniformly near an exit
vector**, for a chart of the induction over the boxes (`BoxChainData.IsGluingTower`), such as
the one that `BoxChainData.exists_isParamChart_of_brokenChain` returns, with radii `r`. Let each
`Φ j` read the flow in box `j` (`BoxChainData.ReadsFlow`), and let `‖z₀‖ < r k`.

Then there are `η > 0`, `ε₀ > 0` and `δ > 0` such that for every `τ ∈ [0, a] ^ (k + 1)` with
`τ k < δ`, `y ∈ S`, `v` with `‖v - z₀‖ < ε₀` and every time `|s| < η`, the new last box parameter
`τ k * Real.exp (-s)` lies in `[0, a]` and is at most `Real.exp (-T₀)`, and there is
`‖v''‖ ≤ r k` such that moving the last exit point of `P (τ, y, v)` by the flow for the time `s`
gives the chain `P (τ'', y, v'')`, where `τ''` is `τ` with that last parameter. -/
theorem IsGluingTower.exists_forall_update_negGradientFlow_eq_of_abs_lt (hΦ : D.ReadsFlow)
    {x : ℕ → M} {S₀ : Set (D.B 0).stable} {w : ℕ → M} {ρ₀ r T : ℕ → ℝ} {k : ℕ} {a : ℝ}
    {Y : Type u} [TopologicalSpace Y] {S : Set Y} {G : Set (Chains M (k + 1))}
    {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {X : Type u}
    [TopologicalSpace X] {A : Set X} {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
    {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
    {T₀ : ℝ} (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ k a S G P A m μ γ h T₀)
    {z₀ : (D.B k).unstable} (hz₀ : ‖z₀‖ < r k) :
    ∃ η > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), τ (Fin.last k) < δ → ∀ y ∈ S,
      ∀ v : (D.B k).unstable, ‖v - z₀‖ < ε₀ → ∀ s : ℝ, |s| < η →
        τ (Fin.last k) * Real.exp (-s) ∈ Icc 0 a ∧
        τ (Fin.last k) * Real.exp (-s) ≤ Real.exp (-T₀) ∧
        ∃ v'' ∈ closedBall (0 : (D.B k).unstable) (r k),
          (P (τ, y, v)).flowMove (negGradientFlow g hf) (Pi.single (k + 1) s) =
            P (Function.update τ (Fin.last k) (τ (Fin.last k) * Real.exp (-s)), y, v'') :=
  ht.isGluingChart.exists_forall_update_negGradientFlow_eq_of_abs_lt (hΦ.of_le ht.r_le) hz₀

end BoxChainData

end SymplecticGeometry

end
