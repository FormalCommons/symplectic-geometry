/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainInduction
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.StableManifold

/-!
# The gluing through several boxes: the last exit near an end that is a minimum

Along a parametrization `P` of chains through the first `k + 1` boxes of
`SymplecticGeometry.BoxChainData` with exit graphs of the last box
(`SymplecticGeometry.BoxChainData.HasChainExitGraphs`), the last exit point of `P (τ, y, v)` is
read in box `k` from `(h (m (τ, y)) (τ k) v, v)`. The exit graphs `h` become flat as the last
box parameter `τ k` tends to `0`, uniformly over the compact set of members, and the reading of
box `k` is continuous on its closed box. So when `τ k` is small and `v` is near an exit vector
`z₀` with `‖z₀‖ < r k`, the last exit point is near the point read from `(0, z₀)`.

When the trajectories end at a nondegenerate critical point `y` of Morse index `0`, a minimum of
`f`, no box is put at `y`: its stable set is open
(`SymplecticGeometry.isOpen_stableSet_negGradientFlow_of_manifoldMorseIndex_eq_zero`), so if the
point read from `(0, z₀)` lies in it, so do the last exit points of the chains above. This file
proves this, and gives the compact set of last free coordinates `v` that the closing off of the
gluing at such an end takes: the points of the closed ball of radius `ε` about `z₀` in an affine
subspace `z₀ + H₁` of the unstable subspace of box `k`.

## Main results

* `SymplecticGeometry.BoxChainData.HasChainExitGraphs.exists_forall_snd_last_mem`: for every
  neighbourhood `U` of the point read from `(0, z₀)`, there are `ε, δ > 0` such that the last
  exit point of `P (τ, y, v)` lies in `U` whenever `τ k < δ` and `‖v - z₀‖ ≤ ε`.
* `SymplecticGeometry.BoxChainData.HasChainExitGraphs.exists_forall_snd_last_mem_stableSet`: the
  same with `U` the stable set of a critical point of Morse index `0`.
* `BoxChainData.HasChainExitGraphs.exists_isCompact_forall_snd_last_mem_stableSet`:
  the compact set `{v | v - z₀ ∈ H₁} ∩ closedBall z₀ ε` of last free coordinates, for a subspace
  `H₁` of the unstable subspace of box `k`.
* `SymplecticGeometry.BoxChainData.IsGluingTower.exists_isCompact_forall_snd_last_mem_stableSet`:
  the same for a chart of the induction over the boxes
  (`SymplecticGeometry.BoxChainData.IsGluingTower`), such as the one that
  `SymplecticGeometry.BoxChainData.exists_isParamChart_of_brokenChain` returns.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

universe u

open Bundle Filter Metric Set Topology TauCeti TauCeti.Manifold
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

namespace HasChainExitGraphs

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ} {a : ℝ} {S : Set Y}
  {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {A : Set X}
  {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
  {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
  {T₀ : ℝ}

/-- **The last exit stays near the broken chain.** Along a parametrization of chains with exit
graphs (`BoxChainData.HasChainExitGraphs`), let the chart of box `k` read its closed box of
radius `r k`, let `‖z₀‖ < r k`, and let `U` be a neighbourhood of the point that box `k` reads
from `(0, z₀)`. Then there are `ε > 0` and `δ > 0` such that for `τ ∈ [0, a] ^ (k + 1)` with last
box parameter `τ k < δ`, `y ∈ S` and `‖v - z₀‖ ≤ ε`, the last exit point of `P (τ, y, v)` lies
in `U`. -/
theorem exists_forall_snd_last_mem (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀)
    (hread : MapsTo (D.B k).addL
      (closedBall (0 : (D.B k).stable) (D.r k) ×ˢ closedBall (0 : (D.B k).unstable) (D.r k))
      (D.B k).q.target)
    {z₀ : (D.B k).unstable} (hz₀ : ‖z₀‖ < D.r k) {U : Set M}
    (hU : U ∈ 𝓝 ((D.B k).read (0, z₀))) :
    ∃ ε > 0, ∃ δ > 0, ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), τ (Fin.last k) < δ →
      ∀ y ∈ S, ∀ v : (D.B k).unstable, ‖v - z₀‖ ≤ ε →
        ((P (τ, y, v)).2.2 (Fin.last k)).2 ∈ U := by
  have hr : 0 < D.r k := (norm_nonneg _).trans_lt hz₀
  -- The reading of box `k` is continuous at `(0, z₀)`, an interior point of its closed box.
  have hc : ContinuousAt (D.B k).read (0, z₀) :=
    ((D.B k).continuousOn_read hread).continuousAt (prod_mem_nhds (closedBall_mem_nhds _ hr)
      (closedBall_mem_nhds_of_mem (mem_ball_zero_iff.2 hz₀)))
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 (hc.preimage_mem_nhds hU)
  -- The exit graphs have norm at most `η / 2` once the last box parameter is below `δ`.
  obtain ⟨δ, hδ, hδh⟩ := mem_nhdsGE_iff_exists_Ico_subset.1
    (hE.isBoxExitGraphs.eventuallyFlatOn.eventually_norm_le (half_pos hη))
  refine ⟨min (η / 2) ((D.r k - ‖z₀‖) / 2), lt_min (half_pos hη) (half_pos (sub_pos.2 hz₀)), δ,
    hδ, fun τ hτ hτδ y hy v hv ↦ ?_⟩
  have hv₁ : ‖v - z₀‖ ≤ η / 2 := hv.trans (min_le_left _ _)
  have hv₂ : ‖v - z₀‖ ≤ (D.r k - ‖z₀‖) / 2 := hv.trans (min_le_right _ _)
  have hvr : v ∈ closedBall 0 (D.r k) := by
    rw [mem_closedBall_zero_iff]
    calc ‖v‖ = ‖(v - z₀) + z₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖v - z₀‖ + ‖z₀‖ := norm_add_le _ _
      _ ≤ D.r k := by linarith [norm_nonneg z₀]
  have hhv : ‖h (m (τ, y)) (τ (Fin.last k)) v‖ ≤ η / 2 :=
    hδh ⟨(hτ _ (mem_univ _)).1, hτδ⟩ _ (hE.mapsTo ⟨hτ, hy⟩) v hvr
  rw [hE.read_exit τ hτ y hy v hvr]
  refine hball ?_
  rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, dist_eq_norm]
  exact ⟨hhv.trans_lt (half_lt_self hη), hv₁.trans_lt (half_lt_self hη)⟩

/-- **The last exit lies in the stable set of a minimum.** Along a parametrization of chains with
exit graphs (`BoxChainData.HasChainExitGraphs`), let the chart of box `k` read its closed box of
radius `r k`, and let `‖z₀‖ < r k` be such that the point that box `k` reads from `(0, z₀)` lies
in the stable set of a nondegenerate critical point `c` of `f` of Morse index `0`. Then there are
`ε > 0` and `δ > 0` such that for `τ ∈ [0, a] ^ (k + 1)` with last box parameter `τ k < δ`,
`y ∈ S` and `‖v - z₀‖ ≤ ε`, the last exit point of `P (τ, y, v)` lies in the stable set of `c`
under the negative gradient flow. -/
theorem exists_forall_snd_last_mem_stableSet (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀)
    (hread : MapsTo (D.B k).addL
      (closedBall (0 : (D.B k).stable) (D.r k) ×ˢ closedBall (0 : (D.B k).unstable) (D.r k))
      (D.B k).q.target)
    {c : M} (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f c = 0) {z₀ : (D.B k).unstable} (hz₀ : ‖z₀‖ < D.r k)
    (hz₀c : (D.B k).read (0, z₀) ∈ Flow.stableSet (negGradientFlow g hf) c) :
    ∃ ε > 0, ∃ δ > 0, ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), τ (Fin.last k) < δ →
      ∀ y ∈ S, ∀ v : (D.B k).unstable, ‖v - z₀‖ ≤ ε →
        ((P (τ, y, v)).2.2 (Fin.last k)).2 ∈ Flow.stableSet (negGradientFlow g hf) c :=
  hE.exists_forall_snd_last_mem hread hz₀
    ((isOpen_stableSet_negGradientFlow_of_manifoldMorseIndex_eq_zero g hf hc hind).mem_nhds hz₀c)

/-- **The compact set of last free coordinates at a minimum.** Along a parametrization of chains
with exit graphs (`BoxChainData.HasChainExitGraphs`), let the chart of box `k` read its closed
box of radius `r k`, let `‖z₀‖ < r k` be such that the point that box `k` reads from `(0, z₀)`
lies in the stable set of a nondegenerate critical point `c` of `f` of Morse index `0`, and let
`H₁` be a subspace of the unstable subspace of box `k`. Then there are `ε > 0` and `δ > 0` such
that the set `K = {v | v - z₀ ∈ H₁} ∩ closedBall z₀ ε` is compact and contains `z₀`, and for
`τ ∈ [0, a] ^ (k + 1)` with last box parameter `τ k < δ`, `y ∈ S` and `v ∈ K`, the last exit
point of `P (τ, y, v)` lies in the stable set of `c` under the negative gradient flow. -/
theorem exists_isCompact_forall_snd_last_mem_stableSet
    (hE : D.HasChainExitGraphs k a S P A m μ γ h T₀)
    (hread : MapsTo (D.B k).addL
      (closedBall (0 : (D.B k).stable) (D.r k) ×ˢ closedBall (0 : (D.B k).unstable) (D.r k))
      (D.B k).q.target)
    {c : M} (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f c = 0) {z₀ : (D.B k).unstable} (hz₀ : ‖z₀‖ < D.r k)
    (hz₀c : (D.B k).read (0, z₀) ∈ Flow.stableSet (negGradientFlow g hf) c)
    (H₁ : Submodule ℝ (D.B k).unstable) :
    ∃ ε > 0, ∃ δ > 0, IsCompact ({v | v - z₀ ∈ H₁} ∩ closedBall z₀ ε) ∧
      z₀ ∈ {v | v - z₀ ∈ H₁} ∩ closedBall z₀ ε ∧
      ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), τ (Fin.last k) < δ →
        ∀ y ∈ S, ∀ v ∈ {v | v - z₀ ∈ H₁} ∩ closedBall z₀ ε,
          ((P (τ, y, v)).2.2 (Fin.last k)).2 ∈ Flow.stableSet (negGradientFlow g hf) c := by
  obtain ⟨ε, hε, δ, hδ, hP⟩ := hE.exists_forall_snd_last_mem_stableSet hread hc hind hz₀ hz₀c
  have hH₁ : IsClosed {v : (D.B k).unstable | v - z₀ ∈ H₁} :=
    H₁.isClosed_of_finiteDimensional.preimage (continuous_sub_right z₀)
  refine ⟨ε, hε, δ, hδ, (isCompact_closedBall z₀ ε).inter_left hH₁,
    ⟨by simp, mem_closedBall_self hε.le⟩,
    fun τ hτ hτδ y hy v hv ↦ hP τ hτ hτδ y hy v (mem_closedBall_iff_norm.1 hv.2)⟩

end HasChainExitGraphs

namespace IsGluingTower

variable {x : ℕ → M} {S₀ : Set (D.B 0).stable} {w : ℕ → M} {ρ₀ r T : ℕ → ℝ}
  {Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable}
  {k : ℕ} {a : ℝ} {Y : Type u} [TopologicalSpace Y] {S : Set Y} {G : Set (Chains M (k + 1))}
  {P : (Fin (k + 1) → ℝ) × Y × (D.B k).unstable → Chains M (k + 1)} {X : Type u}
  [TopologicalSpace X] {A : Set X} {m : (Fin (k + 1) → ℝ) × Y → X} {μ : Chains M (k + 1) → X}
  {γ : X → (D.B k).unstable → (D.B k).stable} {h : X → ℝ → (D.B k).unstable → (D.B k).stable}
  {T₀ : ℝ}

/-- **The compact set of last free coordinates at a minimum**, for a chart of the induction over
the boxes (`BoxChainData.IsGluingTower`), such as the one that
`BoxChainData.exists_isParamChart_of_brokenChain` returns, with radii `r`. Let `‖z₀‖ < r k` be
such that the point that box `k` reads from `(0, z₀)` lies in the stable set of a nondegenerate
critical point `c` of `f` of Morse index `0`, and let `H₁` be a subspace of the unstable subspace
of box `k`. Then there are `ε > 0` and `δ > 0` such that the set
`K = {v | v - z₀ ∈ H₁} ∩ closedBall z₀ ε` is compact and contains `z₀`, and for
`τ ∈ [0, a] ^ (k + 1)` with last box parameter `τ k < δ`, `y ∈ S` and `v ∈ K`, the last exit
point of `P (τ, y, v)` lies in the stable set of `c` under the negative gradient flow. -/
theorem exists_isCompact_forall_snd_last_mem_stableSet
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ k a S G P A m μ γ h T₀)
    {c : M} (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f c = 0) {z₀ : (D.B k).unstable} (hz₀ : ‖z₀‖ < r k)
    (hz₀c : (D.B k).read (0, z₀) ∈ Flow.stableSet (negGradientFlow g hf) c)
    (H₁ : Submodule ℝ (D.B k).unstable) :
    ∃ ε > 0, ∃ δ > 0, IsCompact ({v | v - z₀ ∈ H₁} ∩ closedBall z₀ ε) ∧
      z₀ ∈ {v | v - z₀ ∈ H₁} ∩ closedBall z₀ ε ∧
      ∀ τ ∈ univ.pi (fun _ : Fin (k + 1) ↦ Icc 0 a), τ (Fin.last k) < δ →
        ∀ y ∈ S, ∀ v ∈ {v | v - z₀ ∈ H₁} ∩ closedBall z₀ ε,
          ((P (τ, y, v)).2.2 (Fin.last k)).2 ∈ Flow.stableSet (negGradientFlow g hf) c :=
  ht.isGluingChart.hasChainExitGraphs.exists_isCompact_forall_snd_last_mem_stableSet
    ht.isGluingChart.mapsTo_addL hc hind hz₀ hz₀c H₁

end IsGluingTower

end BoxChainData

end SymplecticGeometry

end
