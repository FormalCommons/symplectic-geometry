/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.BrokenChartBreaks
import SymplecticGeometry.Dynamics.Flow.LevelCrossing
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Orbit
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.LevelCoords
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainRecords

/-!
# The chart of the ends at a broken trajectory: the data at the ends

A `SymplecticGeometry.BrokenTrajectoryChart` `C` at a broken trajectory from `x` to `y` with
critical points `c : Fin (k + 2) → M` bundles the data of the chart lemmas
`SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart.exists_injOn_jointLevelCoords` and
`SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart.exists_isCompact_injOn_levelCoords_zero`
that do not depend on the chart levels, and `BrokenChartBreaks.lean` supplies their hypotheses at
the breaks. This file supplies those at the two ends, for chart levels `b s` strictly between
`f (c (s + 1))` and `f (c s)`, in the form in which the two lemmas take them:

* at a start that is a maximum (`bs = false`): the stable vector `C.y₀`, the section
  `ℓ₀ ((D.B 0).readStable · - y₀)` of
  `NegGradientBoxChart.exists_continuousLinearMap_readStable_sub_section` at the entrance point
  `(D.B 0).read (y₀, 0)` of box `0`, the time back from that point to the level `b 0`
  (`Flow.levelCrossingTime`), and the radius `C.R 0` of the readings of box `0`. The section is
  constant on the entrance points of all the chains of the chart, since these are read in the
  base set `C.S₀` of the tower
  (`BoxChainData.IsGluingTower.readStable_mem_of_isBrokenEndChainsChart`), which lies in the
  slice `y₀ + H₀`;
* at an end that is a minimum (`be = false`): the exit vector `C.v₀`, the section
  `ℓ (unstableEquivKer ((D.B n).readUnstable · - v₀))` of
  `NegGradientBoxChart.exists_continuousLinearMap_readUnstable_sub_section` at the exit point
  `(D.B n).read (0, v₀)` of box `n`, and the time from that point to the level `b (Fin.last k)`.
  The section is constant on the exit points of all the chains of the chart, since these are
  read in the set `C.K`, a part of the slice `v₀ + H` (the field `exists_K_eq`);
* the equal-time estimates at the boxes of the breaks, at real `θ > 0`.

When `bs` (or `be`) is true, the data at that end are arbitrary and the hypotheses hold
vacuously, so that the caller need not split on `bs` and `be`. The other hypotheses of the two
lemmas on radii and readings (`hrR`, `hrR'`, `hread`, `hU`, `hU'`, `hS`, `hS'`, `hcc'`) are
fields of `C`, or `C.isBrokenChainRecord.c_ne`.

## Main results

* `SymplecticGeometry.BrokenTrajectoryChart.exists_sectionAtStart`: the data at the start.
* `SymplecticGeometry.BrokenTrajectoryChart.exists_sectionAtEnd`: the data at the end.
* `SymplecticGeometry.BrokenTrajectoryChart.exists_hasEqualTimeEstimate`: the equal-time
  estimates at the boxes of the breaks.

## References

* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 3, §1
  (transversal sections and flow boxes).
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

universe u

open Bundle Filter Metric Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold NNReal Topology

namespace SymplecticGeometry

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ} [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {bs be : Bool} {n k : ℕ}
  {hk : n + 1 = bs.toNat + k + be.toNat} {I : Type*} {lv : I → ℝ} {x y : M}
  {c : Fin (k + 2) → M} {z : Fin (k + 1) → M}

open BoxChainData (Chains)

namespace BrokenTrajectoryChart

variable (C : BrokenTrajectoryChart g hf bs be hk lv x y c z)

/-- **The data at the start of a broken trajectory chart.** Let `c 0 = x` and
`c (Fin.last (k + 1)) = y`, and let the chart levels `b s` lie strictly between `f (c (s + 1))`
and `f (c s)`. If the start `x` is a maximum (`bs = false`), there are a stable vector `yₛ` of
box `0`, a function `σₛ : M → ℝ`, a time `tₛ` and a radius `r₁` such that:
* `‖yₛ‖ ≤ C.r 0`, `σₛ` is `C¹` at the point `(D.B 0).read (yₛ, 0)` with nonzero derivative along
  its orbit at time `0`, that point moved by the flow for the time `-tₛ` lies on the level `b 0`,
  it is the entrance point into box `0` of the chain `C.e C.q₀`, and `σₛ` takes its value there
  at the entrance point into box `0` of every chain `C.e q` with `q` near `C.q₀`;
* `x` is a nondegenerate critical point of index `finrank ℝ E`, box `0` lies in the target of
  its chart at the radius `r₁` and reads the stable set on its stable factor there and
  conversely, and `‖yₛ‖ < r₁`.

These are the hypotheses `hfirst` and `hfirst'` of
`BoxChainData.IsBrokenEndChainsChart.exists_injOn_jointLevelCoords`. -/
theorem exists_sectionAtStart (hc₀ : c 0 = x) (hcl : c (Fin.last (k + 1)) = y)
    {b : Fin (k + 1) → ℝ} (hb : ∀ s, b s ∈ Ioo (f (c s.succ)) (f (c s.castSucc))) :
    ∃ (yₛ : (C.D.B 0).stable) (σₛ : M → ℝ) (tₛ r₁ : ℝ),
      (bs = false → ‖yₛ‖ ≤ C.r 0 ∧
        ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 σₛ ((C.D.B 0).read (yₛ, 0)) ∧
        deriv (fun s ↦ σₛ (negGradientFlow g hf s ((C.D.B 0).read (yₛ, 0)))) 0 ≠ 0 ∧
        b 0 = f (negGradientFlow g hf (-tₛ) ((C.D.B 0).read (yₛ, 0))) ∧
        ((C.e C.q₀ : Chains M (n + 1)).2.2 0).1 = (C.D.B 0).read (yₛ, 0) ∧
        ∀ᶠ q in 𝓝 C.q₀,
          σₛ ((C.e q : Chains M (n + 1)).2.2 0).1 = σₛ ((C.D.B 0).read (yₛ, 0))) ∧
      (bs = false → IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f x ∧
        manifoldMorseIndex 𝓘(ℝ, E) f x = Module.finrank ℝ E ∧
        MapsTo (C.D.B 0).addL
          (closedBall (0 : (C.D.B 0).stable) r₁ ×ˢ closedBall (0 : (C.D.B 0).unstable) r₁)
          (C.D.B 0).q.target ∧
        (C.D.B 0).StableSetOnFactor r₁ ∧
        (C.D.B 0).StableFactorInStableSet r₁ ∧
        ‖yₛ‖ < r₁) := by
  cases bs with
  | true => exact ⟨0, 0, 0, 0, nofun, nofun⟩
  | false =>
  -- The stable vector `y₀` lies in the base set, in the ball of radius `C.r 0 = D.r 0`.
  have hy₀r : ‖C.y₀‖ ≤ C.r 0 := by
    rw [C.isGluingTower.r_zero, ← mem_closedBall_zero_iff]
    exact C.S₀_subset C.y₀_mem
  have hr0 := C.r_lt 0 (Nat.zero_le n)
  have hyR : ‖C.y₀‖ ≤ C.R 0 := hy₀r.trans hr0.le
  have ht : (C.D.B 0).addL (C.y₀, 0) ∈ (C.D.B 0).q.target :=
    C.mapsTo_target 0 (Nat.zero_le n)
      ⟨mem_closedBall_zero_iff.2 hyR, mem_closedBall_self ((norm_nonneg _).trans hyR)⟩
  obtain ⟨hd, hH₀⟩ := C.slice_start rfl
  obtain ⟨ℓ₀, hℓH, hℓ0, hℓ, hℓv⟩ :=
    (C.D.B 0).exists_continuousLinearMap_readStable_sub_section ht hd hH₀
  -- The entrance point runs from `x` to `D.c 1`, and the level `b 0` lies between their values.
  have hb0 := (BoxChainData.forall_segment_of_forall_castSucc_succ hk
    (hc₀.trans C.cond_start.symm) (hcl.trans C.cond_end.symm) (fun j ↦ (C.c_eq j).symm)
    (Q := fun s p q ↦ b s ∈ Ioo (f q) (f p)) hb).2.1 rfl
  have hu : (C.D.B 0).read (C.y₀, 0) ∈ (negGradientFlow g hf).unstableSet x := by
    refine C.isBrokenChainRecord.p_eq_or.resolve_left fun h ↦ ?_
    exact (C.apply_c_one_lt rfl).ne (congrArg f h).symm
  have hcross := Flow.apply_flow_levelCrossingTime_of_mem_unstableSet_inter_stableSet
    (hf.continuous.comp ((negGradientFlow g hf).continuous_eval_const _))
    hf.continuous.continuousAt hf.continuous.continuousAt
    ⟨hu, C.isBrokenChainRecord.read_mem_stableSet⟩ hb0
  refine ⟨C.y₀, fun p ↦ ℓ₀ ((C.D.B 0).readStable p - C.y₀),
    -(negGradientFlow g hf).levelCrossingTime f (b 0) ((C.D.B 0).read (C.y₀, 0)), C.R 0,
    fun _ ↦ ⟨hy₀r, hℓ, by rw [hℓv]; exact one_ne_zero, by rw [neg_neg, hcross],
      by rw [C.e_q₀, C.fst_entrance_eq], Eventually.of_forall fun q ↦ ?_⟩,
    fun _ ↦ ⟨(C.maximum_start rfl).1, (C.maximum_start rfl).2, C.mapsTo_target 0 (Nat.zero_le n),
      C.stableSetOnFactor_R 0 (Nat.zero_le n), C.stableFactorInStableSet_R 0 (Nat.zero_le n),
      hy₀r.trans_lt hr0⟩⟩
  -- Every chain of the chart enters box `0` over the base set, which lies in the slice.
  have hq := C.S₀_subset_slice rfl
    (C.isGluingTower.readStable_mem_of_isBrokenEndChainsChart C.isBrokenEndChainsChart q)
  beta_reduce
  rw [(hℓH _).2 hq, hℓ0]

/-- **The data at the end of a broken trajectory chart.** Let `c 0 = x` and
`c (Fin.last (k + 1)) = y`, and let the chart levels `b s` lie strictly between `f (c (s + 1))`
and `f (c s)`. If the end `y` is a minimum (`be = false`), there are an unstable vector `zₑ` of
box `n`, a function `σₑ : M → ℝ` and a time `tₑ` such that:
* `‖zₑ‖ ≤ C.r n`, `σₑ` is `C¹` at the point `(D.B n).read (0, zₑ)` with nonzero derivative along
  its orbit at time `0`, that point moved by the flow for the time `tₑ` lies on the level
  `b (Fin.last k)`, it is the exit point from box `n` of the chain `C.e C.q₀`, and `σₑ` takes its
  value there at the exit point from box `n` of every chain `C.e q` with `q` near `C.q₀`;
* `y` is a nondegenerate critical point of index `0`, box `n` reads the unstable set on its
  unstable factor at the radius `C.r n` and conversely, and `‖zₑ‖ < C.r n`.

These are the hypotheses `hlast` and `hlast'` of
`BoxChainData.IsBrokenEndChainsChart.exists_injOn_jointLevelCoords`. -/
theorem exists_sectionAtEnd (hc₀ : c 0 = x) (hcl : c (Fin.last (k + 1)) = y)
    {b : Fin (k + 1) → ℝ} (hb : ∀ s, b s ∈ Ioo (f (c s.succ)) (f (c s.castSucc))) :
    ∃ (zₑ : (C.D.B n).unstable) (σₑ : M → ℝ) (tₑ : ℝ),
      (be = false → ‖zₑ‖ ≤ C.r n ∧
        ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 σₑ ((C.D.B n).read (0, zₑ)) ∧
        deriv (fun s ↦ σₑ (negGradientFlow g hf s ((C.D.B n).read (0, zₑ)))) 0 ≠ 0 ∧
        b (Fin.last k) = f (negGradientFlow g hf tₑ ((C.D.B n).read (0, zₑ))) ∧
        ((C.e C.q₀ : Chains M (n + 1)).2.2 (Fin.last n)).2 = (C.D.B n).read (0, zₑ) ∧
        ∀ᶠ q in 𝓝 C.q₀,
          σₑ ((C.e q : Chains M (n + 1)).2.2 (Fin.last n)).2 = σₑ ((C.D.B n).read (0, zₑ))) ∧
      (be = false → IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f y ∧
        manifoldMorseIndex 𝓘(ℝ, E) f y = 0 ∧
        (C.D.B n).UnstableSetOnFactor (C.r n) ∧
        (C.D.B n).UnstableFactorInUnstableSet (C.r n) ∧
        ‖zₑ‖ < C.r n) := by
  cases be with
  | true => exact ⟨0, 0, 0, nofun, nofun⟩
  | false =>
  obtain ⟨ρ, H, hU, hv₀r, hv₀ρ, hv₀0, hH, ε, -, hK⟩ := C.exists_K_eq rfl
  have hrn := C.r_lt n le_rfl
  have ht : (C.D.B n).addL (0, C.v₀) ∈ (C.D.B n).q.target :=
    C.mapsTo_target n le_rfl
      ⟨mem_closedBall_self ((norm_nonneg C.v₀).trans (hv₀r.le.trans hrn.le)),
        mem_closedBall_zero_iff.2 (hv₀r.le.trans hrn.le)⟩
  obtain ⟨ℓ, hℓH, hℓ0, hℓ, hℓv⟩ :=
    (C.D.B n).exists_continuousLinearMap_readUnstable_sub_section hU ht hv₀ρ hv₀0
      C.isBrokenChainRecord.read_mem_unstableSet hH
  -- The exit point runs from `D.c (n + 1)` to `y`, and the last level lies between their values.
  have hbl := (BoxChainData.forall_segment_of_forall_castSucc_succ hk
    (hc₀.trans C.cond_start.symm) (hcl.trans C.cond_end.symm) (fun j ↦ (C.c_eq j).symm)
    (Q := fun s p q ↦ b s ∈ Ioo (f q) (f p)) hb).2.2 rfl
  have hs : (C.D.B n).read (0, C.v₀) ∈ (negGradientFlow g hf).stableSet y := by
    refine C.isBrokenChainRecord.q_eq_or.resolve_left fun h ↦ ?_
    exact (C.lt_apply_c_last rfl).ne (congrArg f h)
  have hcross := Flow.apply_flow_levelCrossingTime_of_mem_unstableSet_inter_stableSet
    (hf.continuous.comp ((negGradientFlow g hf).continuous_eval_const _))
    hf.continuous.continuousAt hf.continuous.continuousAt
    ⟨C.isBrokenChainRecord.read_mem_unstableSet, hs⟩ hbl
  refine ⟨C.v₀, fun p ↦ ℓ ((C.D.B n).unstableEquivKer ((C.D.B n).readUnstable p - C.v₀)),
    (negGradientFlow g hf).levelCrossingTime f (b (Fin.last k)) ((C.D.B n).read (0, C.v₀)),
    fun _ ↦ ⟨hv₀r.le, hℓ, by rw [hℓv]; exact one_ne_zero, hcross.symm,
      by rw [C.e_q₀, C.isBrokenChainRecord.exit_last_eq], Eventually.of_forall fun q ↦ ?_⟩,
    fun _ ↦ ⟨(C.minimum_end rfl).1, (C.minimum_end rfl).2, C.unstableSetOnFactor n le_rfl,
      (C.unstableFactorInUnstableSet_R n le_rfl).mono hrn.le, hv₀r⟩⟩
  -- Every chain of the chart leaves box `n` with exit vector in `K`, which lies in the slice.
  have hq := (Set.ext_iff.1 hK _).1
    ((BoxChainData.mem_brokenEndChains_iff _).1 (C.e q).property).2.2.2.2
  beta_reduce
  rw [(hℓH _).2 hq.1, hℓ0]

/-- **The equal-time estimates at the boxes of the breaks.** For every real `θ > 0` and every box
`m` of a `BrokenTrajectoryChart` at a break, `bs.toNat ≤ m < bs.toNat + k`, box `m` has an
equal-time estimate at the tower radius `C.r m` for `θ`: the hypothesis `hest` of
`BoxChainData.IsBrokenEndChainsChart.exists_injOn_jointLevelCoords`. -/
theorem exists_hasEqualTimeEstimate :
    ∀ θ > 0, ∀ m : Fin (n + 1), (m : ℕ) ∈ Ico bs.toNat (bs.toNat + k) →
      ∃ T₁ : ℝ, (C.D.B m).HasEqualTimeEstimate (C.r m) θ T₁ :=
  fun θ hθ m _ ↦ C.hasEqualTimeEstimate m (Nat.lt_succ_iff.1 m.isLt) ⟨θ, hθ.le⟩ hθ

end BrokenTrajectoryChart

end SymplecticGeometry

end
