/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.CarriedCoordinate
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.MorseSmale
public import Mathlib.Analysis.Calculus.TangentCone.Defs
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Transversality
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Atlas
import SymplecticGeometry.Analysis.Calculus.TangentCone.LevelSet

/-!
# The gluing through several boxes: normal coordinates of a level slice

Let `B` and `B'` be box charts of the negative gradient flow `φ` of `f` at critical points `c`
and `c'` (`SymplecticGeometry.NegGradientBoxChart`). Let `φ` carry a point `p = B.read (0, y₀)` of
the unstable factor of `B` to `z` at time `t`, and `z` to a point `p' = B'.read (x₀, 0)` of the
stable factor of `B'` at time `t'`, and let `f z = b`. For two functions `h, h' : M → ℝ`, whose
levels through `p` and `p'` serve as sections there, the map
`NegGradientBoxChart.levelNormalCoord B B' h h' t t' z b` reads, at a point of the extended chart
at `z`, three things: the stable coordinate of `B` carried back to the level of `h` through `p`,
the unstable coordinate of `B'` carried forward to the level of `h'` through `p'`, both as in
`Box/CarriedCoordinate.lean`, and the value of `f - b`.

This file shows that, when `φ` is Morse–Smale and `c ≠ c'` are nondegenerate, this map vanishes
at the point of `z`, has there a strict derivative which is onto, and that near that point its
zero set is the level slice `W^u(c) ∩ W^s(c') ∩ {f = b}` read in the chart. These are the
hypotheses of `HasStrictFDerivAt.exists_infDist_sub_tangentConeAt_le`
(`Analysis/Calculus/TangentCone/LevelSet.lean`), and
`NegGradientBoxChart.exists_infDist_sub_tangentConeAt_levelNormalCoord_le` applies it.

For data `D : SymplecticGeometry.BoxChainData`, box `j` sits at `D.c (j + 1)`, so the boxes
`D.B j` and `D.B (j + 1)` give, for each `j`, the normal coordinates of the level between them on
a trajectory broken at `D.c (j + 1)` and `D.c (j + 2)`, for any number of breaks.

The zero set is the intersection of those of the two carried coordinates, which are the unstable
set of `c` and the stable set of `c'`
(`NegGradientBoxChart.readStable_flowTransition_extChartAt_symm_eventuallyEq` and its dual), with
the level. For the derivative, the kernels of the derivatives of the two carried coordinates are
the tangent spaces of `W^u(c)` and `W^s(c')` at `z`
(`NegGradientBoxChart.ker_fderiv_readStable_flowTransition_extChartAt_symm` and its dual), whose
sum is everything by the Morse–Smale condition
(`SymplecticGeometry.IsMorseSmaleGradient.span_mtangentConeAt_sup_eq_top`), so the pair of them
is onto (`ContinuousLinearMap.range_prod_eq`). The kernel of the pair is the tangent space of
`W^u(c) ∩ W^s(c')` (`IsMorseSmaleGradient.span_mtangentConeAt_unstableSet_inter_stableSet`),
which the flow direction spans together with the kernel of `df_z`
(`span_mtangentConeAt_unstableSet_inter_stableSet_sup_ker_eq_top_negGradientFlow`),
and `df_z` is onto `ℝ` since `z` is not critical; so that lemma applies once more.

The map `NegGradientBoxChart.levelBoxCoord B B' h h' t t' z` reads, at the same points, both
coordinates of `B` carried back to the level of `h` and both coordinates of `B'` carried
forward to the level of `h'`: besides the two carried coordinates above, also the unstable one of
`B` and the stable one of `B'`, which are free along the level slice. It is `C¹` at the point
of `z` (`NegGradientBoxChart.contMDiffAt_readStable_readUnstable_flowTransition_extChartAt_symm`),
so Lipschitz near that point (`ContDiffAt.exists_lipschitzOnWith`): the differences of the box
coordinates of two points near `z` are bounded by a constant times the difference of the
points read in the chart.

## Main definitions

* `SymplecticGeometry.NegGradientBoxChart.levelNormalCoord`: the two carried box coordinates and
  `f - b`, read in the extended chart at `z`.
* `SymplecticGeometry.NegGradientBoxChart.levelBoxCoord`: both coordinates of each of the two
  boxes, carried to the levels of `h` and `h'` and read in the extended chart at `z`.

## Main results

* `NegGradientBoxChart.levelNormalCoord_self`: it vanishes at the point of `z`.
* `NegGradientBoxChart.preimage_unstableSet_inter_stableSet_inter_eventuallyEq_levelNormalCoord`:
  near that point, its zero set is the level slice read in the chart.
* `NegGradientBoxChart.hasStrictFDerivAt_levelNormalCoord`: it has a strict derivative there.
* `NegGradientBoxChart.range_fderiv_levelNormalCoord`: that derivative is onto.
* `NegGradientBoxChart.exists_infDist_sub_tangentConeAt_levelNormalCoord_le`: the bound of
  `HasStrictFDerivAt.exists_infDist_sub_tangentConeAt_le` for the level slice.
* `NegGradientBoxChart.contDiffAt_levelBoxCoord`: the carried box coordinates are `C¹` at the
  point of `z`.
* `NegGradientBoxChart.exists_norm_levelBoxCoord_sub_le`: they are Lipschitz near that point.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2, §6.
-/

public section

open Bundle Filter Function Metric Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace SymplecticGeometry

namespace NegGradientBoxChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ} {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {c c' : M}
  (B : NegGradientBoxChart g hf c) (B' : NegGradientBoxChart g hf c')

/-- **Normal coordinates of a level slice.** Read at a point `x` of the extended chart at `z`:
the stable coordinate of the box chart `B` at the point that the transition
`flowTransition (-∇f) h (-t) z` takes `x` to, the unstable coordinate of the box chart `B'` at
the point that `flowTransition (-∇f) h' t' z` takes `x` to, and `f - b`. The gradient is taken in
`g`. -/
noncomputable def levelNormalCoord (h h' : M → ℝ) (t t' : ℝ) (z : M) (b : ℝ) (x : E) :
    (B.stable × B'.unstable) × ℝ :=
  letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  ((B.readStable (flowTransition (-mgradient 𝓘(ℝ, E) f) h (-t) z ((extChartAt 𝓘(ℝ, E) z).symm x)),
    B'.readUnstable (flowTransition (-mgradient 𝓘(ℝ, E) f) h' t' z
      ((extChartAt 𝓘(ℝ, E) z).symm x))),
    f ((extChartAt 𝓘(ℝ, E) z).symm x) - b)

theorem levelNormalCoord_def (h h' : M → ℝ) (t t' : ℝ) (z : M) (b : ℝ) :
    B.levelNormalCoord B' h h' t t' z b = fun x ↦
      letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ((B.readStable (flowTransition (-mgradient 𝓘(ℝ, E) f) h (-t) z
          ((extChartAt 𝓘(ℝ, E) z).symm x)),
        B'.readUnstable (flowTransition (-mgradient 𝓘(ℝ, E) f) h' t' z
          ((extChartAt 𝓘(ℝ, E) z).symm x))),
        f ((extChartAt 𝓘(ℝ, E) z).symm x) - b) := (rfl)

/-- **The normal coordinates vanish at the base point.** Let the negative gradient flow carry the
point `B.read (0, y₀)` of the unstable factor of `B` to `z` at time `t`, and carry `z` to the point
`B'.read (x₀, 0)` of the stable factor of `B'` at time `t'`, with `B.addL (0, y₀)` and
`B'.addL (x₀, 0)` in the targets of the charts, and let `f z = b`. Then for all `h, h'`, the
normal coordinates `B.levelNormalCoord B' h h' t t' z b` vanish at the point of `z`. -/
theorem levelNormalCoord_self {y₀ : B.unstable} (hy₀ : B.addL (0, y₀) ∈ B.q.target)
    {x₀ : B'.stable} (hx₀ : B'.addL (x₀, 0) ∈ B'.q.target) {t t' : ℝ} {z : M}
    (hz : negGradientFlow g hf t (B.read (0, y₀)) = z)
    (hz' : negGradientFlow g hf (-t') (B'.read (x₀, 0)) = z) {b : ℝ} (hb : f z = b)
    (h h' : M → ℝ) :
    B.levelNormalCoord B' h h' t t' z b (extChartAt 𝓘(ℝ, E) z z) = 0 := by
  rw [levelNormalCoord_def]
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · exact B.readStable_flowTransition_extChartAt_symm_self hy₀ hz h
  · exact B'.readUnstable_flowTransition_extChartAt_symm_self hx₀ hz' h'
  · simp [hb]

/-- **The zero set of the normal coordinates is the level slice.** Let the box charts `B` and `B'`
read their boxes of radius `r₁` and `r₁'` inside their charts, with the points of the box of `B`
whose reading lies in `W^u(c)` those on its unstable factor, the points of that factor in
`W^u(c)`, and dually for `B'`, `W^s(c')` and its stable factor. Let the negative gradient flow
carry `B.read (0, y₀)`, with `‖y₀‖ < r₁`, to `z` at time `t`, and `z` to `B'.read (x₀, 0)`, with
`‖x₀‖ < r₁'`, at time `t'`. Then for all `h, h'`, near the point of `z`, the points of the extended
chart at `z` that it reads in `W^u(c) ∩ W^s(c') ∩ {f = b}` are the zeros of
`B.levelNormalCoord B' h h' t t' z b`.

The balls of the boxes, and `‖y₀‖` and `‖x₀‖`, are measured in the norms that the given
`RiemannianBundle` instance puts on the tangent spaces at `c` and `c'`; the transitions in the
normal coordinates are those of `-∇f`, with `∇` taken in `g`. -/
theorem preimage_unstableSet_inter_stableSet_inter_eventuallyEq_levelNormalCoord
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] {r₁ r₁' : ℝ}
    (hread : MapsTo B.addL (closedBall (0 : B.stable) r₁ ×ˢ closedBall (0 : B.unstable) r₁)
      B.q.target)
    (hU : B.UnstableSetOnFactor r₁)
    (hU' : ∀ y ∈ closedBall (0 : B.unstable) r₁,
      B.read (0, y) ∈ (negGradientFlow g hf).unstableSet c)
    (hread' : MapsTo B'.addL (closedBall (0 : B'.stable) r₁' ×ˢ closedBall (0 : B'.unstable) r₁')
      B'.q.target)
    (hS : B'.StableSetOnFactor r₁')
    (hS' : ∀ x ∈ closedBall (0 : B'.stable) r₁',
      B'.read (x, 0) ∈ (negGradientFlow g hf).stableSet c')
    {y₀ : B.unstable} (hy₀ : ‖y₀‖ < r₁) {x₀ : B'.stable} (hx₀ : ‖x₀‖ < r₁') {t t' : ℝ} {z : M}
    (hz : negGradientFlow g hf t (B.read (0, y₀)) = z)
    (hz' : negGradientFlow g hf (-t') (B'.read (x₀, 0)) = z) (b : ℝ) (h h' : M → ℝ) :
    (extChartAt 𝓘(ℝ, E) z).symm ⁻¹' ((negGradientFlow g hf).unstableSet c ∩
        (negGradientFlow g hf).stableSet c' ∩ f ⁻¹' {b}) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) z z)]
      B.levelNormalCoord B' h h' t t' z b ⁻¹' {0} := by
  have hu := B.readStable_flowTransition_extChartAt_symm_eventuallyEq hread hU hU' hy₀ hz h
  have hs := B'.readUnstable_flowTransition_extChartAt_symm_eventuallyEq hread' hS hS' hx₀ hz' h'
  rw [levelNormalCoord_def, preimage_inter, preimage_inter]
  convert (hu.symm.inter hs.symm).inter
    (EventuallyEqSet.rfl (s := (extChartAt 𝓘(ℝ, E) z).symm ⁻¹' (f ⁻¹' {b}))) using 1
  ext x
  simp [Prod.ext_iff, sub_eq_zero, and_assoc]

/-- **The derivative of the normal coordinates.** Let the negative gradient flow carry the point
`B.read (0, y₀)` of the unstable factor of `B` to `z` at time `t`, and carry `z` to the point
`B'.read (x₀, 0)` of the stable factor of `B'` at time `t'`, with `B.addL (0, y₀)` and
`B'.addL (x₀, 0)` in the targets of the charts. Then for all `h, h'` and `b`, the normal
coordinates `B.levelNormalCoord B' h h' t t' z b` have at the point of `z` the strict derivative
whose components are the derivatives there of the two carried coordinates and of `f` read in the
chart. The norms on the stable and unstable spaces are those of `g`. -/
theorem hasStrictFDerivAt_levelNormalCoord_prod {y₀ : B.unstable}
    (hy₀ : B.addL (0, y₀) ∈ B.q.target) {x₀ : B'.stable} (hx₀ : B'.addL (x₀, 0) ∈ B'.q.target)
    {t t' : ℝ} {z : M} (hz : negGradientFlow g hf t (B.read (0, y₀)) = z)
    (hz' : negGradientFlow g hf (-t') (B'.read (x₀, 0)) = z) (b : ℝ) (h h' : M → ℝ) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    HasStrictFDerivAt (B.levelNormalCoord B' h h' t t' z b)
      (((fderiv ℝ (fun x ↦ B.readStable (flowTransition (-mgradient 𝓘(ℝ, E) f) h (-t) z
          ((extChartAt 𝓘(ℝ, E) z).symm x))) (extChartAt 𝓘(ℝ, E) z z)).prod
        (fderiv ℝ (fun x ↦ B'.readUnstable (flowTransition (-mgradient 𝓘(ℝ, E) f) h' t' z
          ((extChartAt 𝓘(ℝ, E) z).symm x))) (extChartAt 𝓘(ℝ, E) z z))).prod
        (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) z).symm) (extChartAt 𝓘(ℝ, E) z z)))
      (extChartAt 𝓘(ℝ, E) z z) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have h₃ : HasStrictFDerivAt (fun x ↦ f ((extChartAt 𝓘(ℝ, E) z).symm x) - b)
      (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) z).symm) (extChartAt 𝓘(ℝ, E) z z))
      (extChartAt 𝓘(ℝ, E) z z) :=
    (((hf.contDiffOn_comp_extChartAt_symm z).contDiffAt
      (extChartAt_target_mem_nhds z)).hasStrictFDerivAt_fderiv (by norm_num)).sub_const b
  rw [levelNormalCoord_def]
  exact ((B.hasStrictFDerivAt_readStable_flowTransition_extChartAt_symm hy₀ hz h).prodMk
    (B'.hasStrictFDerivAt_readUnstable_flowTransition_extChartAt_symm hx₀ hz' h')).prodMk h₃

/-- **The normal coordinates have a strict derivative.** Under the hypotheses of
`NegGradientBoxChart.hasStrictFDerivAt_levelNormalCoord_prod`, the normal coordinates
`B.levelNormalCoord B' h h' t t' z b` have their derivative at the point of `z` as a strict
derivative there. The norms on the stable and unstable spaces are those of `g`. -/
theorem hasStrictFDerivAt_levelNormalCoord {y₀ : B.unstable}
    (hy₀ : B.addL (0, y₀) ∈ B.q.target) {x₀ : B'.stable} (hx₀ : B'.addL (x₀, 0) ∈ B'.q.target)
    {t t' : ℝ} {z : M} (hz : negGradientFlow g hf t (B.read (0, y₀)) = z)
    (hz' : negGradientFlow g hf (-t') (B'.read (x₀, 0)) = z) (b : ℝ) (h h' : M → ℝ) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    HasStrictFDerivAt (B.levelNormalCoord B' h h' t t' z b)
      (fderiv ℝ (B.levelNormalCoord B' h h' t t' z b) (extChartAt 𝓘(ℝ, E) z z))
      (extChartAt 𝓘(ℝ, E) z z) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hN := B.hasStrictFDerivAt_levelNormalCoord_prod B' hy₀ hx₀ hz hz' b h h'
  rwa [hN.hasFDerivAt.fderiv]

/-- **The derivative of the normal coordinates is onto.** Let the negative gradient of `f` for `g`
be Morse–Smale, and `c ≠ c'` nondegenerate critical points of `f`. Under the hypotheses of
`NegGradientBoxChart.preimage_unstableSet_inter_stableSet_inter_eventuallyEq_levelNormalCoord`,
for all `h, h'` and `b`, the derivative of the normal coordinates
`B.levelNormalCoord B' h h' t t' z b` at the point of `z` is onto.

The balls of the boxes, and `‖y₀‖` and `‖x₀‖`, are measured in the norms that the given
`RiemannianBundle` instance puts on the tangent spaces at `c` and `c'`; the transitions, the
derivative and the norms on the stable and unstable spaces of its target are those of `g`. -/
theorem range_fderiv_levelNormalCoord (hms : IsMorseSmaleGradient g f)
    (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c)
    (hc' : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c') (hcc' : c ≠ c')
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] {r₁ r₁' : ℝ}
    (hread : MapsTo B.addL (closedBall (0 : B.stable) r₁ ×ˢ closedBall (0 : B.unstable) r₁)
      B.q.target)
    (hU : B.UnstableSetOnFactor r₁)
    (hU' : ∀ y ∈ closedBall (0 : B.unstable) r₁,
      B.read (0, y) ∈ (negGradientFlow g hf).unstableSet c)
    (hread' : MapsTo B'.addL (closedBall (0 : B'.stable) r₁' ×ˢ closedBall (0 : B'.unstable) r₁')
      B'.q.target)
    (hS : B'.StableSetOnFactor r₁')
    (hS' : ∀ x ∈ closedBall (0 : B'.stable) r₁',
      B'.read (x, 0) ∈ (negGradientFlow g hf).stableSet c')
    {y₀ : B.unstable} (hy₀ : ‖y₀‖ < r₁) {x₀ : B'.stable} (hx₀ : ‖x₀‖ < r₁') {t t' : ℝ} {z : M}
    (hz : negGradientFlow g hf t (B.read (0, y₀)) = z)
    (hz' : negGradientFlow g hf (-t') (B'.read (x₀, 0)) = z) (b : ℝ) (h h' : M → ℝ) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    (fderiv ℝ (B.levelNormalCoord B' h h' t t' z b) (extChartAt 𝓘(ℝ, E) z z)).range = ⊤ := by
  have hy₀t : B.addL (0, y₀) ∈ B.q.target :=
    hread ⟨mem_closedBall_self ((norm_nonneg _).trans hy₀.le), mem_closedBall_zero_iff.2 hy₀.le⟩
  have hx₀t : B'.addL (x₀, 0) ∈ B'.q.target :=
    hread' ⟨mem_closedBall_zero_iff.2 hx₀.le, mem_closedBall_self ((norm_nonneg _).trans hx₀.le)⟩
  have hzu : z ∈ (negGradientFlow g hf).unstableSet c :=
    hz ▸ Flow.isInvariant_unstableSet _ c t (hU' y₀ (mem_closedBall_zero_iff.2 hy₀.le))
  have hzs : z ∈ (negGradientFlow g hf).stableSet c' :=
    hz' ▸ Flow.isInvariant_stableSet _ c' (-t') (hS' x₀ (mem_closedBall_zero_iff.2 hx₀.le))
  have hk₁ := B.ker_fderiv_readStable_flowTransition_extChartAt_symm hread hU hU' hy₀ hz h
  have hk₂ := B'.ker_fderiv_readUnstable_flowTransition_extChartAt_symm hread' hS hS' hx₀ hz' h'
  have hs₁ := B.surjective_fderiv_readStable_flowTransition_extChartAt_symm hread hU hU' hy₀ hz h
  have hs₂ :=
    B'.surjective_fderiv_readUnstable_flowTransition_extChartAt_symm hread' hS hS' hx₀ hz' h'
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hdf : (mvfderiv 𝓘(ℝ, E) f z).range = ⊤ := range_mvfderiv_eq_top_of_mfderiv_ne_zero
    (mfderiv_ne_zero_of_mem_unstableSet_inter_stableSet_negGradientFlow g hf hcc' ⟨hzu, hzs⟩)
  rw [(B.hasStrictFDerivAt_levelNormalCoord_prod B' hy₀t hx₀t hz hz' b h h').hasFDerivAt.fderiv]
  have h₁₂ := hms.span_mtangentConeAt_sup_eq_top hf
    (mem_criticalPoints_iff_mfderiv_eq_zero.1 hc.mem_criticalPoints)
    (mem_criticalPoints_iff_mfderiv_eq_zero.1 hc'.mem_criticalPoints) ⟨hzu, hzs⟩
  rw [← hk₁, ← hk₂] at h₁₂
  have h₁₂₃ := span_mtangentConeAt_unstableSet_inter_stableSet_sup_ker_eq_top_negGradientFlow
    g hf hcc' ⟨hzu, hzs⟩
  rw [hms.span_mtangentConeAt_unstableSet_inter_stableSet hf hc hc' ⟨hzu, hzs⟩, ← hk₁, ← hk₂,
    ← ContinuousLinearMap.ker_prod, mvfderiv_eq_fderiv_comp_extChartAt_symm] at h₁₂₃
  have hs₃ : Surjective (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) z).symm) (extChartAt 𝓘(ℝ, E) z z)) := by
    have := LinearMap.range_eq_top.1 hdf
    rwa [mvfderiv_eq_fderiv_comp_extChartAt_symm] at this
  rw [ContinuousLinearMap.range_prod_eq h₁₂₃, ContinuousLinearMap.range_prod_eq h₁₂,
    LinearMap.range_eq_top.2 hs₁, LinearMap.range_eq_top.2 hs₂,
    LinearMap.range_eq_top.2 hs₃, Submodule.prod_top,
    Submodule.prod_top]


/-- **Box coordinates carried from a level.** Read at a point `x` of the extended chart at `z`:
both coordinates of the box chart `B` at the point that the transition
`flowTransition (-∇f) h (-t) z` takes `x` to, and both coordinates of the box chart `B'` at the
point that `flowTransition (-∇f) h' t' z` takes `x` to. The gradient is taken in `g`. Its
stable component for `B` and its unstable component for `B'` are the first two components of
`NegGradientBoxChart.levelNormalCoord` (`NegGradientBoxChart.levelNormalCoord_fst`). -/
noncomputable def levelBoxCoord (h h' : M → ℝ) (t t' : ℝ) (z : M) (x : E) :
    (B.stable × B.unstable) × (B'.stable × B'.unstable) :=
  letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  ((B.readStable (flowTransition (-mgradient 𝓘(ℝ, E) f) h (-t) z ((extChartAt 𝓘(ℝ, E) z).symm x)),
    B.readUnstable (flowTransition (-mgradient 𝓘(ℝ, E) f) h (-t) z
      ((extChartAt 𝓘(ℝ, E) z).symm x))),
   (B'.readStable (flowTransition (-mgradient 𝓘(ℝ, E) f) h' t' z ((extChartAt 𝓘(ℝ, E) z).symm x)),
    B'.readUnstable (flowTransition (-mgradient 𝓘(ℝ, E) f) h' t' z
      ((extChartAt 𝓘(ℝ, E) z).symm x))))

theorem levelBoxCoord_def (h h' : M → ℝ) (t t' : ℝ) (z : M) :
    B.levelBoxCoord B' h h' t t' z = fun x ↦
      letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ((B.readStable (flowTransition (-mgradient 𝓘(ℝ, E) f) h (-t) z
          ((extChartAt 𝓘(ℝ, E) z).symm x)),
        B.readUnstable (flowTransition (-mgradient 𝓘(ℝ, E) f) h (-t) z
          ((extChartAt 𝓘(ℝ, E) z).symm x))),
       (B'.readStable (flowTransition (-mgradient 𝓘(ℝ, E) f) h' t' z
          ((extChartAt 𝓘(ℝ, E) z).symm x)),
        B'.readUnstable (flowTransition (-mgradient 𝓘(ℝ, E) f) h' t' z
          ((extChartAt 𝓘(ℝ, E) z).symm x)))) := (rfl)

/-- The carried coordinates of `NegGradientBoxChart.levelNormalCoord` are the stable coordinate
of `B` and the unstable coordinate of `B'` in `NegGradientBoxChart.levelBoxCoord`. -/
theorem levelNormalCoord_fst (h h' : M → ℝ) (t t' : ℝ) (z : M) (b : ℝ) (x : E) :
    (B.levelNormalCoord B' h h' t t' z b x).1 =
      ((B.levelBoxCoord B' h h' t t' z x).1.1, (B.levelBoxCoord B' h h' t t' z x).2.2) := by
  rw [levelNormalCoord_def, levelBoxCoord_def]

/-- **The carried box coordinates are `C¹`.** Let the negative gradient flow carry the point
`B.read (0, y₀)` of the unstable factor of `B` to `z` at time `t`, and carry `z` to the point
`B'.read (x₀, 0)` of the stable factor of `B'` at time `t'`, with `B.addL (0, y₀)` and
`B'.addL (x₀, 0)` in the targets of the charts. Then for all `h, h'`, the carried box coordinates
`B.levelBoxCoord B' h h' t t' z` are `C¹` at the point of `z`. The norms on the stable and
unstable spaces are those of `g`. -/
theorem contDiffAt_levelBoxCoord {y₀ : B.unstable} (hy₀ : B.addL (0, y₀) ∈ B.q.target)
    {x₀ : B'.stable} (hx₀ : B'.addL (x₀, 0) ∈ B'.q.target) {t t' : ℝ} {z : M}
    (hz : negGradientFlow g hf t (B.read (0, y₀)) = z)
    (hz' : negGradientFlow g hf (-t') (B'.read (x₀, 0)) = z) (h h' : M → ℝ) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ContDiffAt ℝ 1 (B.levelBoxCoord B' h h' t t' z) (extChartAt 𝓘(ℝ, E) z z) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have h₁ := B.contMDiffAt_readStable_readUnstable_flowTransition_extChartAt_symm hy₀
    (s := -t) (z := z) (by rw [← hz, Flow.map_neg_apply_map]) h
  have h₂ := B'.contMDiffAt_readStable_readUnstable_flowTransition_extChartAt_symm hx₀
    (s := t') (z := z) (by rw [← hz', Flow.map_apply_map_neg]) h'
  rw [levelBoxCoord_def]
  exact (contMDiffAt_iff_contDiffAt.1 h₁).prodMk (contMDiffAt_iff_contDiffAt.1 h₂)

/-- **The carried box coordinates are locally Lipschitz.** Under the hypotheses of
`NegGradientBoxChart.contDiffAt_levelBoxCoord`, there are `L ≥ 0` and a neighbourhood `V` of the
point of `z` in the extended chart at `z` such that for all `p, p' ∈ V`,
`‖Q p - Q p'‖ ≤ L * ‖p - p'‖`, where `Q = B.levelBoxCoord B' h h' t t' z`. In particular this
bounds the differences of the unstable coordinate of `B` and of the stable coordinate of `B'`.
The norms on the stable and unstable spaces are those of `g`. -/
theorem exists_norm_levelBoxCoord_sub_le {y₀ : B.unstable} (hy₀ : B.addL (0, y₀) ∈ B.q.target)
    {x₀ : B'.stable} (hx₀ : B'.addL (x₀, 0) ∈ B'.q.target) {t t' : ℝ} {z : M}
    (hz : negGradientFlow g hf t (B.read (0, y₀)) = z)
    (hz' : negGradientFlow g hf (-t') (B'.read (x₀, 0)) = z) (h h' : M → ℝ) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∃ L : ℝ, 0 ≤ L ∧ ∃ V ∈ 𝓝 (extChartAt 𝓘(ℝ, E) z z), ∀ p ∈ V, ∀ p' ∈ V,
      ‖B.levelBoxCoord B' h h' t t' z p - B.levelBoxCoord B' h h' t t' z p'‖ ≤
        L * ‖p - p'‖ := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨K, V, hV, hK⟩ :=
    (B.contDiffAt_levelBoxCoord B' hy₀ hx₀ hz hz' h h').exists_lipschitzOnWith
  exact ⟨K, K.coe_nonneg, V, hV, fun p hp p' hp' ↦ hK.norm_sub_le hp hp'⟩
/-- **Distance to the tangent cone of the level slice.** Let the negative gradient of `f` for `g`
be Morse–Smale, and `c ≠ c'` nondegenerate critical points of `f`. Under the hypotheses of
`NegGradientBoxChart.preimage_unstableSet_inter_stableSet_inter_eventuallyEq_levelNormalCoord`,
with `f z = b`, for every `δ > 0` there are `C ≥ 0` and a neighbourhood `V` of the point of `z` in
the extended chart at `z` such that for all `p, p' ∈ V`, the distance of `p - p'` to the tangent
cone at the point of `z` of the level slice `W^u(c) ∩ W^s(c') ∩ {f = b}` read in the chart is at
most `C * ‖N p - N p'‖ + δ * ‖p - p'‖`, where `N = B.levelNormalCoord B' h h' t t' z b`.

The balls of the boxes, and `‖y₀‖` and `‖x₀‖`, are measured in the norms that the given
`RiemannianBundle` instance puts on the tangent spaces at `c` and `c'`; the transitions in `N`,
its derivative and the norm in `‖N p - N p'‖` are those of `g`. -/
theorem exists_infDist_sub_tangentConeAt_levelNormalCoord_le (hms : IsMorseSmaleGradient g f)
    (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c)
    (hc' : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c') (hcc' : c ≠ c')
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] {r₁ r₁' : ℝ}
    (hread : MapsTo B.addL (closedBall (0 : B.stable) r₁ ×ˢ closedBall (0 : B.unstable) r₁)
      B.q.target)
    (hU : B.UnstableSetOnFactor r₁)
    (hU' : ∀ y ∈ closedBall (0 : B.unstable) r₁,
      B.read (0, y) ∈ (negGradientFlow g hf).unstableSet c)
    (hread' : MapsTo B'.addL (closedBall (0 : B'.stable) r₁' ×ˢ closedBall (0 : B'.unstable) r₁')
      B'.q.target)
    (hS : B'.StableSetOnFactor r₁')
    (hS' : ∀ x ∈ closedBall (0 : B'.stable) r₁',
      B'.read (x, 0) ∈ (negGradientFlow g hf).stableSet c')
    {y₀ : B.unstable} (hy₀ : ‖y₀‖ < r₁) {x₀ : B'.stable} (hx₀ : ‖x₀‖ < r₁') {t t' : ℝ} {z : M}
    (hz : negGradientFlow g hf t (B.read (0, y₀)) = z)
    (hz' : negGradientFlow g hf (-t') (B'.read (x₀, 0)) = z) {b : ℝ} (hb : f z = b)
    (h h' : M → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∃ V ∈ 𝓝 (extChartAt 𝓘(ℝ, E) z z), ∀ p ∈ V, ∀ p' ∈ V,
      infDist (p - p') (tangentConeAt ℝ ((extChartAt 𝓘(ℝ, E) z).symm ⁻¹'
          ((negGradientFlow g hf).unstableSet c ∩ (negGradientFlow g hf).stableSet c' ∩
            f ⁻¹' {b})) (extChartAt 𝓘(ℝ, E) z z)) ≤
        C * ‖B.levelNormalCoord B' h h' t t' z b p - B.levelNormalCoord B' h h' t t' z b p'‖ +
          δ * ‖p - p'‖ := by
  have hy₀t : B.addL (0, y₀) ∈ B.q.target :=
    hread ⟨mem_closedBall_self ((norm_nonneg _).trans hy₀.le), mem_closedBall_zero_iff.2 hy₀.le⟩
  have hx₀t : B'.addL (x₀, 0) ∈ B'.q.target :=
    hread' ⟨mem_closedBall_zero_iff.2 hx₀.le, mem_closedBall_self ((norm_nonneg _).trans hx₀.le)⟩
  have hzero := B.preimage_unstableSet_inter_stableSet_inter_eventuallyEq_levelNormalCoord B'
    hread hU hU' hread' hS hS' hy₀ hx₀ hz hz' b h h'
  have hrange := B.range_fderiv_levelNormalCoord B' hms hc hc' hcc' hread hU hU' hread' hS hS'
    hy₀ hx₀ hz hz' b h h'
  rw [← B.levelNormalCoord_self B' hy₀t hx₀t hz hz' hb h h'] at hzero
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hN := B.hasStrictFDerivAt_levelNormalCoord B' hy₀t hx₀t hz hz' b h h'
  exact hN.exists_infDist_sub_tangentConeAt_le hrange
    (ContinuousLinearMap.ker_closedComplemented_of_finiteDimensional_range _) hzero hδ

end NegGradientBoxChart

end SymplecticGeometry

end
