/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.CarriedCoordinate
public import TauCeti.Geometry.Manifold.Morse.Index
public import Mathlib.Analysis.Calculus.TangentCone.Defs
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.StableManifold
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Transversality
import SymplecticGeometry.Geometry.Manifold.Flow.TangentCone
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Atlas
import SymplecticGeometry.Analysis.Calculus.TangentCone.LevelSet

/-!
# The gluing through several boxes: normal coordinates of an end level

On a broken trajectory from `a` to `a'`, a level of `f` between two breaks has a box chart on
each side, and `NegGradientBoxChart.levelNormalCoord` (`ParamChainNear/LevelNormal.lean`) reads
its normal coordinates from both. A level before the first break, or after the last one, has a
box on one side only. The trajectory starts there at `a` itself only when `a` is a maximum, of
Morse index `finrank ℝ E`, and ends at `a'` only when `a'` is a minimum, of Morse index `0`. Then
`W^u(a)` (resp. `W^s(a')`) is open
(`SymplecticGeometry.isOpen_unstableSet_negGradientFlow_of_manifoldMorseIndex_eq_finrank` and
`SymplecticGeometry.isOpen_stableSet_negGradientFlow_of_manifoldMorseIndex_eq_zero`), so near a
point `z` of the level it puts no condition, and the level slice is cut out by the carried
coordinate of the one box and by `f - b`.

Let `B` be a box chart of the negative gradient flow `φ` of `f` at a critical point `c`
(`SymplecticGeometry.NegGradientBoxChart`).

* For the first level, let `φ` carry `z` to `B.read (x₀, 0)` at time `t'`. The map
  `B.firstLevelNormalCoord h' t' z b` reads, at a point of the extended chart at `z`, the unstable
  coordinate of `B` carried forward to the level of `h'` through `B.read (x₀, 0)`, as in
  `Box/CarriedCoordinate.lean`, and the value of `f - b`.
* For the last level, let `φ` carry `B.read (0, y₀)` to `z` at time `t`. The map
  `B.lastLevelNormalCoord h t z b` reads the stable coordinate of `B` carried back to the level
  of `h` through `B.read (0, y₀)`, and `f - b`.

For each, this file shows that it vanishes at the point of `z`, that near that point its zero set
is the level slice read in the chart, and that it has there a strict derivative which is onto.
These are the hypotheses of `HasStrictFDerivAt.exists_infDist_sub_tangentConeAt_le`
(`Analysis/Calculus/TangentCone/LevelSet.lean`), which gives the bound on the distance to the
tangent cone of the slice, as
`NegGradientBoxChart.exists_infDist_sub_tangentConeAt_levelNormalCoord_le` does for a level
between two boxes.

The derivative is onto as in `NegGradientBoxChart.range_fderiv_levelNormalCoord`, through
`ContinuousLinearMap.range_prod_eq`, but with no Morse–Smale condition: the kernel of the
derivative of the carried coordinate is the tangent space at `z` of an invariant set, the stable
set of `c` or its unstable set, which contains the flow direction, on which `df_z` is not zero
(`Flow.span_mtangentConeAt_sup_ker_eq_top_of_isInvariant`). This step, shared by the two ends, is
`SymplecticGeometry.range_prod_fderiv_comp_extChartAt_symm_eq_top`.

## Main definitions

* `SymplecticGeometry.NegGradientBoxChart.firstLevelNormalCoord`: the carried unstable coordinate
  and `f - b`, read in the extended chart at `z`.
* `SymplecticGeometry.NegGradientBoxChart.lastLevelNormalCoord`: the carried stable coordinate and
  `f - b`, read in the extended chart at `z`.

## Main results

* `SymplecticGeometry.range_prod_fderiv_comp_extChartAt_symm_eq_top`: a submersion whose kernel is
  the tangent space of an invariant set, paired with `df_z` read in the chart, is onto.
* `NegGradientBoxChart.exists_infDist_sub_tangentConeAt_firstLevelNormalCoord_le`: the bound of
  `HasStrictFDerivAt.exists_infDist_sub_tangentConeAt_le` for the slice
  `W^u(a) ∩ W^s(c) ∩ {f = b}`, `a` a maximum.
* `NegGradientBoxChart.exists_infDist_sub_tangentConeAt_lastLevelNormalCoord_le`: the same for the
  slice `W^u(c) ∩ W^s(a) ∩ {f = b}`, `a` a minimum.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2, §6.
-/

public section

open Bundle Filter Function Metric Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ} {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f}

/-- **A level is transverse to an invariant set, in a chart.** Let `S` be invariant under the
negative gradient flow of `f`, let `z ∈ S` with `df_z ≠ 0`, and let `A` be a linear map onto a
space `F` whose kernel is the span of the tangent cone of `S` at `z`. Then `A`, paired with the
derivative of `f` read in the extended chart at `z`, is onto `F × ℝ`: the flow direction lies in
the kernel of `A`, and `df_z` does not vanish on it. -/
theorem range_prod_fderiv_comp_extChartAt_symm_eq_top {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {A : E →L[ℝ] F} (hA : Surjective A) {S : Set M}
    (hS : IsInvariant (negGradientFlow g hf) S) {z : M} (hzS : z ∈ S)
    (hker : A.ker = Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) S z))
    (hdf : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f z ≠ 0) :
    (A.prod (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) z).symm) (extChartAt 𝓘(ℝ, E) z z))).range =
      ⊤ := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have htop := Flow.span_mtangentConeAt_sup_ker_eq_top_of_isInvariant
    (isMIntegralCurve_negGradientFlow g hf) hS hzS (f := f)
    (mvfderiv_apply_neg_mgradient_lt_zero_iff.2 (mvfderiv_eq_zero_iff.not.2 hdf)).ne
  rw [← hker, mvfderiv_eq_fderiv_comp_extChartAt_symm] at htop
  have hs : Surjective (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) z).symm) (extChartAt 𝓘(ℝ, E) z z)) := by
    have := LinearMap.range_eq_top.1 (range_mvfderiv_eq_top_of_mfderiv_ne_zero hdf)
    rwa [mvfderiv_eq_fderiv_comp_extChartAt_symm] at this
  rw [ContinuousLinearMap.range_prod_eq htop, LinearMap.range_eq_top.2 hA,
    LinearMap.range_eq_top.2 hs, Submodule.prod_top]

namespace NegGradientBoxChart

variable {c : M} (B : NegGradientBoxChart g hf c)

/-! ### The first level, before the box -/

/-- **Normal coordinates of the first level.** Read at a point `x` of the extended chart at `z`:
the unstable coordinate of the box chart `B` at the point that the transition
`flowTransition (-∇f) h' t' z` takes `x` to, and `f - b`. The gradient is taken in `g`. -/
noncomputable def firstLevelNormalCoord (h' : M → ℝ) (t' : ℝ) (z : M) (b : ℝ) (x : E) :
    B.unstable × ℝ :=
  letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  (B.readUnstable (flowTransition (-mgradient 𝓘(ℝ, E) f) h' t' z
      ((extChartAt 𝓘(ℝ, E) z).symm x)),
    f ((extChartAt 𝓘(ℝ, E) z).symm x) - b)

theorem firstLevelNormalCoord_def (h' : M → ℝ) (t' : ℝ) (z : M) (b : ℝ) :
    B.firstLevelNormalCoord h' t' z b = fun x ↦
      letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (B.readUnstable (flowTransition (-mgradient 𝓘(ℝ, E) f) h' t' z
          ((extChartAt 𝓘(ℝ, E) z).symm x)),
        f ((extChartAt 𝓘(ℝ, E) z).symm x) - b) := (rfl)

/-- **The normal coordinates of the first level vanish at the base point.** Let the negative
gradient flow carry `z` to the point `B.read (x₀, 0)` of the stable factor of `B` at time `t'`,
with `B.addL (x₀, 0)` in the target of the chart, and let `f z = b`. Then for every `h'`, the
normal coordinates `B.firstLevelNormalCoord h' t' z b` vanish at the point of `z`. -/
theorem firstLevelNormalCoord_self {x₀ : B.stable} (hx₀ : B.addL (x₀, 0) ∈ B.q.target)
    {t' : ℝ} {z : M} (hz' : negGradientFlow g hf (-t') (B.read (x₀, 0)) = z) {b : ℝ}
    (hb : f z = b) (h' : M → ℝ) :
    B.firstLevelNormalCoord h' t' z b (extChartAt 𝓘(ℝ, E) z z) = 0 := by
  rw [firstLevelNormalCoord_def]
  refine Prod.ext ?_ ?_
  · exact B.readUnstable_flowTransition_extChartAt_symm_self hx₀ hz' h'
  · simp [hb]

/-- **The zero set of the normal coordinates of the first level is the level slice.** Let `a` be
a nondegenerate critical point of `f` of Morse index `finrank ℝ E`, a maximum. Let the box chart
`B` read its box of radius `r₁` inside its chart, with the points of the box whose reading lies in
`W^s(c)` those on its stable factor, and the points of that factor in `W^s(c)`. Let the negative
gradient flow carry a point `z` of `W^u(a)` to `B.read (x₀, 0)`, with `‖x₀‖ < r₁`, at time `t'`.
Then for all `b` and `h'`, near the point of `z`, the points of the extended chart at `z` that it
reads in `W^u(a) ∩ W^s(c) ∩ {f = b}` are the zeros of `B.firstLevelNormalCoord h' t' z b`.

The balls of the box, and `‖x₀‖`, are measured in the norm that the given `RiemannianBundle`
instance puts on the tangent space at `c`; the flow and the transition are those of `-∇f`, with
`∇` taken in `g`. -/
theorem preimage_unstableSet_inter_stableSet_inter_eventuallyEq_firstLevelNormalCoord {a : M}
    (ha : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f a)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f a = Module.finrank ℝ E)
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] {r₁ : ℝ}
    (hread : MapsTo B.addL (closedBall (0 : B.stable) r₁ ×ˢ closedBall (0 : B.unstable) r₁)
      B.q.target)
    (hS : B.StableSetOnFactor r₁)
    (hS' : ∀ x ∈ closedBall (0 : B.stable) r₁,
      B.read (x, 0) ∈ (negGradientFlow g hf).stableSet c)
    {x₀ : B.stable} (hx₀ : ‖x₀‖ < r₁) {t' : ℝ} {z : M}
    (hz' : negGradientFlow g hf (-t') (B.read (x₀, 0)) = z)
    (hza : z ∈ (negGradientFlow g hf).unstableSet a) (b : ℝ) (h' : M → ℝ) :
    (extChartAt 𝓘(ℝ, E) z).symm ⁻¹' ((negGradientFlow g hf).unstableSet a ∩
        (negGradientFlow g hf).stableSet c ∩ f ⁻¹' {b}) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) z z)]
      B.firstLevelNormalCoord h' t' z b ⁻¹' {0} := by
  have hs := B.readUnstable_flowTransition_extChartAt_symm_eventuallyEq hread hS hS' hx₀ hz' h'
  have hu : (extChartAt 𝓘(ℝ, E) z).symm ⁻¹' (negGradientFlow g hf).unstableSet a
      =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) z z)] (univ : Set E) :=
    eventuallyEqSet_univ.2 ((continuousAt_extChartAt_symm z).preimage_mem_nhds
      ((isOpen_unstableSet_negGradientFlow_of_manifoldMorseIndex_eq_finrank g hf ha hind).mem_nhds
        (by rwa [extChartAt_to_inv])))
  rw [firstLevelNormalCoord_def, preimage_inter, preimage_inter]
  convert (hu.inter hs.symm).inter
    (EventuallyEqSet.rfl (s := (extChartAt 𝓘(ℝ, E) z).symm ⁻¹' (f ⁻¹' {b}))) using 1
  ext x
  simp [Prod.ext_iff, sub_eq_zero]

/-- **The derivative of the normal coordinates of the first level.** Let the negative gradient
flow carry `z` to the point `B.read (x₀, 0)` of the stable factor of `B` at time `t'`, with
`B.addL (x₀, 0)` in the target of the chart. Then for all `b` and `h'`, the normal coordinates
`B.firstLevelNormalCoord h' t' z b` have at the point of `z` the strict derivative whose
components are the derivatives there of the carried unstable coordinate and of `f` read in the
chart. The norm on the unstable space is that of `g`. -/
theorem hasStrictFDerivAt_firstLevelNormalCoord_prod {x₀ : B.stable}
    (hx₀ : B.addL (x₀, 0) ∈ B.q.target) {t' : ℝ} {z : M}
    (hz' : negGradientFlow g hf (-t') (B.read (x₀, 0)) = z) (b : ℝ) (h' : M → ℝ) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    HasStrictFDerivAt (B.firstLevelNormalCoord h' t' z b)
      ((fderiv ℝ (fun x ↦ B.readUnstable (flowTransition (-mgradient 𝓘(ℝ, E) f) h' t' z
          ((extChartAt 𝓘(ℝ, E) z).symm x))) (extChartAt 𝓘(ℝ, E) z z)).prod
        (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) z).symm) (extChartAt 𝓘(ℝ, E) z z)))
      (extChartAt 𝓘(ℝ, E) z z) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have h₂ := (hf.hasStrictFDerivAt_comp_extChartAt_symm two_ne_zero z).sub_const b
  rw [firstLevelNormalCoord_def]
  exact (B.hasStrictFDerivAt_readUnstable_flowTransition_extChartAt_symm hx₀ hz' h').prodMk h₂

/-- **The normal coordinates of the first level have a strict derivative.** Under the hypotheses
of `NegGradientBoxChart.hasStrictFDerivAt_firstLevelNormalCoord_prod`, the normal coordinates
`B.firstLevelNormalCoord h' t' z b` have their derivative at the point of `z` as a strict
derivative there. The norm on the unstable space is that of `g`. -/
theorem hasStrictFDerivAt_firstLevelNormalCoord {x₀ : B.stable}
    (hx₀ : B.addL (x₀, 0) ∈ B.q.target) {t' : ℝ} {z : M}
    (hz' : negGradientFlow g hf (-t') (B.read (x₀, 0)) = z) (b : ℝ) (h' : M → ℝ) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    HasStrictFDerivAt (B.firstLevelNormalCoord h' t' z b)
      (fderiv ℝ (B.firstLevelNormalCoord h' t' z b) (extChartAt 𝓘(ℝ, E) z z))
      (extChartAt 𝓘(ℝ, E) z z) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hN := B.hasStrictFDerivAt_firstLevelNormalCoord_prod hx₀ hz' b h'
  rwa [hN.hasFDerivAt.fderiv]

/-- **The derivative of the normal coordinates of the first level is onto.** Let `a ≠ c`. Let the
box chart `B` read its box of radius `r₁` inside its chart, with the points of the box whose
reading lies in `W^s(c)` those on its stable factor, and the points of that factor in `W^s(c)`.
Let the negative gradient flow carry a point `z` of `W^u(a)` to `B.read (x₀, 0)`, with
`‖x₀‖ < r₁`, at time `t'`. Then for all `b` and `h'`, the derivative of the normal coordinates
`B.firstLevelNormalCoord h' t' z b` at the point of `z` is onto.

The balls of the box, and `‖x₀‖`, are measured in the norm that the given `RiemannianBundle`
instance puts on the tangent space at `c`; the flow, the transition, the derivative and the norm
on the unstable space of its target are those of `g`. -/
theorem range_fderiv_firstLevelNormalCoord {a : M} (hac : a ≠ c)
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] {r₁ : ℝ}
    (hread : MapsTo B.addL (closedBall (0 : B.stable) r₁ ×ˢ closedBall (0 : B.unstable) r₁)
      B.q.target)
    (hS : B.StableSetOnFactor r₁)
    (hS' : ∀ x ∈ closedBall (0 : B.stable) r₁,
      B.read (x, 0) ∈ (negGradientFlow g hf).stableSet c)
    {x₀ : B.stable} (hx₀ : ‖x₀‖ < r₁) {t' : ℝ} {z : M}
    (hz' : negGradientFlow g hf (-t') (B.read (x₀, 0)) = z)
    (hza : z ∈ (negGradientFlow g hf).unstableSet a) (b : ℝ) (h' : M → ℝ) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    (fderiv ℝ (B.firstLevelNormalCoord h' t' z b) (extChartAt 𝓘(ℝ, E) z z)).range = ⊤ := by
  have hx₀t : B.addL (x₀, 0) ∈ B.q.target := B.addL_zero_right_mem_target hread hx₀.le
  have hzs : z ∈ (negGradientFlow g hf).stableSet c :=
    hz' ▸ Flow.isInvariant_stableSet _ c (-t') (hS' x₀ (mem_closedBall_zero_iff.2 hx₀.le))
  have hk := B.ker_fderiv_readUnstable_flowTransition_extChartAt_symm hread hS hS' hx₀ hz' h'
  have hs := B.surjective_fderiv_readUnstable_flowTransition_extChartAt_symm hread hS hS' hx₀ hz' h'
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  rw [(B.hasStrictFDerivAt_firstLevelNormalCoord_prod hx₀t hz' b h').hasFDerivAt.fderiv]
  exact range_prod_fderiv_comp_extChartAt_symm_eq_top hs (Flow.isInvariant_stableSet _ c) hzs hk
    (mfderiv_ne_zero_of_mem_unstableSet_inter_stableSet_negGradientFlow g hf hac ⟨hza, hzs⟩)

/-- **Distance to the tangent cone of the first level slice.** Let `a ≠ c`, with `a` a
nondegenerate critical point of `f` of Morse index `finrank ℝ E`, a maximum. Under the hypotheses
of
`NegGradientBoxChart.preimage_unstableSet_inter_stableSet_inter_eventuallyEq_firstLevelNormalCoord`,
with `f z = b`, for every `δ > 0` there are `C ≥ 0` and a neighbourhood `V` of the point of `z` in
the extended chart at `z` such that for all `p, p' ∈ V`, the distance of `p - p'` to the tangent
cone at the point of `z` of the level slice `W^u(a) ∩ W^s(c) ∩ {f = b}` read in the chart is at
most `C * ‖N p - N p'‖ + δ * ‖p - p'‖`, where `N = B.firstLevelNormalCoord h' t' z b`.

The balls of the box, and `‖x₀‖`, are measured in the norm that the given `RiemannianBundle`
instance puts on the tangent space at `c`; the transition in `N`, its derivative and the norm in
`‖N p - N p'‖` are those of `g`. -/
theorem exists_infDist_sub_tangentConeAt_firstLevelNormalCoord_le {a : M} (hac : a ≠ c)
    (ha : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f a)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f a = Module.finrank ℝ E)
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] {r₁ : ℝ}
    (hread : MapsTo B.addL (closedBall (0 : B.stable) r₁ ×ˢ closedBall (0 : B.unstable) r₁)
      B.q.target)
    (hS : B.StableSetOnFactor r₁)
    (hS' : ∀ x ∈ closedBall (0 : B.stable) r₁,
      B.read (x, 0) ∈ (negGradientFlow g hf).stableSet c)
    {x₀ : B.stable} (hx₀ : ‖x₀‖ < r₁) {t' : ℝ} {z : M}
    (hz' : negGradientFlow g hf (-t') (B.read (x₀, 0)) = z)
    (hza : z ∈ (negGradientFlow g hf).unstableSet a) {b : ℝ} (hb : f z = b) (h' : M → ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∃ V ∈ 𝓝 (extChartAt 𝓘(ℝ, E) z z), ∀ p ∈ V, ∀ p' ∈ V,
      infDist (p - p') (tangentConeAt ℝ ((extChartAt 𝓘(ℝ, E) z).symm ⁻¹'
          ((negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet c ∩
            f ⁻¹' {b})) (extChartAt 𝓘(ℝ, E) z z)) ≤
        C * ‖B.firstLevelNormalCoord h' t' z b p - B.firstLevelNormalCoord h' t' z b p'‖ +
          δ * ‖p - p'‖ := by
  have hx₀t : B.addL (x₀, 0) ∈ B.q.target := B.addL_zero_right_mem_target hread hx₀.le
  have hzero := B.preimage_unstableSet_inter_stableSet_inter_eventuallyEq_firstLevelNormalCoord
    ha hind hread hS hS' hx₀ hz' hza b h'
  have hrange := B.range_fderiv_firstLevelNormalCoord hac hread hS hS' hx₀ hz' hza b h'
  rw [← B.firstLevelNormalCoord_self hx₀t hz' hb h'] at hzero
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hN := B.hasStrictFDerivAt_firstLevelNormalCoord hx₀t hz' b h'
  exact hN.exists_infDist_sub_tangentConeAt_le hrange
    (ContinuousLinearMap.ker_closedComplemented_of_finiteDimensional_range _) hzero hδ

/-! ### The last level, after the box -/

/-- **Normal coordinates of the last level.** Read at a point `x` of the extended chart at `z`:
the stable coordinate of the box chart `B` at the point that the transition
`flowTransition (-∇f) h (-t) z` takes `x` to, and `f - b`. The gradient is taken in `g`. -/
noncomputable def lastLevelNormalCoord (h : M → ℝ) (t : ℝ) (z : M) (b : ℝ) (x : E) :
    B.stable × ℝ :=
  letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  (B.readStable (flowTransition (-mgradient 𝓘(ℝ, E) f) h (-t) z
      ((extChartAt 𝓘(ℝ, E) z).symm x)),
    f ((extChartAt 𝓘(ℝ, E) z).symm x) - b)

theorem lastLevelNormalCoord_def (h : M → ℝ) (t : ℝ) (z : M) (b : ℝ) :
    B.lastLevelNormalCoord h t z b = fun x ↦
      letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (B.readStable (flowTransition (-mgradient 𝓘(ℝ, E) f) h (-t) z
          ((extChartAt 𝓘(ℝ, E) z).symm x)),
        f ((extChartAt 𝓘(ℝ, E) z).symm x) - b) := (rfl)

/-- **The normal coordinates of the last level vanish at the base point.** Let the negative
gradient flow carry the point `B.read (0, y₀)` of the unstable factor of `B` to `z` at time `t`,
with `B.addL (0, y₀)` in the target of the chart, and let `f z = b`. Then for every `h`, the
normal coordinates `B.lastLevelNormalCoord h t z b` vanish at the point of `z`. -/
theorem lastLevelNormalCoord_self {y₀ : B.unstable} (hy₀ : B.addL (0, y₀) ∈ B.q.target)
    {t : ℝ} {z : M} (hz : negGradientFlow g hf t (B.read (0, y₀)) = z) {b : ℝ}
    (hb : f z = b) (h : M → ℝ) :
    B.lastLevelNormalCoord h t z b (extChartAt 𝓘(ℝ, E) z z) = 0 := by
  rw [lastLevelNormalCoord_def]
  refine Prod.ext ?_ ?_
  · exact B.readStable_flowTransition_extChartAt_symm_self hy₀ hz h
  · simp [hb]

/-- **The zero set of the normal coordinates of the last level is the level slice.** Let `a` be a
nondegenerate critical point of `f` of Morse index `0`, a minimum. Let the box chart `B` read its
box of radius `r₁` inside its chart, with the points of the box whose reading lies in `W^u(c)`
those on its unstable factor, and the points of that factor in `W^u(c)`. Let the negative gradient
flow carry `B.read (0, y₀)`, with `‖y₀‖ < r₁`, at time `t` to a point `z` of `W^s(a)`. Then for
all `b` and `h`, near the point of `z`, the points of the extended chart at `z` that it reads in
`W^u(c) ∩ W^s(a) ∩ {f = b}` are the zeros of `B.lastLevelNormalCoord h t z b`.

The balls of the box, and `‖y₀‖`, are measured in the norm that the given `RiemannianBundle`
instance puts on the tangent space at `c`; the flow and the transition are those of `-∇f`, with
`∇` taken in `g`. -/
theorem preimage_unstableSet_inter_stableSet_inter_eventuallyEq_lastLevelNormalCoord {a : M}
    (ha : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f a)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f a = 0)
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] {r₁ : ℝ}
    (hread : MapsTo B.addL (closedBall (0 : B.stable) r₁ ×ˢ closedBall (0 : B.unstable) r₁)
      B.q.target)
    (hU : B.UnstableSetOnFactor r₁)
    (hU' : ∀ y ∈ closedBall (0 : B.unstable) r₁,
      B.read (0, y) ∈ (negGradientFlow g hf).unstableSet c)
    {y₀ : B.unstable} (hy₀ : ‖y₀‖ < r₁) {t : ℝ} {z : M}
    (hz : negGradientFlow g hf t (B.read (0, y₀)) = z)
    (hza : z ∈ (negGradientFlow g hf).stableSet a) (b : ℝ) (h : M → ℝ) :
    (extChartAt 𝓘(ℝ, E) z).symm ⁻¹' ((negGradientFlow g hf).unstableSet c ∩
        (negGradientFlow g hf).stableSet a ∩ f ⁻¹' {b}) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) z z)]
      B.lastLevelNormalCoord h t z b ⁻¹' {0} := by
  have hu := B.readStable_flowTransition_extChartAt_symm_eventuallyEq hread hU hU' hy₀ hz h
  have hs : (extChartAt 𝓘(ℝ, E) z).symm ⁻¹' (negGradientFlow g hf).stableSet a
      =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) z z)] (univ : Set E) :=
    eventuallyEqSet_univ.2 ((continuousAt_extChartAt_symm z).preimage_mem_nhds
      ((isOpen_stableSet_negGradientFlow_of_manifoldMorseIndex_eq_zero g hf ha hind).mem_nhds
        (by rwa [extChartAt_to_inv])))
  rw [lastLevelNormalCoord_def, preimage_inter, preimage_inter]
  convert (hu.symm.inter hs).inter
    (EventuallyEqSet.rfl (s := (extChartAt 𝓘(ℝ, E) z).symm ⁻¹' (f ⁻¹' {b}))) using 1
  ext x
  simp [Prod.ext_iff, sub_eq_zero]

/-- **The derivative of the normal coordinates of the last level.** Let the negative gradient
flow carry the point `B.read (0, y₀)` of the unstable factor of `B` to `z` at time `t`, with
`B.addL (0, y₀)` in the target of the chart. Then for all `b` and `h`, the normal coordinates
`B.lastLevelNormalCoord h t z b` have at the point of `z` the strict derivative whose components
are the derivatives there of the carried stable coordinate and of `f` read in the chart. The norm
on the stable space is that of `g`. -/
theorem hasStrictFDerivAt_lastLevelNormalCoord_prod {y₀ : B.unstable}
    (hy₀ : B.addL (0, y₀) ∈ B.q.target) {t : ℝ} {z : M}
    (hz : negGradientFlow g hf t (B.read (0, y₀)) = z) (b : ℝ) (h : M → ℝ) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    HasStrictFDerivAt (B.lastLevelNormalCoord h t z b)
      ((fderiv ℝ (fun x ↦ B.readStable (flowTransition (-mgradient 𝓘(ℝ, E) f) h (-t) z
          ((extChartAt 𝓘(ℝ, E) z).symm x))) (extChartAt 𝓘(ℝ, E) z z)).prod
        (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) z).symm) (extChartAt 𝓘(ℝ, E) z z)))
      (extChartAt 𝓘(ℝ, E) z z) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have h₂ := (hf.hasStrictFDerivAt_comp_extChartAt_symm two_ne_zero z).sub_const b
  rw [lastLevelNormalCoord_def]
  exact (B.hasStrictFDerivAt_readStable_flowTransition_extChartAt_symm hy₀ hz h).prodMk h₂

/-- **The normal coordinates of the last level have a strict derivative.** Under the hypotheses of
`NegGradientBoxChart.hasStrictFDerivAt_lastLevelNormalCoord_prod`, the normal coordinates
`B.lastLevelNormalCoord h t z b` have their derivative at the point of `z` as a strict derivative
there. The norm on the stable space is that of `g`. -/
theorem hasStrictFDerivAt_lastLevelNormalCoord {y₀ : B.unstable}
    (hy₀ : B.addL (0, y₀) ∈ B.q.target) {t : ℝ} {z : M}
    (hz : negGradientFlow g hf t (B.read (0, y₀)) = z) (b : ℝ) (h : M → ℝ) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    HasStrictFDerivAt (B.lastLevelNormalCoord h t z b)
      (fderiv ℝ (B.lastLevelNormalCoord h t z b) (extChartAt 𝓘(ℝ, E) z z))
      (extChartAt 𝓘(ℝ, E) z z) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hN := B.hasStrictFDerivAt_lastLevelNormalCoord_prod hy₀ hz b h
  rwa [hN.hasFDerivAt.fderiv]

/-- **The derivative of the normal coordinates of the last level is onto.** Let `c ≠ a`. Let the
box chart `B` read its box of radius `r₁` inside its chart, with the points of the box whose
reading lies in `W^u(c)` those on its unstable factor, and the points of that factor in `W^u(c)`.
Let the negative gradient flow carry `B.read (0, y₀)`, with `‖y₀‖ < r₁`, at time `t` to a point
`z` of `W^s(a)`. Then for all `b` and `h`, the derivative of the normal coordinates
`B.lastLevelNormalCoord h t z b` at the point of `z` is onto.

The balls of the box, and `‖y₀‖`, are measured in the norm that the given `RiemannianBundle`
instance puts on the tangent space at `c`; the flow, the transition, the derivative and the norm
on the stable space of its target are those of `g`. -/
theorem range_fderiv_lastLevelNormalCoord {a : M} (hca : c ≠ a)
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] {r₁ : ℝ}
    (hread : MapsTo B.addL (closedBall (0 : B.stable) r₁ ×ˢ closedBall (0 : B.unstable) r₁)
      B.q.target)
    (hU : B.UnstableSetOnFactor r₁)
    (hU' : ∀ y ∈ closedBall (0 : B.unstable) r₁,
      B.read (0, y) ∈ (negGradientFlow g hf).unstableSet c)
    {y₀ : B.unstable} (hy₀ : ‖y₀‖ < r₁) {t : ℝ} {z : M}
    (hz : negGradientFlow g hf t (B.read (0, y₀)) = z)
    (hza : z ∈ (negGradientFlow g hf).stableSet a) (b : ℝ) (h : M → ℝ) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    (fderiv ℝ (B.lastLevelNormalCoord h t z b) (extChartAt 𝓘(ℝ, E) z z)).range = ⊤ := by
  have hy₀t : B.addL (0, y₀) ∈ B.q.target := B.addL_zero_left_mem_target hread hy₀.le
  have hzu : z ∈ (negGradientFlow g hf).unstableSet c :=
    hz ▸ Flow.isInvariant_unstableSet _ c t (hU' y₀ (mem_closedBall_zero_iff.2 hy₀.le))
  have hk := B.ker_fderiv_readStable_flowTransition_extChartAt_symm hread hU hU' hy₀ hz h
  have hs := B.surjective_fderiv_readStable_flowTransition_extChartAt_symm hread hU hU' hy₀ hz h
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  rw [(B.hasStrictFDerivAt_lastLevelNormalCoord_prod hy₀t hz b h).hasFDerivAt.fderiv]
  exact range_prod_fderiv_comp_extChartAt_symm_eq_top hs (Flow.isInvariant_unstableSet _ c) hzu
    hk (mfderiv_ne_zero_of_mem_unstableSet_inter_stableSet_negGradientFlow g hf hca ⟨hzu, hza⟩)

/-- **Distance to the tangent cone of the last level slice.** Let `c ≠ a`, with `a` a
nondegenerate critical point of `f` of Morse index `0`, a minimum. Under the hypotheses of
`NegGradientBoxChart.preimage_unstableSet_inter_stableSet_inter_eventuallyEq_lastLevelNormalCoord`,
with `f z = b`, for every `δ > 0` there are `C ≥ 0` and a neighbourhood `V` of the point of `z` in
the extended chart at `z` such that for all `p, p' ∈ V`, the distance of `p - p'` to the tangent
cone at the point of `z` of the level slice `W^u(c) ∩ W^s(a) ∩ {f = b}` read in the chart is at
most `C * ‖N p - N p'‖ + δ * ‖p - p'‖`, where `N = B.lastLevelNormalCoord h t z b`.

The balls of the box, and `‖y₀‖`, are measured in the norm that the given `RiemannianBundle`
instance puts on the tangent space at `c`; the transition in `N`, its derivative and the norm in
`‖N p - N p'‖` are those of `g`. -/
theorem exists_infDist_sub_tangentConeAt_lastLevelNormalCoord_le {a : M} (hca : c ≠ a)
    (ha : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f a)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f a = 0)
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] {r₁ : ℝ}
    (hread : MapsTo B.addL (closedBall (0 : B.stable) r₁ ×ˢ closedBall (0 : B.unstable) r₁)
      B.q.target)
    (hU : B.UnstableSetOnFactor r₁)
    (hU' : ∀ y ∈ closedBall (0 : B.unstable) r₁,
      B.read (0, y) ∈ (negGradientFlow g hf).unstableSet c)
    {y₀ : B.unstable} (hy₀ : ‖y₀‖ < r₁) {t : ℝ} {z : M}
    (hz : negGradientFlow g hf t (B.read (0, y₀)) = z)
    (hza : z ∈ (negGradientFlow g hf).stableSet a) {b : ℝ} (hb : f z = b) (h : M → ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∃ V ∈ 𝓝 (extChartAt 𝓘(ℝ, E) z z), ∀ p ∈ V, ∀ p' ∈ V,
      infDist (p - p') (tangentConeAt ℝ ((extChartAt 𝓘(ℝ, E) z).symm ⁻¹'
          ((negGradientFlow g hf).unstableSet c ∩ (negGradientFlow g hf).stableSet a ∩
            f ⁻¹' {b})) (extChartAt 𝓘(ℝ, E) z z)) ≤
        C * ‖B.lastLevelNormalCoord h t z b p - B.lastLevelNormalCoord h t z b p'‖ +
          δ * ‖p - p'‖ := by
  have hy₀t : B.addL (0, y₀) ∈ B.q.target := B.addL_zero_left_mem_target hread hy₀.le
  have hzero := B.preimage_unstableSet_inter_stableSet_inter_eventuallyEq_lastLevelNormalCoord
    ha hind hread hU hU' hy₀ hz hza b h
  have hrange := B.range_fderiv_lastLevelNormalCoord hca hread hU hU' hy₀ hz hza b h
  rw [← B.lastLevelNormalCoord_self hy₀t hz hb h] at hzero
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hN := B.hasStrictFDerivAt_lastLevelNormalCoord hy₀t hz b h
  exact hN.exists_infDist_sub_tangentConeAt_le hrange
    (ContinuousLinearMap.ker_closedComplemented_of_finiteDimensional_range _) hzero hδ

end NegGradientBoxChart

end SymplecticGeometry

end
