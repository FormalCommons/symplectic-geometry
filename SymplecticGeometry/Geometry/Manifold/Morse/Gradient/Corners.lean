/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import SymplecticGeometry.Dynamics.Flow.BrokenTrajectory.Through
public import SymplecticGeometry.Geometry.Manifold.Morse.CriticalPoints
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.BrokenTrajectory.Breaks
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.BrokenTrajectory.Level
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.MorseSmale
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.BrokenChartBreaks
public import TauCeti.Geometry.Manifold.Corners.CornerBall
public import TauCeti.Geometry.Manifold.Corners.Depth
public import TauCeti.Geometry.Manifold.TangentCone.Basic
import SymplecticGeometry.Algebra.BigOperators.Fin
import SymplecticGeometry.Geometry.Manifold.Corners.CornerBallQuadrant
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.BrokenTrajectory.Through
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.BrokenChartLevelCoords
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.CornerCoords
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.LevelInverse
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.StableManifold
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Transversality
import SymplecticGeometry.Order.Fin.Basic
import TauCeti.Geometry.Manifold.Boundary.Invariance
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Topology.Closure
import TauCeti.Topology.Order.OrderClosed
import TauCeti.Topology.OpenPartialHomeomorph.ClosedBall

/-!
# Level charts of the spaces of broken trajectories of a Morse–Smale negative gradient

Let `M` be a compact boundaryless manifold, `g` a smooth Riemannian metric on `M` and `f` a
function whose negative gradient for `g` is Morse–Smale. The space of broken trajectories of the
negative gradient flow from a critical point `x` to a critical point `y` is read near a broken
trajectory `γ` by *level charts*: by the points of the nearby broken trajectories on one regular
level in each segment of `γ`, read through maps `φ s` that are coordinates on the strata of these
levels, and by the gluing parameters at the breaks of `γ`. Such a chart is a homeomorphism from an
open neighbourhood of `γ` onto a corner ball `TauCeti.cornerBall`, whose coordinates in the corner
directions are the gluing parameters.

The case without breaks and without boxes comes first: `x` is a nondegenerate maximum, of
Morse index the dimension of `M`, `y` a nondegenerate minimum, of index `0`, and `γ` is not broken,
that is its point `z₀` on a level `b₀` between `f y` and `f x` lies on a trajectory from `x` to
`y`. Then the chart has no corner coordinate (`ι = Fin 0`), and its other coordinate is
`φ₀ (extChartAt z₀ (γ'(b₀))) - φ₀ (extChartAt z₀ z₀)`, for any `φ₀ : E → ℝ^d` that is `C¹` at the
chart point of `z₀` with derivative there injective on the tangent space of the stratum
`Σ₀ = Wᵘ(x) ∩ Wˢ(y) ∩ f ⁻¹' {b₀}`, of dimension `d`
(`IsMorseSmaleGradient.exists_levelChart_of_manifoldMorseIndex_eq_finrank_of_eq_zero`, in the
namespace `SymplecticGeometry`).

The proof: `Wᵘ(x)` and `Wˢ(y)` are open
(`SymplecticGeometry.isOpen_unstableSet_negGradientFlow_of_manifoldMorseIndex_eq_finrank`,
`SymplecticGeometry.isOpen_stableSet_negGradientFlow_of_manifoldMorseIndex_eq_zero`), so the
broken trajectories near `γ` have their point on `b₀` in `Σ₀`, by the continuity of that point
(`SymplecticGeometry.continuousOn_brokenTrajectoryLevelPoint_negGradientFlow_level`), and each of
them is the record through that point
(`Flow.eq_brokenRecordThrough_of_brokenTrajectoryLevelPoint_mem`, with one piece). The stratum
`Σ₀` is flattened by the slice chart of
`SymplecticGeometry.IsMorseSmaleGradient.exists_isSliceChart_unstableSet_inter_stableSet_level`,
in which `φ₀` is a local homeomorphism of `Σ₀`
(`IsMorseSmaleGradient.exists_openPartialHomeomorph_comp_extChartAt_level`). So the reading
of a broken trajectory near `γ` is injective on a compact neighbourhood of `γ`: the records
through the points of a compact neighbourhood of `z₀` in `Σ₀`, the image of a closed ball
under the inverse of that local homeomorphism. Its values near `0` are hit by the records
through that inverse, which tend to `γ`. Tau Ceti's `TauCeti.exists_homeomorph_cornerBall_of_injOn`,
with `ι = Fin 0`, then gives the chart.
Here the reading on one level is the inverse of `Flow.brokenRecordThrough`, as Tau Ceti's
`Flow.levelSliceHomeomorph` reads the unbroken trajectories between two levels; this file needs
it on an open part of `Σ₀` only, as a map into the space of broken trajectories.

The case with at least one box, that is when `0 < k`, `x` is not a maximum or `y` is not a
minimum, is
`IsMorseSmaleGradient.exists_levelChart_of_pos`; its corner coordinates are the box parameters
`τ j` of a chart of the chains of the boxes near `γ`. It is
`SymplecticGeometry.BrokenTrajectoryChart.exists_levelChart`, at the data that
`SymplecticGeometry.IsMorseSmaleGradient.nonempty_brokenTrajectoryChart` chooses at `γ`. Its
proof: the box parameters, read on the records of the chains, are continuous functions `τ j`
that vanish exactly at the breaks
(`SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart.exists_cornerCoords`); the records of
the chains over a compact neighbourhood `B` of the broken chain in the cube form a compact
neighbourhood of `γ`, as the records of the chains form a closed embedding of the cube onto a
neighbourhood of `γ`
(`BoxChainData.IsGluingTower.isClosedEmbedding_chainLevelPoints_and_range_mem_nhdsWithin`).
On it the reading is injective, by the injectivity of the joint reading on the chart levels at
fixed box parameters
(`SymplecticGeometry.BrokenTrajectoryChart.exists_injOn_jointLevelCoords`, whose bound `a'` and
set `W` are also so small that the points on the chart levels stay where the `φ s` are `C¹`).
Near `0`, the values of the reading are hit by the records of the chains at the points that
`SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart.exists_levelCoords_eq` gives, which tend
to `γ`; the points of a record on the chart levels are those of its chain, by
`IsBrokenEndChainsChart.brokenTrajectoryLevelPoint_chainLevelPoints_eq_chainLevelPoints`.
`TauCeti.exists_homeomorph_cornerBall_of_injOn`, with `ι = Fin k`, then gives the chart. The box
parameter of a box plays the part of the corner parameter $e^{-T}$ of a gluing of
[Wehrheim2012], Theorem 2.7 (iv), and of the corner of Tau Ceti's
`TauCeti/Analysis/Calculus/Morse/Gluing/Corner.lean`, for the boxes of this library; it is not a
transit time between two levels.

The two cases together are `IsMorseSmaleGradient.exists_levelChart`, the level chart at every
broken trajectory of the space, given by its critical points and its points on the strata: without
a box, `k = 0` and the two ends are a maximum and a minimum, and the chart of the first case is
read in the product of the coordinate spaces over `Fin 1`.

The last section assembles these charts into a charted space. At a broken trajectory `γ` from `x`
to `y`, `n + ind y + 1 = ind x`, the proof writes `γ` as the record through a chain
(`SymplecticGeometry.exists_eq_brokenRecordThrough_negGradientFlow`), takes a level of the family
`lv` in each segment, and takes for `φ s` a linear map injective on the tangent space of the
stratum
(`IsMorseSmaleGradient.exists_continuousLinearMap_ker_inf_span_mtangentConeAt_level_eq_bot`); the
dimensions of the strata add up to `n` less the number `k` of breaks of `γ`. The level chart is
then read in the quadrant `EuclideanQuadrant n` through
`SymplecticGeometry.cornerBallToQuadrant`, in which the depth of a point is its number of vanishing
corner coordinates (`SymplecticGeometry.depthAt_cornerBallToQuadrant`), and restricted to the
neighbourhood of `γ` on which the number of breaks counts the vanishing corner coordinates
(`SymplecticGeometry.eventually_negGradientBrokenTrajectoryNumBreaks_eq`). These charts form the
atlas of Tau Ceti's `TauCeti.chartedSpaceOfOpenParametrizations`
(`IsMorseSmaleGradient.exists_chartedSpace_brokenTrajectorySpace`). The points without breaks are
then the interior points, which are dense by Tau Ceti's
`ModelWithCorners.dense_interior_of_finiteDimensional`, and they are records of unbroken
trajectories (`IsMorseSmaleGradient.closure_trajectorySpace`).

The charts give the space of broken trajectories the topological structure of a manifold with
corners whose depth is the number of breaks, as [Wehrheim2012], Theorem 2.3, states with a smooth
structure; the first case here is the interior chart at an unbroken trajectory between a maximum
and a minimum, and the second gives the charts at the broken trajectories with a box. The
corner-ball model and the chart theorem are those of Tau Ceti's
`TauCeti/Geometry/Manifold/Corners/CornerBall.lean`; the corner that such charts model at a
twice-broken trajectory is built, for the model gluing in split hyperbolic boxes, in Tau Ceti's
`TauCeti/Analysis/Calculus/Morse/Gluing/Corner.lean`.

## Main results

* `IsMorseSmaleGradient.exists_levelChart_of_manifoldMorseIndex_eq_finrank_of_eq_zero`:
  the level chart at an unbroken trajectory from a maximum to a minimum.
* `BrokenTrajectoryChart.exists_levelChart`: the level chart at the data of a broken trajectory
  chart.
* `IsMorseSmaleGradient.exists_levelChart_of_pos`: the level chart at a broken trajectory with at
  least one box.
* `IsMorseSmaleGradient.exists_levelChart`: the level chart at every broken trajectory.
* `IsMorseSmaleGradient.exists_chartedSpace_brokenTrajectorySpace`: the space of broken
  trajectories is a charted space on the quadrant in which the depth of a point is its number of
  breaks.
* `IsMorseSmaleGradient.closure_trajectorySpace`: the unbroken trajectories are dense.
* `IsMorseSmaleGradient.eventually_mem_trajectoryRecords_of_manifoldMorseIndex_eq_add_two`: when
  the space of broken trajectories is one dimensional, the points near a broken one are unbroken.
* `IsMorseSmaleGradient.exists_negGradientBrokenTrajectoryBreaks_eq_singleton`: when the space of
  broken trajectories is one dimensional, a point with a break has exactly one break;
  `IsMorseSmaleGradient.bijOn_snd_setOf_negGradientBrokenTrajectoryBreaks_eq_singleton`: so the
  pairs `(r, γ)` with `γ` broken at `r` only are the points with a break, each with its break.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], Theorems 2.3 and 2.7.
* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 3.
-/

public section

open Set Filter Topology TauCeti
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

/-- **The level chart at an unbroken trajectory from a maximum to a minimum.** Let the negative
gradient of a Morse function `f` for `g` be Morse–Smale, let `x` be a nondegenerate critical point
of Morse index the dimension of `M` and `y` one of index `0`, and let `lv` be levels dense between
`f y` and `f x`, none of those strictly between `f y` and `f x` a critical value. Let `γ` be a
broken trajectory from `x` to `y` whose point `z₀` on a level `b₀ ∈ (f y, f x)` lies on a
trajectory from `x` to `y`, so that `γ` is not broken. Let `φ₀ : E → ℝ^d` be `C¹` at
`extChartAt 𝓘(ℝ, E) z₀ z₀`, with derivative there injective on the tangent space of
`Wᵘ(x) ∩ Wˢ(y) ∩ f ⁻¹' {b₀}` at `z₀` (the span of `TauCeti.mtangentConeAt`), and
`d + ind y + 1 = ind x`, the dimension of that space.

Then there are an open neighbourhood `O` of `γ` in the space of broken trajectories, `δ > 0` and a
homeomorphism `χ` from `O` onto the corner ball `TauCeti.cornerBall (Fin 0) ℝ^d δ`, the ball
`B(0, δ)` of `ℝ^d` with no corner coordinate, that sends a broken trajectory `γ'` to
`φ₀ (extChartAt 𝓘(ℝ, E) z₀ (γ'(b₀))) - φ₀ (extChartAt 𝓘(ℝ, E) z₀ z₀)`, where `γ'(b₀)` is the
point of `γ'` on the level `b₀`. -/
theorem IsMorseSmaleGradient.exists_levelChart_of_manifoldMorseIndex_eq_finrank_of_eq_zero
    (hms : IsMorseSmaleGradient g f) (hmorse : IsMorse 𝓘(ℝ, E) f)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {x y : M}
    (hx : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f x)
    (hy : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f y)
    (hxind : manifoldMorseIndex 𝓘(ℝ, E) f x = Module.finrank ℝ E)
    (hyind : manifoldMorseIndex 𝓘(ℝ, E) f y = 0)
    {ι : Type*} {lv : ι → ℝ} (hdense : Ioo (f y) (f x) ⊆ closure (range lv))
    (hlv : ∀ i : lv ⁻¹' Ioo (f y) (f x), ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, f q ≠ lv i)
    (γ : (negGradientFlow g hf).brokenTrajectorySpace f lv x y) {b₀ : ℝ}
    (hb₀ : b₀ ∈ Ioo (f y) (f x)) {z₀ : M}
    (hz₀ : (negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
      ((lv ⁻¹' Ioo (f y) (f x)).domRestrict lv) γ b₀ = z₀)
    (hz₀m : z₀ ∈ (negGradientFlow g hf).unstableSet x ∩ (negGradientFlow g hf).stableSet y)
    {d : ℕ} {φ₀ : E → EuclideanSpace ℝ (Fin d)}
    (hφ : ContDiffAt ℝ 1 φ₀ (extChartAt 𝓘(ℝ, E) z₀ z₀))
    (hker : (fderiv ℝ φ₀ (extChartAt 𝓘(ℝ, E) z₀ z₀)).ker ⊓
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet x ∩ (negGradientFlow g hf).stableSet y ∩
          f ⁻¹' {b₀}) z₀) = ⊥)
    (hd : d + manifoldMorseIndex 𝓘(ℝ, E) f y + 1 = manifoldMorseIndex 𝓘(ℝ, E) f x) :
    ∃ (O : Set ((negGradientFlow g hf).brokenTrajectorySpace f lv x y)) (δ : ℝ)
      (χ : O ≃ₜ cornerBall (Fin 0) (EuclideanSpace ℝ (Fin d)) δ),
      IsOpen O ∧ γ ∈ O ∧ 0 < δ ∧ ∀ γ' : O,
        (χ γ' : (Fin 0 → ℝ) × EuclideanSpace ℝ (Fin d)) =
          (Fin.elim0, φ₀ (extChartAt 𝓘(ℝ, E) z₀
              ((negGradientFlow g hf).brokenTrajectoryLevelPoint f x y
                ((lv ⁻¹' Ioo (f y) (f x)).domRestrict lv) (γ' : _) b₀)) -
            φ₀ (extChartAt 𝓘(ℝ, E) z₀ z₀)) := by
  have hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q,
      y ∈ criticalPoints 𝓘(ℝ, E) f → y = q := fun q _ ↦ hmorse.eventually_eq_of_mem_criticalPoints q
  -- Abbreviations; `γ` is reverted so that they also abbreviate its type.
  revert γ
  set Φ := negGradientFlow g hf
  set L := Φ.brokenTrajectorySpace f lv x y
  intro γ hz₀
  set U := Φ.unstableSet x ∩ Φ.stableSet y
  set S₀ := U ∩ f ⁻¹' {b₀}
  set P : L → M := fun γ' ↦ Φ.brokenTrajectoryLevelPoint f x y
    ((lv ⁻¹' Ioo (f y) (f x)).domRestrict lv) γ' b₀
  have hstrict : ∀ w, (∃ t, Φ t w ≠ w) → StrictAnti fun t ↦ f (Φ t w) :=
    fun _ ↦ strictAnti_negGradientFlow g hf
  have hxy : x ≠ y := fun h ↦ by
    have := hb₀.1.trans hb₀.2
    rw [h] at this
    exact lt_irrefl _ this
  -- The chain `x, y` of the unbroken trajectories, and its rest points.
  set ch : Fin 2 → M := ![x, y]
  have hxc : ∀ j t, Φ t (ch j) = ch j := fun j t ↦ by
    fin_cases j
    · exact (forall_negGradientFlow_eq_self_iff g hf).2 hx.mem_criticalPoints t
    · exact (forall_negGradientFlow_eq_self_iff g hf).2 hy.mem_criticalPoints t
  have hxne : ∀ s : Fin 1, ch s.castSucc ≠ ch s.succ := fun s ↦ by
    fin_cases s
    exact hxy
  have hcch : ∀ i : lv ⁻¹' Ioo (f (ch (Fin.last 1))) (f (ch 0)), ∀ j, lv i ≠ f (ch j) := by
    intro i j
    fin_cases j
    · exact (hlv i x hx.mem_criticalPoints).symm
    · exact (hlv i y hy.mem_criticalPoints).symm
  have hseg : ∀ s : Fin 1, Φ.unstableSet (ch s.castSucc) ∩ Φ.stableSet (ch s.succ) = U := by
    intro s
    fin_cases s
    rfl
  -- The record through a point of `Wᵘ(x) ∩ Wˢ(y)`.
  set R : M → (lv ⁻¹' Ioo (f y) (f x) → M) := fun p ↦
    Flow.brokenRecordThrough Φ f lv ch fun _ ↦ p
  have hRmem : ∀ p ∈ U, R p ∈ L := fun p hp ↦
    Flow.brokenRecordThrough_mem_brokenTrajectorySpace (hf.continuous (n := 2)) hstrict hxne hxc
      (fun s ↦ by rw [hseg]; exact hp) hcch
  have hRcont : ContinuousOn R U := by
    have h := Flow.continuousOn_brokenRecordThrough (c := lv) (hf.continuous (n := 2)) hstrict
      hxne
    exact h.comp (continuous_pi fun _ ↦ continuous_id).continuousOn
      fun p hp s _ ↦ by fin_cases s; exact hp
  have hPR : ∀ p ∈ S₀, Φ.brokenTrajectoryLevelPoint f x y
      ((lv ⁻¹' Ioo (f y) (f x)).domRestrict lv) (R p) b₀ = p := fun p hp ↦ by
    have h := Flow.brokenTrajectoryLevelPoint_brokenRecordThrough_value_point
      (hf.continuous (n := 2)) hstrict hxne hdense hxc (fun s ↦ by rw [hseg]; exact hp.1) hcch 0
    rwa [show f p = b₀ from hp.2] at h
  -- A broken trajectory whose point on `b₀` lies in `Wᵘ(x) ∩ Wˢ(y)` is the record through it.
  have hRP : ∀ γ' : L, P γ' ∈ U → (γ' : lv ⁻¹' Ioo (f y) (f x) → M) = R (P γ') :=
    fun γ' h ↦ Flow.eq_brokenRecordThrough_of_brokenTrajectoryLevelPoint_mem
      (x := ch) (hf.continuous (n := 2)) hstrict hxne hdense hcch γ'.property
      (b := fun _ ↦ b₀) fun s ↦ by rw [hseg]; exact h
  have hPcont : Continuous P :=
    (continuousOn_brokenTrajectoryLevelPoint_negGradientFlow_level g hf hisol hdense
      b₀).domRestrict
  have hPlev : ∀ γ' : L, f (P γ') = b₀ := fun γ' ↦
    apply_brokenTrajectoryLevelPoint_negGradientFlow g hf γ'.property (Ioo_subset_Icc_self hb₀)
  have hUo : IsOpen U :=
    (isOpen_unstableSet_negGradientFlow_of_manifoldMorseIndex_eq_finrank g hf hx hxind).inter
      (isOpen_stableSet_negGradientFlow_of_manifoldMorseIndex_eq_zero g hf hy hyind)
  have hz₀S : z₀ ∈ S₀ := ⟨hz₀m, by rw [← hz₀]; exact hPlev γ⟩
  -- `φ₀` read in the chart at `z₀` is a local homeomorphism `e` of `S₀` at `z₀`.
  obtain ⟨e, hze, he⟩ := hms.exists_openPartialHomeomorph_comp_extChartAt_level hf hx hy hxy hz₀S
    hφ hker hd
  -- A set `V` of `M` cutting the source of `e` out of `S₀`.
  obtain ⟨V, -, hVe⟩ := isOpen_induced_iff.1 e.open_source
  have hmemS : ∀ γ' : L, P γ' ∈ U → P γ' ∈ S₀ := fun γ' h ↦ ⟨h, hPlev γ'⟩
  have hmeme : ∀ γ' : L, ∀ h : P γ' ∈ U, P γ' ∈ V → (⟨P γ', hmemS γ' h⟩ : S₀) ∈ e.source :=
    fun γ' h hV ↦ by rw [← hVe]; exact hV
  -- The broken trajectories whose point on `b₀` lies in `U ∩ V`.
  set W : Set L := P ⁻¹' (U ∩ V)
  -- A compact neighbourhood `Kp` of `z₀` within `S₀`, inside the source of `e`: the image
  -- under the inverse of `e` of a closed ball in its target.
  obtain ⟨r, -, hball, hKse, hKsn⟩ :=
    e.exists_symm_image_closedBall_subset hze (e.open_source.mem_nhds hze)
  set Ks : Set S₀ := e.symm '' Metric.closedBall (e ⟨z₀, hz₀S⟩) r
  have hKsc : IsCompact Ks :=
    (isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono hball)
  set Kp : Set M := Subtype.val '' Ks
  have hKpS : Kp ⊆ S₀ := Subtype.coe_image_subset _ _
  have hKpV : Kp ⊆ V := by
    rintro _ ⟨p, hp, rfl⟩
    rw [← mem_preimage, hVe]
    exact hKse hp
  obtain ⟨G, hG, hGK⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    (mem_nhds_subtype_iff_nhdsWithin.1 hKsn)
  -- The records through the points of `Kp` form a compact neighbourhood `N ⊆ W` of `γ`.
  set N : Set L := Subtype.val ⁻¹' (R '' Kp) with hNdef
  have hNW : N ⊆ W := by
    rintro γ' ⟨p, hp, hpγ⟩
    have hPγ : P γ' = p := by
      simp only [P]
      rw [← hpγ]
      exact hPR p (hKpS hp)
    rw [mem_preimage, hPγ]
    exact ⟨(hKpS hp).1, hKpV hp⟩
  have hNc : IsCompact N := by
    rw [Subtype.isCompact_iff, hNdef, Subtype.image_preimage_coe,
      inter_eq_self_of_subset_right (by rintro _ ⟨p, hp, rfl⟩; exact hRmem p (hKpS hp).1)]
    exact (hKsc.image continuous_subtypeVal).image_of_continuousOn
      (hRcont.mono fun p hp ↦ (hKpS hp).1)
  have hNγ : N ∈ 𝓝 γ := by
    have hGU : G ∩ U ∈ 𝓝 (P γ) := by
      rw [show P γ = z₀ from hz₀]
      exact inter_mem hG (hUo.mem_nhds hz₀m)
    refine mem_of_superset (hPcont.continuousAt.preimage_mem_nhds hGU) fun γ' hγ' ↦ ?_
    exact ⟨P γ', hGK ⟨hγ'.1, hmemS γ' hγ'.2⟩, (hRP γ' hγ'.2).symm⟩
  -- The reading `Ξ` and the records `Λ` through the inverse of `e`.
  set a := φ₀ (extChartAt 𝓘(ℝ, E) z₀ z₀)
  set Ξ : L → (Fin 0 → ℝ) × EuclideanSpace ℝ (Fin d) :=
    fun γ' ↦ (Fin.elim0, φ₀ (extChartAt 𝓘(ℝ, E) z₀ (P γ')) - a)
  have hΞe : ∀ γ' (hW : γ' ∈ W),
      φ₀ (extChartAt 𝓘(ℝ, E) z₀ (P γ')) = e ⟨P γ', hmemS γ' hW.1⟩ := fun γ' hW ↦
    ((he _ (hmeme γ' hW.1 hW.2)).2).symm
  have hea : e ⟨z₀, hz₀S⟩ = a := (he _ hze).2
  set Λ : (Fin 0 → ℝ) × EuclideanSpace ℝ (Fin d) → L :=
    fun s ↦ ⟨R (e.symm (s.2 + a)), hRmem _ (e.symm (s.2 + a)).property.1⟩
  have hpos : {s : (Fin 0 → ℝ) × EuclideanSpace ℝ (Fin d) | ∀ i, 0 < s.1 i} = univ :=
    eq_univ_of_forall fun _ i ↦ i.elim0
  have hta : e.symm a = ⟨z₀, hz₀S⟩ := by
    rw [← hea, e.left_inv hze]
  have hRz₀ : R z₀ = γ := by
    rw [← hz₀]
    exact (hRP γ (by rw [show P γ = z₀ from hz₀]; exact hz₀m)).symm
  -- Continuity of the reading on `N`, where it is read by `e`.
  have hΞc : ContinuousOn Ξ N := by
    refine continuousOn_const.prodMk (ContinuousOn.sub ?_ continuousOn_const)
    refine ContinuousOn.mono (s := W) (continuousOn_iff_continuous_domRestrict.2 ?_) hNW
    have hG : Continuous fun γ'' : W ↦ e ⟨P γ'', hmemS γ'' γ''.property.1⟩ :=
      e.continuousOn.comp_continuous ((hPcont.comp continuous_subtypeVal).subtype_mk _)
        fun γ'' ↦ hmeme γ'' γ''.property.1 γ''.property.2
    convert hG using 1
    funext γ''
    exact hΞe γ'' γ''.property
  -- Injectivity: the point on `b₀` determines the broken trajectory, and `e` is injective.
  have hΞi : InjOn Ξ N := by
    intro γ₁ h₁ γ₂ h₂ heq
    have h2 : φ₀ (extChartAt 𝓘(ℝ, E) z₀ (P γ₁)) = φ₀ (extChartAt 𝓘(ℝ, E) z₀ (P γ₂)) :=
      sub_left_inj.1 (congrArg Prod.snd heq)
    rw [hΞe γ₁ (hNW h₁), hΞe γ₂ (hNW h₂)] at h2
    have hP12 : P γ₁ = P γ₂ := congrArg Subtype.val
      (e.injOn (hmeme γ₁ (hNW h₁).1 (hNW h₁).2) (hmeme γ₂ (hNW h₂).1 (hNW h₂).2) h2)
    exact Subtype.ext ((hRP γ₁ (hNW h₁).1).trans (hP12 ▸ (hRP γ₂ (hNW h₂).1).symm))
  -- The records `Λ s` tend to `γ`.
  have hΛ : Tendsto Λ (𝓝[{s | ∀ i, 0 < s.1 i}] 0) (𝓝 γ) := by
    rw [hpos, nhdsWithin_univ]
    refine tendsto_subtype_rng.2 ?_
    have h1 : Tendsto (fun s : (Fin 0 → ℝ) × EuclideanSpace ℝ (Fin d) ↦ s.2 + a) (𝓝 0)
        (𝓝 a) :=
      (continuous_snd.add continuous_const).tendsto' 0 a (zero_add a)
    have h2 := (continuous_subtypeVal.continuousAt.comp
      (e.continuousAt_symm (hea ▸ e.map_source hze))).tendsto.comp h1
    have h3 := (hRcont.continuousAt (hUo.mem_nhds hz₀m)).tendsto.comp
      (by simpa [Function.comp_def, hta] using h2)
    rw [hRz₀] at h3
    exact h3
  -- Near `0`, the reading of `Λ s` is `s`.
  have hΞΛ : ∀ᶠ s in 𝓝[{s | ∀ i, 0 < s.1 i}] 0, Ξ (Λ s) = s := by
    rw [hpos, nhdsWithin_univ]
    have ht : {s : (Fin 0 → ℝ) × EuclideanSpace ℝ (Fin d) | s.2 + a ∈ e.target} ∈ 𝓝 0 :=
      (e.open_target.preimage (continuous_snd.add continuous_const)).mem_nhds
        (show (0 : (Fin 0 → ℝ) × EuclideanSpace ℝ (Fin d)).2 + a ∈ e.target by
          rw [Prod.snd_zero, zero_add, ← hea]; exact e.map_source hze)
    filter_upwards [ht] with s hs
    have hPΛ : P (Λ s) = e.symm (s.2 + a) := hPR _ (e.symm (s.2 + a)).property
    refine Prod.ext (funext fun i ↦ i.elim0) ?_
    simp only [Ξ]
    rw [hPΛ, ← (he _ (e.map_target hs)).2, e.right_inv hs, add_sub_cancel_right]
  obtain ⟨O, δ, χ, hOo, hγO, -, hδ, hχ⟩ := exists_homeomorph_cornerBall_of_injOn hNγ hNc hΞc hΞi
    (fun _ _ i ↦ i.elim0) hΛ hΞΛ
  exact ⟨O, δ, χ, hOo, hγO, hδ, fun γ' ↦ hχ γ'⟩

open BoxChainData (Chains)

namespace BrokenTrajectoryChart

variable [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {bs be : Bool} {n k : ℕ}
  {hk : n + 1 = bs.toNat + k + be.toNat} {I : Type*} {lv : I → ℝ} {x y : M}
  {c : Fin (k + 2) → M} {z : Fin (k + 1) → M}

variable (C : BrokenTrajectoryChart g hf bs be hk lv x y c z)

/-- **Injectivity of a reading of the records of the chains.** Let `F` be injective at fixed box
parameters on the points `q` of the cube with box parameters at most `a'` and `q.2 ∈ W`, and let
`B` be a set of such points of the cube. Let `Ξ` send each broken trajectory that is the record
on the levels `lv` of a chain `C.e q`, `q ∈ B`, to `(q.1, F q - F C.q₀)`. Then `Ξ` is injective on
the records of the chains `C.e q`, `q ∈ B`. -/
theorem injOn_of_forall_chainLevelPoints_eq {V : Type*} [AddCommGroup V]
    {F : (Fin k → ℝ) × C.Y × (C.D.B n).unstable → V} {a' : ℝ}
    {W : Set (C.Y × (C.D.B n).unstable)}
    (hFinj : ∀ q q' : ((univ.pi fun _ : Fin k ↦ Icc 0 C.a) ×ˢ (C.S ×ˢ C.K) : Set _),
      (q : (Fin k → ℝ) × C.Y × (C.D.B n).unstable).1 =
          (q' : (Fin k → ℝ) × C.Y × (C.D.B n).unstable).1 →
        (∀ l, (q : (Fin k → ℝ) × C.Y × (C.D.B n).unstable).1 l ≤ a') →
        (q : (Fin k → ℝ) × C.Y × (C.D.B n).unstable).2 ∈ W →
        (q' : (Fin k → ℝ) × C.Y × (C.D.B n).unstable).2 ∈ W → F q = F q' → q = q')
    {B : Set ((univ.pi fun _ : Fin k ↦ Icc 0 C.a) ×ˢ (C.S ×ˢ C.K) : Set _)}
    (hB : ∀ q ∈ B,
      (q : (Fin k → ℝ) × C.Y × (C.D.B n).unstable) ∈ (univ.pi fun _ ↦ Icc 0 a') ×ˢ W)
    {Ξ : (negGradientFlow g hf).brokenTrajectorySpace f lv (cond bs (C.D.c 1) x)
      (cond be (C.D.c (n + 1)) y) → (Fin k → ℝ) × V}
    (hΞ : ∀ q (γ' : (negGradientFlow g hf).brokenTrajectorySpace f lv (cond bs (C.D.c 1) x)
      (cond be (C.D.c (n + 1)) y)),
      (γ' : lv ⁻¹' Ioo (f (cond be (C.D.c (n + 1)) y)) (f (cond bs (C.D.c 1) x)) → M) =
      C.D.chainLevelPoints (C.e q : Chains M (n + 1)) lv (f (cond be (C.D.c (n + 1)) y))
        (f (cond bs (C.D.c 1) x)) →
      Ξ γ' = ((q : (Fin k → ℝ) × C.Y × (C.D.B n).unstable).1, F q - F C.q₀)) :
    InjOn Ξ (Subtype.val ⁻¹' ((fun q ↦ C.D.chainLevelPoints (C.e q : Chains M (n + 1)) lv
      (f (cond be (C.D.c (n + 1)) y)) (f (cond bs (C.D.c 1) x))) '' B)) := by
  rintro γ₁ ⟨q₁, hq₁, hqγ₁⟩ γ₂ ⟨q₂, hq₂, hqγ₂⟩ heq
  rw [hΞ q₁ γ₁ hqγ₁.symm, hΞ q₂ γ₂ hqγ₂.symm, Prod.ext_iff] at heq
  obtain rfl := hFinj q₁ q₂ heq.1 (fun l ↦ ((hB q₁ hq₁).1 l (mem_univ l)).2) (hB q₁ hq₁).2
    (hB q₂ hq₂).2 (sub_left_inj.1 heq.2)
  exact Subtype.ext (hqγ₁.symm.trans hqγ₂)

/-- **Records of the chains inverting a reading near `0`.** Let `σ` be such that, for `p` near
`0` with nonnegative box parameters `p.1`, the point `(p.1, σ p)` lies in the cube and
`F (p.1, σ p) = F (0, w₀) + p.2`, where `w₀` is the second component of `C.q₀`, and `σ p` tends
to `w₀`. Let `Ξ` send each broken trajectory that is the record on the levels `lv` of a chain
`C.e q` to `(q.1, F q - F C.q₀)`, and let `γ` be the record of the broken chain of `C`. Then there
are broken trajectories `Λ p` that tend to `γ` as `p` tends to `0` with positive box parameters,
and `Ξ (Λ p) = p` for such `p` near `0`. -/
theorem exists_tendsto_eventually_eq_of_chainLevelPoints_eq
    (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q)
    {V : Type*} [NormedAddCommGroup V] {F : (Fin k → ℝ) × C.Y × (C.D.B n).unstable → V}
    {σ : (Fin k → ℝ) × V → C.Y × (C.D.B n).unstable}
    (hσ : ∀ᶠ p in 𝓝[univ.pi fun _ ↦ Ici 0] 0 ×ˢ 𝓝 0,
      (p.1, σ p) ∈ (univ.pi fun _ : Fin k ↦ Icc 0 C.a) ×ˢ (C.S ×ˢ C.K) ∧
        F (p.1, σ p) = F (0, (C.q₀ : (Fin k → ℝ) × C.Y × (C.D.B n).unstable).2) + p.2)
    (hσt : Tendsto σ (𝓝[univ.pi fun _ ↦ Ici 0] 0 ×ˢ 𝓝 0)
      (𝓝 (C.q₀ : (Fin k → ℝ) × C.Y × (C.D.B n).unstable).2))
    {Ξ : (negGradientFlow g hf).brokenTrajectorySpace f lv (cond bs (C.D.c 1) x)
      (cond be (C.D.c (n + 1)) y) → (Fin k → ℝ) × V}
    (hΞ : ∀ q (γ' : (negGradientFlow g hf).brokenTrajectorySpace f lv (cond bs (C.D.c 1) x)
      (cond be (C.D.c (n + 1)) y)),
      (γ' : lv ⁻¹' Ioo (f (cond be (C.D.c (n + 1)) y)) (f (cond bs (C.D.c 1) x)) → M) =
      C.D.chainLevelPoints (C.e q : Chains M (n + 1)) lv (f (cond be (C.D.c (n + 1)) y))
        (f (cond bs (C.D.c 1) x)) →
      Ξ γ' = ((q : (Fin k → ℝ) × C.Y × (C.D.B n).unstable).1, F q - F C.q₀))
    (γ : (negGradientFlow g hf).brokenTrajectorySpace f lv (cond bs (C.D.c 1) x)
      (cond be (C.D.c (n + 1)) y))
    (hγ : (γ : lv ⁻¹' Ioo (f (cond be (C.D.c (n + 1)) y)) (f (cond bs (C.D.c 1) x)) → M) =
      C.D.chainLevelPoints (C.P (0, C.ι C.y₀, C.v₀)) lv (f (cond be (C.D.c (n + 1)) y))
        (f (cond bs (C.D.c 1) x))) :
    ∃ Λ : (Fin k → ℝ) × V → (negGradientFlow g hf).brokenTrajectorySpace f lv
        (cond bs (C.D.c 1) x) (cond be (C.D.c (n + 1)) y),
      Tendsto Λ (𝓝[{p | ∀ i, 0 < p.1 i}] 0) (𝓝 γ) ∧
        ∀ᶠ p in 𝓝[{p | ∀ i, 0 < p.1 i}] 0, Ξ (Λ p) = p := by
  have hle : 𝓝[{p : (Fin k → ℝ) × V | ∀ i, 0 < p.1 i}] 0 ≤
      𝓝[univ.pi fun _ ↦ Ici 0] 0 ×ˢ 𝓝 0 := by
    rw [← nhdsWithin_univ (a := (0 : V)), ← nhdsWithin_prod_eq]
    exact nhdsWithin_mono _ fun p hp ↦ ⟨fun i _ ↦ (hp i).le, mem_univ _⟩
  -- The points `(p.1, σ p)` of the cube tend to `C.q₀`.
  have hψ : Tendsto (fun p : (Fin k → ℝ) × V ↦ (p.1, σ p)) (𝓝[{p | ∀ i, 0 < p.1 i}] 0)
      (𝓝 (C.q₀ : (Fin k → ℝ) × C.Y × (C.D.B n).unstable)) := by
    rw [C.coe_q₀_eq_mk_zero_snd]
    exact ((continuous_fst.tendsto' 0 0 rfl).mono_left nhdsWithin_le_nhds).prodMk_nhds
      (hσt.mono_left hle)
  obtain ⟨Λ, hΛmem, hΛt, hΛL⟩ := C.exists_tendsto_chainLevelPoints hisol hψ
    (mem_of_superset (hle hσ) fun _ hp ↦ hp.1)
  rw [← hγ] at hΛt
  refine ⟨fun p ↦ ⟨Λ p, hΛmem p⟩, tendsto_subtype_rng.2 hΛt, ?_⟩
  filter_upwards [hle hσ, hΛL] with p hp hp'
  obtain ⟨hpc, hΛp⟩ := hp'
  rw [hΞ _ _ hΛp, hp.2, ← C.coe_q₀_eq_mk_zero_snd, add_sub_cancel_left]

/-- **The level chart at the data of a broken trajectory chart.** Let `C` be a
`BrokenTrajectoryChart` for a Morse–Smale negative gradient with isolated critical points, with the
Riemannian structure of `g`, at the broken trajectory given by `c` and `z`, with `c 0 = x` and
`c (Fin.last (k + 1)) = y`, and let `xs` and `ye` be the ends `cond bs (C.D.c 1) x` and
`cond be (C.D.c (n + 1)) y` of the chains of `C.e`. Let `b`, `z'`, `φ` be as in
`BrokenTrajectoryChart.exists_injOn_jointLevelCoords`: chart levels `b s` strictly between
`f (c (s + 1))` and `f (c s)` and none of them a critical value, the points `z' s` of the
record through the points `z` on them, and maps `φ s` that are `C¹` at the chart points of the
`z' s`, with derivative there injective on the span of the tangent cone of the stratum, of
dimension `d s`. Let `γ` be the broken trajectory from `xs` to `ye` that the broken chain of `C`
records on the levels `lv`.

Then there are an open neighbourhood `O` of `γ`, `δ > 0`, functions `τ j` on the broken
trajectories, continuous on `O`, that vanish at a point `γ'` of `O` exactly when the point of
`γ'` on the level of `c (j + 1)` is `c (j + 1)`, and a homeomorphism `χ` from `O` onto the corner
ball `TauCeti.cornerBall (Fin k) V δ`, `V = ∀ s, ℝ^(d s)`, that sends `γ'` to the `τ j γ'` and the
differences `φ s (extChartAt (z' s) (γ'(b s))) - φ s (extChartAt (z' s) (z' s))`. The proof takes
for the `τ j` the box parameters of the chains of `C.e`, read on their records
(`BoxChainData.IsBrokenEndChainsChart.exists_cornerCoords`). -/
theorem exists_levelChart (hMS : IsMorseSmaleGradient g f)
    (hg : ‹Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)› = ⟨g.toRiemannianMetric⟩)
    (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q)
    (hc₀ : c 0 = x) (hcl : c (Fin.last (k + 1)) = y) {b : Fin (k + 1) → ℝ}
    (hb : ∀ s, b s ∈ Ioo (f (c s.succ)) (f (c s.castSucc)))
    (hbc : ∀ s, ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, f q ≠ b s)
    {z' : Fin (k + 1) → M}
    (hz' : ∀ s, z' s = (negGradientFlow g hf).brokenTrajectoryLevelPoint f (c 0)
      (c (Fin.last (k + 1)))
      ((lv ⁻¹' Ioo (f (c (Fin.last (k + 1)))) (f (c 0))).domRestrict lv)
      (Flow.brokenRecordThrough (negGradientFlow g hf) f lv c z) (b s))
    {d : Fin (k + 1) → ℕ} {φ : ∀ s, E → EuclideanSpace ℝ (Fin (d s))}
    (hφ : ∀ s, ContDiffAt ℝ 1 (φ s) (extChartAt 𝓘(ℝ, E) (z' s) (z' s)))
    (hker : ∀ s, (fderiv ℝ (φ s) (extChartAt 𝓘(ℝ, E) (z' s) (z' s))).ker ⊓
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet (c s.castSucc) ∩
          (negGradientFlow g hf).stableSet (c s.succ) ∩ f ⁻¹' {b s}) (z' s)) = ⊥)
    (hd : ∀ s, d s + manifoldMorseIndex 𝓘(ℝ, E) f (c s.succ) + 1 =
      manifoldMorseIndex 𝓘(ℝ, E) f (c s.castSucc))
    {xs ye : M} (hxs : cond bs (C.D.c 1) x = xs) (hye : cond be (C.D.c (n + 1)) y = ye)
    (γ : (negGradientFlow g hf).brokenTrajectorySpace f lv xs ye)
    (hγ : (γ : lv ⁻¹' Ioo (f ye) (f xs) → M) =
      C.D.chainLevelPoints (C.P (0, C.ι C.y₀, C.v₀)) lv (f ye) (f xs)) :
    ∃ (O : Set ((negGradientFlow g hf).brokenTrajectorySpace f lv xs ye)) (δ : ℝ)
      (τ : Fin k → (negGradientFlow g hf).brokenTrajectorySpace f lv xs ye → ℝ)
      (χ : O ≃ₜ cornerBall (Fin k) (∀ s, EuclideanSpace ℝ (Fin (d s))) δ),
      IsOpen O ∧ γ ∈ O ∧ 0 < δ ∧ (∀ j, ContinuousOn (τ j) O) ∧
      (∀ j : Fin k, ∀ γ' ∈ O, τ j γ' = 0 ↔
        (negGradientFlow g hf).brokenTrajectoryLevelPoint f xs
          ye
          ((lv ⁻¹' Ioo (f ye) (f xs)).domRestrict lv)
          γ' (f (c j.succ.castSucc)) = c j.succ.castSucc) ∧
      ∀ γ' : O, (χ γ' : (Fin k → ℝ) × ∀ s, EuclideanSpace ℝ (Fin (d s))) =
        (fun j ↦ τ j γ', fun s ↦ φ s (extChartAt 𝓘(ℝ, E) (z' s)
          ((negGradientFlow g hf).brokenTrajectoryLevelPoint f xs
            ye
            ((lv ⁻¹' Ioo (f ye) (f xs)).domRestrict
              lv) (γ' : _) (b s))) - φ s (extChartAt 𝓘(ℝ, E) (z' s) (z' s))) := by
  classical
  subst hxs hye
  have hbI := C.mem_Ioo_cond hc₀ hcl hb
  have hrec := C.isBrokenChainRecord
  -- The point of the record of a chain on a chart level is its point there.
  have hlp := C.brokenTrajectoryLevelPoint_chainLevelPoints_e hbI hbc
  have hz : ∀ s, z' s = C.D.chainLevelPoints (C.e C.q₀ : Chains M (n + 1)) (Sum.elim lv b)
      (f (cond be (C.D.c (n + 1)) y)) (f (cond bs (C.D.c 1) x)) ⟨.inr s, hbI s⟩ := fun s ↦ by
    rw [hz' s, C.brokenTrajectoryLevelPoint_eq_chainLevelPoints_e_q₀ hc₀ hcl hbI hbc s]
  -- Neighbourhoods of the `z' s` on which the readings `φ s` in the charts are continuous.
  set O : Fin (k + 1) → Set M := fun s ↦ (extChartAt 𝓘(ℝ, E) (z' s)).source ∩
    extChartAt 𝓘(ℝ, E) (z' s) ⁻¹' {p | ContDiffAt ℝ 1 (φ s) p}
  have hO : ∀ s, O s ∈ 𝓝 (z' s) := fun s ↦ inter_mem (extChartAt_source_mem_nhds (z' s))
    ((continuousAt_extChartAt (z' s)).preimage_mem_nhds ((hφ s).eventually (by simp)))
  have hOc : ∀ s, ∀ p ∈ O s, ContinuousAt (fun p ↦ φ s (extChartAt 𝓘(ℝ, E) (z' s) p)) p :=
    fun s p hp ↦ (show ContDiffAt ℝ 1 (φ s) _ from hp.2).continuousAt.comp
      (continuousAt_extChartAt' hp.1)
  -- The joint reading `F` of the cube on the chart levels.
  set F : (Fin k → ℝ) × C.Y × (C.D.B n).unstable → ∀ s, EuclideanSpace ℝ (Fin (d s)) :=
    fun q ↦ if hq : q ∈ (univ.pi fun _ : Fin k ↦ Icc 0 C.a) ×ˢ (C.S ×ˢ C.K) then
      fun s ↦ φ s (extChartAt 𝓘(ℝ, E) (z' s)
        (C.D.chainLevelPoints (C.e ⟨q, hq⟩ : Chains M (n + 1)) (Sum.elim lv b)
          (f (cond be (C.D.c (n + 1)) y)) (f (cond bs (C.D.c 1) x)) ⟨.inr s, hbI s⟩))
    else 0
  have hF : ∀ q : ((univ.pi fun _ : Fin k ↦ Icc 0 C.a) ×ˢ (C.S ×ˢ C.K) : Set _),
      F q = fun s ↦ φ s (extChartAt 𝓘(ℝ, E) (z' s)
        (C.D.chainLevelPoints (C.e q : Chains M (n + 1)) (Sum.elim lv b)
          (f (cond be (C.D.c (n + 1)) y)) (f (cond bs (C.D.c 1) x)) ⟨.inr s, hbI s⟩)) :=
    fun q ↦ dite_eq_left_of_eq_true (eq_true q.property)
  obtain ⟨a', ha', ha'a, W, hWS, hWc, hw₀, hW, hFinj, hinj₀, hnhds, hO'⟩ :=
    C.exists_injOn_jointLevelCoords hMS hg hisol hc₀ hcl hb hbc hz' hφ hker hd hF hO
  -- The chains with given box parameters and level coordinates.
  have hlvb : ∀ i : Sum.elim lv b ⁻¹' Ioo (f (cond be (C.D.c (n + 1)) y))
      (f (cond bs (C.D.c 1) x)), ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, f q ≠ Sum.elim lv b i := by
    rintro ⟨i | s, hi⟩ q hq
    · exact hrec.lv_ne ⟨i, hi⟩ q hq
    · exact hbc s q hq
  obtain ⟨σ, hσ, hσt⟩ := C.isBrokenEndChainsChart.exists_levelCoords_eq C.isGluingTower
    C.readsFlow hrec.c_mem_criticalPoints C.e.continuous ha' ha'a hlvb hWc hWS
    (φ := fun u s ↦ φ s (extChartAt 𝓘(ℝ, E) (z' s) (u ⟨.inr s, hbI s⟩)))
    (by
      rintro _ ⟨q, hq, rfl⟩
      refine (continuousAt_pi.2 fun s ↦ ?_).continuousWithinAt
      exact ContinuousAt.comp (g := fun p ↦ φ s (extChartAt 𝓘(ℝ, E) (z' s) p))
        (f := fun u : Sum.elim lv b ⁻¹' Ioo (f (cond be (C.D.c (n + 1)) y))
          (f (cond bs (C.D.c 1) x)) → M ↦ u ⟨.inr s, hbI s⟩) (hOc s _ (hO' q hq s))
        (continuous_apply _).continuousAt)
    (fun q _ ↦ hF q) hw₀ hinj₀ hnhds
  -- The corner coordinates, and the records of the chains as a closed embedding of the cube.
  obtain ⟨N₀, hN₀, -, τ, hτL, hτc, hτI, -, hτiff⟩ := C.exists_cornerCoords hisol
  obtain ⟨-, hsub, -⟩ := C.isClosedEmbedding_chainLevelPoints_and_range_mem_nhdsWithin hisol
  set L := fun q : ((univ.pi fun _ : Fin k ↦ Icc 0 C.a) ×ˢ (C.S ×ˢ C.K) : Set _) ↦
    C.D.chainLevelPoints (C.e q : Chains M (n + 1)) lv (f (cond be (C.D.c (n + 1)) y))
      (f (cond bs (C.D.c 1) x))
  -- A compact neighbourhood `B` of `C.q₀` in the cube, inside `[0, a'] ^ k ×ˢ W`, whose records
  -- lie in `N₀` and form a compact neighbourhood `N` of `γ`.
  obtain ⟨B, hBA, -, -, hBN₀, hBc, hBγ⟩ := C.exists_isCompact_image_chainLevelPoints_mem_nhdsWithin
    hisol (C.preimage_pi_Icc_prod_mem_nhds_q₀ ha' hW) hN₀
  rw [← hγ] at hBγ
  set N : Set ((negGradientFlow g hf).brokenTrajectorySpace f lv (cond bs (C.D.c 1) x)
    (cond be (C.D.c (n + 1)) y)) := Subtype.val ⁻¹' (L '' B) with hNdef
  have hNγ : N ∈ 𝓝 γ := preimage_coe_mem_nhds_subtype.2 hBγ
  have hNc : IsCompact N := by
    rw [Subtype.isCompact_iff, hNdef, Subtype.image_preimage_coe,
      inter_eq_self_of_subset_right ((image_subset_range _ _).trans hsub)]
    exact hBc
  have hNN₀ : ∀ γ' ∈ N, (γ' : lv ⁻¹' Ioo (f (cond be (C.D.c (n + 1)) y))
      (f (cond bs (C.D.c 1) x)) → M) ∈ N₀ := fun _ h ↦ hBN₀ h
  -- The reading `Ξ`.
  set Ξ : (negGradientFlow g hf).brokenTrajectorySpace f lv (cond bs (C.D.c 1) x)
      (cond be (C.D.c (n + 1)) y) → (Fin k → ℝ) × ∀ s, EuclideanSpace ℝ (Fin (d s)) :=
    fun γ' ↦ (fun j ↦ τ j γ', fun s ↦ φ s (extChartAt 𝓘(ℝ, E) (z' s)
      ((negGradientFlow g hf).brokenTrajectoryLevelPoint f (cond bs (C.D.c 1) x)
        (cond be (C.D.c (n + 1)) y)
        ((lv ⁻¹' Ioo (f (cond be (C.D.c (n + 1)) y)) (f (cond bs (C.D.c 1) x))).domRestrict lv)
        (γ' : _) (b s))) - φ s (extChartAt 𝓘(ℝ, E) (z' s) (z' s))) with hΞdef
  have hΞL : ∀ q (γ' : (negGradientFlow g hf).brokenTrajectorySpace f lv (cond bs (C.D.c 1) x)
      (cond be (C.D.c (n + 1)) y)), (γ' : lv ⁻¹' Ioo (f (cond be (C.D.c (n + 1)) y))
      (f (cond bs (C.D.c 1) x)) → M) = L q →
      Ξ γ' = ((q : (Fin k → ℝ) × C.Y × (C.D.B n).unstable).1, F q - F C.q₀) := fun q γ' hγ' ↦ by
    obtain rfl : γ' = ⟨L q, hsub ⟨q, rfl⟩⟩ := Subtype.ext hγ'
    refine Prod.ext (funext fun j ↦ hτL q j) (funext fun s ↦ ?_)
    simp only [hΞdef, Pi.sub_apply, hF]
    rw [← hz, hlp]
  -- `Ξ` is continuous on `N`: the points on the chart levels of its records lie in the `O s`.
  have hΞc : ContinuousOn Ξ N := by
    refine ContinuousOn.prodMk (continuousOn_pi.2 fun j ↦
      (hτc j).comp continuous_subtypeVal.continuousOn hNN₀) ?_
    rintro γ' ⟨q, hq, hqγ⟩
    refine (continuousAt_pi.2 fun s ↦ ContinuousAt.sub ?_ continuousAt_const).continuousWithinAt
    have hP := ((continuousOn_brokenTrajectoryLevelPoint_negGradientFlow_level g hf hisol
      hrec.dense (b s)).domRestrict).continuousAt (x := γ')
    have hmem : (negGradientFlow g hf).brokenTrajectoryLevelPoint f (cond bs (C.D.c 1) x)
        (cond be (C.D.c (n + 1)) y)
        ((lv ⁻¹' Ioo (f (cond be (C.D.c (n + 1)) y)) (f (cond bs (C.D.c 1) x))).domRestrict lv)
        (γ' : _) (b s) ∈ O s := by
      rw [← hqγ, hlp]
      exact hO' q (hBA hq) s
    exact ContinuousAt.comp (g := fun p ↦ φ s (extChartAt 𝓘(ℝ, E) (z' s) p)) (hOc s _ hmem) hP
  -- `Ξ` is injective on `N`, by the injectivity of the joint reading at fixed box parameters.
  have hΞi : InjOn Ξ N := C.injOn_of_forall_chainLevelPoints_eq hFinj (fun _ hq ↦ hBA hq) hΞL
  -- The inverse near `0`: the record of the chain at `(τ, σ (τ, ξ))`.
  obtain ⟨Λ, hΛt, hΞΛ⟩ := C.exists_tendsto_eventually_eq_of_chainLevelPoints_eq hisol
    (hσ.mono fun _ hp ↦ hp.2.2) hσt hΞL γ hγ
  obtain ⟨O', δ, χ, hO'o, hγO', hO'N, hδ, hχ⟩ := exists_homeomorph_cornerBall_of_injOn hNγ hNc hΞc
    hΞi (fun γ' hγ' i ↦ (hτI i _ (hNN₀ γ' hγ')).1) hΛt hΞΛ
  refine ⟨O', δ, fun j γ' ↦ τ j γ', χ, hO'o, hγO', hδ,
    fun j ↦ (hτc j).comp continuous_subtypeVal.continuousOn fun γ' h ↦ hNN₀ γ' (hO'N h),
    fun j γ' hγ' ↦ ?_, hχ⟩
  rw [← C.c_eq j]
  exact hτiff j _ (hNN₀ γ' (hO'N hγ'))

end BrokenTrajectoryChart

/-- **The level chart at a broken trajectory with a box.** Let the negative gradient of a Morse
function `f` for `g` be Morse–Smale, with the Riemannian structure of `g`, and let `γ` be the
broken trajectory from `c 0` to `c (Fin.last (k + 1))` given by critical points `c`, consecutive
ones distinct, and points `z s ∈ Wᵘ(c s) ∩ Wˢ(c (s + 1))`, that is the record
`Flow.brokenRecordThrough` through the `z s` on levels `lv` dense between the values of `f` at the
ends, none of them a critical value. Let there be a box: `0 < k`, `c 0` is not a maximum or
`c (Fin.last (k + 1))` is not a minimum. Let `b s ∈ (f (c (s + 1)), f (c s))` be levels that are not
critical values, `z' s = γ(b s)` the points of `γ` on them, and `φ s : E → ℝ^(d s)` maps that are
`C¹` at `extChartAt (z' s) (z' s)`, with derivative there whose kernel meets the span of
`TauCeti.mtangentConeAt` of the stratum `Wᵘ(c s) ∩ Wˢ(c (s + 1)) ∩ f ⁻¹' {b s}` at `z' s` only in
`0`, where `d s + ind (c (s + 1)) + 1 = ind (c s)`.

Then there are an open neighbourhood `O` of `γ` in the space of broken trajectories, `δ > 0`,
functions `τ j`, `j : Fin k`, continuous on `O`, that vanish at a point `γ'` of `O` exactly when
the point of `γ'` on the level of `c (j + 1)` is `c (j + 1)`, that is when `γ'` breaks there, and
a homeomorphism `χ` from `O` onto the corner ball `TauCeti.cornerBall (Fin k) V δ`,
`V = ∀ s, ℝ^(d s)`, a neighbourhood of `0` in the quadrant `[0, ∞)^k × V`, that sends `γ'` to
the `τ j γ'` and the differences
`φ s (extChartAt (z' s) (γ'(b s))) - φ s (extChartAt (z' s) (z' s))`.
Any choice of the levels `b` and of the maps `φ` gives such a chart. The `τ j` are the box
parameters of a chart of the chains near `γ` that the proof chooses, so they appear
existentially. -/
theorem IsMorseSmaleGradient.exists_levelChart_of_pos
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (hMS : IsMorseSmaleGradient g f) (hmorse : IsMorse 𝓘(ℝ, E) f)
    (hg : ‹Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)› = ⟨g.toRiemannianMetric⟩)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {k : ℕ} {c : Fin (k + 2) → M} {z : Fin (k + 1) → M}
    (hcc : ∀ j : Fin (k + 1), c j.castSucc ≠ c j.succ)
    (hz : ∀ j : Fin (k + 1), z j ∈ (negGradientFlow g hf).unstableSet (c j.castSucc) ∩
      (negGradientFlow g hf).stableSet (c j.succ))
    (hpos : 0 < k ∨ manifoldMorseIndex 𝓘(ℝ, E) f (c 0) < Module.finrank ℝ E ∨
      0 < manifoldMorseIndex 𝓘(ℝ, E) f (c (Fin.last (k + 1))))
    {I : Type*} {lv : I → ℝ}
    (hdense : Ioo (f (c (Fin.last (k + 1)))) (f (c 0)) ⊆ closure (range lv))
    (hlv : ∀ i : lv ⁻¹' Ioo (f (c (Fin.last (k + 1)))) (f (c 0)),
      ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, f q ≠ lv i)
    (γ : (negGradientFlow g hf).brokenTrajectorySpace f lv (c 0) (c (Fin.last (k + 1))))
    (hγ : (γ : lv ⁻¹' Ioo (f (c (Fin.last (k + 1)))) (f (c 0)) → M) =
      Flow.brokenRecordThrough (negGradientFlow g hf) f lv c z)
    {b : Fin (k + 1) → ℝ} (hb : ∀ s, b s ∈ Ioo (f (c s.succ)) (f (c s.castSucc)))
    (hbc : ∀ s, ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, f q ≠ b s)
    {z' : Fin (k + 1) → M}
    (hz' : ∀ s, (negGradientFlow g hf).brokenTrajectoryLevelPoint f (c 0) (c (Fin.last (k + 1)))
      ((lv ⁻¹' Ioo (f (c (Fin.last (k + 1)))) (f (c 0))).domRestrict lv) γ (b s) = z' s)
    {d : Fin (k + 1) → ℕ} {φ : ∀ s, E → EuclideanSpace ℝ (Fin (d s))}
    (hφ : ∀ s, ContDiffAt ℝ 1 (φ s) (extChartAt 𝓘(ℝ, E) (z' s) (z' s)))
    (hker : ∀ s, (fderiv ℝ (φ s) (extChartAt 𝓘(ℝ, E) (z' s) (z' s))).ker ⊓
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet (c s.castSucc) ∩
          (negGradientFlow g hf).stableSet (c s.succ) ∩ f ⁻¹' {b s}) (z' s)) = ⊥)
    (hd : ∀ s, d s + manifoldMorseIndex 𝓘(ℝ, E) f (c s.succ) + 1 =
      manifoldMorseIndex 𝓘(ℝ, E) f (c s.castSucc)) :
    ∃ (O : Set ((negGradientFlow g hf).brokenTrajectorySpace f lv (c 0) (c (Fin.last (k + 1)))))
      (δ : ℝ) (τ : Fin k →
        (negGradientFlow g hf).brokenTrajectorySpace f lv (c 0) (c (Fin.last (k + 1))) → ℝ)
      (χ : O ≃ₜ cornerBall (Fin k) (∀ s, EuclideanSpace ℝ (Fin (d s))) δ),
      IsOpen O ∧ γ ∈ O ∧ 0 < δ ∧ (∀ j, ContinuousOn (τ j) O) ∧
      (∀ j : Fin k, ∀ γ' ∈ O, τ j γ' = 0 ↔
        (negGradientFlow g hf).brokenTrajectoryLevelPoint f (c 0) (c (Fin.last (k + 1)))
          ((lv ⁻¹' Ioo (f (c (Fin.last (k + 1)))) (f (c 0))).domRestrict lv) γ'
          (f (c j.succ.castSucc)) =
          c j.succ.castSucc) ∧
      ∀ γ' : O, (χ γ' : (Fin k → ℝ) × ∀ s, EuclideanSpace ℝ (Fin (d s))) =
        (fun j ↦ τ j γ', fun s ↦ φ s (extChartAt 𝓘(ℝ, E) (z' s)
          ((negGradientFlow g hf).brokenTrajectoryLevelPoint f (c 0) (c (Fin.last (k + 1)))
            ((lv ⁻¹' Ioo (f (c (Fin.last (k + 1)))) (f (c 0))).domRestrict lv) (γ' : _) (b s))) -
          φ s (extChartAt 𝓘(ℝ, E) (z' s) (z' s))) := by
  have hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q,
      y ∈ criticalPoints 𝓘(ℝ, E) f → y = q := fun q _ ↦ hmorse.eventually_eq_of_mem_criticalPoints q
  -- The chart of the chains records by a Boolean flag whether each end starts a box.
  set bs := decide (manifoldMorseIndex 𝓘(ℝ, E) f (c 0) < Module.finrank ℝ E)
  set be := decide (0 < manifoldMorseIndex 𝓘(ℝ, E) f (c (Fin.last (k + 1))))
  have hpos' : 0 < bs.toNat + k + be.toNat := by
    rcases hpos with h | h | h
    · omega
    · simp only [bs, decide_eq_true h, Bool.toNat_true]; omega
    · simp only [be, decide_eq_true h, Bool.toNat_true]; omega
  obtain ⟨n, hk⟩ : ∃ n, n + 1 = bs.toNat + k + be.toNat := ⟨_, Nat.succ_pred_eq_of_pos hpos'⟩
  obtain ⟨C⟩ := hMS.nonempty_brokenTrajectoryChart hmorse hg rfl rfl hcc hz bs be
    decide_eq_true_iff decide_eq_true_iff hk hdense hlv
  have hz'' : ∀ s, z' s = (negGradientFlow g hf).brokenTrajectoryLevelPoint f (c 0)
      (c (Fin.last (k + 1)))
      ((lv ⁻¹' Ioo (f (c (Fin.last (k + 1)))) (f (c 0))).domRestrict lv)
      (Flow.brokenRecordThrough (negGradientFlow g hf) f lv c z) (b s) := fun s ↦ by
    rw [← hz' s, hγ]
  have hγ' := hγ.trans C.chainLevelPoints_eq.symm
  exact C.exists_levelChart hMS hg hisol rfl rfl hb hbc hz'' hφ hker hd C.cond_start C.cond_end γ
    hγ'

/-- **The level chart at a broken trajectory.** Let the negative gradient of a Morse function `f`
for `g` be Morse–Smale, with the Riemannian structure of `g`, and let `γ` be the broken trajectory
from `c 0` to `c (Fin.last (k + 1))` given by critical points `c`, consecutive ones distinct, and
points `z s ∈ Wᵘ(c s) ∩ Wˢ(c (s + 1))`, that is the record `Flow.brokenRecordThrough` through the
`z s` on levels `lv` dense between the values of `f` at the ends, none of those between them a
critical value. Let `b s ∈ (f (c (s + 1)), f (c s))` be levels that are
not critical values, `z' s = γ(b s)` the points of `γ` on them, and `φ s : E → ℝ^(d s)` maps that
are `C¹` at `extChartAt (z' s) (z' s)`, with derivative there whose kernel meets the span of
`TauCeti.mtangentConeAt` of the stratum `Wᵘ(c s) ∩ Wˢ(c (s + 1)) ∩ f ⁻¹' {b s}` at `z' s` only in
`0`, where `d s + ind (c (s + 1)) + 1 = ind (c s)`.

Then there are an open neighbourhood `O` of `γ` in the space of broken trajectories, `δ > 0`,
functions `τ j`, `j : Fin k`, continuous on `O`, that vanish at a point `γ'` of `O` exactly when
the point of `γ'` on the level of `c (j + 1)` is `c (j + 1)`, that is when `γ'` breaks there, and
a homeomorphism `χ` from `O` onto the corner ball `TauCeti.cornerBall (Fin k) V δ`,
`V = ∀ s, ℝ^(d s)`, a neighbourhood of `0` in the quadrant `[0, ∞)^k × V`, that sends `γ'` to
the `τ j γ'` and the differences
`φ s (extChartAt (z' s) (γ'(b s))) - φ s (extChartAt (z' s) (z' s))`.
Any choice of the levels `b` and of the maps `φ` gives such a chart, and the `τ j` appear
existentially. With a box, that is when `0 < k`, `c 0` is not a maximum or
`c (Fin.last (k + 1))` is not a minimum, this is
`IsMorseSmaleGradient.exists_levelChart_of_pos`; without one, `γ` is an unbroken trajectory from a
maximum to a minimum, and this is
`IsMorseSmaleGradient.exists_levelChart_of_manifoldMorseIndex_eq_finrank_of_eq_zero`. -/
theorem IsMorseSmaleGradient.exists_levelChart
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (hMS : IsMorseSmaleGradient g f) (hmorse : IsMorse 𝓘(ℝ, E) f)
    (hg : ‹Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)› = ⟨g.toRiemannianMetric⟩)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {k : ℕ} {c : Fin (k + 2) → M} {z : Fin (k + 1) → M}
    (hcc : ∀ j : Fin (k + 1), c j.castSucc ≠ c j.succ)
    (hz : ∀ j : Fin (k + 1), z j ∈ (negGradientFlow g hf).unstableSet (c j.castSucc) ∩
      (negGradientFlow g hf).stableSet (c j.succ))
    {I : Type*} {lv : I → ℝ}
    (hdense : Ioo (f (c (Fin.last (k + 1)))) (f (c 0)) ⊆ closure (range lv))
    (hlv : ∀ i : lv ⁻¹' Ioo (f (c (Fin.last (k + 1)))) (f (c 0)),
      ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, f q ≠ lv i)
    (γ : (negGradientFlow g hf).brokenTrajectorySpace f lv (c 0) (c (Fin.last (k + 1))))
    (hγ : (γ : lv ⁻¹' Ioo (f (c (Fin.last (k + 1)))) (f (c 0)) → M) =
      Flow.brokenRecordThrough (negGradientFlow g hf) f lv c z)
    {b : Fin (k + 1) → ℝ} (hb : ∀ s, b s ∈ Ioo (f (c s.succ)) (f (c s.castSucc)))
    (hbc : ∀ s, ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, f q ≠ b s)
    {z' : Fin (k + 1) → M}
    (hz' : ∀ s, (negGradientFlow g hf).brokenTrajectoryLevelPoint f (c 0) (c (Fin.last (k + 1)))
      ((lv ⁻¹' Ioo (f (c (Fin.last (k + 1)))) (f (c 0))).domRestrict lv) γ (b s) = z' s)
    {d : Fin (k + 1) → ℕ} {φ : ∀ s, E → EuclideanSpace ℝ (Fin (d s))}
    (hφ : ∀ s, ContDiffAt ℝ 1 (φ s) (extChartAt 𝓘(ℝ, E) (z' s) (z' s)))
    (hker : ∀ s, (fderiv ℝ (φ s) (extChartAt 𝓘(ℝ, E) (z' s) (z' s))).ker ⊓
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet (c s.castSucc) ∩
          (negGradientFlow g hf).stableSet (c s.succ) ∩ f ⁻¹' {b s}) (z' s)) = ⊥)
    (hd : ∀ s, d s + manifoldMorseIndex 𝓘(ℝ, E) f (c s.succ) + 1 =
      manifoldMorseIndex 𝓘(ℝ, E) f (c s.castSucc)) :
    ∃ (O : Set ((negGradientFlow g hf).brokenTrajectorySpace f lv (c 0) (c (Fin.last (k + 1)))))
      (δ : ℝ) (τ : Fin k →
        (negGradientFlow g hf).brokenTrajectorySpace f lv (c 0) (c (Fin.last (k + 1))) → ℝ)
      (χ : O ≃ₜ cornerBall (Fin k) (∀ s, EuclideanSpace ℝ (Fin (d s))) δ),
      IsOpen O ∧ γ ∈ O ∧ 0 < δ ∧ (∀ j, ContinuousOn (τ j) O) ∧
      (∀ j : Fin k, ∀ γ' ∈ O, τ j γ' = 0 ↔
        (negGradientFlow g hf).brokenTrajectoryLevelPoint f (c 0) (c (Fin.last (k + 1)))
          ((lv ⁻¹' Ioo (f (c (Fin.last (k + 1)))) (f (c 0))).domRestrict lv) γ'
          (f (c j.succ.castSucc)) =
          c j.succ.castSucc) ∧
      ∀ γ' : O, (χ γ' : (Fin k → ℝ) × ∀ s, EuclideanSpace ℝ (Fin (d s))) =
        (fun j ↦ τ j γ', fun s ↦ φ s (extChartAt 𝓘(ℝ, E) (z' s)
          ((negGradientFlow g hf).brokenTrajectoryLevelPoint f (c 0) (c (Fin.last (k + 1)))
            ((lv ⁻¹' Ioo (f (c (Fin.last (k + 1)))) (f (c 0))).domRestrict lv) (γ' : _) (b s))) -
          φ s (extChartAt 𝓘(ℝ, E) (z' s) (z' s))) := by
  by_cases hpos : 0 < k ∨ manifoldMorseIndex 𝓘(ℝ, E) f (c 0) < Module.finrank ℝ E ∨
      0 < manifoldMorseIndex 𝓘(ℝ, E) f (c (Fin.last (k + 1)))
  · exact hMS.exists_levelChart_of_pos hmorse hg hf hcc hz hpos hdense hlv γ hγ hb hbc hz' hφ hker
      hd
  -- Without a box, `k = 0`, `c 0` is a maximum and `c 1` a minimum.
  obtain ⟨hk0, hbs0, hbe0⟩ := (not_or.1 hpos).imp_right not_or.1
  obtain rfl := Nat.eq_zero_of_not_pos hk0
  have hcrit := mem_criticalPoints_of_chain g hf hz
  have hxind : manifoldMorseIndex 𝓘(ℝ, E) f (c 0) = Module.finrank ℝ E :=
    manifoldMorseIndex_le_finrank.antisymm (not_lt.1 hbs0)
  have hyind : manifoldMorseIndex 𝓘(ℝ, E) f (c (Fin.last 1)) = 0 := Nat.eq_zero_of_not_pos hbe0
  -- The point `z' 0` lies on the trajectory through `z 0`.
  have hz'm : z' 0 ∈ (negGradientFlow g hf).unstableSet (c 0) ∩
      (negGradientFlow g hf).stableSet (c (Fin.last 1)) := by
    rw [← hz' 0, hγ]
    exact (Flow.brokenTrajectoryLevelPoint_mem_unstableSet_inter_stableSet (hf.continuous (n := 2))
      (fun _ ↦ strictAnti_negGradientFlow g hf)
      (TauCeti.subset_closure_range_domRestrict_preimage isOpen_Ioo hdense) rfl rfl
      (fun j t ↦ (forall_negGradientFlow_eq_self_iff g hf).2 (hcrit j) t) hcc hz
      (Flow.apply_brokenRecordThrough_and_exists (hf.continuous (n := 2))
        (fun _ ↦ strictAnti_negGradientFlow g hf) hz fun i j ↦ (hlv i _ (hcrit j)).symm)
      (j := 0) (hb 0)).1
  obtain ⟨O, δ, χ, hO, hγO, hδ, hχ⟩ :=
    hMS.exists_levelChart_of_manifoldMorseIndex_eq_finrank_of_eq_zero hmorse hf
      (hmorse.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints (hcrit 0))
      (hmorse.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints (hcrit (Fin.last 1)))
      hxind hyind hdense hlv γ (hb 0) (hz' 0) hz'm (hφ 0) (hker 0) (hd 0)
  -- The chart into `ℝ^(d 0)`, read in the product over `Fin 1`.
  set e := Homeomorph.piUnique fun s : Fin 1 ↦ EuclideanSpace ℝ (Fin (d s))
  have hne : ∀ v, ‖e.symm v‖ = ‖v‖ := fun v ↦
    le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun s ↦ by
      rw [Subsingleton.elim s default]; exact le_of_eq (congrArg norm (e.apply_symm_apply v)))
      ((congrArg norm (e.apply_symm_apply v)).symm.le.trans (norm_le_pi_norm (e.symm v) default))
  refine ⟨O, δ, Fin.elim0, χ.trans (((Homeomorph.refl (Fin 0 → ℝ)).prodCongr e.symm).subtype
    fun p ↦ ?_), hO, hγO, hδ, fun j ↦ j.elim0, fun j ↦ j.elim0, fun γ' ↦ ?_⟩
  · simp [cornerBall_def, hne]
  · refine Prod.ext (funext fun j ↦ j.elim0) (funext fun s ↦ ?_)
    obtain rfl := Fin.fin_one_eq_zero s
    rw [Homeomorph.trans_apply, Homeomorph.subtype_apply_coe, Homeomorph.coe_prodCongr,
      Prod.map_snd, hχ γ']
    exact uniqueElim_default (ι := Fin 1) (α := fun s ↦ EuclideanSpace ℝ (Fin (d s))) _

/-! ### The charted space of broken trajectories -/

/-- **A level chart in the quadrant at every broken trajectory.** Let the negative gradient of a
Morse function `f` for `g` be Morse–Smale, with the Riemannian structure of `g`, let `x` and `y`
be points with `n + ind y + 1 = ind x`, and let `lv` be levels dense between `f y` and `f x`, none
of those strictly between `f y` and `f x` a critical value. At every broken trajectory `γ` from `x`
to `y` there is an open partial homeomorphism from the space of broken trajectories to the
quadrant `EuclideanQuadrant n` whose source contains `γ`, such that the depth in `𝓡c n` of the
image of each point of its source, its number of vanishing coordinates, is the number of breaks
of that point. -/
theorem IsMorseSmaleGradient.exists_openPartialHomeomorph_brokenTrajectorySpace
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (hMS : IsMorseSmaleGradient g f) (hmorse : IsMorse 𝓘(ℝ, E) f)
    (hg : ‹Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)› = ⟨g.toRiemannianMetric⟩)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {x y : M} {n : ℕ}
    (hn : n + manifoldMorseIndex 𝓘(ℝ, E) f y + 1 = manifoldMorseIndex 𝓘(ℝ, E) f x)
    {I : Type*} {lv : I → ℝ} (hdense : Ioo (f y) (f x) ⊆ closure (range lv))
    (hlv : ∀ i : lv ⁻¹' Ioo (f y) (f x), ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, f q ≠ lv i)
    (γ : (negGradientFlow g hf).brokenTrajectorySpace f lv x y) :
    ∃ e : OpenPartialHomeomorph ((negGradientFlow g hf).brokenTrajectorySpace f lv x y)
        (EuclideanQuadrant n), γ ∈ e.source ∧ ∀ γ' ∈ e.source,
      (𝓡c n).depthAt ((𝓡c n) (e γ')) =
        negGradientBrokenTrajectoryNumBreaks g hf lv x y (γ' : lv ⁻¹' Ioo (f y) (f x) → M) := by
  -- `γ` is the record through a chain of critical points.
  obtain ⟨k, c, z, rfl, rfl, hcrit, hcc, hz, hγ⟩ :=
    exists_eq_brokenRecordThrough_negGradientFlow g hf hdense hlv γ.property
  -- After the substitution, the casts along `c 0 = x` and `c (Fin.last _) = y` in `hγ` are
  -- along `rfl`; this restates `hγ` without them, in the form that the lemmas below take.
  replace hγ : (γ : _ → M) = Flow.brokenRecordThrough (negGradientFlow g hf) f lv c z := hγ
  have hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q,
      y ∈ criticalPoints 𝓘(ℝ, E) f → y = q := fun q _ ↦ hmorse.eventually_eq_of_mem_criticalPoints q
  have hnd : ∀ j, IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f (c j) := fun j ↦
    hmorse.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints (hcrit j)
  have hanti := Flow.strictAnti_apply_of_chain_of_strictAnti (hf.continuous (n := 2))
    (fun y ↦ strictAnti_negGradientFlow g hf (x := y)) hcc hz
  -- The chart levels: a level of `lv` in each segment.
  have hb : ∀ s : Fin (k + 1), ∃ i : lv ⁻¹' Ioo (f (c (Fin.last (k + 1)))) (f (c 0)),
      lv i ∈ Ioo (f (c s.succ)) (f (c s.castSucc)) := fun s ↦ by
    have hsub := hanti.antitone.Ioo_succ_castSucc_subset s
    obtain ⟨i, hi⟩ := TauCeti.exists_mem_Ioo_of_Ioo_subset_closure_range
      (hanti Fin.castSucc_lt_succ) (hsub.trans hdense)
    exact ⟨⟨i, hsub hi⟩, hi⟩
  choose bi hbi using hb
  set P := (negGradientFlow g hf).brokenTrajectoryLevelPoint f (c 0) (c (Fin.last (k + 1)))
    ((lv ⁻¹' Ioo (f (c (Fin.last (k + 1)))) (f (c 0))).domRestrict lv)
  have hz'm : ∀ s, P γ (lv (bi s)) ∈ (negGradientFlow g hf).unstableSet (c s.castSucc) ∩
      (negGradientFlow g hf).stableSet (c s.succ) ∩ f ⁻¹' {lv (bi s)} := fun s ↦ by
    rw [hγ]
    exact Flow.brokenTrajectoryLevelPoint_mem_unstableSet_inter_stableSet (hf.continuous (n := 2))
      (fun _ ↦ strictAnti_negGradientFlow g hf)
      (TauCeti.subset_closure_range_domRestrict_preimage isOpen_Ioo hdense) rfl rfl
      (fun j t ↦ (forall_negGradientFlow_eq_self_iff g hf).2 (hcrit j) t) hcc hz
      (Flow.apply_brokenRecordThrough_and_exists (hf.continuous (n := 2))
        (fun _ ↦ strictAnti_negGradientFlow g hf) hz fun i j ↦ (hlv i _ (hcrit j)).symm)
      (hbi s)
  -- The maps `φ s`: linear maps injective on the tangent spaces of the strata.
  have hd := fun s : Fin (k + 1) ↦
    hMS.finrank_span_mtangentConeAt_unstableSet_inter_stableSet_level_add_manifoldMorseIndex hf
      (hnd _) (hnd _) (hcc s) (hz'm s)
  choose φ hφ using fun s ↦
    hMS.exists_continuousLinearMap_ker_inf_span_mtangentConeAt_level_eq_bot hf (hnd _) (hnd _)
      (hcc s) (hz'm s) (hd s)
  obtain ⟨O, δ, τ, χ, hO, hγO, -, -, hτ, hχ⟩ :=
    hMS.exists_levelChart hmorse hg hf hcc hz hdense hlv γ hγ hbi (fun s q hq ↦ hlv _ q hq)
      (fun s ↦ rfl) (fun s ↦ (φ s).contDiff.contDiffAt)
      (fun s ↦ by rw [ContinuousLinearMap.fderiv]; exact hφ s) hd
  -- The dimension count.
  have hdim : Nat.card (Fin k) + Module.finrank ℝ (∀ s, EuclideanSpace ℝ (Fin
      (Module.finrank ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet (c s.castSucc) ∩
          (negGradientFlow g hf).stableSet (c s.succ) ∩ f ⁻¹' {lv (bi s)})
            (P γ (lv (bi s)))))))) = n := by
    -- The indices drop by `d s + 1` along the segments, so the sum telescopes.
    have hsum := Fin.sum_add_apply_last (d := fun s ↦ Module.finrank ℝ (Submodule.span ℝ
      (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet (c s.castSucc) ∩
        (negGradientFlow g hf).stableSet (c s.succ) ∩ f ⁻¹' {lv (bi s)}) (P γ (lv (bi s))))) + 1)
      (m := fun j ↦ manifoldMorseIndex 𝓘(ℝ, E) f (c j)) fun s ↦ by rw [← hd s]; ring
    rw [Module.finrank_pi_fintype]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, finrank_euclideanSpace_fin,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hsum ⊢
    omega
  -- The breaks near `γ` are those of the chain that the nearby records pass through.
  obtain ⟨U, hUb, hU, hγU⟩ := eventually_nhds_iff.1 ((eventually_nhds_subtype_iff _ γ _).2
    (hγ ▸ eventually_negGradientBrokenTrajectoryNumBreaks_eq g hf hcrit hcc hz hdense
      (fun i j ↦ (hlv i _ (hcrit j)).symm) hisol))
  have : Nonempty O := ⟨⟨γ, hγO⟩⟩
  have hemb := (isOpenEmbedding_cornerBallToQuadrant hdim δ).comp χ.isOpenEmbedding
  refine ⟨((hemb.toOpenPartialHomeomorph _).liftOpenEmbedding
    hO.isOpenEmbedding_subtypeVal).restrOpen U hU, ⟨⟨⟨γ, hγO⟩, mem_univ _, rfl⟩, hγU⟩, ?_⟩
  rintro _ ⟨⟨γ', -, rfl⟩, hγ'U⟩
  rw [OpenPartialHomeomorph.coe_restrOpen, OpenPartialHomeomorph.liftOpenEmbedding_apply,
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply, Function.comp_apply,
    depthAt_cornerBallToQuadrant, hUb _ hγ'U, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun j ↦ by
    rw [hχ γ', mem_ofPred_eq]; exact hτ j _ γ'.property)

/-- **The spaces of broken trajectories of a Morse–Smale negative gradient are topological
manifolds with corners, whose corner strata are given by the breaks.** Let the negative gradient
of a Morse function `f` for `g` be Morse–Smale, with the Riemannian structure of `g`, let `x` and
`y` be points with `n + ind y + 1 = ind x`, and let `lv` be levels dense between `f y` and `f x`,
none of those strictly between `f y` and `f x` a critical value. Then the space of broken
trajectories from `x` to `y` has a charted space structure modelled on the quadrant
`EuclideanQuadrant n` such that, in every chart of its atlas, the depth in `𝓡c n` of the image of
a point of the source, its number of vanishing coordinates, is the number of breaks of that point.

[Wehrheim2012], Theorem 2.3, gives these spaces a smooth structure of manifolds with corners; this
theorem gives the topological structure only, with the charts but without the smooth
compatibility of their transition maps. -/
theorem IsMorseSmaleGradient.exists_chartedSpace_brokenTrajectorySpace
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (hMS : IsMorseSmaleGradient g f) (hmorse : IsMorse 𝓘(ℝ, E) f)
    (hg : ‹Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)› = ⟨g.toRiemannianMetric⟩)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {x y : M} {n : ℕ}
    (hn : n + manifoldMorseIndex 𝓘(ℝ, E) f y + 1 = manifoldMorseIndex 𝓘(ℝ, E) f x)
    {I : Type*} {lv : I → ℝ} (hdense : Ioo (f y) (f x) ⊆ closure (range lv))
    (hlv : ∀ i : lv ⁻¹' Ioo (f y) (f x), ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, f q ≠ lv i) :
    ∃ C : ChartedSpace (EuclideanQuadrant n)
        ((negGradientFlow g hf).brokenTrajectorySpace f lv x y),
      ∀ e ∈ C.atlas, ∀ γ ∈ e.source, (𝓡c n).depthAt ((𝓡c n) (e γ)) =
        negGradientBrokenTrajectoryNumBreaks g hf lv x y (γ : lv ⁻¹' Ioo (f y) (f x) → M) := by
  choose e he using
    hMS.exists_openPartialHomeomorph_brokenTrajectorySpace hmorse hg hf hn hdense hlv
  refine ⟨chartedSpaceOfOpenParametrizations (fun γ ↦ (e γ).symm) id fun γ ↦ (he γ).1,
    fun e' he' γ hγ ↦ ?_⟩
  obtain ⟨γ₀, rfl⟩ := (mem_atlas_chartedSpaceOfOpenParametrizations_iff _ _ _ e').1 he'
  rw [OpenPartialHomeomorph.symm_symm] at hγ ⊢
  exact (he γ₀).2 γ hγ

/-- **The unbroken trajectories are dense in the space of broken trajectories** of a Morse–Smale
negative gradient, under the hypotheses of
`IsMorseSmaleGradient.exists_chartedSpace_brokenTrajectorySpace`: the closure of the set of
records of unbroken trajectories from `x` to `y` is the whole space of broken trajectories. -/
theorem IsMorseSmaleGradient.closure_trajectorySpace
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (hMS : IsMorseSmaleGradient g f) (hmorse : IsMorse 𝓘(ℝ, E) f)
    (hg : ‹Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)› = ⟨g.toRiemannianMetric⟩)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {x y : M} {n : ℕ}
    (hn : n + manifoldMorseIndex 𝓘(ℝ, E) f y + 1 = manifoldMorseIndex 𝓘(ℝ, E) f x)
    {I : Type*} {lv : I → ℝ} (hdense : Ioo (f y) (f x) ⊆ closure (range lv))
    (hlv : ∀ i : lv ⁻¹' Ioo (f y) (f x), ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, f q ≠ lv i) :
    closure {γ : (negGradientFlow g hf).brokenTrajectorySpace f lv x y |
      (γ : lv ⁻¹' Ioo (f y) (f x) → M) ∈ (negGradientFlow g hf).trajectoryRecords f x y
        ((lv ⁻¹' Ioo (f y) (f x)).domRestrict lv)} = univ := by
  obtain ⟨C, hC⟩ := hMS.exists_chartedSpace_brokenTrajectorySpace hmorse hg hf hn hdense hlv
  let _ := C
  refine eq_univ_of_univ_subset ((ModelWithCorners.dense_interior_of_finiteDimensional
    (I := 𝓡c n) (M := (negGradientFlow g hf).brokenTrajectorySpace f lv x y)).closure_eq ▸
      closure_mono fun γ hγ ↦
        mem_trajectoryRecords_of_negGradientBrokenTrajectoryNumBreaks_eq_zero g hf hdense hlv
          γ.property ?_)
  rw [← hC _ (chart_mem_atlas _ γ) γ (mem_chart_source _ γ), ← Function.comp_apply
    (f := 𝓡c n), ← extChartAt_coe, ← ModelWithCorners.depth_def]
  exact ModelWithCorners.depth_eq_zero_iff.2 hγ

/-- **Near a broken point of a one-dimensional space of broken trajectories, the other points are
unbroken.** Under the hypotheses of `IsMorseSmaleGradient.exists_chartedSpace_brokenTrajectorySpace`
with `ind x = ind y + 2`, if a point `w₀` of the space of broken trajectories from `x` to `y` has a
break, then every other point of that space near `w₀` is the record of an unbroken trajectory from
`x` to `y`. In a chart of `IsMorseSmaleGradient.exists_openPartialHomeomorph_brokenTrajectorySpace`
with values in the half-line `EuclideanQuadrant 1`, the depth of a point is its number of breaks,
so every point with a break is sent to `0`. -/
theorem IsMorseSmaleGradient.eventually_mem_trajectoryRecords_of_manifoldMorseIndex_eq_add_two
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (hMS : IsMorseSmaleGradient g f) (hmorse : IsMorse 𝓘(ℝ, E) f)
    (hg : ‹Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)› = ⟨g.toRiemannianMetric⟩)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {x y : M}
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 2)
    {I : Type*} {lv : I → ℝ} (hdense : Ioo (f y) (f x) ⊆ closure (range lv))
    (hlv : ∀ i : lv ⁻¹' Ioo (f y) (f x), ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, f q ≠ lv i)
    {w₀ : lv ⁻¹' Ioo (f y) (f x) → M}
    (hw₀ : w₀ ∈ (negGradientFlow g hf).brokenTrajectorySpace f lv x y)
    (hbr : (negGradientBrokenTrajectoryBreaks g hf lv x y w₀).Nonempty) :
    ∀ᶠ w in 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f lv x y] w₀, w ≠ w₀ →
      w ∈ (negGradientFlow g hf).trajectoryRecords f x y
        ((lv ⁻¹' Ioo (f y) (f x)).domRestrict lv) := by
  obtain ⟨e, he, hdep⟩ := hMS.exists_openPartialHomeomorph_brokenTrajectorySpace hmorse hg hf
    (n := 1) (by omega) hdense hlv ⟨w₀, hw₀⟩
  have hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ z in 𝓝 q,
      z ∈ criticalPoints 𝓘(ℝ, E) f → z = q := fun q _ ↦ hmorse.eventually_eq_of_mem_criticalPoints q
  -- In the half-line, a point of positive depth is the origin.
  have hzero : ∀ γ ∈ e.source,
      0 < negGradientBrokenTrajectoryNumBreaks g hf lv x y (γ : lv ⁻¹' Ioo (f y) (f x) → M) →
        e γ = 0 := by
    intro γ hγ hpos
    rw [← hdep γ hγ, ModelWithCorners.depthAt_modelWithCornersEuclideanQuadrant (mem_range_self _),
      Nat.card_pos_iff] at hpos
    obtain ⟨⟨i, hi⟩⟩ := hpos.1
    ext j
    rw [Subsingleton.elim j i]
    exact hi
  have hpos₀ := (negGradientBrokenTrajectoryNumBreaks_pos_iff g hf hisol w₀).2 hbr
  refine (eventually_nhds_subtype_iff _ ⟨w₀, hw₀⟩ _).1 ?_
  filter_upwards [e.open_source.mem_nhds he] with γ hγ hne
  refine mem_trajectoryRecords_of_negGradientBrokenTrajectoryNumBreaks_eq_zero g hf hdense hlv
    γ.property (Nat.eq_zero_of_not_pos fun hpos ↦ hne ?_)
  exact congrArg Subtype.val
    (e.injOn hγ he ((hzero γ hγ hpos).trans (hzero _ he hpos₀).symm))

/-- **A point with a break of a one-dimensional space of broken trajectories is broken once.**
Under the hypotheses of `IsMorseSmaleGradient.exists_homeomorph_Ico_brokenTrajectorySpace`, a
broken trajectory `γ` from `x` to `y` with a break has exactly one break: in a chart of
`IsMorseSmaleGradient.exists_openPartialHomeomorph_brokenTrajectorySpace` with values in the
half-line, its number of breaks is the depth of a point of `ℝ¹`, at most `1`. -/
theorem IsMorseSmaleGradient.exists_negGradientBrokenTrajectoryBreaks_eq_singleton
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (hMS : IsMorseSmaleGradient g f) (hmorse : IsMorse 𝓘(ℝ, E) f)
    (hg : ‹Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)› = ⟨g.toRiemannianMetric⟩)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {x y : M}
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 2)
    {I : Type*} {lv : I → ℝ} (hdense : Ioo (f y) (f x) ⊆ closure (range lv))
    (hlv : ∀ i : lv ⁻¹' Ioo (f y) (f x), ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, f q ≠ lv i)
    (γ : (negGradientFlow g hf).brokenTrajectorySpace f lv x y)
    (hbr : (negGradientBrokenTrajectoryBreaks g hf lv x y
      (γ : lv ⁻¹' Ioo (f y) (f x) → M)).Nonempty) :
    ∃ r, negGradientBrokenTrajectoryBreaks g hf lv x y (γ : lv ⁻¹' Ioo (f y) (f x) → M) = {r} := by
  obtain ⟨e, he, hdep⟩ := hMS.exists_openPartialHomeomorph_brokenTrajectorySpace hmorse hg hf
    (n := 1) (by omega) hdense hlv γ
  have hle := (𝓡c 1).depthAt_le_finrank ((𝓡c 1) (e γ))
  rw [hdep γ he, finrank_euclideanSpace_fin, negGradientBrokenTrajectoryNumBreaks_def] at hle
  have hpos := (negGradientBrokenTrajectoryNumBreaks_pos_iff g hf
    (fun q _ ↦ hmorse.eventually_eq_of_mem_criticalPoints q) _).2 hbr
  rw [negGradientBrokenTrajectoryNumBreaks_def] at hpos
  exact Set.ncard_eq_one.1 (by omega)

/-- **The points with a break of a one-dimensional space of broken trajectories, with their
break.** Under the hypotheses of
`IsMorseSmaleGradient.exists_negGradientBrokenTrajectoryBreaks_eq_singleton`, the second
projection is a bijection from the pairs `(r, γ)` with `γ` broken at `r` only onto the broken
trajectories `γ` from `x` to `y` with a break. -/
theorem IsMorseSmaleGradient.bijOn_snd_setOf_negGradientBrokenTrajectoryBreaks_eq_singleton
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (hMS : IsMorseSmaleGradient g f) (hmorse : IsMorse 𝓘(ℝ, E) f)
    (hg : ‹Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)› = ⟨g.toRiemannianMetric⟩)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {x y : M}
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 2)
    {I : Type*} {lv : I → ℝ} (hdense : Ioo (f y) (f x) ⊆ closure (range lv))
    (hlv : ∀ i : lv ⁻¹' Ioo (f y) (f x), ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, f q ≠ lv i) :
    BijOn (Prod.snd : M × (negGradientFlow g hf).brokenTrajectorySpace f lv x y → _)
      {rγ | negGradientBrokenTrajectoryBreaks g hf lv x y
        (rγ.2 : lv ⁻¹' Ioo (f y) (f x) → M) = {rγ.1}}
      {γ | (negGradientBrokenTrajectoryBreaks g hf lv x y
        (γ : lv ⁻¹' Ioo (f y) (f x) → M)).Nonempty} := by
  refine ⟨fun rγ hrγ ↦ ?_, fun rγ hrγ rγ' hrγ' heq ↦ ?_, fun γ hγ ↦ ?_⟩
  · simp only [mem_ofPred_eq] at hrγ ⊢
    rw [hrγ]
    exact singleton_nonempty _
  · simp only [mem_ofPred_eq] at hrγ hrγ'
    rw [heq, hrγ', singleton_eq_singleton_iff] at hrγ
    exact Prod.ext hrγ.symm heq
  · obtain ⟨r, hr⟩ := hMS.exists_negGradientBrokenTrajectoryBreaks_eq_singleton hmorse hg hf hk
      hdense hlv γ hγ
    exact ⟨(r, γ), hr, rfl⟩

end SymplecticGeometry

end
