/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Basic
public import TauCeti.Dynamics.Flow.LevelCrossing
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import SymplecticGeometry.Geometry.Manifold.Flow.LevelCrossing

/-!
# Level-crossing times of the negative gradient flow, read in a box chart

Let `φ = SymplecticGeometry.negGradientFlow g hf` be the negative gradient flow of a `C²` function
`f` on a compact manifold, and `a` a value. This file shows that the time
`Flow.levelCrossingTime φ f a` at which an orbit crosses the level `{f = a}` is `C¹` at every
point that is not critical and whose orbit meets the level, and hence that, read in a box chart
`B` at a critical point through `(x, y) ↦ B.q.symm (x + y)` on `B.stable × B.unstable`, it is
Lipschitz on a closed ball around each such point.

These are the crossing times `ℓ±` of the levels `a±` above and below the critical point which
turn the box time of a glued orbit into its transit time between the levels: for an orbit that
meets the level, `Flow.levelCrossingTime_flow` gives `ℓ (φ t x) = ℓ x - t`, so the time from the
level `a⁺` to the level `a⁻` along the orbit of `x` is `t + ℓ⁻ (φ t x) - ℓ⁺ x` for every `t`, and
for an unbroken trajectory it is the transit time of
`SymplecticGeometry.brokenTrajectoryTransitTime_negGradientFlow_eq_ofReal_sub_levelCrossingTime`.

## Main results

* `SymplecticGeometry.contMDiffAt_levelCrossingTime_negGradientFlow`: the crossing time is `C¹`
  at a point that is not critical and whose orbit meets the level.
* `SymplecticGeometry.NegGradientBoxChart.exists_lipschitzOnWith_comp_symm`: a function on `M`
  that is `C¹` at a point of the target of a box chart is Lipschitz near it when read in that
  chart on `B.stable × B.unstable`.
* `SymplecticGeometry.NegGradientBoxChart.exists_lipschitzOnWith_levelCrossingTime`: so is the
  crossing time, at a point that is not critical and whose orbit meets the level.

## Implementation notes

The smoothness is that of `TauCeti.contMDiffAt_levelCrossingTime`
(`Geometry/Manifold/Flow/LevelCrossing.lean`), applied to `f` itself: `f` strictly decreases
along every orbit that is not a rest point, so near a point that is not critical each orbit meets
the level at most once, and `df (-∇f) = -‖∇f‖² ≠ 0` on the level where the orbit crosses it. The
Lipschitz bound is Mathlib's `ContDiffAt.exists_lipschitzOnWith`.

## References

* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 3,
  §1 (transversal sections).
* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 3.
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

/-- **The crossing time of a level by the negative gradient flow is `C¹`** at a point `x` that is
not a critical point of `f` and whose orbit meets the level `{f = a}`. -/
theorem contMDiffAt_levelCrossingTime_negGradientFlow (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {a : ℝ} {x : M} (hxc : x ∉ criticalPoints 𝓘(ℝ, E) f)
    (hx : ∃ t, f (negGradientFlow g hf t x) = a) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 (Flow.levelCrossingTime (negGradientFlow g hf) f a) x := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  have hcomplete := isCompleteVectorField_of_compactSpace (g.contMDiff_neg_mgradient hf)
  have hΦ : flowOf (-mgradient 𝓘(ℝ, E) f) = ⇑(negGradientFlow g hf) := by
    funext t y
    rw [flowOf_apply, negGradientFlow_apply]
  -- Near `x` there is no critical point, and `f` strictly decreases along the orbits of the
  -- points there, so each of their orbits meets the level at most once.
  have huniq : ∀ᶠ y in 𝓝 x, {t | f (negGradientFlow g hf t y) = a}.Subsingleton := by
    filter_upwards [(isClosed_criticalPoints (hf.of_le one_le_two)).isOpen_compl.mem_nhds hxc]
      with y hy
    have hanti := strictAnti_negGradientFlow g hf
      (not_forall.1 (mt (forall_negGradientFlow_eq_self_iff g hf).1 hy))
    exact fun s hs t ht ↦ hanti.injective (hs.trans ht.symm)
  -- The crossing point is on the orbit of `x`, so it is not critical either: a critical point
  -- is a rest point, and flowing back from it would give `x` itself.
  set T := Flow.levelCrossingTime (negGradientFlow g hf) f a x
  have hyc : negGradientFlow g hf T x ∉ criticalPoints 𝓘(ℝ, E) f := fun h ↦ hxc <| by
    have hback := negGradientFlow_eq_self g hf h (-T)
    rw [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply] at hback
    rwa [hback]
  exact contMDiffAt_levelCrossingTime le_rfl (g.contMDiff_neg_mgradient hf) hcomplete hΦ
    huniq hx ((hf.of_le one_le_two) _)
    (mvfderiv_apply_neg_mgradient_lt_zero_iff.2 fun h ↦ hyc (mem_criticalPoints.2
      (mvfderiv_eq_zero_iff.1 h))).ne

namespace NegGradientBoxChart

variable {g} {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {c : M} (B : NegGradientBoxChart g hf c)

/-- **A `C¹` function read in a box chart is locally Lipschitz.** Let `B` be a box chart at `c`
and `x₀ ∈ B.stable × B.unstable` a point whose sum lies in the target of the chart `B.q`. If
`h : M → ℝ` is `C¹` at the point `B.q.symm (x₀.1 + x₀.2)` of `M`, then
`x ↦ h (B.q.symm (x.1 + x.2))` is Lipschitz on a closed ball of positive radius around `x₀`. -/
theorem exists_lipschitzOnWith_comp_symm {x₀ : B.stable × B.unstable}
    (hx₀ : tangentSpaceCastModel 𝓘(ℝ, E) c ((x₀.1 : TangentSpace 𝓘(ℝ, E) c) + x₀.2) ∈
      B.q.target)
    {h : M → ℝ} (hh : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 h
      (B.q.symm (tangentSpaceCastModel 𝓘(ℝ, E) c ((x₀.1 : TangentSpace 𝓘(ℝ, E) c) + x₀.2)))) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∃ K : ℝ≥0, ∃ r > 0, LipschitzOnWith K
      (fun x : B.stable × B.unstable ↦ h (B.q.symm
        (tangentSpaceCastModel 𝓘(ℝ, E) c ((x.1 : TangentSpace 𝓘(ℝ, E) c) + x.2))))
      (closedBall x₀ r) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  -- The point of `E` is a continuous linear function of `x`.
  let L : B.stable × B.unstable →L[ℝ] E :=
    (tangentSpaceCastModel 𝓘(ℝ, E) c).toContinuousLinearMap.comp
      (B.stable.subtypeL.coprod B.unstable.subtypeL)
  have hL (x : B.stable × B.unstable) :
      L x = tangentSpaceCastModel 𝓘(ℝ, E) c ((x.1 : TangentSpace 𝓘(ℝ, E) c) + x.2) := by
    simp [L]
  have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := 2) one_le_two
  have hsymm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 B.q.symm (L x₀) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas B.mem_maximalAtlas).of_le one_le_two).contMDiffAt
      (B.q.open_target.mem_nhds (by rwa [hL]))
  have hh' : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 h (B.q.symm (L x₀)) := by rwa [hL]
  have hcomp : ContDiffAt ℝ 1 (fun x ↦ h (B.q.symm (L x))) x₀ :=
    contMDiffAt_iff_contDiffAt.1 ((hh'.comp (L x₀) hsymm).comp x₀
      (contMDiffAt_iff_contDiffAt.2 L.contDiff.contDiffAt))
  obtain ⟨K, t, ht, hK⟩ := hcomp.exists_lipschitzOnWith
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1 ht
  refine ⟨K, r / 2, half_pos hr, ?_⟩
  simp_rw [← hL]
  exact hK.mono ((closedBall_subset_ball (half_lt_self hr)).trans hrt)

/-- **The crossing time of a level, read in a box chart, is locally Lipschitz.** Let `B` be a box
chart at `c` for the negative gradient flow `φ` of `f`, and `x₀ ∈ B.stable × B.unstable` a point
whose sum lies in the target of the chart `B.q`, such that `B.q.symm (x₀.1 + x₀.2)` is not a
critical point of `f` and its orbit meets the level `{f = a}`. Then
`x ↦ Flow.levelCrossingTime φ f a (B.q.symm (x.1 + x.2))` is Lipschitz on a closed ball of
positive radius around `x₀`. -/
theorem exists_lipschitzOnWith_levelCrossingTime {a : ℝ} {x₀ : B.stable × B.unstable}
    (hx₀ : tangentSpaceCastModel 𝓘(ℝ, E) c ((x₀.1 : TangentSpace 𝓘(ℝ, E) c) + x₀.2) ∈
      B.q.target)
    (hxc : B.q.symm (tangentSpaceCastModel 𝓘(ℝ, E) c ((x₀.1 : TangentSpace 𝓘(ℝ, E) c) + x₀.2)) ∉
      criticalPoints 𝓘(ℝ, E) f)
    (hx : ∃ t, f (negGradientFlow g hf t
      (B.q.symm (tangentSpaceCastModel 𝓘(ℝ, E) c ((x₀.1 : TangentSpace 𝓘(ℝ, E) c) + x₀.2)))) =
        a) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∃ K : ℝ≥0, ∃ r > 0, LipschitzOnWith K
      (fun x : B.stable × B.unstable ↦ Flow.levelCrossingTime (negGradientFlow g hf) f a
        (B.q.symm (tangentSpaceCastModel 𝓘(ℝ, E) c ((x.1 : TangentSpace 𝓘(ℝ, E) c) + x.2))))
      (closedBall x₀ r) :=
  B.exists_lipschitzOnWith_comp_symm hx₀
    (contMDiffAt_levelCrossingTime_negGradientFlow g hf hxc hx)

end NegGradientBoxChart

end SymplecticGeometry

end
