/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Basic

/-!
# The stable and unstable sets near the factors of a box chart

Let `B` be a box chart at a critical point `c` of `f`
(`SymplecticGeometry.NegGradientBoxChart`), reading its box of radius `r₁` inside its chart. This
file describes the stable and unstable sets of `c` near the open factors of that box: near a point
of the open unstable factor, the unstable set is read on that factor, as soon as the box reads it
there (`NegGradientBoxChart.UnstableSetOnFactor`); if moreover the chart reads the unstable factor
into the unstable set (`NegGradientBoxChart.UnstableFactorInUnstableSet`), the unstable set is,
near such a point, the zero set of the stable coordinate. The same holds for the stable set near
the open stable factor.

These statements were in `SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Basic`, which
has reached the size limit of a file.

## Main declarations

* `SymplecticGeometry.NegGradientBoxChart.eventually_exists_read_zero_eq_of_mem_unstableSet`:
  if the points of a box whose reading lies in the unstable set of `c` are those on the unstable
  factor, then near a point of the open unstable factor, the points of the unstable set are read
  on that factor.
* `SymplecticGeometry.NegGradientBoxChart.eventually_exists_read_zero_eq_of_mem_stableSet`:
  dually, if the points of a box whose reading lies in the stable set of `c` are those on the
  stable factor, then near a point of the open stable factor, the points of the stable set are
  read on that factor.
* `SymplecticGeometry.NegGradientBoxChart.eventually_readStable_eq_zero_iff_mem_unstableSet` and
  `SymplecticGeometry.NegGradientBoxChart.eventually_readUnstable_eq_zero_iff_mem_stableSet`: if
  moreover the points of the unstable, resp. stable, factor of the box lie in the unstable, resp.
  stable, set, then near a point of that open factor, the zeros of the stable, resp. unstable,
  coordinate are the points of the unstable, resp. stable, set.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2 (charts near the critical points).
-/

public section

open Bundle Filter Metric Set Topology TauCeti
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

namespace NegGradientBoxChart

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {c : M} (B : NegGradientBoxChart g hf c)
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- **Near the open unstable factor, the unstable set is read on it.** Let the box chart `B` read
its box of radius `r₁` inside its chart, and let the points of that box whose reading lies in the
unstable set of `c` be those on the unstable factor (`NegGradientBoxChart.UnstableSetOnFactor`).
For `‖y₀‖ < r₁`, every point near the point read from `(0, y₀)` that lies in the unstable set of
`c` is read from a point `(0, y)` with `‖y‖ ≤ r₁`. -/
theorem eventually_exists_read_zero_eq_of_mem_unstableSet {r₁ : ℝ}
    (hread : MapsTo B.addL (closedBall (0 : B.stable) r₁ ×ˢ closedBall (0 : B.unstable) r₁)
      B.q.target)
    (hU : B.UnstableSetOnFactor r₁)
    {y₀ : B.unstable} (hy₀ : ‖y₀‖ < r₁) :
    ∀ᶠ x in 𝓝 (B.read (0, y₀)), x ∈ (negGradientFlow g hf).unstableSet c →
      ∃ y ∈ closedBall (0 : B.unstable) r₁, B.read (0, y) = x := by
  have hr : 0 < r₁ := (norm_nonneg _).trans_lt hy₀
  filter_upwards [B.eventually_mem_source_and_mem
    (B.addL_zero_left_mem_target hread hy₀.le)
    ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball_self hr, mem_ball_zero_iff.2 hy₀⟩)]
    with x ⟨hx, hxb⟩ hxU
  have hxread := B.read_readStable_readUnstable hx
  have hK : (B.readStable x, B.readUnstable x) ∈
      closedBall (0 : B.stable) r₁ ×ˢ closedBall (0 : B.unstable) r₁ :=
    ⟨ball_subset_closedBall hxb.1, ball_subset_closedBall hxb.2⟩
  have h1 : B.readStable x = 0 := hU.fst_eq_zero hK (by rwa [hxread])
  exact ⟨_, hK.2, by rw [← h1, hxread]⟩

/-- **Near a point of the unstable factor, the zeros of the stable coordinate form the unstable
set.** Let the box chart `B` read its box of radius `r₁` inside its chart, let the points of that
box whose reading lies in the unstable set of `c` be those on the unstable factor, and let the
points of the unstable factor of that box lie in the unstable set. Then near `B.read (0, y₀)`,
with `‖y₀‖ < r₁`, a point has stable coordinate `0` exactly when it lies in the unstable set of
`c`. -/
theorem eventually_readStable_eq_zero_iff_mem_unstableSet {r₁ : ℝ}
    (hread : MapsTo B.addL (closedBall (0 : B.stable) r₁ ×ˢ closedBall (0 : B.unstable) r₁)
      B.q.target)
    (hU : B.UnstableSetOnFactor r₁)
    (hU' : B.UnstableFactorInUnstableSet r₁)
    {y₀ : B.unstable} (hy₀ : ‖y₀‖ < r₁) :
    ∀ᶠ w in 𝓝 (B.read (0, y₀)),
      B.readStable w = 0 ↔ w ∈ (negGradientFlow g hf).unstableSet c := by
  have hr : 0 < r₁ := (norm_nonneg _).trans_lt hy₀
  filter_upwards [B.eventually_exists_read_zero_eq_of_mem_unstableSet hread hU hy₀,
    B.eventually_mem_source_and_mem
      (B.addL_zero_left_mem_target hread hy₀.le)
      ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball_self hr, mem_ball_zero_iff.2 hy₀⟩)]
    with w hw ⟨hsrc, hwb⟩
  refine ⟨fun h1 ↦ ?_, fun hu ↦ ?_⟩
  · rw [← B.read_readStable_readUnstable hsrc, h1]
    exact hU'.read_mem (ball_subset_closedBall hwb.2)
  · obtain ⟨y, hy, rfl⟩ := hw hu
    exact B.readStable_read (B.addL_zero_left_mem_target hread (mem_closedBall_zero_iff.1 hy))

/-- **Near the open stable factor, the stable set is read on it.** Let the box chart `B` read its
box of radius `r₁` inside its chart, and let the points of that box whose reading lies in the
stable set of `c` be those on the stable factor (`NegGradientBoxChart.StableSetOnFactor`). For
`‖x₀‖ < r₁`, every point near the point read from `(x₀, 0)` that lies in the stable set of `c` is
read from a point `(x, 0)` with `‖x‖ ≤ r₁`. -/
theorem eventually_exists_read_zero_eq_of_mem_stableSet {r₁ : ℝ}
    (hread : MapsTo B.addL (closedBall (0 : B.stable) r₁ ×ˢ closedBall (0 : B.unstable) r₁)
      B.q.target)
    (hS : B.StableSetOnFactor r₁)
    {x₀ : B.stable} (hx₀ : ‖x₀‖ < r₁) :
    ∀ᶠ p in 𝓝 (B.read (x₀, 0)), p ∈ (negGradientFlow g hf).stableSet c →
      ∃ x ∈ closedBall (0 : B.stable) r₁, B.read (x, 0) = p := by
  have hr : 0 < r₁ := (norm_nonneg _).trans_lt hx₀
  filter_upwards [B.eventually_mem_source_and_mem
    (B.addL_zero_right_mem_target hread hx₀.le)
    ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball_zero_iff.2 hx₀, mem_ball_self hr⟩)]
    with p ⟨hp, hpb⟩ hpS
  have hpread := B.read_readStable_readUnstable hp
  have hK : (B.readStable p, B.readUnstable p) ∈
      closedBall (0 : B.stable) r₁ ×ˢ closedBall (0 : B.unstable) r₁ :=
    ⟨ball_subset_closedBall hpb.1, ball_subset_closedBall hpb.2⟩
  have h2 : B.readUnstable p = 0 := hS.snd_eq_zero hK (by rwa [hpread])
  exact ⟨_, hK.1, by rw [← h2, hpread]⟩

/-- **Near a point of the stable factor, the zeros of the unstable coordinate form the stable
set.** Let the box chart `B` read its box of radius `r₁` inside its chart, let the points of that
box whose reading lies in the stable set of `c` be those on the stable factor, and let the points
of the stable factor of that box lie in the stable set. Then near `B.read (x₀, 0)`, with
`‖x₀‖ < r₁`, a point has unstable coordinate `0` exactly when it lies in the stable set of
`c`. -/
theorem eventually_readUnstable_eq_zero_iff_mem_stableSet {r₁ : ℝ}
    (hread : MapsTo B.addL (closedBall (0 : B.stable) r₁ ×ˢ closedBall (0 : B.unstable) r₁)
      B.q.target)
    (hS : B.StableSetOnFactor r₁)
    (hS' : B.StableFactorInStableSet r₁)
    {x₀ : B.stable} (hx₀ : ‖x₀‖ < r₁) :
    ∀ᶠ w in 𝓝 (B.read (x₀, 0)),
      B.readUnstable w = 0 ↔ w ∈ (negGradientFlow g hf).stableSet c := by
  have hr : 0 < r₁ := (norm_nonneg _).trans_lt hx₀
  filter_upwards [B.eventually_exists_read_zero_eq_of_mem_stableSet hread hS hx₀,
    B.eventually_mem_source_and_mem
      (B.addL_zero_right_mem_target hread hx₀.le)
      ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball_zero_iff.2 hx₀, mem_ball_self hr⟩)]
    with w hw ⟨hsrc, hwb⟩
  refine ⟨fun h2 ↦ ?_, fun hs ↦ ?_⟩
  · rw [← B.read_readStable_readUnstable hsrc, h2]
    exact hS'.read_mem (ball_subset_closedBall hwb.1)
  · obtain ⟨x, hx, rfl⟩ := hw hs
    exact B.readUnstable_read
      (B.addL_zero_right_mem_target hread (mem_closedBall_zero_iff.1 hx))

end NegGradientBoxChart

end SymplecticGeometry

end
