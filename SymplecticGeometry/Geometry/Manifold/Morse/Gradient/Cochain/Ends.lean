/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.BrokenTrajectory.Breaks
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Cochain.Coboundary
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Cochain.TrajectorySign
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.MorseSmale
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.Broken.End.Coordinate
import SymplecticGeometry.Geometry.Manifold.Boundary.EndpointCoordinate
import SymplecticGeometry.Geometry.Manifold.Instances.HalfLine.Charts
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.BrokenTrajectory.Compact
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.BrokenTrajectory.Index
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Corners
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.Coordinates
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Trajectory
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Transversality
import SymplecticGeometry.Topology.Bases
import TauCeti.Data.Set.Card
import TauCeti.Geometry.Manifold.Boundary.EndpointCoordinate
import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Levels
public import TauCeti.Geometry.Manifold.Boundary.OrientingCoordinates

/-!
# The ends of the one-dimensional spaces of broken trajectories

Let the negative gradient of a Morse function `f` for a metric `g` on a compact manifold `M` be
Morse–Smale, and let `x` and `y` be critical points with `ind x = ind y + 2`. The space of broken
trajectories from `x` to `y` is then a compact one-dimensional manifold with boundary, whose
boundary points are the broken trajectories, once broken. This file studies its ends: their local
shape, and, by the oriented count of the ends of such a space, the cancellation of the products of
Weber's signs of the pairs of rigid trajectories through an intermediate critical point, which
gives `δ² = 0` for the Morse coboundary.

## The local shape

The charts of
`SymplecticGeometry.IsMorseSmaleGradient.exists_openPartialHomeomorph_brokenTrajectorySpace`
(`Morse/Gradient/Corners.lean`), with values in the half-line `EuclideanQuadrant 1`, have the
number of breaks of a point as the depth of its image. So a point with a break is sent to `0`, and
a point without a break to a positive number (`EuclideanQuadrant.depthAt_pos_iff_val_eq_zero`).
Read in `EuclideanHalfSpace 1`, which has the same points, these charts give, by the lemmas of
`Instances/HalfLine/Charts.lean`, the two local models that Tau Ceti's
`TauCeti.ncard_setOf_isLocalMax_eq_ncard_setOf_isLocalMin_of_forall_exists_homeomorph_Ico` takes
as hypotheses:

* `IsMorseSmaleGradient.exists_homeomorph_Ico_brokenTrajectorySpace`: a point with a break has a
  neighbourhood `N` with a homeomorphism `[0, ε) ≃ₜ N` sending `0` to it;
* `IsMorseSmaleGradient.exists_homeomorph_isOpen_brokenTrajectorySpace`: a point without a break
  has a neighbourhood homeomorphic to an open subset of `ℝ`.

Together they make the space first countable
(`IsMorseSmaleGradient.firstCountableTopology_brokenTrajectorySpace`).

That theorem also asks for a compact Hausdorff space: the space of broken trajectories is compact
by `SymplecticGeometry.compactSpace_brokenTrajectorySpace_negGradientFlow`, and Hausdorff as a
subspace of the functions into `M`.

## The order near a broken end

At a point `w₀` broken once, at `r`, take levels `b < f r < a`, and write `π w` for the point of
`w` on the level `a` and `κ w` for the real transit time of `w` from `a` to `b`.
`IsMorseSmaleGradient.eventually_ne_imp_eventually_units_mul_toReal_transitTime_lt_iff` shows that
near `w₀` the other points are unbroken, `κ` is continuous there, and the signed `εᵤ εᵥ · κ` orders
the space near each of them as a function increasing along the orientation of the level slice,
read through `π`, does. The proof passes from the statement along sequences of
`IsMorseSmaleGradient.eventually_eventually_units_mul_levelCrossingTime_lt_iff_and_of_tendsto`
(`Orientation/Broken/End/Coordinate.lean`) to neighbourhoods, which are countably generated as
the space is first countable, and identifies `κ` with the time to the level `b` from `π w` at
the unbroken points, by
`levelCrossingTime_brokenTrajectoryLevelPoint_negGradientFlow_eq_toReal_transitTime`. It follows
the private `exists_tendsto_atBot_and_eventually_mul_lt_iff` and the `hnear` step of the
private `exists_coordinate_of_mem_morseBrokenTrajectorySet` of Tau Ceti's
`TauCeti/Geometry/Manifold/Morse/Boundary/SignedDifferential.lean`, with the transit time in place
of the logarithm of a leaving coordinate and the space of broken trajectories in place of the
closure of the pairs of points on two levels.

## A coordinate at a broken end

`IsMorseSmaleGradient.exists_orientingCoordinate_brokenTrajectorySpace` feeds this order, the
half-open chart at `w₀` and the limit `κ → ∞` at `w₀` of
`SymplecticGeometry.tendsto_toReal_brokenTrajectoryTransitTime_negGradientFlow_atTop` into Tau
Ceti's `TauCeti.exists_orientingCoordinate_of_tendsto_atBot`, with `s = -1` and, for its `ε`, the
sign of `εᵤ εᵥ`. The coordinate it gives at `w₀` has a local minimum there when `εᵤ εᵥ < 0` and a
local maximum when `0 < εᵤ εᵥ`. The steps are those of the private
`exists_coordinate_of_mem_morseBrokenTrajectorySet` of the same Tau Ceti file.

## Orienting the space

`IsMorseSmaleGradient.exists_isOrientingCoordinates_brokenTrajectorySpace` orients the space of
broken trajectories by coordinates, given a level `a` above and a level `b` below every critical
value strictly between the ends. The orienting coordinates of the level slice on the level `a`
(`IsMorseSmaleGradient.exists_isOrientingCoordinates`, `Orientation/Coordinates.lean`) are read
on the unbroken points through `π` by Tau Ceti's
`TauCeti.exists_extend_pullback_orientingCoordinates`;
`π` is continuous, the unbroken points are those it sends into the slice, they form an open set,
and `π` is injective on them (`Morse/Gradient/BrokenTrajectory/`). Every other point is broken
exactly once (`IsMorseSmaleGradient.exists_negGradientBrokenTrajectoryBreaks_eq_singleton`), and
there `IsMorseSmaleGradient.exists_orientingCoordinate_brokenTrajectorySpace` gives a coordinate,
with the signs `εᵤ`, `εᵥ` of the two pieces taken to be their Weber signs through
`IsMorseSmaleGradient.weberSign_eq_one_iff` and `IsMorseSmaleGradient.weberSign_eq_neg_one_iff`
(`IsMorseSmaleGradient.exists_orientingCoordinate_weberSign_brokenTrajectorySpace`).
`TauCeti.exists_isOrientingCoordinates_and_eq_of_forall_notMem`
(`Geometry/Manifold/Boundary/EndpointCoordinate.lean`) assembles the two kinds of coordinates and
keeps the pulled-back ones at the unbroken points. So the coordinate at a broken point has a local
minimum when the product of the Weber signs of its pieces is `-1` and a local maximum when it is
`1`. The steps are those of Tau Ceti's
`IsMorseSmale.exists_isOrientingCoordinates_closure_morseTrajectoryPairs`, in the namespace
`TauCeti.IsAdaptedPseudoGradient` and the file
`TauCeti/Geometry/Manifold/Morse/Boundary/SignedDifferential.lean`.

## Counting the ends

A point `x` broken at `r` only has `ind p = ind r + 1 = ind q + 2`, its point on the level `a` in
`W^u(p) ∩ W^s(r)` and its point on the level `b` in `W^u(r) ∩ W^s(q)`
(`IsMorseSmaleGradient.manifoldMorseIndex_eq_add_one_and_brokenTrajectoryLevelPoint_mem`, from
the index drop `IsMorseSmaleGradient.manifoldMorseIndex_lt` along each piece). The product of
Weber's signs of the pieces is then `1` or `-1`, and Tau Ceti's
`TauCeti.IsOrientingCoordinates.isLocalMax_iff_and_isLocalMin_iff_of_forall_exists_homeomorph_Ico`
turns the two implications of
`IsMorseSmaleGradient.exists_isOrientingCoordinates_brokenTrajectorySpace` into equivalences. The
space is compact when `c` is countable, by
`SymplecticGeometry.compactSpace_brokenTrajectorySpace_negGradientFlow`, so
`TauCeti.ncard_setOf_isLocalMax_eq_ncard_setOf_isLocalMin_of_forall_exists_homeomorph_Ico` gives
`IsMorseSmaleGradient.ncard_setOf_weberSign_mul_weberSign_eq_neg_one_eq_ncard_setOf_eq_one`: the
points of product `-1` are as many as those of product `1`. The steps are those of the private
`ncard_sep_brokenTrajectorySign_and_eq_of_levels` and of
`IsMorseSmale.ncard_sep_brokenTrajectorySign_eq_neg_one_eq_ncard_sep_brokenTrajectorySign_eq_one`
of the same Tau Ceti file.

## The broken points as pairs of rigid trajectories

With `a` and `b` as above, the points `x` broken at `r` only are, through their points on the
levels `a` and `b`, the pairs `(u, v)` with `u ∈ W^u(p) ∩ W^s(r) ∩ f ⁻¹' {a}` and
`v ∈ W^u(r) ∩ W^s(q) ∩ f ⁻¹' {b}`
(`IsMorseSmaleGradient.bijOn_brokenTrajectoryLevelPoint_of_breaks_eq_singleton`). Two such points
agree above `f r` and below it, by `brokenTrajectoryLevelPoint_negGradientFlow_eq_of_eq`, and the
record `Flow.brokenRecordThrough` through the chain `p, r, q` and the points `u`, `v` is one
with the given pair. Over all `r` of index `ind q + 1`
(`IsMorseSmaleGradient.bijOn_break_brokenTrajectoryLevelPoint`), and with each point with a break
paired with its single break
(`IsMorseSmaleGradient.bijOn_snd_setOf_negGradientBrokenTrajectoryBreaks_eq_singleton`), this
identifies the points with a break of the space with the triples `(r, u, v)`, as Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.image_levelPoint_morseBrokenTrajectorySet` and
`TauCeti.IsAdaptedPseudoGradient.injOn_levelPoint_morseBrokenTrajectorySet`
(`TauCeti/Geometry/Manifold/Morse/Boundary/Compactification.lean`) do for the broken pairs of the
closure of the pairs of points on two levels.

## The cancellation of Weber's signs

`IsMorseSmaleGradient.sum_weberSign_mul_weberSign_eq_zero` sums the product of Weber's signs over
the critical points `q` of the middle index and the points `u`, `v` of the middle-level slices
(`negGradientTrajectorySlice`, `Cochain/Coboundary.lean`) of the trajectories `p → q` and `q → r`,
and finds zero. The slices are moved to the levels `a` and `b` by
`finsum_mem_negGradientTrajectorySlice_eq_of_level`, the pairs become the points with a break as
above, and the sum becomes the number of those of product `1` minus the number of those of product
`-1` (Tau Ceti's `Set.finsum_mem_eq_ncard_sub_ncard`), which the oriented count makes zero. The
steps are those of Tau Ceti's `IsMorseSmale.finsum_mem_brokenTrajectorySign_eq_zero`.

## References

* [J. Weber, *The Morse–Witten complex via dynamical systems*][Weber2006], Proposition 4.4.
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], Theorem 2.3.
-/

public section

open Filter Set Topology TauCeti
open scoped ContDiff Manifold ENNReal

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

/-- At a point `γ` of a one-dimensional space of broken trajectories, a chart with values in the
half-line `EuclideanHalfSpace 1` whose source contains `γ` and that sends `γ` to a point of
coordinate `0` exactly when `γ` has a break. -/
private theorem IsMorseSmaleGradient.exists_openPartialHomeomorph_halfLine_brokenTrajectorySpace
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (hMS : IsMorseSmaleGradient g f) (hmorse : IsMorse 𝓘(ℝ, E) f)
    (hg : ‹Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)› = ⟨g.toRiemannianMetric⟩)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {x y : M}
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 2)
    {I : Type*} {lv : I → ℝ} (hdense : Ioo (f y) (f x) ⊆ closure (range lv))
    (hlv : ∀ i : lv ⁻¹' Ioo (f y) (f x), ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, f q ≠ lv i)
    (γ : (negGradientFlow g hf).brokenTrajectorySpace f lv x y) :
    ∃ e : OpenPartialHomeomorph ((negGradientFlow g hf).brokenTrajectorySpace f lv x y)
        (EuclideanHalfSpace 1), γ ∈ e.source ∧
      ((e γ).val 0 = 0 ↔
        (negGradientBrokenTrajectoryBreaks g hf lv x y
          (γ : lv ⁻¹' Ioo (f y) (f x) → M)).Nonempty) := by
  obtain ⟨e, he, hdep⟩ := hMS.exists_openPartialHomeomorph_brokenTrajectorySpace hmorse hg hf
    (n := 1) (by omega) hdense hlv γ
  -- `EuclideanQuadrant 1` and `EuclideanHalfSpace 1` are the same subset of `ℝ¹`.
  refine ⟨e.transHomeomorph ((Homeomorph.refl _).subtype fun _ ↦ by simp [Fin.forall_fin_one]),
    he, ?_⟩
  rw [OpenPartialHomeomorph.transHomeomorph_apply, Function.comp_apply,
    Homeomorph.subtype_apply_coe, Homeomorph.refl_apply, id_eq,
    ← EuclideanQuadrant.depthAt_pos_iff_val_eq_zero, hdep γ he]
  exact negGradientBrokenTrajectoryNumBreaks_pos_iff g hf
    (fun q _ ↦ hmorse.eventually_eq_of_mem_criticalPoints q) _

/-- **The points with a break of a one-dimensional space of broken trajectories are ends.** Let the
negative gradient of a Morse function `f` for `g` be Morse–Smale, with the Riemannian structure of
`g`, let `x` and `y` be points with `ind x = ind y + 2`, and let `lv` be levels dense between
`f y` and `f x`, none of those strictly between `f y` and `f x` a critical value. Then every broken
trajectory `γ` from `x` to `y` with a break has a neighbourhood `N` in the space of broken
trajectories with a homeomorphism `[0, ε) ≃ₜ N`, for some `ε > 0`, that sends `0` to `γ`. -/
theorem IsMorseSmaleGradient.exists_homeomorph_Ico_brokenTrajectorySpace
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
    ∃ N ∈ 𝓝 γ, ∃ (ε : ℝ) (hε : 0 < ε) (e : Ico (0 : ℝ) ε ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hε⟩ : (negGradientFlow g hf).brokenTrajectorySpace f lv x y) = γ := by
  obtain ⟨e, he, hiff⟩ :=
    hMS.exists_openPartialHomeomorph_halfLine_brokenTrajectorySpace hmorse hg hf hk hdense hlv γ
  exact e.exists_homeomorph_Ico_of_val_zero_eq_zero he (hiff.2 hbr)

/-- **The points without a break of a one-dimensional space of broken trajectories are interior
points.** Under the hypotheses of
`IsMorseSmaleGradient.exists_homeomorph_Ico_brokenTrajectorySpace`,
every broken trajectory from `x` to `y` without a break has a neighbourhood in the space of broken
trajectories homeomorphic to an open subset of `ℝ`. -/
theorem IsMorseSmaleGradient.exists_homeomorph_isOpen_brokenTrajectorySpace
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (hMS : IsMorseSmaleGradient g f) (hmorse : IsMorse 𝓘(ℝ, E) f)
    (hg : ‹Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)› = ⟨g.toRiemannianMetric⟩)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {x y : M}
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 2)
    {I : Type*} {lv : I → ℝ} (hdense : Ioo (f y) (f x) ⊆ closure (range lv))
    (hlv : ∀ i : lv ⁻¹' Ioo (f y) (f x), ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, f q ≠ lv i)
    (γ : (negGradientFlow g hf).brokenTrajectorySpace f lv x y)
    (hbr : ¬(negGradientBrokenTrajectoryBreaks g hf lv x y
      (γ : lv ⁻¹' Ioo (f y) (f x) → M)).Nonempty) :
    ∃ N ∈ 𝓝 γ, ∃ V : Set ℝ, IsOpen V ∧ Nonempty (V ≃ₜ N) := by
  obtain ⟨e, he, hiff⟩ :=
    hMS.exists_openPartialHomeomorph_halfLine_brokenTrajectorySpace hmorse hg hf hk hdense hlv γ
  exact e.exists_homeomorph_isOpen_of_val_zero_pos he
    (lt_of_le_of_ne (e γ).property (Ne.symm (mt hiff.1 hbr)))

/-- **A one-dimensional space of broken trajectories is first countable.** Under the hypotheses of
`IsMorseSmaleGradient.exists_homeomorph_Ico_brokenTrajectorySpace`, the space of broken
trajectories from `x` to `y` is first countable: each of its points has a neighbourhood
homeomorphic to a half-open interval `[0, ε)` or to an open subset of `ℝ`. -/
theorem IsMorseSmaleGradient.firstCountableTopology_brokenTrajectorySpace
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (hMS : IsMorseSmaleGradient g f) (hmorse : IsMorse 𝓘(ℝ, E) f)
    (hg : ‹Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)› = ⟨g.toRiemannianMetric⟩)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {x y : M}
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 2)
    {I : Type*} {lv : I → ℝ} (hdense : Ioo (f y) (f x) ⊆ closure (range lv))
    (hlv : ∀ i : lv ⁻¹' Ioo (f y) (f x), ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, f q ≠ lv i) :
    FirstCountableTopology ((negGradientFlow g hf).brokenTrajectorySpace f lv x y) := by
  refine FirstCountableTopology.of_forall_exists_mem_nhds fun γ ↦ ?_
  by_cases hbr : (negGradientBrokenTrajectoryBreaks g hf lv x y
      (γ : lv ⁻¹' Ioo (f y) (f x) → M)).Nonempty
  · obtain ⟨N, hN, ε, hε, e, -⟩ :=
      hMS.exists_homeomorph_Ico_brokenTrajectorySpace hmorse hg hf hk hdense hlv γ hbr
    exact ⟨N, hN, e.symm.isInducing.firstCountableTopology⟩
  · obtain ⟨N, hN, V, -, ⟨e⟩⟩ :=
      hMS.exists_homeomorph_isOpen_brokenTrajectorySpace hmorse hg hf hk hdense hlv γ hbr
    exact ⟨N, hN, e.symm.isInducing.firstCountableTopology⟩

/-- **Near a once-broken trajectory, the transit time orders the unbroken trajectories as the
orientation does.** Let the negative gradient of a Morse function `f` of class `C³` for `g` be
Morse–Smale, with the Riemannian structure of `g`, let `p`, `q` be critical points with
`ind p = ind q + 2`, and `c` levels dense in `(f q, f p)`, no critical value of `f` in that
interval being one of them. Let `w₀` be a point of the space `Y` of broken trajectories
from `p` to `q` broken once, at `r`, let `b < f r < a` be levels strictly between `f q` and
`f p`, and `εᵤ`, `εᵥ` the signs of the two pieces of `w₀` as in
`IsMorseSmaleGradient.eventually_mvfderiv_units_mul_exp_neg_levelCrossingTime_lt_zero_of_tendsto`.
For `w ∈ Y` write `π w` for its point on the level `a` and `κ w` for the real transit time of `w`
from the level `a` to the level `b`. Let `G : M → M → ℝ` be such that at each point `z` of
`S = W^u(p) ∩ W^s(q) ∩ f ⁻¹' {a}`, `G z` is differentiable at `z` with positive derivative along
each vector spanning the tangent line of `S` at `z` whose orientation is
`unstableSetInterStableSetLevelOrientation` of `p`, `q`.

Then every `w ∈ Y` near `w₀` other than `w₀` is unbroken, `κ` is continuous at `w`, and for `w'`
near `w` in `Y`, `εᵤ εᵥ · κ` compares `w'` with `w` as `G (π w) ∘ π` does, on both sides. This is
the hypothesis `hnear` of `TauCeti.exists_orientingCoordinate_of_tendsto_atBot` at `w₀`, with
`ref z w = G (π z) (π w)` and, for its `ε = ±1`, the sign of the unit `εᵤ εᵥ`: the comparisons
are unchanged when `εᵤ εᵥ` is replaced by its sign. -/
theorem IsMorseSmaleGradient.eventually_ne_imp_eventually_units_mul_toReal_transitTime_lt_iff
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (h : IsMorseSmaleGradient g f) (hmorse : IsMorse 𝓘(ℝ, E) f)
    (hg : ‹Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)› = ⟨g.toRiemannianMetric⟩)
    {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} (hf₃ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 3 f) {p r q : M} {a b : ℝ}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hr : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f r)
    (hq : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f q)
    (op : Orientation ℝ (unstableTangent g hf p) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    (or : Orientation ℝ (unstableTangent g hf r) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f r)))
    (oq : Orientation ℝ (unstableTangent g hf q) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 2)
    {ι : Type*} {c : ι → ℝ} (hdense : Ioo (f q) (f p) ⊆ closure (range c))
    (hc : ∀ i : c ⁻¹' Ioo (f q) (f p), ∀ s ∈ criticalPoints 𝓘(ℝ, E) f, f s ≠ c i)
    (w₀ : (negGradientFlow g hf).brokenTrajectorySpace f c p q)
    (hr₀ : (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
      ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w₀ (f r) = r)
    (honce : ∀ s ∈ criticalPoints 𝓘(ℝ, E) f, (negGradientFlow g hf).brokenTrajectoryLevelPoint
      f p q ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w₀ (f s) = s →
        f s ∈ Ioo (f q) (f p) → s = r)
    (ha : a ∈ Ioo (f r) (f p)) (hb : b ∈ Ioo (f q) (f r)) {εu εv : ℝˣ}
    (hεu : ∀ (hk₁ : manifoldMorseIndex 𝓘(ℝ, E) f p = 0 + 1 + manifoldMorseIndex 𝓘(ℝ, E) f r)
      (hy₀ : (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
          ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w₀ a ∈
        (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet r ∩
          f ⁻¹' {f ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
            ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w₀ a)}),
      h.unstableSetInterStableSetLevelOrientation hf hp hr op or hk₁ hy₀ =
        εu • positiveOrientation)
    (hεv : ∀ (hk₂ : manifoldMorseIndex 𝓘(ℝ, E) f r = 0 + 1 + manifoldMorseIndex 𝓘(ℝ, E) f q)
      (hz₀ : (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
          ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w₀ b ∈
        (negGradientFlow g hf).unstableSet r ∩ (negGradientFlow g hf).stableSet q ∩
          f ⁻¹' {f ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
            ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w₀ b)}),
      h.unstableSetInterStableSetLevelOrientation hf hr hq or oq hk₂ hz₀ =
        εv • positiveOrientation)
    {G : M → M → ℝ}
    (hG : ∀ (z : M) (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩
        (negGradientFlow g hf).stableSet q ∩ f ⁻¹' {a}),
      MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (G z) z ∧
      ∀ b' : Module.Basis (Fin 1) ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
          ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
            f ⁻¹' {a}) z)),
        b'.orientation = h.unstableSetInterStableSetLevelOrientation hf hp hq op oq (k := 1)
          (by omega) hz →
        0 < mvfderiv 𝓘(ℝ, E) (G z) z (b' 0).val) :
    ∀ᶠ w in 𝓝 w₀, w ≠ w₀ →
      (w : c ⁻¹' Ioo (f q) (f p) → M) ∈ (negGradientFlow g hf).trajectoryRecords f p q
        ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) ∧
      ContinuousAt (fun w' : (negGradientFlow g hf).brokenTrajectorySpace f c p q ↦
        ((negGradientFlow g hf).brokenTrajectoryTransitTime f p q
          ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w' a b).toReal) w ∧
      ∀ᶠ w' : (negGradientFlow g hf).brokenTrajectorySpace f c p q in 𝓝 w,
        (((εu * εv : ℝˣ) : ℝ) * ((negGradientFlow g hf).brokenTrajectoryTransitTime f p q
              ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w a b).toReal <
            ((εu * εv : ℝˣ) : ℝ) * ((negGradientFlow g hf).brokenTrajectoryTransitTime f p q
              ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w' a b).toReal ↔
          G ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
              ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w a)
              ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
                ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w a) <
            G ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
              ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w a)
              ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
                ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w' a)) ∧
        (((εu * εv : ℝˣ) : ℝ) * ((negGradientFlow g hf).brokenTrajectoryTransitTime f p q
              ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w' a b).toReal <
            ((εu * εv : ℝˣ) : ℝ) * ((negGradientFlow g hf).brokenTrajectoryTransitTime f p q
              ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w a b).toReal ↔
          G ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
              ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w a)
              ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
                ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w' a) <
            G ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
              ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w a)
              ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
                ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w a)) := by
  -- The unbroken points of `Y`, the point `π` on the level `a` and the transit time `T`.
  set U : Set ((negGradientFlow g hf).brokenTrajectorySpace f c p q) :=
    (↑) ⁻¹' (negGradientFlow g hf).trajectoryRecords f p q
      ((c ⁻¹' Ioo (f q) (f p)).domRestrict c)
  set π : (negGradientFlow g hf).brokenTrajectorySpace f c p q → M := fun w ↦
    (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
      ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w a with hπ
  set T : (negGradientFlow g hf).brokenTrajectorySpace f c p q → ℝ≥0∞ := fun w ↦
    (negGradientFlow g hf).brokenTrajectoryTransitTime f p q
      ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w a b with hT
  have hisol : ∀ s ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ z in 𝓝 s,
      z ∈ criticalPoints 𝓘(ℝ, E) f → z = s := fun s _ ↦ hmorse.eventually_eq_of_mem_criticalPoints s
  have hpr : r ≠ p := fun h ↦ (ha.1.trans ha.2).ne (by rw [h])
  have hrq : r ≠ q := fun h ↦ (hb.1.trans hb.2).ne' (by rw [h])
  have ha' : a ∈ Ioo (f q) (f p) := ⟨hb.1.trans (hb.2.trans ha.1), ha.2⟩
  have hb' : b ∈ Ioo (f q) (f p) := ⟨hb.1, hb.2.trans (ha.1.trans ha.2)⟩
  have hba : b < a := hb.2.trans ha.1
  have hbr : (negGradientBrokenTrajectoryBreaks g hf c p q
      (w₀ : c ⁻¹' Ioo (f q) (f p) → M)).Nonempty :=
    ⟨r, (mem_negGradientBrokenTrajectoryBreaks g hf).2 ⟨hr.mem_criticalPoints, hpr, hrq, hr₀⟩⟩
  -- The unbroken points form an open set of `Y`, on which `π` lands in `S` and `T` is finite.
  have hRo : IsOpen U :=
    isOpen_preimage_val_trajectoryRecords_negGradientFlow g hf hisol hdense hc
  have hπc : Continuous π := continuousOn_iff_continuous_domRestrict.1
    (continuousOn_brokenTrajectoryLevelPoint_negGradientFlow_level g hf hisol hdense a)
  have hTc : Continuous T := continuousOn_iff_continuous_domRestrict.1
    (continuousOn_brokenTrajectoryTransitTime_negGradientFlow g hf hisol hdense
      (Ioo_subset_Icc_self ha') hba)
  have hTtop (w : (negGradientFlow g hf).brokenTrajectorySpace f c p q) (hw : w ∈ U) : T w ≠ ⊤ :=
    brokenTrajectoryTransitTime_negGradientFlow_ne_top_of_mem_trajectoryRecords g hf hdense hw ha'
      hb' hba
  have hπS (w : (negGradientFlow g hf).brokenTrajectorySpace f c p q) (hw : w ∈ U) :
      π w ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
        f ⁻¹' {a} :=
    (brokenTrajectoryLevelPoint_negGradientFlow_mem_iff_mem_trajectoryRecords g hf hdense
      w.property ha').2 hw
  -- At an unbroken point, the transit time is the time from `π w` to the level `b`.
  have hTt (w : (negGradientFlow g hf).brokenTrajectorySpace f c p q) (hw : w ∈ U) :
      (T w).toReal = Flow.levelCrossingTime (negGradientFlow g hf) f b (π w) :=
    (levelCrossingTime_brokenTrajectoryLevelPoint_negGradientFlow_eq_toReal_transitTime g hf
      hdense hw ha' hb' hba).symm
  -- Near `w₀`, the other points of `Y` are unbroken.
  have hnear : ∀ᶠ w in 𝓝[≠] w₀, w ∈ U := by
    have h₀ := h.eventually_mem_trajectoryRecords_of_manifoldMorseIndex_eq_add_two hmorse hg hf
      hk hdense hc w₀.property hbr
    rw [← map_nhds_subtypeVal] at h₀
    have h₁ : ∀ᶠ w : (negGradientFlow g hf).brokenTrajectorySpace f c p q in 𝓝 w₀,
        (w : c ⁻¹' Ioo (f q) (f p) → M) ≠ w₀ → w ∈ U :=
      eventually_map.1 h₀
    filter_upwards [nhdsWithin_le_nhds h₁, self_mem_nhdsWithin] with w hw hne
    exact hw (Subtype.coe_ne_coe.2 hne)
  have := h.firstCountableTopology_brokenTrajectorySpace hmorse hg hf hk hdense hc
  simp only [← mem_compl_singleton_iff]
  rw [← eventually_nhdsWithin_iff, eventually_iff_seq_eventually]
  intro u hu
  have hR : ∀ᶠ n in atTop, u n ∈ U := hu.eventually hnear
  have hu' : Tendsto (fun n ↦ (u n : c ⁻¹' Ioo (f q) (f p) → M)) atTop (𝓝 w₀) :=
    (continuous_subtypeVal.tendsto _).comp (hu.mono_right nhdsWithin_le_nhds)
  filter_upwards [h.eventually_eventually_units_mul_levelCrossingTime_lt_iff_and_of_tendsto hf₃ hp
    hr hq op or oq hk hisol hdense w₀.property hr₀ honce ha hb hu' hR hεu hεv hG, hR]
    with n hn hRn
  refine ⟨hRn, (ENNReal.continuousAt_toReal (hTtop _ hRn)).comp hTc.continuousAt, ?_⟩
  -- Near `u n`, the points of `Y` are unbroken, and `π` sends them near `π (u n)` in `S`.
  have hπt : Tendsto π (𝓝 (u n)) (𝓝[(negGradientFlow g hf).unstableSet p ∩
      (negGradientFlow g hf).stableSet q ∩ f ⁻¹' {a}] (π (u n))) :=
    tendsto_nhdsWithin_iff.2 ⟨hπc.continuousAt,
      Filter.mem_of_superset (hRo.mem_nhds hRn) fun w hw ↦ hπS w hw⟩
  filter_upwards [hπt.eventually hn.2, hRo.mem_nhds hRn] with w hw hRw
  have hTn := hTt _ hRn
  have hTw := hTt w hRw
  simp only [hT, hπ] at hTn hTw
  rw [hTn, hTw]
  exact hw

/-- **A coordinate at a once-broken trajectory of a one-dimensional space of broken
trajectories.** Under the hypotheses of
`IsMorseSmaleGradient.eventually_ne_imp_eventually_units_mul_toReal_transitTime_lt_iff`, with
`π w` the point of `w ∈ Y` on the level `a`, let moreover each unbroken `z ∈ Y` have an open
neighbourhood `Uref z` on which `w ↦ G (π z) (π w)` is continuous and injective. Then there are an
open `V ∋ w₀` and `ψ : Y → ℝ`, continuous and injective on `V`, such that every `z ∈ V` other than
`w₀` is unbroken and, for `w` near `z`, `ψ z < ψ w` exactly when `G (π z) (π z) < G (π z) (π w)`;
and `ψ` has a local minimum at `w₀` if `εᵤ εᵥ < 0` and a local maximum if `0 < εᵤ εᵥ`.

This is the private `exists_coordinate_of_mem_morseBrokenTrajectorySet` of Tau Ceti's
`TauCeti/Geometry/Manifold/Morse/Boundary/SignedDifferential.lean` for the spaces of broken
trajectories in place of the closure of the pairs of points on two levels; the local minimum is
read off the sign of `-εᵤ εᵥ` in place of the sign of the broken trajectory there. -/
theorem IsMorseSmaleGradient.exists_orientingCoordinate_brokenTrajectorySpace
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (h : IsMorseSmaleGradient g f) (hmorse : IsMorse 𝓘(ℝ, E) f)
    (hg : ‹Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)› = ⟨g.toRiemannianMetric⟩)
    {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} (hf₃ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 3 f) {p r q : M} {a b : ℝ}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hr : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f r)
    (hq : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f q)
    (op : Orientation ℝ (unstableTangent g hf p) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    (or : Orientation ℝ (unstableTangent g hf r) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f r)))
    (oq : Orientation ℝ (unstableTangent g hf q) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 2)
    {ι : Type*} {c : ι → ℝ} (hdense : Ioo (f q) (f p) ⊆ closure (range c))
    (hc : ∀ i : c ⁻¹' Ioo (f q) (f p), ∀ s ∈ criticalPoints 𝓘(ℝ, E) f, f s ≠ c i)
    (w₀ : (negGradientFlow g hf).brokenTrajectorySpace f c p q)
    (hr₀ : (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
      ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w₀ (f r) = r)
    (honce : ∀ s ∈ criticalPoints 𝓘(ℝ, E) f, (negGradientFlow g hf).brokenTrajectoryLevelPoint
      f p q ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w₀ (f s) = s →
        f s ∈ Ioo (f q) (f p) → s = r)
    (ha : a ∈ Ioo (f r) (f p)) (hb : b ∈ Ioo (f q) (f r)) {εu εv : ℝˣ}
    (hεu : ∀ (hk₁ : manifoldMorseIndex 𝓘(ℝ, E) f p = 0 + 1 + manifoldMorseIndex 𝓘(ℝ, E) f r)
      (hy₀ : (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
          ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w₀ a ∈
        (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet r ∩
          f ⁻¹' {f ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
            ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w₀ a)}),
      h.unstableSetInterStableSetLevelOrientation hf hp hr op or hk₁ hy₀ =
        εu • positiveOrientation)
    (hεv : ∀ (hk₂ : manifoldMorseIndex 𝓘(ℝ, E) f r = 0 + 1 + manifoldMorseIndex 𝓘(ℝ, E) f q)
      (hz₀ : (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
          ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w₀ b ∈
        (negGradientFlow g hf).unstableSet r ∩ (negGradientFlow g hf).stableSet q ∩
          f ⁻¹' {f ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
            ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w₀ b)}),
      h.unstableSetInterStableSetLevelOrientation hf hr hq or oq hk₂ hz₀ =
        εv • positiveOrientation)
    {G : M → M → ℝ}
    (hG : ∀ (z : M) (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩
        (negGradientFlow g hf).stableSet q ∩ f ⁻¹' {a}),
      MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (G z) z ∧
      ∀ b' : Module.Basis (Fin 1) ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
          ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
            f ⁻¹' {a}) z)),
        b'.orientation = h.unstableSetInterStableSetLevelOrientation hf hp hq op oq (k := 1)
          (by omega) hz →
        0 < mvfderiv 𝓘(ℝ, E) (G z) z (b' 0).val)
    {Uref : (negGradientFlow g hf).brokenTrajectorySpace f c p q →
      Set ((negGradientFlow g hf).brokenTrajectorySpace f c p q)}
    (hUref : ∀ z : (negGradientFlow g hf).brokenTrajectorySpace f c p q,
      (z : c ⁻¹' Ioo (f q) (f p) → M) ∈ (negGradientFlow g hf).trajectoryRecords f p q
        ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) →
      IsOpen (Uref z) ∧ z ∈ Uref z ∧
        ContinuousOn (fun w : (negGradientFlow g hf).brokenTrajectorySpace f c p q ↦
          G ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
              ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) z a)
            ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
              ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w a)) (Uref z) ∧
        InjOn (fun w : (negGradientFlow g hf).brokenTrajectorySpace f c p q ↦
          G ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
              ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) z a)
            ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
              ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w a)) (Uref z)) :
    ∃ (V : Set ((negGradientFlow g hf).brokenTrajectorySpace f c p q))
      (ψ : (negGradientFlow g hf).brokenTrajectorySpace f c p q → ℝ),
      IsOpen V ∧ w₀ ∈ V ∧ ContinuousOn ψ V ∧ InjOn ψ V ∧
      (∀ z ∈ V, z ≠ w₀ →
        (z : c ⁻¹' Ioo (f q) (f p) → M) ∈ (negGradientFlow g hf).trajectoryRecords f p q
          ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) ∧
        ∀ᶠ w in 𝓝 z, (ψ z < ψ w ↔
          G ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
              ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) z a)
            ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
              ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) z a) <
          G ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
              ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) z a)
            ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
              ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w a))) ∧
      (((εu * εv : ℝˣ) : ℝ) < 0 → IsLocalMin ψ w₀) ∧
      (0 < ((εu * εv : ℝˣ) : ℝ) → IsLocalMax ψ w₀) := by
  set U : Set ((negGradientFlow g hf).brokenTrajectorySpace f c p q) :=
    (↑) ⁻¹' (negGradientFlow g hf).trajectoryRecords f p q
      ((c ⁻¹' Ioo (f q) (f p)).domRestrict c)
  set κ : (negGradientFlow g hf).brokenTrajectorySpace f c p q → ℝ := fun w ↦
    ((negGradientFlow g hf).brokenTrajectoryTransitTime f p q
      ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w a b).toReal with hκ
  have hisol : ∀ s ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ z in 𝓝 s,
      z ∈ criticalPoints 𝓘(ℝ, E) f → z = s := fun s _ ↦ hmorse.eventually_eq_of_mem_criticalPoints s
  have hpr : r ≠ p := fun h ↦ (ha.1.trans ha.2).ne (by rw [h])
  have hrq : r ≠ q := fun h ↦ (hb.1.trans hb.2).ne' (by rw [h])
  have ha' : a ∈ Ioo (f q) (f p) := ⟨hb.1.trans (hb.2.trans ha.1), ha.2⟩
  have hb' : b ∈ Ioo (f q) (f p) := ⟨hb.1, hb.2.trans (ha.1.trans ha.2)⟩
  have hbr : (negGradientBrokenTrajectoryBreaks g hf c p q
      (w₀ : c ⁻¹' Ioo (f q) (f p) → M)).Nonempty :=
    ⟨r, (mem_negGradientBrokenTrajectoryBreaks g hf).2 ⟨hr.mem_criticalPoints, hpr, hrq, hr₀⟩⟩
  have hw₀U : w₀ ∉ U := fun hw ↦ hbr.ne_empty
    (negGradientBrokenTrajectoryBreaks_eq_empty_of_mem_trajectoryRecords g hf hdense
      (Flow.mem_brokenTrajectorySpace.1 w₀.property).1 hw)
  -- Near `w₀`, the other points are unbroken, and `κ` tends to `∞` there.
  have hnear := h.eventually_ne_imp_eventually_units_mul_toReal_transitTime_lt_iff hmorse hg hf₃
    hp hr hq op or oq hk hdense hc w₀ hr₀ honce ha hb hεu hεv hG
  have hval : Tendsto (↑) (𝓝[≠] w₀) (𝓝[(negGradientFlow g hf).trajectoryRecords f p q
      ((c ⁻¹' Ioo (f q) (f p)).domRestrict c)] (w₀ : c ⁻¹' Ioo (f q) (f p) → M)) :=
    tendsto_nhdsWithin_iff.2 ⟨continuous_subtypeVal.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, (eventually_nhdsWithin_iff.2 hnear).mono fun _ hw ↦ hw.1⟩
  have hlim : Tendsto (fun w ↦ -1 * κ w) (𝓝[≠] w₀) atBot := by
    simp only [neg_one_mul, tendsto_neg_atBot_iff]
    refine (tendsto_toReal_brokenTrajectoryTransitTime_negGradientFlow_atTop g hf hisol hdense
      w₀.property hr₀ hr.mem_criticalPoints ha' hb' ⟨hb.2, ha.1⟩ fun s hs hs₀ hsI ↦ ?_).comp hval
    rw [honce s hs hs₀ ⟨hb.1.trans_le hsI.1, hsI.2.trans_lt ha.2⟩]
  -- The half-open chart at `w₀`.
  obtain ⟨N, hN, δ, hδ, e, he⟩ :=
    h.exists_homeomorph_Ico_brokenTrajectorySpace hmorse hg hf hk hdense hc w₀ hbr
  -- The sign `ε = ±1` of the unit `εᵤ εᵥ` compares as `εᵤ εᵥ` does.
  obtain ⟨ε, hε, hεneg, hεlt⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      (ε = -1 ↔ ((εu * εv : ℝˣ) : ℝ) < 0) ∧
      ∀ x y : ℝ, ε * x < ε * y ↔ ((εu * εv : ℝˣ) : ℝ) * x < ((εu * εv : ℝˣ) : ℝ) * y := by
    rcases (εu * εv).ne_zero.lt_or_gt with hneg | hpos
    · exact ⟨-1, .inr rfl, iff_of_true rfl hneg, fun x y ↦ by
        rw [mul_lt_mul_left_of_neg hneg, mul_lt_mul_left_of_neg (by norm_num)]⟩
    · exact ⟨1, .inl rfl, iff_of_false (by norm_num) (not_lt.2 hpos.le), fun x y ↦ by
        rw [mul_lt_mul_iff_right₀ hpos, one_mul, one_mul]⟩
  obtain ⟨V, ψ, hVo, hwV, hψc, hψi, hψ, hmin, hmax⟩ := exists_orientingCoordinate_of_tendsto_atBot
    (isOpen_preimage_val_trajectoryRecords_negGradientFlow g hf hisol hdense hc) hw₀U hUref hN hδ e
    he (κ := κ) hε (.inr rfl) (hnear.mono fun w hw hne ↦ by
      obtain ⟨hwU, hwc, hwo⟩ := hw hne
      exact ⟨hwU, hwc, hwo.mono fun w' hw' ↦ by simpa only [hκ, hεlt] using hw'⟩) hlim
  refine ⟨V, ψ, hVo, hwV, hψc, hψi, hψ, fun hneg ↦ hmin (by rw [hεneg.2 hneg]; norm_num),
    fun hpos ↦ hmax ?_⟩
  rcases hε with rfl | hε
  · norm_num
  · exact absurd (hεneg.1 hε) (not_lt.2 hpos.le)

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

/-- **The pieces of a once-broken trajectory of index difference two.** Let the negative gradient
of a Morse function `f` for `g` be Morse–Smale, let `p`, `q` be points with `ind p = ind q + 2`,
`c` levels dense in `(f q, f p)`, and `b`, `a` levels in `(f q, f p)` with every critical value of
`(f q, f p)` in `(b, a)`. If a broken trajectory `x` from `p` to `q` is broken at `r` only, then
`ind p = ind r + 1` and `ind r = ind q + 1`, its point on the level `a` lies in
`W^u(p) ∩ W^s(r)`, and its point on the level `b` lies in `W^u(r) ∩ W^s(q)`. -/
theorem IsMorseSmaleGradient.manifoldMorseIndex_eq_add_one_and_brokenTrajectoryLevelPoint_mem
    (h : IsMorseSmaleGradient g f) (hmorse : IsMorse 𝓘(ℝ, E) f)
    {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {p q r : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hq : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f q)
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 2)
    {ι : Type*} {c : ι → ℝ} (hdense : Ioo (f q) (f p) ⊆ closure (range c))
    {a b : ℝ} (ha : a < f p) (hb : f q < b)
    (hab : ∀ s ∈ criticalPoints 𝓘(ℝ, E) f, f s ∈ Ioo (f q) (f p) → f s ∈ Ioo b a)
    (x : (negGradientFlow g hf).brokenTrajectorySpace f c p q)
    (hxr : negGradientBrokenTrajectoryBreaks g hf c p q (x : c ⁻¹' Ioo (f q) (f p) → M) = {r}) :
    manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f r + 1 ∧
      manifoldMorseIndex 𝓘(ℝ, E) f r = manifoldMorseIndex 𝓘(ℝ, E) f q + 1 ∧
      (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
          ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) x a ∈
        (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet r ∧
      (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
          ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) x b ∈
        (negGradientFlow g hf).unstableSet r ∩ (negGradientFlow g hf).stableSet q := by
  obtain ⟨hrc, hrp, hrq, hr₀⟩ := (mem_negGradientBrokenTrajectoryBreaks g hf).1
    (hxr ▸ mem_singleton r)
  have hr := hmorse.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hrc
  have hrI := mem_Ioo_of_mem_negGradientBrokenTrajectoryBreaks g hf
    (Flow.mem_brokenTrajectorySpace.1 x.property).2 (hxr ▸ mem_singleton r)
  have honce (s : M) := eq_of_negGradientBrokenTrajectoryBreaks_eq_singleton g hf hxr (s := s)
  have hrab := hab r hrc hrI
  have hu := brokenTrajectoryLevelPoint_negGradientFlow_mem_unstableSet_inter_stableSet_of_lt g hf
    hdense x.property hr₀ hrc hrI.1.le ⟨hrab.2, ha⟩ fun s hs hs₀ hsI ↦
      hsI.1.ne' (by rw [honce s hs hs₀ ⟨hrI.1.trans hsI.1, hsI.2⟩])
  have hv := brokenTrajectoryLevelPoint_negGradientFlow_mem_unstableSet_inter_stableSet_of_gt g hf
    hdense x.property hr₀ hrc hrI.2.le ⟨hb, hrab.1⟩ fun s hs hs₀ hsI ↦
      hsI.2.ne (by rw [honce s hs hs₀ ⟨hsI.1, hsI.2.trans hrI.2⟩])
  have h₁ := h.manifoldMorseIndex_lt hf hp hr (Ne.symm hrp) hu
  have h₂ := h.manifoldMorseIndex_lt hf hr hq hrq hv
  exact ⟨by omega, by omega, hu, hv⟩

/-- **The points broken at one critical point are the pairs of rigid trajectories through it.**
Let the negative gradient of a Morse function `f` for `g` be Morse–Smale, let `p`, `q` be points
with `ind p = ind q + 2`, `c` levels dense in `(f q, f p)`, none of which is a critical value, and
`b < a` levels in `(f q, f p)` with every critical value of `(f q, f p)` in `(b, a)`. For a
critical point `r` with `ind r = ind q + 1`, the map sending a broken trajectory `x` from `p` to `q`
to its points on the levels `a` and `b` is a bijection from the broken trajectories broken at `r`
only onto `(W^u(p) ∩ W^s(r) ∩ f ⁻¹' {a}) × (W^u(r) ∩ W^s(q) ∩ f ⁻¹' {b})`.

Its inverse sends `(u, v)` to the record through the chain `p, r, q` and the points `u`, `v`
(`Flow.brokenRecordThrough`). Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.injOn_levelPoint_morseBrokenTrajectorySet` and
`TauCeti.IsAdaptedPseudoGradient.image_levelPoint_morseBrokenTrajectorySet` say the same of the
triples `(r, z₁, z₂)` that it takes as broken trajectories, rather than of the points of the space
of broken trajectories. -/
theorem IsMorseSmaleGradient.bijOn_brokenTrajectoryLevelPoint_of_breaks_eq_singleton
    (h : IsMorseSmaleGradient g f) (hmorse : IsMorse 𝓘(ℝ, E) f)
    {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {p q r : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hq : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f q)
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 2)
    {ι : Type*} {c : ι → ℝ} (hdense : Ioo (f q) (f p) ⊆ closure (range c))
    (hc : ∀ i : c ⁻¹' Ioo (f q) (f p), ∀ s ∈ criticalPoints 𝓘(ℝ, E) f, f s ≠ c i)
    {a b : ℝ} (ha : a < f p) (hb : f q < b) (hba : b < a)
    (hab : ∀ s ∈ criticalPoints 𝓘(ℝ, E) f, f s ∈ Ioo (f q) (f p) → f s ∈ Ioo b a)
    (hr : r ∈ criticalPoints 𝓘(ℝ, E) f)
    (hrk : manifoldMorseIndex 𝓘(ℝ, E) f r = manifoldMorseIndex 𝓘(ℝ, E) f q + 1) :
    BijOn (fun x : (negGradientFlow g hf).brokenTrajectorySpace f c p q ↦
        ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
          ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) x a,
        (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
          ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) x b))
      {x | negGradientBrokenTrajectoryBreaks g hf c p q (x : c ⁻¹' Ioo (f q) (f p) → M) = {r}}
      (((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet r ∩
          f ⁻¹' {a}) ×ˢ
        ((negGradientFlow g hf).unstableSet r ∩ (negGradientFlow g hf).stableSet q ∩
          f ⁻¹' {b})) := by
  have haI : a ∈ Icc (f q) (f p) := ⟨(hb.trans hba).le, ha.le⟩
  have hbI : b ∈ Icc (f q) (f p) := ⟨hb.le, (hba.trans ha).le⟩
  refine ⟨fun x hxr ↦ ?_, fun x hxr x' _ hxx' ↦ ?_, fun uv ⟨hu, hv⟩ ↦ ?_⟩
  · -- Into: the pieces lie on the right sets, and the points on their levels.
    obtain ⟨-, -, hu, hv⟩ :=
      h.manifoldMorseIndex_eq_add_one_and_brokenTrajectoryLevelPoint_mem hmorse hp hq hk hdense
        ha hb hab x hxr
    exact ⟨⟨hu, apply_brokenTrajectoryLevelPoint_negGradientFlow g hf x.property haI⟩,
      ⟨hv, apply_brokenTrajectoryLevelPoint_negGradientFlow g hf x.property hbI⟩⟩
  · -- Injective: two such points agree above `f r` by their points on `a`, and below `f r` by
    -- their points on `b`.
    obtain ⟨-, -, hu, hv⟩ :=
      h.manifoldMorseIndex_eq_add_one_and_brokenTrajectoryLevelPoint_mem hmorse hp hq hk hdense
        ha hb hab x hxr
    obtain ⟨hua, hvb⟩ := Prod.ext_iff.1 hxx'
    refine Subtype.ext (funext fun i ↦ ?_)
    rw [← brokenTrajectoryLevelPoint_negGradientFlow_apply_level g hf hdense x.property,
      ← brokenTrajectoryLevelPoint_negGradientFlow_apply_level g hf hdense x'.property]
    rcases (hc i r hr).lt_or_gt with hlt | hgt
    · exact brokenTrajectoryLevelPoint_negGradientFlow_eq_of_eq g hf hdense x.property
        x'.property hua hu ⟨hlt, i.property.2⟩
    · exact brokenTrajectoryLevelPoint_negGradientFlow_eq_of_eq g hf hdense x.property
        x'.property hvb hv ⟨i.property.1, hgt⟩
  · -- Onto: the record through the chain `p, r, q` and the points `u`, `v`.
    have hpr : p ≠ r := fun h ↦ by rw [h] at hk; omega
    have hrq : r ≠ q := fun h ↦ by rw [h] at hrk; omega
    have hpc := hp.mem_criticalPoints
    have hqc := hq.mem_criticalPoints
    set ch : Fin 3 → M := ![p, r, q]
    set z : Fin 2 → M := ![uv.1, uv.2]
    have hchc : ∀ j, ch j ∈ criticalPoints 𝓘(ℝ, E) f := by
      intro j; fin_cases j <;> assumption
    have hchne : ∀ s : Fin 2, ch s.castSucc ≠ ch s.succ := by
      intro s; fin_cases s
      exacts [hpr, hrq]
    have hz : ∀ s, z s ∈ (negGradientFlow g hf).unstableSet (ch s.castSucc) ∩
        (negGradientFlow g hf).stableSet (ch s.succ) := by
      intro s; fin_cases s
      exacts [hu.1, hv.1]
    have hch : ∀ i : c ⁻¹' Ioo (f (ch (Fin.last 2))) (f (ch 0)), ∀ j, c i ≠ f (ch j) := by
      intro i j
      fin_cases j
      exacts [i.property.2.ne, (hc i r hr).symm, i.property.1.ne']
    have hmem := Flow.brokenRecordThrough_mem_brokenTrajectorySpace (hf.continuous (n := 2))
      (fun y ↦ strictAnti_negGradientFlow g hf (x := y)) hchne
      (fun j ↦ negGradientFlow_eq_self g hf (hchc j)) hz hch
    refine ⟨⟨_, hmem⟩, ?_, Prod.ext ?_ ?_⟩
    · have hbr := negGradientBrokenTrajectoryBreaks_brokenRecordThrough g hf hchc hchne hz hdense
        hch
      exact hbr.trans (range_unique.trans rfl)
    · have := Flow.brokenTrajectoryLevelPoint_brokenRecordThrough_value_point
        (hf.continuous (n := 2)) (fun y ↦ strictAnti_negGradientFlow g hf (x := y)) hchne hdense
        (fun j ↦ negGradientFlow_eq_self g hf (hchc j)) hz hch 0
      have h0 : f (z 0) = a := hu.2
      rw [h0] at this
      exact this
    · have := Flow.brokenTrajectoryLevelPoint_brokenRecordThrough_value_point
        (hf.continuous (n := 2)) (fun y ↦ strictAnti_negGradientFlow g hf (x := y)) hchne hdense
        (fun j ↦ negGradientFlow_eq_self g hf (hchc j)) hz hch 1
      have h1 : f (z 1) = b := hv.2
      rw [h1] at this
      exact this

/-- **The broken points of a one-dimensional space of broken trajectories are the pairs of rigid
trajectories.** Under the hypotheses of
`IsMorseSmaleGradient.bijOn_brokenTrajectoryLevelPoint_of_breaks_eq_singleton`, the map sending a
pair `(r, x)`, with `x` a broken trajectory from `p` to `q` broken at `r` only, to `r` and the
points of `x` on the levels `a` and `b` is a bijection onto the triples `(r, u, v)` with `r` a
critical point of index `ind q + 1`, `u ∈ W^u(p) ∩ W^s(r) ∩ f ⁻¹' {a}` and
`v ∈ W^u(r) ∩ W^s(q) ∩ f ⁻¹' {b}`. By
`IsMorseSmaleGradient.bijOn_snd_setOf_negGradientBrokenTrajectoryBreaks_eq_singleton`, these
pairs are the points with a break of the space of broken trajectories, each with its break. -/
theorem IsMorseSmaleGradient.bijOn_break_brokenTrajectoryLevelPoint
    (h : IsMorseSmaleGradient g f) (hmorse : IsMorse 𝓘(ℝ, E) f)
    {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {p q : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hq : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f q)
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 2)
    {ι : Type*} {c : ι → ℝ} (hdense : Ioo (f q) (f p) ⊆ closure (range c))
    (hc : ∀ i : c ⁻¹' Ioo (f q) (f p), ∀ s ∈ criticalPoints 𝓘(ℝ, E) f, f s ≠ c i)
    {a b : ℝ} (ha : a < f p) (hb : f q < b) (hba : b < a)
    (hab : ∀ s ∈ criticalPoints 𝓘(ℝ, E) f, f s ∈ Ioo (f q) (f p) → f s ∈ Ioo b a) :
    BijOn (fun rx : M × (negGradientFlow g hf).brokenTrajectorySpace f c p q ↦
        (rx.1, (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
          ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) rx.2 a,
        (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
          ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) rx.2 b))
      {rx | negGradientBrokenTrajectoryBreaks g hf c p q
        (rx.2 : c ⁻¹' Ioo (f q) (f p) → M) = {rx.1}}
      {t | t.1 ∈ criticalPoints 𝓘(ℝ, E) f ∧
        manifoldMorseIndex 𝓘(ℝ, E) f t.1 = manifoldMorseIndex 𝓘(ℝ, E) f q + 1 ∧
        t.2 ∈ ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet t.1 ∩
            f ⁻¹' {a}) ×ˢ
          ((negGradientFlow g hf).unstableSet t.1 ∩ (negGradientFlow g hf).stableSet q ∩
            f ⁻¹' {b})} := by
  have hbij (r : M) (hr : r ∈ criticalPoints 𝓘(ℝ, E) f)
      (hrk : manifoldMorseIndex 𝓘(ℝ, E) f r = manifoldMorseIndex 𝓘(ℝ, E) f q + 1) :=
    h.bijOn_brokenTrajectoryLevelPoint_of_breaks_eq_singleton (hf := hf) hmorse hp hq hk hdense hc
      ha hb hba hab hr hrk
  -- The break of a point broken once is a critical point of the middle index.
  have hbreak (r : M) (x : (negGradientFlow g hf).brokenTrajectorySpace f c p q)
      (hxr : negGradientBrokenTrajectoryBreaks g hf c p q (x : c ⁻¹' Ioo (f q) (f p) → M) = {r}) :
      r ∈ criticalPoints 𝓘(ℝ, E) f ∧
        manifoldMorseIndex 𝓘(ℝ, E) f r = manifoldMorseIndex 𝓘(ℝ, E) f q + 1 :=
    ⟨((mem_negGradientBrokenTrajectoryBreaks g hf).1 (hxr ▸ mem_singleton r)).1,
      (h.manifoldMorseIndex_eq_add_one_and_brokenTrajectoryLevelPoint_mem hmorse hp hq hk hdense
        ha hb hab x hxr).2.1⟩
  refine ⟨fun ⟨r, x⟩ hxr ↦ ?_, fun ⟨r, x⟩ hxr ⟨r', x'⟩ hx'r heq ↦ ?_,
    fun ⟨r, u, v⟩ ⟨hr, hrk, huv⟩ ↦ ?_⟩
  · obtain ⟨hr, hrk⟩ := hbreak r x hxr
    exact ⟨hr, hrk, (hbij r hr hrk).mapsTo hxr⟩
  · obtain rfl : r = r' := congrArg Prod.fst heq
    obtain ⟨hr, hrk⟩ := hbreak r x hxr
    exact Prod.ext rfl ((hbij r hr hrk).injOn hxr hx'r (congrArg Prod.snd heq))
  · obtain ⟨x, hxr, hx⟩ := (hbij r hr hrk).surjOn huv
    exact ⟨(r, x), hxr, Prod.ext rfl hx⟩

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

/-- In index difference one, the orientation of the zero-dimensional level slice at a point `y`
is `ε` times the positive one, for the unit `ε` that is Weber's sign at `y`; the unit is chosen
once for all proofs of the hypotheses. -/
private theorem IsMorseSmaleGradient.exists_units_forall_orientation_eq_and_weberSign_eq
    (h : IsMorseSmaleGradient g f) {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {p r : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hr : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f r)
    (op : Orientation ℝ (unstableTangent g hf p) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    (or : Orientation ℝ (unstableTangent g hf r) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f r)))
    (y : M) :
    ∃ ε : ℝˣ, ∀ (hk₁ : manifoldMorseIndex 𝓘(ℝ, E) f p = 0 + 1 + manifoldMorseIndex 𝓘(ℝ, E) f r)
      (hy : y ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet r ∩
        f ⁻¹' {f y}),
      h.unstableSetInterStableSetLevelOrientation hf hp hr op or hk₁ hy = ε • positiveOrientation ∧
        (weberSign g hf hp hr op or (by omega) hy.1 : ℝ) = ε := by
  by_cases H : ∃ (_ : manifoldMorseIndex 𝓘(ℝ, E) f p = 0 + 1 + manifoldMorseIndex 𝓘(ℝ, E) f r)
    (_ : y ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet r ∩
      f ⁻¹' {f y}), True
  · obtain ⟨hk₁, hy, -⟩ := H
    rcases h.weberSign_eq_one_or_eq_neg_one hf hp hr op or (by omega) hy.1 with h1 | h1
    · refine ⟨1, fun hk₁' hy' ↦ ⟨?_, by rw [h1]; simp⟩⟩
      rw [one_smul]
      exact (h.weberSign_eq_one_iff hf hp hr op or (by omega) hk₁' hy').1 h1
    · refine ⟨-1, fun hk₁' hy' ↦ ⟨?_, by rw [h1]; simp⟩⟩
      rw [Module.Ray.units_smul_of_neg _ (by simp)]
      exact (h.weberSign_eq_neg_one_iff hf hp hr op or (by omega) hk₁' hy').1 h1
  · exact ⟨1, fun hk₁ hy ↦ absurd ⟨hk₁, hy, trivial⟩ H⟩

/-- **The coordinate at a once-broken point, with Weber's signs.** Under the hypotheses of
`IsMorseSmaleGradient.exists_isOrientingCoordinates_brokenTrajectorySpace`, let `G z` be a
function on `M` for each point `z` of the level slice `S = W^u(p) ∩ W^s(q) ∩ f ⁻¹' {a}`,
differentiable at `z` with derivative positive along the orientation of `S` at `z`, and let the
functions `G (π z) ∘ π` be continuous and injective on open neighbourhoods `Uref z` of the
unbroken points `z`, where `π w` is the point of `w` on the level `a`. Then a broken trajectory
`x` from `p` to `q` with a break has a coordinate `ψ`, continuous and injective on an open
neighbourhood `V` of `x`, whose other points are unbroken and near each of which `ψ` orders the
points as `G (π z) ∘ π` does. Moreover, if `x` is broken at `r` only, with `u` its point on the
level `a` and `v` its point on the level `b`, then `ψ` has a local minimum at `x` when
`weberSign (o p) (o r) u * weberSign (o r) (o q) v = -1` and a local maximum when it is `1`. -/
theorem IsMorseSmaleGradient.exists_orientingCoordinate_weberSign_brokenTrajectorySpace
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (h : IsMorseSmaleGradient g f) (hmorse : IsMorse 𝓘(ℝ, E) f)
    (hg : ‹Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)› = ⟨g.toRiemannianMetric⟩)
    {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} (hf₃ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 3 f) {p q : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hq : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f q)
    (o : (s : criticalPoints 𝓘(ℝ, E) f) →
      Orientation ℝ (unstableTangent g hf s) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f s)))
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 2)
    {ι : Type*} {c : ι → ℝ} (hdense : Ioo (f q) (f p) ⊆ closure (range c))
    (hc : ∀ i : c ⁻¹' Ioo (f q) (f p), ∀ s ∈ criticalPoints 𝓘(ℝ, E) f, f s ≠ c i)
    {a b : ℝ} (ha : a < f p) (hb : f q < b)
    (hab : ∀ s ∈ criticalPoints 𝓘(ℝ, E) f, f s ∈ Ioo (f q) (f p) → f s ∈ Ioo b a)
    {G : M → M → ℝ}
    (hG : ∀ (z : M) (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩
        (negGradientFlow g hf).stableSet q ∩ f ⁻¹' {a}),
      MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (G z) z ∧
      ∀ e : Module.Basis (Fin 1) ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
          ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
            f ⁻¹' {a}) z)),
        e.orientation =
          h.unstableSetInterStableSetLevelOrientation hf hp hq (o ⟨p, hp.mem_criticalPoints⟩)
            (o ⟨q, hq.mem_criticalPoints⟩) (k := 1) (by omega) hz →
        0 < mvfderiv 𝓘(ℝ, E) (G z) z (e 0).val)
    {Uref : (negGradientFlow g hf).brokenTrajectorySpace f c p q →
      Set ((negGradientFlow g hf).brokenTrajectorySpace f c p q)}
    (hUref : ∀ z : (negGradientFlow g hf).brokenTrajectorySpace f c p q,
      (z : c ⁻¹' Ioo (f q) (f p) → M) ∈ (negGradientFlow g hf).trajectoryRecords f p q
        ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) →
      IsOpen (Uref z) ∧ z ∈ Uref z ∧
        ContinuousOn (fun w : (negGradientFlow g hf).brokenTrajectorySpace f c p q ↦
          G ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
              ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) z a)
            ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
              ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w a)) (Uref z) ∧
        InjOn (fun w : (negGradientFlow g hf).brokenTrajectorySpace f c p q ↦
          G ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
              ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) z a)
            ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
              ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w a)) (Uref z))
    (x : (negGradientFlow g hf).brokenTrajectorySpace f c p q)
    (hbr : (negGradientBrokenTrajectoryBreaks g hf c p q
      (x : c ⁻¹' Ioo (f q) (f p) → M)).Nonempty) :
    ∃ (V : Set ((negGradientFlow g hf).brokenTrajectorySpace f c p q))
      (ψ : (negGradientFlow g hf).brokenTrajectorySpace f c p q → ℝ),
      IsOpen V ∧ x ∈ V ∧ ContinuousOn ψ V ∧ InjOn ψ V ∧
      (∀ z ∈ V, z ≠ x →
        (z : c ⁻¹' Ioo (f q) (f p) → M) ∈ (negGradientFlow g hf).trajectoryRecords f p q
          ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) ∧
        ∀ᶠ w in 𝓝 z, (ψ z < ψ w ↔
          G ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
              ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) z a)
            ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
              ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) z a) <
          G ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
              ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) z a)
            ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
              ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w a))) ∧
      ∀ (r : M) (hr : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f r),
        negGradientBrokenTrajectoryBreaks g hf c p q (x : c ⁻¹' Ioo (f q) (f p) → M) = {r} →
        ∀ (hk₁ : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f r + 1)
          (hk₂ : manifoldMorseIndex 𝓘(ℝ, E) f r = manifoldMorseIndex 𝓘(ℝ, E) f q + 1)
          (hu : (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
              ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) x a ∈
            (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet r)
          (hv : (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
              ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) x b ∈
            (negGradientFlow g hf).unstableSet r ∩ (negGradientFlow g hf).stableSet q),
          (weberSign g hf hp hr (o ⟨p, hp.mem_criticalPoints⟩) (o ⟨r, hr.mem_criticalPoints⟩)
              hk₁ hu *
             weberSign g hf hr hq (o ⟨r, hr.mem_criticalPoints⟩) (o ⟨q, hq.mem_criticalPoints⟩)
              hk₂ hv = -1 →
            IsLocalMin ψ x) ∧
          (weberSign g hf hp hr (o ⟨p, hp.mem_criticalPoints⟩) (o ⟨r, hr.mem_criticalPoints⟩)
              hk₁ hu *
             weberSign g hf hr hq (o ⟨r, hr.mem_criticalPoints⟩) (o ⟨q, hq.mem_criticalPoints⟩)
              hk₂ hv = 1 →
            IsLocalMax ψ x) := by
  obtain ⟨r, hxr⟩ :=
    h.exists_negGradientBrokenTrajectoryBreaks_eq_singleton hmorse hg hf hk hdense hc x hbr
  obtain ⟨hrc, -, -, hr₀⟩ := (mem_negGradientBrokenTrajectoryBreaks g hf).1
    (hxr ▸ mem_singleton r)
  have hr := hmorse.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hrc
  have hrI := mem_Ioo_of_mem_negGradientBrokenTrajectoryBreaks g hf
    (Flow.mem_brokenTrajectorySpace.1 x.property).2 (hxr ▸ mem_singleton r)
  have honce (s : M) := eq_of_negGradientBrokenTrajectoryBreaks_eq_singleton g hf hxr (s := s)
  have hrab := hab r hrc hrI
  -- Weber's signs of the two pieces, as units.
  obtain ⟨εu, hεu⟩ := h.exists_units_forall_orientation_eq_and_weberSign_eq hp hr
    (o ⟨p, hp.mem_criticalPoints⟩) (o ⟨r, hr.mem_criticalPoints⟩)
    ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
      ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) x a)
  obtain ⟨εv, hεv⟩ := h.exists_units_forall_orientation_eq_and_weberSign_eq hr hq
    (o ⟨r, hr.mem_criticalPoints⟩) (o ⟨q, hq.mem_criticalPoints⟩)
    ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
      ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) x b)
  obtain ⟨V, ψ, hVo, hxV, hψc, hψi, hψ, hmin, hmax⟩ :=
    h.exists_orientingCoordinate_brokenTrajectorySpace hmorse hg hf₃ hp hr hq
      (o ⟨p, hp.mem_criticalPoints⟩) (o ⟨r, hr.mem_criticalPoints⟩) (o ⟨q, hq.mem_criticalPoints⟩)
      hk hdense hc x hr₀ honce ⟨hrab.2, ha⟩ ⟨hb, hrab.1⟩ (εu := εu) (εv := εv)
      (fun hk₁ hy ↦ (hεu hk₁ hy).1) (fun hk₂ hz ↦ (hεv hk₂ hz).1) hG hUref
  refine ⟨V, ψ, hVo, hxV, hψc, hψi, hψ, fun r' hr' hxr' hk₁ hk₂ hu hv ↦ ?_⟩
  obtain rfl : r' = r := singleton_injective (hxr'.symm.trans hxr)
  refine ⟨fun h' ↦ hmin ?_, fun h' ↦ hmax ?_⟩ <;>
  · rw [Units.val_mul, ← (hεu (by omega) ⟨hu, rfl⟩).2, ← (hεv (by omega) ⟨hv, rfl⟩).2,
      ← Int.cast_mul, h']
    norm_num

/-- **Orienting coordinates on a one-dimensional space of broken trajectories.** Let the negative
gradient of a Morse function `f` (of class `C³`) for `g` be Morse–Smale, with the Riemannian
structure of `g`, let `p` and `q` be critical points with `ind p = ind q + 2`, `o s` an orientation
of the unstable tangent space at each critical point `s`, and `c` levels dense
between `f q` and `f p`, where no level of `c` in `(f q, f p)` is a critical value. Let `b < a` be
levels in `(f q, f p)` such that each critical value in `(f q, f p)` lies in `(b, a)`, and write
`π w` for the point of `w` on the level `a`.

Then the space `Y` of broken trajectories from `p` to `q` has orienting coordinates `φ`
(`TauCeti.IsOrientingCoordinates`) such that:

* at each unbroken `x ∈ Y`, for which `π x` lies on the level slice
  `S = W^u(p) ∩ W^s(q) ∩ f ⁻¹' {a}`, the coordinate `φ x` orders the points near `x` as `F ∘ π`
  does, for every function `F` on `M` differentiable at `π x` whose derivative is positive along
  the orientation `unstableSetInterStableSetLevelOrientation` of `S` at `π x`;
* at each `x ∈ Y` broken once, at `r`, with `u` the point of `x` on the level `a` and `v` its point
  on the level `b`, the coordinate `φ x` has a local minimum at `x` when the product of Weber's
  signs `weberSign (o p) (o r) u * weberSign (o r) (o q) v` is `-1`, and a local maximum when it is
  `1`.

This is Tau Ceti's `IsMorseSmale.exists_isOrientingCoordinates_closure_morseTrajectoryPairs`, in the
namespace `TauCeti.IsAdaptedPseudoGradient`
(`TauCeti/Geometry/Manifold/Morse/Boundary/SignedDifferential.lean`) for the space of broken
trajectories in place of the closure of the pairs of points on two levels, and with Weber's signs
of the two pieces in place of the sign of a broken trajectory. It also records that the
coordinates induce the orientation of the level slice on the unbroken trajectories. -/
theorem IsMorseSmaleGradient.exists_isOrientingCoordinates_brokenTrajectorySpace
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (h : IsMorseSmaleGradient g f) (hmorse : IsMorse 𝓘(ℝ, E) f)
    (hg : ‹Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)› = ⟨g.toRiemannianMetric⟩)
    {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} (hf₃ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 3 f) {p q : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hq : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f q)
    (o : (s : criticalPoints 𝓘(ℝ, E) f) →
      Orientation ℝ (unstableTangent g hf s) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f s)))
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 2)
    {ι : Type*} {c : ι → ℝ} (hdense : Ioo (f q) (f p) ⊆ closure (range c))
    (hc : ∀ i : c ⁻¹' Ioo (f q) (f p), ∀ s ∈ criticalPoints 𝓘(ℝ, E) f, f s ≠ c i)
    {a b : ℝ} (ha : a < f p) (hb : f q < b) (hba : b < a)
    (hab : ∀ s ∈ criticalPoints 𝓘(ℝ, E) f, f s ∈ Ioo (f q) (f p) → f s ∈ Ioo b a) :
    ∃ (U : (negGradientFlow g hf).brokenTrajectorySpace f c p q →
        Set ((negGradientFlow g hf).brokenTrajectorySpace f c p q))
      (φ : (negGradientFlow g hf).brokenTrajectorySpace f c p q →
        (negGradientFlow g hf).brokenTrajectorySpace f c p q → ℝ),
      IsOrientingCoordinates U φ ∧
      (∀ (x : (negGradientFlow g hf).brokenTrajectorySpace f c p q)
        (hx : (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
            ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) x a ∈
          (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩ f ⁻¹' {a})
        (F : M → ℝ), MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) F
          ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
            ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) x a) →
        (∀ e : Module.Basis (Fin 1) ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
            ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
              f ⁻¹' {a})
            ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
              ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) x a))),
          e.orientation = h.unstableSetInterStableSetLevelOrientation hf hp hq
            (o ⟨p, hp.mem_criticalPoints⟩) (o ⟨q, hq.mem_criticalPoints⟩) (k := 1) (by omega) hx →
          0 < mvfderiv 𝓘(ℝ, E) F ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
            ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) x a) (e 0).val) →
        ∀ᶠ w in 𝓝 x, (φ x x < φ x w ↔
          F ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
            ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) x a) <
          F ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
            ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w a))) ∧
      ∀ (x : (negGradientFlow g hf).brokenTrajectorySpace f c p q) (r : M)
        (hr : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f r),
        negGradientBrokenTrajectoryBreaks g hf c p q (x : c ⁻¹' Ioo (f q) (f p) → M) = {r} →
        ∀ (hk₁ : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f r + 1)
          (hk₂ : manifoldMorseIndex 𝓘(ℝ, E) f r = manifoldMorseIndex 𝓘(ℝ, E) f q + 1)
          (hu : (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
              ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) x a ∈
            (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet r)
          (hv : (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
              ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) x b ∈
            (negGradientFlow g hf).unstableSet r ∩ (negGradientFlow g hf).stableSet q),
          (weberSign g hf hp hr (o ⟨p, hp.mem_criticalPoints⟩) (o ⟨r, hr.mem_criticalPoints⟩)
              hk₁ hu *
             weberSign g hf hr hq (o ⟨r, hr.mem_criticalPoints⟩) (o ⟨q, hq.mem_criticalPoints⟩)
              hk₂ hv = -1 →
            IsLocalMin (φ x) x) ∧
          (weberSign g hf hp hr (o ⟨p, hp.mem_criticalPoints⟩) (o ⟨r, hr.mem_criticalPoints⟩)
              hk₁ hu *
             weberSign g hf hr hq (o ⟨r, hr.mem_criticalPoints⟩) (o ⟨q, hq.mem_criticalPoints⟩)
              hk₂ hv = 1 →
            IsLocalMax (φ x) x) := by
  set S := (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩ f ⁻¹' {a}
  set π : (negGradientFlow g hf).brokenTrajectorySpace f c p q → M := fun w ↦
    (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
      ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w a
  have hisol : ∀ s ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ z in 𝓝 s,
      z ∈ criticalPoints 𝓘(ℝ, E) f → z = s := fun s _ ↦ hmorse.eventually_eq_of_mem_criticalPoints s
  have ha' : a ∈ Ioo (f q) (f p) := ⟨hb.trans hba, ha⟩
  have hk₁ : manifoldMorseIndex 𝓘(ℝ, E) f p = 1 + 1 + manifoldMorseIndex 𝓘(ℝ, E) f q := by omega
  -- `π` is continuous, the unbroken points are those it sends into `S`, and it is injective there.
  have hmemS (w : (negGradientFlow g hf).brokenTrajectorySpace f c p q) :
      π w ∈ S ↔ (w : c ⁻¹' Ioo (f q) (f p) → M) ∈ (negGradientFlow g hf).trajectoryRecords f p q
        ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) :=
    brokenTrajectoryLevelPoint_negGradientFlow_mem_iff_mem_trajectoryRecords g hf hdense
      w.property ha'
  have hπc : Continuous π :=
    (continuousOn_brokenTrajectoryLevelPoint_negGradientFlow_level g hf hisol hdense
      a).comp_continuous continuous_subtypeVal fun w ↦ w.property
  have hP' : IsOpen (π ⁻¹' S) := by
    convert isOpen_preimage_val_trajectoryRecords_negGradientFlow g hf hisol hdense hc using 1
    exact Set.ext hmemS
  have hπi : InjOn π (π ⁻¹' S) := fun w hw w' hw' he ↦ Subtype.ext
    (injOn_brokenTrajectoryLevelPoint_negGradientFlow g hf hdense ha' ((hmemS w).1 hw)
      ((hmemS w').1 hw') he)
  -- The orienting coordinates of the level slice, read on `Y` through `π`.
  obtain ⟨US, gS, hgS, hgp⟩ :=
    h.exists_isOrientingCoordinates hp hq (o ⟨p, hp.mem_criticalPoints⟩)
      (o ⟨q, hq.mem_criticalPoints⟩) hk₁ a
  obtain ⟨G, Uref, hG, hUref, hcoh⟩ := exists_extend_pullback_orientingCoordinates (π := π) hgS
    (fun x z hz ↦ (hgp x z hz).1.continuousAt) hπc hP' hπi
  have hGS (z : M) (hz : z ∈ S) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (G z) z ∧
      ∀ e : Module.Basis (Fin 1) ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) S z)),
        e.orientation = h.unstableSetInterStableSetLevelOrientation hf hp hq
          (o ⟨p, hp.mem_criticalPoints⟩) (o ⟨q, hq.mem_criticalPoints⟩) (k := 1) (by omega) hz →
        0 < mvfderiv 𝓘(ℝ, E) (G z) z (e 0).val := by
    have hz' := hgp ⟨z, hz⟩ ⟨z, hz⟩ (hgS.mem _)
    rw [hG z hz]
    exact ⟨hz'.1.mdifferentiableAt (by simp), fun e he ↦ hz'.2 e he.symm⟩
  obtain ⟨U, φ, hφ, hφP, hQ⟩ := exists_isOrientingCoordinates_and_eq_of_forall_notMem
    (ref := fun z w ↦ G (π z) (π w)) hUref hcoh
    _ fun x hx ↦ by
      -- A point that `π` does not send into `S` is broken.
      have hbr : (negGradientBrokenTrajectoryBreaks g hf c p q
          (x : c ⁻¹' Ioo (f q) (f p) → M)).Nonempty := by
        rw [← negGradientBrokenTrajectoryNumBreaks_pos_iff g hf hisol, Nat.pos_iff_ne_zero]
        exact fun h0 ↦ hx ((hmemS x).2
          (mem_trajectoryRecords_of_negGradientBrokenTrajectoryNumBreaks_eq_zero
            g hf hdense hc x.property h0))
      obtain ⟨V, ψ, hVo, hxV, hψc, hψi, hψ, hsign⟩ :=
        h.exists_orientingCoordinate_weberSign_brokenTrajectorySpace hmorse hg hf₃ hp hq o hk
          hdense hc ha hb hab hGS
          (fun z hz ↦ have ⟨hUo, hUm, _, hUc, hUi⟩ := hUref z ((hmemS z).2 hz)
            ⟨hUo, hUm, hUc, hUi⟩) x hbr
      exact ⟨V, ψ, hVo, hxV, hψc, hψi, fun z hz hzx ↦ ⟨(hmemS z).2 (hψ z hz hzx).1,
        (hψ z hz hzx).2⟩, hsign⟩
  refine ⟨U, φ, hφ, fun x hx F hFd hFpos ↦ ?_, fun x r hr hxr ↦ hQ x (fun hx ↦ ?_) r hr hxr⟩
  · -- At an unbroken point, the coordinate is `G (π x) ∘ π`, which orders `S` near `π x` as `F`.
    rw [(hφP x hx).2]
    obtain ⟨e, he⟩ :=
      h.exists_basis_orientation_eq_unstableSetInterStableSetLevelOrientation hp hq
        (o ⟨p, hp.mem_criticalPoints⟩) (o ⟨q, hq.mem_criticalPoints⟩) hk₁ hx
    have hord := h.eventually_mul_lt_iff_and_of_mvfderiv_pos hp hq hk₁ hx (hGS _ hx).1 hFd
      (e 0).property (ε := 1) (.inl rfl) (by simpa using (hGS _ hx).2 e he)
      (hFpos e he) (κ := G (π x)) (.of_forall fun _ ↦ ⟨Iff.rfl, Iff.rfl⟩)
    filter_upwards [(tendsto_nhdsWithin_iff.2 ⟨hπc.continuousAt, hP'.mem_nhds hx⟩).eventually
      hord] with w hw
    simpa using hw.1
  · -- A point broken at `r` is not unbroken.
    have hne := (hmemS x).1 hx
    have hE := negGradientBrokenTrajectoryBreaks_eq_empty_of_mem_trajectoryRecords g hf hdense
      (Flow.mem_brokenTrajectorySpace.1 x.property).1 hne
    rw [hxr] at hE
    exact (singleton_nonempty r).ne_empty hE

/-- **The oriented count of the ends of a one-dimensional space of broken trajectories.** Under the
hypotheses of `IsMorseSmaleGradient.exists_isOrientingCoordinates_brokenTrajectorySpace`, with
countably many levels `c`, the broken trajectories `x` from `p` to `q` broken at a single point
`r` whose product `weberSign (o p) (o r) u * weberSign (o r) (o q) v` of Weber's signs of the
pieces is `-1` are as many as those for which it is `1`, where `u` and `v` are the points of `x` on
the levels `a` and `b`.

This is Tau Ceti's
`IsMorseSmale.ncard_sep_brokenTrajectorySign_eq_neg_one_eq_ncard_sep_brokenTrajectorySign_eq_one`,
in the namespace `TauCeti.IsAdaptedPseudoGradient`, for the space of broken trajectories in place
of the closure of the pairs of points on two levels, with Weber's signs of the two pieces in place
of the sign of a broken trajectory, and with the broken points counted in the space itself rather
than as triples of a critical point and two points on the levels. -/
theorem IsMorseSmaleGradient.ncard_setOf_weberSign_mul_weberSign_eq_neg_one_eq_ncard_setOf_eq_one
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (h : IsMorseSmaleGradient g f) (hmorse : IsMorse 𝓘(ℝ, E) f)
    (hg : ‹Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)› = ⟨g.toRiemannianMetric⟩)
    {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} (hf₃ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 3 f) {p q : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hq : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f q)
    (o : (s : criticalPoints 𝓘(ℝ, E) f) →
      Orientation ℝ (unstableTangent g hf s) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f s)))
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 2)
    {ι : Type*} [Countable ι] {c : ι → ℝ} (hdense : Ioo (f q) (f p) ⊆ closure (range c))
    (hc : ∀ i : c ⁻¹' Ioo (f q) (f p), ∀ s ∈ criticalPoints 𝓘(ℝ, E) f, f s ≠ c i)
    {a b : ℝ} (ha : a < f p) (hb : f q < b) (hba : b < a)
    (hab : ∀ s ∈ criticalPoints 𝓘(ℝ, E) f, f s ∈ Ioo (f q) (f p) → f s ∈ Ioo b a) :
    {x : (negGradientFlow g hf).brokenTrajectorySpace f c p q | ∃ (r : M)
        (hr : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f r),
        negGradientBrokenTrajectoryBreaks g hf c p q (x : c ⁻¹' Ioo (f q) (f p) → M) = {r} ∧
        ∃ (hk₁ : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f r + 1)
          (hk₂ : manifoldMorseIndex 𝓘(ℝ, E) f r = manifoldMorseIndex 𝓘(ℝ, E) f q + 1)
          (hu : (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
              ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) x a ∈
            (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet r)
          (hv : (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
              ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) x b ∈
            (negGradientFlow g hf).unstableSet r ∩ (negGradientFlow g hf).stableSet q),
          weberSign g hf hp hr (o ⟨p, hp.mem_criticalPoints⟩) (o ⟨r, hr.mem_criticalPoints⟩)
              hk₁ hu *
            weberSign g hf hr hq (o ⟨r, hr.mem_criticalPoints⟩) (o ⟨q, hq.mem_criticalPoints⟩)
              hk₂ hv = -1}.ncard =
      {x : (negGradientFlow g hf).brokenTrajectorySpace f c p q | ∃ (r : M)
        (hr : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f r),
        negGradientBrokenTrajectoryBreaks g hf c p q (x : c ⁻¹' Ioo (f q) (f p) → M) = {r} ∧
        ∃ (hk₁ : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f r + 1)
          (hk₂ : manifoldMorseIndex 𝓘(ℝ, E) f r = manifoldMorseIndex 𝓘(ℝ, E) f q + 1)
          (hu : (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
              ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) x a ∈
            (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet r)
          (hv : (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
              ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) x b ∈
            (negGradientFlow g hf).unstableSet r ∩ (negGradientFlow g hf).stableSet q),
          weberSign g hf hp hr (o ⟨p, hp.mem_criticalPoints⟩) (o ⟨r, hr.mem_criticalPoints⟩)
              hk₁ hu *
            weberSign g hf hr hq (o ⟨r, hr.mem_criticalPoints⟩) (o ⟨q, hq.mem_criticalPoints⟩)
              hk₂ hv = 1}.ncard := by
  set B := {x : (negGradientFlow g hf).brokenTrajectorySpace f c p q |
    (negGradientBrokenTrajectoryBreaks g hf c p q (x : c ⁻¹' Ioo (f q) (f p) → M)).Nonempty}
  have := compactSpace_brokenTrajectorySpace_negGradientFlow g hf hmorse.finite_criticalPoints p q
    fun i s ↦ (hc i s s.property).symm
  -- The local models: half-open intervals at the points of `B`, open sets of `ℝ` elsewhere.
  have hBm : ∀ x ∈ B, ∃ N ∈ 𝓝 x, ∃ (ε : ℝ) (hε : 0 < ε) (e : Ico (0 : ℝ) ε ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hε⟩ : (negGradientFlow g hf).brokenTrajectorySpace f c p q) = x :=
    fun x hx ↦ h.exists_homeomorph_Ico_brokenTrajectorySpace hmorse hg hf hk hdense hc x hx
  have hXm : ∀ x ∉ B, ∃ N ∈ 𝓝 x, ∃ V : Set ℝ, IsOpen V ∧ Nonempty (V ≃ₜ N) :=
    fun x hx ↦ h.exists_homeomorph_isOpen_brokenTrajectorySpace hmorse hg hf hk hdense hc x hx
  have hmemB (x : (negGradientFlow g hf).brokenTrajectorySpace f c p q) (r : M)
      (hxr : negGradientBrokenTrajectoryBreaks g hf c p q (x : c ⁻¹' Ioo (f q) (f p) → M) = {r}) :
      x ∈ B := by
    simp only [B, mem_ofPred_eq, hxr, singleton_nonempty]
  obtain ⟨U, φ, hφ, -, hQ⟩ :=
    h.exists_isOrientingCoordinates_brokenTrajectorySpace hmorse hg hf₃ hp hq o hk hdense hc ha hb
      hba hab
  set op := (o ⟨p, hp.mem_criticalPoints⟩)
  set oq := (o ⟨q, hq.mem_criticalPoints⟩)
  -- At a point broken at `r` only, the local maxima and minima of the coordinate are read off the
  -- product of Weber's signs, which is `1` or `-1`.
  have hread (x : (negGradientFlow g hf).brokenTrajectorySpace f c p q) (r : M)
      (hr : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f r)
      (hxr : negGradientBrokenTrajectoryBreaks g hf c p q (x : c ⁻¹' Ioo (f q) (f p) → M) = {r})
      (hk₁ : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f r + 1)
      (hk₂ : manifoldMorseIndex 𝓘(ℝ, E) f r = manifoldMorseIndex 𝓘(ℝ, E) f q + 1)
      (hu : (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
          ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) x a ∈
        (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet r)
      (hv : (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
          ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) x b ∈
        (negGradientFlow g hf).unstableSet r ∩ (negGradientFlow g hf).stableSet q) :
      (IsLocalMax (φ x) x ↔
        weberSign g hf hp hr op (o ⟨r, hr.mem_criticalPoints⟩) hk₁ hu *
          weberSign g hf hr hq (o ⟨r, hr.mem_criticalPoints⟩) oq hk₂ hv = 1) ∧
      (IsLocalMin (φ x) x ↔
        weberSign g hf hp hr op (o ⟨r, hr.mem_criticalPoints⟩) hk₁ hu *
          weberSign g hf hr hq (o ⟨r, hr.mem_criticalPoints⟩) oq hk₂ hv =
          -1) := by
    obtain ⟨hmin, hmax⟩ := hQ x r hr hxr hk₁ hk₂ hu hv
    exact hφ.isLocalMax_iff_and_isLocalMin_iff_of_forall_exists_homeomorph_Ico
      (Module.finrank_self ℝ) hBm hXm (hmemB x r hxr) (Int.isUnit_iff.1 <| IsUnit.mul
        (Int.isUnit_iff.2 (h.weberSign_eq_one_or_eq_neg_one hf hp hr _ _ hk₁ hu))
        (Int.isUnit_iff.2 (h.weberSign_eq_one_or_eq_neg_one hf hr hq _ _ hk₂ hv))) hmax hmin
  -- So the two sets are the local minima and the local maxima in `B`, which are as many.
  have hset (ε : ℤ) (P : (negGradientFlow g hf).brokenTrajectorySpace f c p q → Prop)
      (hP : ∀ (x : (negGradientFlow g hf).brokenTrajectorySpace f c p q) (r : M)
        (hr : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f r),
        negGradientBrokenTrajectoryBreaks g hf c p q (x : c ⁻¹' Ioo (f q) (f p) → M) = {r} →
        ∀ (hk₁ : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f r + 1)
          (hk₂ : manifoldMorseIndex 𝓘(ℝ, E) f r = manifoldMorseIndex 𝓘(ℝ, E) f q + 1)
          (hu : (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
              ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) x a ∈
            (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet r)
          (hv : (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
              ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) x b ∈
            (negGradientFlow g hf).unstableSet r ∩ (negGradientFlow g hf).stableSet q),
          (P x ↔ weberSign g hf hp hr op (o ⟨r, hr.mem_criticalPoints⟩) hk₁ hu *
            weberSign g hf hr hq (o ⟨r, hr.mem_criticalPoints⟩) oq hk₂ hv = ε)) :
      {x : (negGradientFlow g hf).brokenTrajectorySpace f c p q | ∃ (r : M)
        (hr : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f r),
        negGradientBrokenTrajectoryBreaks g hf c p q (x : c ⁻¹' Ioo (f q) (f p) → M) = {r} ∧
        ∃ (hk₁ : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f r + 1)
          (hk₂ : manifoldMorseIndex 𝓘(ℝ, E) f r = manifoldMorseIndex 𝓘(ℝ, E) f q + 1)
          (hu : (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
              ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) x a ∈
            (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet r)
          (hv : (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
              ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) x b ∈
            (negGradientFlow g hf).unstableSet r ∩ (negGradientFlow g hf).stableSet q),
          weberSign g hf hp hr op (o ⟨r, hr.mem_criticalPoints⟩) hk₁ hu *
            weberSign g hf hr hq (o ⟨r, hr.mem_criticalPoints⟩) oq hk₂ hv = ε} =
        {x ∈ B | P x} := by
    ext x
    refine ⟨fun ⟨r, hr, hxr, hk₁, hk₂, hu, hv, hε⟩ ↦
      ⟨hmemB x r hxr, (hP x r hr hxr hk₁ hk₂ hu hv).2 hε⟩, fun ⟨hx, hPx⟩ ↦ ?_⟩
    -- A point of `B` is broken once, at a point of the middle index, with pieces on the right sets.
    obtain ⟨r, hxr⟩ :=
      h.exists_negGradientBrokenTrajectoryBreaks_eq_singleton hmorse hg hf hk hdense hc x hx
    have hr := hmorse.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
      ((mem_negGradientBrokenTrajectoryBreaks g hf).1 (hxr ▸ mem_singleton r)).1
    obtain ⟨hk₁, hk₂, hu, hv⟩ :=
      h.manifoldMorseIndex_eq_add_one_and_brokenTrajectoryLevelPoint_mem hmorse hp hq hk hdense
        ha hb hab x hxr
    exact ⟨r, hr, hxr, hk₁, hk₂, hu, hv, (hP x r hr hxr hk₁ hk₂ hu hv).1 hPx⟩
  rw [hset (-1) (fun x ↦ IsLocalMin (φ x) x) fun x r hr hxr hk₁ hk₂ hu hv ↦
      (hread x r hr hxr hk₁ hk₂ hu hv).2,
    hset 1 (fun x ↦ IsLocalMax (φ x) x) fun x r hr hxr hk₁ hk₂ hu hv ↦
      (hread x r hr hxr hk₁ hk₂ hu hv).1]
  exact (ncard_setOf_isLocalMax_eq_ncard_setOf_isLocalMin_of_forall_exists_homeomorph_Ico
    (Module.finrank_self ℝ) hBm hXm hφ).symm

/-- **Weber's signs cancel over the broken index-two trajectories.** Let the negative gradient of a
Morse function `f` (of class `C³`) for `g` be Morse–Smale, with the Riemannian structure of `g`,
let `p` and `r` be critical points with `ind p = ind r + 2`, and let `o s` be an orientation of
the unstable tangent space at each critical point `s`. Then the sum,
over the critical points `q` with `ind q = ind r + 1`, the points `u` of the middle-level slice of
trajectories from `p` to `q` and the points `v` of that from `q` to `r`, of
`weberSign (o p) (o q) u * weberSign (o q) (o r) v` is zero.

The pairs `(u, v)` are, through their points on two levels, the broken trajectories from `p` to
`r` with a break, and the sum is the number of those of product `1` minus the number of those of
product `-1`, which are as many by
`IsMorseSmaleGradient.ncard_setOf_weberSign_mul_weberSign_eq_neg_one_eq_ncard_setOf_eq_one`. This
is Tau Ceti's `IsMorseSmale.finsum_mem_brokenTrajectorySign_eq_zero`, in the namespace
`TauCeti.IsAdaptedPseudoGradient`, for the negative gradient of `f` and Weber's signs. -/
theorem IsMorseSmaleGradient.sum_weberSign_mul_weberSign_eq_zero
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (h : IsMorseSmaleGradient g f) (hmorse : IsMorse 𝓘(ℝ, E) f)
    (hg : ‹Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)› = ⟨g.toRiemannianMetric⟩)
    {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} (hf₃ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 3 f)
    (p r : criticalPoints 𝓘(ℝ, E) f)
    (o : (s : criticalPoints 𝓘(ℝ, E) f) →
      Orientation ℝ (unstableTangent g hf s) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f s)))
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f r + 2) :
    ∑ᶠ q : {q : criticalPoints 𝓘(ℝ, E) f //
        manifoldMorseIndex 𝓘(ℝ, E) f q = manifoldMorseIndex 𝓘(ℝ, E) f r + 1},
      ∑ᶠ u : negGradientTrajectorySlice g hf p q, ∑ᶠ v : negGradientTrajectorySlice g hf q r,
        weberSign g hf
            (hmorse.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints p.property)
            (hmorse.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints q.val.property)
            (o p) (o q.val) (by rw [hk, q.property])
            (negGradientTrajectorySlice_subset g hf _ _ u.property) *
          weberSign g hf
            (hmorse.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints q.val.property)
            (hmorse.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints r.property)
            (o q.val) (o r) q.property
            (negGradientTrajectorySlice_subset g hf _ _ v.property) = 0 := by
  classical
  have hp := hmorse.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints p.property
  have hr := hmorse.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints r.property
  have hQ (q : {q : criticalPoints 𝓘(ℝ, E) f //
      manifoldMorseIndex 𝓘(ℝ, E) f q = manifoldMorseIndex 𝓘(ℝ, E) f r + 1}) :=
    hmorse.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints q.val.property
  -- The product of Weber's signs, as a function of the middle point `q` and the two points.
  set w : M → M → M → ℤ := fun q u v ↦
    if hq : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f q ∧
        manifoldMorseIndex 𝓘(ℝ, E) f q = manifoldMorseIndex 𝓘(ℝ, E) f r + 1 ∧
        u ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∧
        v ∈ (negGradientFlow g hf).unstableSet q ∩ (negGradientFlow g hf).stableSet r then
      weberSign g hf hp hq.1 (o p) (o ⟨q, hq.1.mem_criticalPoints⟩) (by omega) hq.2.2.1 *
        weberSign g hf hq.1 hr (o ⟨q, hq.1.mem_criticalPoints⟩) (o r) hq.2.1 hq.2.2.2
    else 0 with hw
  -- It is constant along the trajectories of `u` and of `v`.
  have hwu (q u v : M) (t : ℝ) : w q (negGradientFlow g hf t u) v = w q u v := by
    simp only [hw, (Flow.isInvariant_unstableSet_inter_stableSet _ (p : M) q).flow_apply_mem_iff]
    split_ifs with hq
    exacts [congrArg (· * _) (weberSign_negGradientFlow hf hp hq.1 _ _ _ hq.2.2.1 t), rfl]
  have hwv (q u v : M) (t : ℝ) : w q u (negGradientFlow g hf t v) = w q u v := by
    simp only [hw, (Flow.isInvariant_unstableSet_inter_stableSet _ q (r : M)).flow_apply_mem_iff]
    split_ifs with hq
    exacts [congrArg (_ * ·) (weberSign_negGradientFlow hf hq.1 hr _ _ _ hq.2.2.2 t), rfl]
  refine (finsum_congr (g := fun q : {q : criticalPoints 𝓘(ℝ, E) f //
      manifoldMorseIndex 𝓘(ℝ, E) f q = manifoldMorseIndex 𝓘(ℝ, E) f r + 1} ↦
    ∑ᶠ u ∈ negGradientTrajectorySlice g hf p q, ∑ᶠ v ∈ negGradientTrajectorySlice g hf q r,
      w q u v) fun q ↦ ?_).trans ?_
  · rw [← finsum_set_coe_eq_finsum_mem]
    refine finsum_congr fun u ↦ ?_
    rw [← finsum_set_coe_eq_finsum_mem]
    refine finsum_congr fun v ↦ ?_
    simp only [hw]
    rw [dite_eq_left ⟨hQ q, q.property, negGradientTrajectorySlice_subset g hf _ _ u.property,
      negGradientTrajectorySlice_subset g hf _ _ v.property⟩]
  -- A middle point with a pair of trajectories has its value strictly between `f r` and `f p`.
  have hzero (q : {q : criticalPoints 𝓘(ℝ, E) f //
      manifoldMorseIndex 𝓘(ℝ, E) f q = manifoldMorseIndex 𝓘(ℝ, E) f r + 1})
      (hq : f q ∉ Ioo (f r) (f p)) :
      ∑ᶠ u ∈ negGradientTrajectorySlice g hf p q, ∑ᶠ v ∈ negGradientTrajectorySlice g hf q r,
        w q u v = 0 :=
    finsum_mem_eq_zero_of_forall_eq_zero fun u hu ↦ finsum_mem_eq_zero_of_forall_eq_zero
      fun v hv ↦ by
        have hu' := mem_Ioo_of_mem_unstableSet_inter_stableSet_negGradientFlow g hf
          (fun h' ↦ by rw [h', q.property] at hk; omega)
          (negGradientTrajectorySlice_subset g hf _ _ hu)
        have hv' := mem_Ioo_of_mem_unstableSet_inter_stableSet_negGradientFlow g hf
          (fun h' ↦ by have := q.property; rw [h'] at this; omega)
          (negGradientTrajectorySlice_subset g hf _ _ hv)
        exact (hq ⟨hv'.1.trans hv'.2, hu'.1.trans hu'.2⟩).elim
  by_cases hlt : f r < f p
  swap
  · exact finsum_eq_zero_of_forall_eq_zero fun q ↦ hzero q fun h' ↦ hlt (h'.1.trans h'.2)
  -- Two levels `b < a` around the critical values between `f r` and `f p`, and countably many
  -- levels, dense and not critical.
  obtain ⟨a, b, hb, hba, ha, hab⟩ := hmorse.exists_lt_lt_forall_mem_Ioo hlt
  obtain ⟨ι, _, c, hc', hdense'⟩ := hmorse.exists_levels
  have hdense := hdense' p r
  have hc : ∀ i : c ⁻¹' Ioo (f r) (f p), ∀ s ∈ criticalPoints 𝓘(ℝ, E) f, f s ≠ c i :=
    fun i s hs ↦ (hc' i ⟨s, hs⟩).symm
  -- The points broken at `q`, and the product of Weber's signs at a point broken once.
  set B : M → Set ((negGradientFlow g hf).brokenTrajectorySpace f c p r) := fun q ↦
    {x | negGradientBrokenTrajectoryBreaks g hf c p r (x : c ⁻¹' Ioo (f r) (f p) → M) = {q}}
    with hB
  set G : (negGradientFlow g hf).brokenTrajectorySpace f c p r → ℤ := fun x ↦
    ∑ᶠ s ∈ negGradientBrokenTrajectoryBreaks g hf c p r (x : c ⁻¹' Ioo (f r) (f p) → M),
      w s ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p r
          ((c ⁻¹' Ioo (f r) (f p)).domRestrict c) x a)
        ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p r
          ((c ⁻¹' Ioo (f r) (f p)).domRestrict c) x b) with hG
  have hGw (x : (negGradientFlow g hf).brokenTrajectorySpace f c p r) (s : M)
      (hs : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f s) (hxs : x ∈ B s)
      (hk₁ : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f s + 1)
      (hk₂ : manifoldMorseIndex 𝓘(ℝ, E) f s = manifoldMorseIndex 𝓘(ℝ, E) f r + 1)
      (hu : (negGradientFlow g hf).brokenTrajectoryLevelPoint f p r
          ((c ⁻¹' Ioo (f r) (f p)).domRestrict c) x a ∈
        (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet s)
      (hv : (negGradientFlow g hf).brokenTrajectoryLevelPoint f p r
          ((c ⁻¹' Ioo (f r) (f p)).domRestrict c) x b ∈
        (negGradientFlow g hf).unstableSet s ∩ (negGradientFlow g hf).stableSet r) :
      G x = weberSign g hf hp hs (o p) (o ⟨s, hs.mem_criticalPoints⟩) hk₁ hu *
        weberSign g hf hs hr (o ⟨s, hs.mem_criticalPoints⟩) (o r) hk₂ hv := by
    simp only [hG, hB, mem_ofPred_eq] at hxs ⊢
    rw [hxs, finsum_mem_singleton, hw]
    exact dite_eq_left ⟨hs, hk₂, hu, hv⟩
  -- For each middle point `q`, the pairs of trajectories through `q` are the points broken at `q`.
  have hper (q : {q : criticalPoints 𝓘(ℝ, E) f //
      manifoldMorseIndex 𝓘(ℝ, E) f q = manifoldMorseIndex 𝓘(ℝ, E) f r + 1}) :
      (B q).Finite ∧
        ∑ᶠ u ∈ negGradientTrajectorySlice g hf p q, ∑ᶠ v ∈ negGradientTrajectorySlice g hf q r,
          w q u v = ∑ᶠ x ∈ B q, G x := by
    by_cases hqI : f q ∈ Ioo (f r) (f p)
    swap
    · have hE : B q = ∅ := eq_empty_of_forall_notMem fun x hx ↦ hqI <|
        mem_Ioo_of_mem_negGradientBrokenTrajectoryBreaks g hf
          (Flow.mem_brokenTrajectorySpace.1 x.property).2
          (by simp only [hB, mem_ofPred_eq] at hx; exact hx ▸ mem_singleton _)
      rw [hE, hzero q hqI, finsum_mem_empty]
      exact ⟨finite_empty, rfl⟩
    have hqab := hab q q.val.property hqI
    have hbij := h.bijOn_brokenTrajectoryLevelPoint_of_breaks_eq_singleton (hf := hf) hmorse hp hr
      hk hdense hc ha hb hba hab q.val.property q.property
    have hA := h.finite_unstableSet_inter_stableSet_inter_level hf hmorse (p := (p : M)) (r := q)
      (by rw [hk, q.property]) a
    have hB' := h.finite_unstableSet_inter_stableSet_inter_level hf hmorse q.property b
    refine ⟨Finite.of_finite_image (hbij.image_eq ▸ hA.prod hB') hbij.injOn, ?_⟩
    rw [finsum_mem_negGradientTrajectorySlice_eq_of_level g hf _ ⟨hqab.2, ha⟩
        fun u _ t ↦ finsum_mem_congr rfl fun v _ ↦ hwu q u v t,
      finsum_mem_congr rfl fun u _ ↦ finsum_mem_negGradientTrajectorySlice_eq_of_level g hf _
        ⟨hb, hqab.1⟩ fun v _ t ↦ hwv q u v t,
      finsum_mem_eq_of_bijOn _ hbij (g := fun uv ↦ w q uv.1 uv.2) fun x hx ↦ by
        simp only [hG, mem_ofPred_eq] at hx ⊢
        rw [hx, finsum_mem_singleton],
      show _ ×ˢ _ = ((hA.toFinset ×ˢ hB'.toFinset : Finset (M × M)) : Set (M × M)) by ext; simp,
      finsum_mem_coe_finset, Finset.sum_product, finsum_mem_eq_finite_toFinset_sum _ hA]
    exact Finset.sum_congr rfl fun u _ ↦ finsum_mem_eq_finite_toFinset_sum _ hB'
  -- Summing over `q`: the points with a break, counted with the product of Weber's signs.
  have := hmorse.finite_criticalPoints.to_subtype
  have hdisj : (univ : Set {q : criticalPoints 𝓘(ℝ, E) f //
      manifoldMorseIndex 𝓘(ℝ, E) f q = manifoldMorseIndex 𝓘(ℝ, E) f r + 1}).PairwiseDisjoint
      fun q ↦ B q := fun q _ q' _ hne ↦ disjoint_left.2 fun x hx hx' ↦
    hne <| by
      simp only [hB, mem_ofPred_eq] at hx hx'
      exact Subtype.ext (Subtype.ext (singleton_injective (hx.symm.trans hx')))
  set U := ⋃ q ∈ (univ : Set {q : criticalPoints 𝓘(ℝ, E) f //
      manifoldMorseIndex 𝓘(ℝ, E) f q = manifoldMorseIndex 𝓘(ℝ, E) f r + 1}), B q with hU
  -- The points of `U` are broken once, at a middle point, with the right pieces.
  have hpiece := fun x (q : M) (hxq : x ∈ B q) ↦
    h.manifoldMorseIndex_eq_add_one_and_brokenTrajectoryLevelPoint_mem hmorse hp hr hk hdense ha hb
      hab x hxq
  have hpm (x) (hx : x ∈ U) : G x = 1 ∨ G x = -1 := by
    obtain ⟨q, -, hxq⟩ := mem_iUnion₂.1 hx
    obtain ⟨hk₁, hk₂, hu, hv⟩ := hpiece x q hxq
    have hq := hQ q
    rw [hGw x q hq hxq hk₁ hk₂ hu hv]
    exact Int.isUnit_iff.1 <| IsUnit.mul
      (Int.isUnit_iff.2 (h.weberSign_eq_one_or_eq_neg_one hf hp hq _ _ hk₁ hu))
      (Int.isUnit_iff.2 (h.weberSign_eq_one_or_eq_neg_one hf hq hr _ _ hk₂ hv))
  rw [← finsum_mem_univ, finsum_mem_congr rfl fun q _ ↦ (hper q).2,
    ← finsum_mem_biUnion hdisj finite_univ fun q _ ↦ (hper q).1, ← hU,
    finsum_mem_eq_ncard_sub_ncard (finite_univ.biUnion fun q _ ↦ (hper q).1) hpm, sub_eq_zero]
  -- The points of `U` of product `ε` are those that the oriented count counts.
  convert (congrArg (Nat.cast : ℕ → ℤ)
    (h.ncard_setOf_weberSign_mul_weberSign_eq_neg_one_eq_ncard_setOf_eq_one hmorse hg hf₃ hp hr o
      hk hdense hc ha hb hba hab)).symm using 3 <;>
  · ext x
    refine ⟨fun ⟨hx, hε⟩ ↦ ?_, fun ⟨s, hs, hxs, hk₁, hk₂, hu, hv, hε⟩ ↦
      ⟨mem_iUnion₂.2 ⟨⟨⟨s, hs.mem_criticalPoints⟩, hk₂⟩, mem_univ _, hxs⟩,
        (hGw x s hs hxs hk₁ hk₂ hu hv).trans hε⟩⟩
    obtain ⟨q, -, hxq⟩ := mem_iUnion₂.1 hx
    obtain ⟨hk₁, hk₂, hu, hv⟩ := hpiece x q hxq
    exact ⟨q, hQ q, hxq, hk₁, hk₂, hu, hv, (hGw x q (hQ q) hxq hk₁ hk₂ hu hv).symm.trans hε⟩

end SymplecticGeometry

end
