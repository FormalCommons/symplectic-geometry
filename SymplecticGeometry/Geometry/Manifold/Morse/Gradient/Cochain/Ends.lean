/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.BrokenTrajectory.Breaks
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.MorseSmale
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.Broken.End.Coordinate
import SymplecticGeometry.Geometry.Manifold.Instances.HalfLine.Charts
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Corners
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Trajectory
import SymplecticGeometry.Topology.Bases
import TauCeti.Geometry.Manifold.Boundary.EndpointCoordinate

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

end SymplecticGeometry

end
