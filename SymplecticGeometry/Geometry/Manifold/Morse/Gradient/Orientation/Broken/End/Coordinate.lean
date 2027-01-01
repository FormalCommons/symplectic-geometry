/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.Broken.End.Sign
public import TauCeti.Analysis.SpecialFunctions.Exp.Negative
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Corners
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Trajectory
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Transversality
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.TangentCone.Curve

/-!
# The signed factor `e^{-T}` at an end of a one-dimensional space of broken trajectories

Let the negative gradient of a Morse function `f` for `g` be Morse–Smale, and `p`, `q` critical
points with `ind p = ind q + 2`, so that the space of broken trajectories from `p` to `q` is one
dimensional. Let `w₀` be a point of it broken once, at `r`, and `b < f r < a` levels between
`f q` and `f p`. Let `εᵤ`, `εᵥ` be the signs of the orientations
`unstableSetInterStableSetLevelOrientation` of the two pieces of `w₀`, as in
`Orientation/Broken/End/Sign.lean`, and `T w` the transit time of `w` from the level `a` to the
level `b`. This file studies the function

  `s w = εᵤ εᵥ · e^{-T w}`,

written with `ENNReal.expNeg`, which is `0` where `T w = ∞`. It is continuous on the space of
broken trajectories (`continuousOn_expNeg_brokenTrajectoryTransitTime_negGradientFlow`).

## Main results

In the namespace `SymplecticGeometry.IsMorseSmaleGradient`:

* `units_mul_expNeg_brokenTrajectoryTransitTime_eq_zero_and_eventually_pos`: `s w₀ = 0`, and `s`
  has at `w₀` a strict local minimum on the space of broken trajectories if `εᵤ εᵥ > 0`, a
  strict local maximum if `εᵤ εᵥ < 0`. Near `w₀` the other points are unbroken
  (`IsMorseSmaleGradient.eventually_mem_trajectoryRecords_of_manifoldMorseIndex_eq_add_two`), so
  their transit time is finite.
* `eventually_mvfderiv_units_mul_exp_neg_levelCrossingTime_lt_zero_of_tendsto`: along unbroken
  records `w n → w₀`, eventually `s (w n) = εᵤ εᵥ · e^{-t(yₙ)}`, where `yₙ` is the
  point of `w n` on the level `a` and `t` the time to the level `b`
  (`Flow.levelCrossingTime`), and the derivative of `y ↦ εᵤ εᵥ · e^{-t(y)}` at `yₙ` along a
  vector positive for `unstableSetInterStableSetLevelOrientation` of `p`, `q` is negative. So the
  coordinate `s` *decreases* along the orientation at the unbroken trajectories near `w₀`.
* `eventually_eventually_units_mul_levelCrossingTime_lt_iff_and_of_tendsto`: the same fact read as
  an order. For a family `G` with `G z` increasing along the orientation of the level slice
  `S = W^u(p) ∩ W^s(q) ∩ f ⁻¹' {a}` at each `z ∈ S`, eventually `εᵤ εᵥ · t` orders `S` near `yₙ` as
  `G yₙ` does, on both sides of `yₙ`.

The sign of the derivative comes from
`eventually_units_mul_mvfderiv_levelCrossingTime_pos_of_tendsto_brokenTrajectorySpace`, where the
time to the level `b` increases along the orientation with exactly the sign `εᵤ εᵥ`, and from
the chain rule `d(e^{-t}) = -e^{-t} dt` (`TauCeti.mvfderiv_scalar_comp`).

These are the facts that turn `s` into a coordinate at the end `w₀` compatible with the
orientations, as Tau Ceti does for an adapted pseudo-gradient, in the namespace
`TauCeti.IsAdaptedPseudoGradient`, with
`IsMorseSmale.eventually_pos_negativeCoord_toChart_flow_nhdsWithin_closure`
(`Morse/Boundary/Broken/End.lean`) and `exists_isOrientingCoordinates_closure_morseTrajectoryPairs`.
The strict extremum here adapts the first of these: near the broken end the other points are
unbroken, and there the coordinate has a sign; the factor `e^{-T}` of the transit time takes the
place of Tau Ceti's leaving coordinate in a Morse chart.

The order follows Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.eventually_eventually_mul_lt_iff_and_of_mvfderiv_pos`
(`Morse/Boundary/Broken/LeavingCoordinate.lean`), with the time `t` in place of the leaving
coordinate: a slice chart of `S` at `yₙ`
(`IsMorseSmaleGradient.exists_isSliceChart_unstableSet_inter_stableSet_level_finrank`) and
`TauCeti.IsSliceChart.eventually_mul_lt_iff_and_of_mvfderiv_pos` compare `εᵤ εᵥ · t` with `G yₙ`
along a positive vector of the tangent line.

## References

* [J. Weber, *The Morse–Witten complex via dynamical systems*, Expo. Math. 24 (2006),
  127–159][Weber2006], §3.4 (orientations of the connecting manifolds).
-/

public section

open Bundle Filter Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology NNReal ENNReal

namespace SymplecticGeometry

namespace IsMorseSmaleGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ} {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f}

/-- **The signed factor `e^{-T}` has a strict local extremum at a once-broken trajectory.** Under
the hypotheses of `IsMorseSmaleGradient.exists_chartedSpace_brokenTrajectorySpace`, with `p`, `q`
for `x`, `y`, `c` for `lv` and `ind p = ind q + 2`, let the point `w₀` of the space of broken
trajectories from `p` to `q` be broken once, at `r`, and let
`b < f r < a` be levels strictly between `f q` and `f p`. Let `ε` be a unit, and
`s w = ε · e^{-T w}` (with `ENNReal.expNeg`), where `T w` is the transit time of `w` from the level
`a` to the level `b`. Then `s w₀ = 0`, and every other point `w` near `w₀` has `0 < ε · s w`: so
`s` has at `w₀` a strict local minimum on the space of broken trajectories if `0 < ε`, and a
strict local maximum if `ε < 0`. With `ε = εᵤ εᵥ` this is the extremum at the end `w₀`. -/
theorem units_mul_expNeg_brokenTrajectoryTransitTime_eq_zero_and_eventually_pos
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (h : IsMorseSmaleGradient g f) (hmorse : IsMorse 𝓘(ℝ, E) f)
    (hg : ‹RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)› = ⟨g.toRiemannianMetric⟩)
    {p q r : M} {a b : ℝ}
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 2)
    {ι : Type*} {c : ι → ℝ} (hdense : Ioo (f q) (f p) ⊆ closure (range c))
    (hc : ∀ i : c ⁻¹' Ioo (f q) (f p), ∀ s ∈ criticalPoints 𝓘(ℝ, E) f, f s ≠ c i)
    {w₀ : c ⁻¹' Ioo (f q) (f p) → M}
    (hw₀ : w₀ ∈ (negGradientFlow g hf).brokenTrajectorySpace f c p q)
    (hrc : r ∈ criticalPoints 𝓘(ℝ, E) f)
    (hr₀ : (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
      ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w₀ (f r) = r)
    (honce : ∀ s ∈ criticalPoints 𝓘(ℝ, E) f, (negGradientFlow g hf).brokenTrajectoryLevelPoint
      f p q ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w₀ (f s) = s →
        f s ∈ Ioo (f q) (f p) → s = r)
    (ha : a ∈ Ioo (f r) (f p)) (hb : b ∈ Ioo (f q) (f r)) (ε : ℝˣ) :
    (ε : ℝ) * (ENNReal.expNeg ((negGradientFlow g hf).brokenTrajectoryTransitTime f p q
        ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w₀ a b) : ℝ) = 0 ∧
      ∀ᶠ w in 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f c p q] w₀, w ≠ w₀ →
        0 < (ε : ℝ) * ((ε : ℝ) * (ENNReal.expNeg ((negGradientFlow g hf).brokenTrajectoryTransitTime
          f p q ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w a b) : ℝ)) := by
  have hpr : r ≠ p := fun h ↦ (ha.1.trans ha.2).ne (by rw [h])
  have hrq : r ≠ q := fun h ↦ (hb.1.trans hb.2).ne' (by rw [h])
  have ha' : a ∈ Ioo (f q) (f p) := ⟨hb.1.trans (hb.2.trans ha.1), ha.2⟩
  have hb' : b ∈ Ioo (f q) (f p) := ⟨hb.1, hb.2.trans (ha.1.trans ha.2)⟩
  have hba : b < a := hb.2.trans ha.1
  refine ⟨?_, ?_⟩
  · -- The transit time of `w₀` past its break is infinite.
    rw [(brokenTrajectoryTransitTime_negGradientFlow_eq_top_iff g hf hdense hw₀
      (Ioo_subset_Icc_self ha') (Ioo_subset_Icc_self hb') ⟨hb.2, ha.1⟩
      fun s hs hs₀ hsI ↦ by
        rw [honce s hs hs₀ ⟨hb'.1.trans_le hsI.1, hsI.2.trans_lt ha'.2⟩]).2 (hr₀.symm ▸ hrc)]
    simp
  · filter_upwards [h.eventually_mem_trajectoryRecords_of_manifoldMorseIndex_eq_add_two hmorse hg hf
      hk hdense hc hw₀ ⟨r, (mem_negGradientBrokenTrajectoryBreaks g hf).2 ⟨hrc, hpr, hrq, hr₀⟩⟩]
      with w hw hne
    have hT := brokenTrajectoryTransitTime_negGradientFlow_ne_top_of_mem_trajectoryRecords g hf
      hdense (hw hne) ha' hb' hba
    have hpos : 0 < (ENNReal.expNeg ((negGradientFlow g hf).brokenTrajectoryTransitTime f p q
        ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w a b) : ℝ) :=
      NNReal.coe_pos.2 (pos_iff_ne_zero.2 (ENNReal.expNeg_eq_zero_iff.not.2 hT))
    rw [← mul_assoc]
    exact mul_pos (mul_self_pos.2 ε.ne_zero) hpos

/-- **The signed factor `e^{-T}` decreases along the orientation near a once-broken trajectory.**
Under the hypotheses of
`eventually_units_mul_mvfderiv_levelCrossingTime_pos_of_tendsto_brokenTrajectorySpace`, write `T w`
for the transit time of `w` from the level `a` to the level `b`, `yₙ` for the point of `w n` on the
level `a`, and `t` for the time to the level `b`, `Flow.levelCrossingTime φ f b`. Then eventually
`yₙ ∈ W^u(p) ∩ W^s(q)`, `e^{-T (w n)} = e^{-t(yₙ)}`, and for every basis `b'` of the line tangent
to the level slice of `W^u(p) ∩ W^s(q)` at `yₙ` whose orientation is
`unstableSetInterStableSetLevelOrientation` of `p`, `q`, the derivative of
`y ↦ εᵤ εᵥ · e^{-t(y)}` at `yₙ` along `b' 0` is negative. So the coordinate `εᵤ εᵥ · e^{-T}` at
the end decreases along the orientation of the unbroken trajectories near it. -/
theorem eventually_mvfderiv_units_mul_exp_neg_levelCrossingTime_lt_zero_of_tendsto
    (h : IsMorseSmaleGradient g f) (hf₃ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 3 f) {ι : Type*}
    {c : ι → ℝ} {p r q : M} {a b : ℝ}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hr : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f r)
    (hq : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f q)
    (op : Orientation ℝ (unstableTangent g hf p) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    (or : Orientation ℝ (unstableTangent g hf r) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f r)))
    (oq : Orientation ℝ (unstableTangent g hf q) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 2)
    {w₀ : c ⁻¹' Ioo (f q) (f p) → M}
    (hisol : ∀ s ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 s, y ∈ criticalPoints 𝓘(ℝ, E) f → y = s)
    (hdense : Ioo (f q) (f p) ⊆ closure (range c))
    (hw₀ : w₀ ∈ (negGradientFlow g hf).brokenTrajectorySpace f c p q)
    (hr₀ : (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
      ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w₀ (f r) = r)
    (honce : ∀ s ∈ criticalPoints 𝓘(ℝ, E) f, (negGradientFlow g hf).brokenTrajectoryLevelPoint
      f p q ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w₀ (f s) = s →
        f s ∈ Ioo (f q) (f p) → s = r)
    (ha : a ∈ Ioo (f r) (f p)) (hb : b ∈ Ioo (f q) (f r))
    {w : ℕ → c ⁻¹' Ioo (f q) (f p) → M} (hw : Tendsto w atTop (𝓝 w₀))
    (hwR : ∀ᶠ n in atTop, w n ∈ (negGradientFlow g hf).trajectoryRecords f p q
      ((c ⁻¹' Ioo (f q) (f p)).domRestrict c)) {εu εv : ℝˣ}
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
        εv • positiveOrientation) :
    ∀ᶠ n in atTop, ∃ hyn : (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
        ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) (w n) a ∈
          (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q,
      (ENNReal.expNeg ((negGradientFlow g hf).brokenTrajectoryTransitTime f p q
          ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) (w n) a b) : ℝ) =
        Real.exp (-Flow.levelCrossingTime (negGradientFlow g hf) f b
          ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
            ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) (w n) a)) ∧
      ∀ b' : Module.Basis (Fin 1) ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
          f ⁻¹' {f ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
            ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) (w n) a)})
        ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
          ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) (w n) a))),
      b'.orientation = h.unstableSetInterStableSetLevelOrientation hf hp hq op oq (k := 1)
        (by omega) ⟨hyn, rfl⟩ →
      mvfderiv 𝓘(ℝ, E) (fun y ↦ ((εu * εv : ℝˣ) : ℝ) *
          Real.exp (-Flow.levelCrossingTime (negGradientFlow g hf) f b y))
        ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
          ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) (w n) a) (b' 0).val < 0 := by
  -- The chain rule: the derivative of `εᵤ εᵥ e^{-t}` is `-εᵤ εᵥ e^{-t} dt`.
  have hchain (x : M) (v : TangentSpace 𝓘(ℝ, E) x)
      (hD : 0 < ((εu * εv : ℝˣ) : ℝ) *
        mvfderiv 𝓘(ℝ, E) (Flow.levelCrossingTime (negGradientFlow g hf) f b) x v) :
      mvfderiv 𝓘(ℝ, E) (fun y ↦ ((εu * εv : ℝˣ) : ℝ) *
        Real.exp (-Flow.levelCrossingTime (negGradientFlow g hf) f b y)) x v < 0 := by
    set t := Flow.levelCrossingTime (negGradientFlow g hf) f b
    have hdiff := mdifferentiableAt_of_mvfderiv_apply_ne_zero (right_ne_zero_of_mul hD.ne')
    have hφ : HasDerivAt (fun s : ℝ ↦ ((εu * εv : ℝˣ) : ℝ) * Real.exp (-s))
        (((εu * εv : ℝˣ) : ℝ) * (Real.exp (-t x) * -1)) (t x) :=
      ((hasDerivAt_neg _).exp).const_mul _
    rw [show (fun y ↦ ((εu * εv : ℝˣ) : ℝ) * Real.exp (-t y)) =
        (fun s : ℝ ↦ ((εu * εv : ℝˣ) : ℝ) * Real.exp (-s)) ∘ t from rfl,
      mvfderiv_scalar_comp hdiff hφ.differentiableAt, hφ.deriv]
    simp only [smul_apply, smul_eq_mul]
    have he := Real.exp_pos (-t x)
    nlinarith
  obtain ⟨-, -, -, -, -, -, hev⟩ :=
    tendsto_brokenTrajectoryLevelPoint_negGradientFlow_and_transitTime g hf hisol hdense hw₀ hr₀
      hr.mem_criticalPoints honce ha hb hw hwR
  have hpq : p ≠ q := (Flow.mem_brokenTrajectorySpace.1 hw₀).1
  have hb' : b ∈ Icc (f q) (f p) := ⟨hb.1.le, (hb.2.trans (ha.1.trans ha.2)).le⟩
  have hS :=
    h.eventually_units_mul_mvfderiv_levelCrossingTime_pos_of_tendsto_brokenTrajectorySpace
      hf₃ hp hr hq op or oq hk hisol hdense hw₀ hr₀ honce ha hb hw hwR hεu hεv
  filter_upwards [hS, hev, hwR] with n hSn hevn hwn
  obtain ⟨hyn, hpos⟩ := hSn
  obtain ⟨-, hT, hflow⟩ := hevn
  refine ⟨hyn, ?_, fun b' hb'o ↦ hchain _ _ (hpos b' hb'o)⟩
  -- The time to the level `b` from `yₙ` is the transit time.
  rw [levelCrossingTime_negGradientFlow_eq g hf hpq hyn (by
      rw [hflow]
      exact apply_brokenTrajectoryLevelPoint_negGradientFlow g hf
        (trajectoryRecords_negGradientFlow_subset_brokenTrajectorySpace g hf hpq hwn) hb')]
  lift (negGradientFlow g hf).brokenTrajectoryTransitTime f p q
    ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) (w n) a b to ℝ≥0 using hT with t
  rw [ENNReal.expNeg_coe, Real.coe_toNNReal _ (Real.exp_pos _).le, ENNReal.coe_toReal]

/-- **Near a once-broken trajectory, `εᵤ εᵥ · t` orders the level slice as the orientation does.**
Under the hypotheses of
`eventually_mvfderiv_units_mul_exp_neg_levelCrossingTime_lt_zero_of_tendsto`, let `yₙ` be the
point of `w n` on the level `a`, `t` the time to the level `b`, `Flow.levelCrossingTime φ f b`,
and `S = W^u(p) ∩ W^s(q) ∩ f ⁻¹' {a}`. Let `G : M → M → ℝ` be such that at each `z ∈ S`, `G z` is
differentiable at `z` with positive derivative along each vector `b' 0` spanning the tangent line
of `S` at `z` whose orientation is `unstableSetInterStableSetLevelOrientation` of `p`, `q`. Then
eventually `yₙ ∈ S`, and for `y` in `S` near `yₙ`, `εᵤ εᵥ · t y > εᵤ εᵥ · t yₙ` exactly when
`G yₙ y > G yₙ yₙ`, and `εᵤ εᵥ · t y < εᵤ εᵥ · t yₙ` exactly when `G yₙ y < G yₙ yₙ`.

So `εᵤ εᵥ · t` increases along the orientation of the level slice at the unbroken trajectories near
`w₀`: equivalently, `εᵤ εᵥ · e^{-t}` decreases along it. This is the form of the hypothesis `hnear`
of `TauCeti.exists_orientingCoordinate_of_tendsto_atBot`, with `t` for its `κ`, once the unit
`εᵤ εᵥ` is replaced by its sign. -/
theorem eventually_eventually_units_mul_levelCrossingTime_lt_iff_and_of_tendsto
    (h : IsMorseSmaleGradient g f) (hf₃ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 3 f) {ι : Type*}
    {c : ι → ℝ} {p r q : M} {a b : ℝ}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hr : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f r)
    (hq : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f q)
    (op : Orientation ℝ (unstableTangent g hf p) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    (or : Orientation ℝ (unstableTangent g hf r) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f r)))
    (oq : Orientation ℝ (unstableTangent g hf q) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 2)
    {w₀ : c ⁻¹' Ioo (f q) (f p) → M}
    (hisol : ∀ s ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 s, y ∈ criticalPoints 𝓘(ℝ, E) f → y = s)
    (hdense : Ioo (f q) (f p) ⊆ closure (range c))
    (hw₀ : w₀ ∈ (negGradientFlow g hf).brokenTrajectorySpace f c p q)
    (hr₀ : (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
      ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w₀ (f r) = r)
    (honce : ∀ s ∈ criticalPoints 𝓘(ℝ, E) f, (negGradientFlow g hf).brokenTrajectoryLevelPoint
      f p q ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) w₀ (f s) = s →
        f s ∈ Ioo (f q) (f p) → s = r)
    (ha : a ∈ Ioo (f r) (f p)) (hb : b ∈ Ioo (f q) (f r))
    {w : ℕ → c ⁻¹' Ioo (f q) (f p) → M} (hw : Tendsto w atTop (𝓝 w₀))
    (hwR : ∀ᶠ n in atTop, w n ∈ (negGradientFlow g hf).trajectoryRecords f p q
      ((c ⁻¹' Ioo (f q) (f p)).domRestrict c)) {εu εv : ℝˣ}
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
    ∀ᶠ n in atTop, (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
        ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) (w n) a ∈
          (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
            f ⁻¹' {a} ∧
      ∀ᶠ y in 𝓝[(negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
          f ⁻¹' {a}] (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
            ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) (w n) a,
        (((εu * εv : ℝˣ) : ℝ) * Flow.levelCrossingTime (negGradientFlow g hf) f b
              ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
                ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) (w n) a) <
            ((εu * εv : ℝˣ) : ℝ) * Flow.levelCrossingTime (negGradientFlow g hf) f b y ↔
          G ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
              ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) (w n) a)
              ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
                ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) (w n) a) <
            G ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
              ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) (w n) a) y) ∧
        (((εu * εv : ℝˣ) : ℝ) * Flow.levelCrossingTime (negGradientFlow g hf) f b y <
            ((εu * εv : ℝˣ) : ℝ) * Flow.levelCrossingTime (negGradientFlow g hf) f b
              ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
                ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) (w n) a) ↔
          G ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
              ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) (w n) a) y <
            G ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
              ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) (w n) a)
              ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
                ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) (w n) a)) := by
  have hpq : p ≠ q := (Flow.mem_brokenTrajectorySpace.1 hw₀).1
  have hk₁ : manifoldMorseIndex 𝓘(ℝ, E) f p = 1 + 1 + manifoldMorseIndex 𝓘(ℝ, E) f q := by omega
  have ha' : a ∈ Icc (f q) (f p) := ⟨(hb.1.trans (hb.2.trans ha.1)).le, ha.2.le⟩
  have hS :=
    h.eventually_units_mul_mvfderiv_levelCrossingTime_pos_of_tendsto_brokenTrajectorySpace
      hf₃ hp hr hq op or oq hk hisol hdense hw₀ hr₀ honce ha hb hw hwR hεu hεv
  filter_upwards [hS, hwR] with n hSn hwn
  obtain ⟨hyn, hpos⟩ := hSn
  have hfa := apply_brokenTrajectoryLevelPoint_negGradientFlow g hf
    (trajectoryRecords_negGradientFlow_subset_brokenTrajectorySpace g hf hpq hwn) ha'
  refine ⟨⟨hyn, hfa⟩, ?_⟩
  generalize (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
    ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) (w n) a = y at hyn hpos hfa ⊢
  subst hfa
  set ε : ℝ := ((εu * εv : ℝˣ) : ℝ)
  -- A slice chart of the level slice at `y`, and a positive vector `b₀ 0` of its tangent line.
  obtain ⟨q', hq', hyq', L, hs, hL⟩ :=
    h.exists_isSliceChart_unstableSet_inter_stableSet_level_finrank hf hp hq hk₁ ⟨hyn, rfl⟩
  have hcard : Fintype.card (Fin 1) = Module.finrank ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
      ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
        f ⁻¹' {f y}) y)) := by
    rw [Fintype.card_fin, h.finrank_span_mtangentConeAt_unstableSet_inter_stableSet_level hf hp
      hq hk₁ ⟨hyn, rfl⟩]
  set b₀ := (h.unstableSetInterStableSetLevelOrientation hf hp hq op oq (k := 1) (by omega)
    ⟨hyn, rfl⟩).someBasis hcard
  have hb₀ : b₀.orientation = h.unstableSetInterStableSetLevelOrientation hf hp hq op oq (k := 1)
      (by omega) ⟨hyn, rfl⟩ :=
    Orientation.someBasis_orientation _ _
  -- The derivative of `ε t` along `b₀ 0` is positive.
  have hD : 0 < mvfderiv 𝓘(ℝ, E) (ε • Flow.levelCrossingTime (negGradientFlow g hf) f b) y
      (b₀ 0).val := by
    have hsmul (v : TangentSpace 𝓘(ℝ, E) y) :
        mvfderiv 𝓘(ℝ, E) (ε • Flow.levelCrossingTime (negGradientFlow g hf) f b) y v =
          ε * mvfderiv 𝓘(ℝ, E) (Flow.levelCrossingTime (negGradientFlow g hf) f b) y v := by
      rw [mvfderiv_const_smul_field, smul_apply, smul_eq_mul]
    exact (hpos b₀ hb₀).trans_eq (hsmul _).symm
  obtain ⟨hGd, hGpos⟩ := hG y ⟨hyn, rfl⟩
  have key := hs.eventually_mul_lt_iff_and_of_mvfderiv_pos (n := ∞) (by simp) hq' hL hyq'
    ⟨hyn, rfl⟩ (mdifferentiableAt_of_mvfderiv_apply_ne_zero hD.ne') hGd (b₀ 0).property
    (Or.inl rfl) (by simpa using hD) (hGpos b₀ hb₀)
    (κ := ε • Flow.levelCrossingTime (negGradientFlow g hf) f b)
    (.of_forall fun _ ↦ ⟨Iff.rfl, Iff.rfl⟩)
  simpa only [Int.cast_one, one_mul, Pi.smul_apply, smul_eq_mul] using key

end IsMorseSmaleGradient

end SymplecticGeometry

end
