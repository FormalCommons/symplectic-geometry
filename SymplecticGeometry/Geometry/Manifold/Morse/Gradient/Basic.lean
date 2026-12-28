/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.GradientFlow
public import TauCeti.Geometry.Manifold.Morse.Stable.Transversality
public import SymplecticGeometry.Geometry.Manifold.Riemannian.Gradient.Basic
import SymplecticGeometry.Dynamics.Flow.Orbit.Basic
import SymplecticGeometry.Dynamics.Flow.Stable
import SymplecticGeometry.Dynamics.Flow.StrictLyapunov.Basic
import SymplecticGeometry.Geometry.Manifold.Flow.Basic
import SymplecticGeometry.Geometry.Manifold.Flow.TransverseSlice
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Morse.Trajectory

/-!
# The negative gradient flow on a compact manifold

Let `M` be a compact boundaryless manifold modelled on a finite-dimensional space `E`, `g` a smooth
Riemannian metric on `M` and `f` a `C²` function. The negative gradient `-∇f` of `f` for `g` is
a `C¹` vector field (`TauCeti.Manifold.contMDiff_neg_mgradient_one`), complete since
`M` is compact (`TauCeti.isCompleteVectorField_of_compactSpace`), so it has a global flow
(`TauCeti.globalFlow`). This file defines that flow, for any metric, and gives its basic
properties. The Morse–Smale condition for it is in
`SymplecticGeometry.Geometry.Manifold.Morse.Gradient.MorseSmale`.

## Main declarations

* `SymplecticGeometry.negGradientFlow g hf`: the global flow of the negative gradient of a `C²`
  function `f` for the metric `g`, with `SymplecticGeometry.negGradientFlow_apply`; it is the
  maximal flow `flowOf` of `-∇f` (`SymplecticGeometry.flowOf_neg_mgradient_eq_negGradientFlow`),
  and its derivative at each time carries the velocity `-∇f` along the orbit
  (`SymplecticGeometry.mfderiv_negGradientFlow_apply_neg_mgradient`). It fixes the critical
  points of `f` (`SymplecticGeometry.negGradientFlow_eq_self`), so a
  critical point lies in its own stable and unstable sets
  (`SymplecticGeometry.self_mem_stableSet_negGradientFlow`,
  `SymplecticGeometry.self_mem_unstableSet_negGradientFlow`) and a critical point on the stable or
  unstable set of `c` is `c`
  (`SymplecticGeometry.eq_of_mem_criticalPoints_of_mem_stableSet_negGradientFlow`,
  `SymplecticGeometry.eq_of_mem_criticalPoints_of_mem_unstableSet_negGradientFlow`), and `f`
  decreases along its orbits, strictly along those of points that are not critical
  (`SymplecticGeometry.strictAnti_negGradientFlow_of_notMem_criticalPoints`, by Tau Ceti's
  `IsMIntegralCurve.strictAnti_comp_neg_mgradient`) and so along those that are not rest points
  (`SymplecticGeometry.strictAnti_negGradientFlow`), so it is a strict Lyapunov function of the
  flow (`SymplecticGeometry.antitone_negGradientFlow`,
  `SymplecticGeometry.negGradientFlow_apply_eq_self_of_forall_apply_eq`); in particular a point
  whose orbit converges to the same point `x` in both time directions is `x`
  (`SymplecticGeometry.eq_of_mem_unstableSet_inter_stableSet_negGradientFlow`). Its rest points are
  the critical points (`SymplecticGeometry.forall_negGradientFlow_eq_self_iff`,
  `SymplecticGeometry.setOf_forall_negGradientFlow_eq_self`), so they are
  isolated when the critical points are
  (`SymplecticGeometry.eventually_forall_negGradientFlow_eq_self_imp_eq`,
  `SymplecticGeometry.forall_eventually_forall_negGradientFlow_eq_self_imp_eq`), and near a point
  that is not critical each orbit meets a level at most once
  (`SymplecticGeometry.eventually_subsingleton_negGradientFlow_eq`) and two points of one orbit
  near it are joined by a small time
  (`SymplecticGeometry.exists_mem_nhds_forall_abs_lt_of_negGradientFlow_mem`), so near a point
  where the field crosses a slice transversally an orbit meets the slice at most once, at any
  time (`exists_mem_nhds_forall_eq_zero_of_apply_negGradientFlow_mem_of_isCompl`, from
  `Flow.exists_forall_eq_zero_of_apply_flow_mem_of_isCompl`); a point along
  whose orbit `f` is constant is critical
  (`SymplecticGeometry.mem_criticalPoints_of_forall_apply_negGradientFlow_eq`). Its time maps
  are `C^n` when `f` is `C^(n+1)` (`SymplecticGeometry.contMDiff_negGradientFlow_apply`), and
  so is the flow jointly in the time and the point
  (`SymplecticGeometry.contMDiff_negGradientFlow_uncurry`).
* `TauCeti.IsAdaptedPseudoGradient.flow_eq_negGradientFlow`: for any proof that `-∇f` is an
  adapted pseudo-gradient, such as `TauCeti.isAdaptedPseudoGradient_neg_mgradient` when `f` is
  smooth and `g` is Euclidean in a Morse chart at each critical point, its flow is the negative
  gradient flow.
* `SymplecticGeometry.negGradientFlow_smul`: multiplying `f` by a constant `c` changes the flow by
  the time change `Flow.timeChange` by `c`.
* `SymplecticGeometry.negGradientFlow_neg`: the flow for `-f` is the flow for `f` run backwards,
  by `TauCeti.globalFlow_neg`.
* `SymplecticGeometry.negGradientStableSet_eq_biUnion_stableSet`: Tau Ceti's stable set
  `TauCeti.negGradientStableSet` of a set `C` is the union of the stable sets of the points of `C`
  for `SymplecticGeometry.negGradientFlow`.

`SymplecticGeometry.negGradientFlow`, `SymplecticGeometry.negGradientFlow_apply`,
`SymplecticGeometry.negGradientFlow_eq_self` and
`SymplecticGeometry.negGradientStableSet_eq_biUnion_stableSet` follow Tau Ceti's private
declarations of the same names in `TauCeti.Geometry.Manifold.Morse.Lojasiewicz.Retraction`, for a
metric given explicitly and a compact manifold in place of a complete negative gradient.

The rescaling of the flow follows Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.flow_mul_eq_of_isMIntegralCurve`, for the negative gradient
instead of an adapted pseudo-gradient.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 2.
-/

public section

open Bundle Filter Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ}

/-- The **negative gradient flow** of a `C²` function `f` for a smooth metric `g` on a compact
boundaryless manifold: the global flow of the complete vector field `-∇f`. -/
noncomputable def negGradientFlow (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) : Flow ℝ M :=
  letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  globalFlow (-mgradient 𝓘(ℝ, E) f) (contMDiff_neg_mgradient_one hf)
    (isCompleteVectorField_of_compactSpace (contMDiff_neg_mgradient_one hf))

/-- The negative gradient flow at time `t` is the maximal integral curve of `-∇f` at time `t`. -/
theorem negGradientFlow_apply (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (t : ℝ) (y : M) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    negGradientFlow g hf t y = maximalIntegralCurve (-mgradient 𝓘(ℝ, E) f) y t := by
  rw [negGradientFlow, globalFlow_apply]

/-- The negative gradient flow is the maximal flow `flowOf` of `-∇f`. -/
theorem flowOf_neg_mgradient_eq_negGradientFlow (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    flowOf (-mgradient 𝓘(ℝ, E) f) = ⇑(negGradientFlow g hf) := by
  funext t y
  rw [flowOf_apply, negGradientFlow_apply]

/-- **The flow carries the velocity along.** The derivative at `y` of the negative gradient flow
at time `t` sends the velocity `-∇f y` to the velocity `-∇f` at the point reached at time `t`:
the case `v = -∇f` of Tau Ceti's `TauCeti.mfderiv_flowOf_apply_self`. -/
theorem mfderiv_negGradientFlow_apply_neg_mgradient (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (t : ℝ)
    (y : M) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf t) y (-mgradient 𝓘(ℝ, E) f y) =
      -mgradient 𝓘(ℝ, E) f (negGradientFlow g hf t y) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have := mfderiv_flowOf_apply_self (contMDiff_neg_mgradient_one hf)
    ((isCompleteVectorField_of_compactSpace (contMDiff_neg_mgradient_one hf)).mem_flowDomain t y)
  rwa [flowOf_neg_mgradient_eq_negGradientFlow g hf] at this

/-- The orbits of the negative gradient flow are integral curves of `-∇f`. -/
theorem isMIntegralCurve_negGradientFlow (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (y : M) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    IsMIntegralCurve (fun t ↦ negGradientFlow g hf t y) (-mgradient 𝓘(ℝ, E) f) := by
  rw [negGradientFlow]
  exact isMIntegralCurve_globalFlow _ _ y

/-- The negative gradient flow fixes the critical points of `f`. -/
theorem negGradientFlow_eq_self (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {p : M}
    (hp : p ∈ criticalPoints 𝓘(ℝ, E) f) (t : ℝ) :
    negGradientFlow g hf t p = p := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  rw [negGradientFlow_apply, maximalIntegralCurve_neg_mgradient_eq_self hf hp]

/-- The orbit of a point that is not a critical point of `f` meets no critical point. -/
theorem negGradientFlow_notMem_criticalPoints (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {x : M}
    (hx : x ∉ criticalPoints 𝓘(ℝ, E) f) (t : ℝ) :
    negGradientFlow g hf t x ∉ criticalPoints 𝓘(ℝ, E) f := fun h ↦ hx <| by
  rwa [Flow.eq_of_fixed_of_mem_orbit (negGradientFlow_eq_self g hf h) (Flow.mem_orbit _ x t)]

/-- A critical point of `f`, fixed by the negative gradient flow, lies in its own stable set. -/
theorem self_mem_stableSet_negGradientFlow (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {q : M}
    (hq : q ∈ criticalPoints 𝓘(ℝ, E) f) : q ∈ Flow.stableSet (negGradientFlow g hf) q :=
  Flow.self_mem_stableSet_iff.2 (negGradientFlow_eq_self g hf hq)

/-- A critical point of `f`, fixed by the negative gradient flow, lies in its own unstable set. -/
theorem self_mem_unstableSet_negGradientFlow (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {q : M}
    (hq : q ∈ criticalPoints 𝓘(ℝ, E) f) : q ∈ Flow.unstableSet (negGradientFlow g hf) q :=
  Flow.self_mem_unstableSet_iff.2 (negGradientFlow_eq_self g hf hq)

/-- **A critical point on a stable set of the negative gradient flow is its limit.** If a critical
point `p` of `f` lies in the stable set of `c` under the negative gradient flow, then `p = c`. -/
theorem eq_of_mem_criticalPoints_of_mem_stableSet_negGradientFlow
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {p c : M} (hp : p ∈ criticalPoints 𝓘(ℝ, E) f)
    (h : p ∈ (negGradientFlow g hf).stableSet c) : p = c :=
  Flow.eq_of_mem_stableSet (negGradientFlow_eq_self g hf hp) h

/-- **A critical point on an unstable set of the negative gradient flow is its limit.** If a
critical point `p` of `f` lies in the unstable set of `c` under the negative gradient flow, then
`p = c`. -/
theorem eq_of_mem_criticalPoints_of_mem_unstableSet_negGradientFlow
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {p c : M} (hp : p ∈ criticalPoints 𝓘(ℝ, E) f)
    (h : p ∈ (negGradientFlow g hf).unstableSet c) : p = c :=
  Flow.eq_of_mem_unstableSet (negGradientFlow_eq_self g hf hp) h

/-- **`f` strictly decreases along the orbit of a point that is not critical** under its negative
gradient flow. -/
theorem strictAnti_negGradientFlow_of_notMem_criticalPoints (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {p : M} (hp : p ∉ criticalPoints 𝓘(ℝ, E) f) :
    StrictAnti fun t ↦ f (negGradientFlow g hf t p) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  exact (isMIntegralCurve_negGradientFlow g hf p).strictAnti_comp_neg_mgradient hf
    (by rwa [Flow.map_zero_apply])

/-- **`f` strictly decreases along an orbit of its negative gradient flow that is not a rest
point.** -/
theorem strictAnti_negGradientFlow (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {x : M}
    (hx : ∃ t, negGradientFlow g hf t x ≠ x) :
    StrictAnti fun t ↦ f (negGradientFlow g hf t x) :=
  -- A critical point is a rest point, so `x` is not one.
  strictAnti_negGradientFlow_of_notMem_criticalPoints g hf fun hc ↦
    hx.elim fun s hs ↦ hs (negGradientFlow_eq_self g hf hc s)

/-- The value of `f` decreases along the orbits of the negative gradient flow. -/
theorem antitone_negGradientFlow (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (x : M) :
    Antitone fun t ↦ f (negGradientFlow g hf t x) :=
  Flow.antitone_apply_of_strictAnti (strictAnti_negGradientFlow g hf)

/-- **An orbit along which `f` is constant is a rest point** of the negative gradient flow, since
`f` decreases strictly along the orbit of every point that the flow moves. -/
theorem negGradientFlow_apply_eq_self_of_forall_apply_eq (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {y : M} (hy : ∀ t, f (negGradientFlow g hf t y) = f y) (t : ℝ) :
    negGradientFlow g hf t y = y :=
  Flow.apply_eq_self_of_forall_apply_eq_of_strictAnti (strictAnti_negGradientFlow g hf) hy t

/-- **A trajectory from a point back to itself is constant.** If the orbit of `y` converges to the
same point `x` in backward and in forward time, then `y = x`. -/
theorem eq_of_mem_unstableSet_inter_stableSet_negGradientFlow
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {x y : M}
    (hy : y ∈ (negGradientFlow g hf).unstableSet x ∩ (negGradientFlow g hf).stableSet x) :
    y = x :=
  Flow.eq_of_mem_unstableSet_inter_stableSet_of_antitone hf.continuous.continuousAt
    (antitone_negGradientFlow g hf) (fun _ ↦ negGradientFlow_apply_eq_self_of_forall_apply_eq g hf)
    hy

/-- The rest points of the negative gradient flow are the critical points of `f`. -/
theorem forall_negGradientFlow_eq_self_iff (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {p : M} :
    (∀ t, negGradientFlow g hf t p = p) ↔ p ∈ criticalPoints 𝓘(ℝ, E) f := by
  refine ⟨fun h ↦ by_contra fun hp ↦ ?_, fun hp ↦ negGradientFlow_eq_self g hf hp⟩
  -- `f` would drop strictly along the orbit of `p`, which is constant.
  have := strictAnti_negGradientFlow_of_notMem_criticalPoints g hf hp zero_lt_one
  simp only [h] at this
  exact lt_irrefl _ this

/-- The set of rest points of the negative gradient flow is the set of critical points of `f`. -/
theorem setOf_forall_negGradientFlow_eq_self (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) :
    {p : M | ∀ t, negGradientFlow g hf t p = p} = criticalPoints 𝓘(ℝ, E) f :=
  Set.ext fun _ ↦ forall_negGradientFlow_eq_self_iff g hf

/-- **Orbits near a point that is not critical cross each level at most once.** If `x` is not a
critical point of `f`, then for every point `y` near `x` the orbit of `y` under the negative
gradient flow meets the level `{f = a}` at most once. -/
theorem eventually_subsingleton_negGradientFlow_eq (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {x : M}
    (hxc : x ∉ criticalPoints 𝓘(ℝ, E) f) (a : ℝ) :
    ∀ᶠ y in 𝓝 x, {t | f (negGradientFlow g hf t y) = a}.Subsingleton := by
  -- Near `x` there is no critical point, and `f` strictly decreases along the orbit of each
  -- point that is not critical.
  filter_upwards [(isClosed_criticalPoints (hf.of_le one_le_two)).isOpen_compl.mem_nhds hxc]
    with y hy
  exact fun s hs t ht ↦
    (strictAnti_negGradientFlow_of_notMem_criticalPoints g hf hy).injective (hs.trans ht.symm)

/-- **Near a point that is not critical, two points of one orbit are joined by a small time.** If
`p` is not a critical point of `f` and `ε > 0`, then `p` has a neighbourhood `V` such that,
whenever both `x` and its image under the negative gradient flow at a time `t` lie in `V`, then
`|t| < ε`; `t` is not assumed small, so an orbit cannot leave `V` and come back. -/
theorem exists_mem_nhds_forall_abs_lt_of_negGradientFlow_mem (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {p : M} (hp : p ∉ criticalPoints 𝓘(ℝ, E) f) {ε : ℝ} (hε : 0 < ε) :
    ∃ V ∈ 𝓝 p, ∀ x ∈ V, ∀ t, negGradientFlow g hf t x ∈ V → |t| < ε := by
  have hlt : f (negGradientFlow g hf ε p) < f p := by
    simpa only [Flow.map_zero_apply] using
      strictAnti_negGradientFlow_of_notMem_criticalPoints g hf hp hε
  exact Flow.exists_mem_nhds_forall_abs_lt_of_apply_mem hf.continuous.continuousAt
    hf.continuous.continuousAt hlt
    (Eventually.of_forall (antitone_negGradientFlow g hf))

/-- **Near a point where the field crosses a slice, an orbit meets the slice at most once.** Let
`pr : M → W` be `C¹` at `z`, with `pr z` in a subspace `K`, and let the derivative of `pr` at `z`
along `-∇f` be nonzero and span a complement of `K`. Then `z` has a neighbourhood `N` such that,
if `p` and `φ s p` both lie in `N` and on the slice `pr ⁻¹' K`, then `s = 0`, for the negative
gradient flow `φ`. The time `s` is not assumed small: `z` is not critical, so an orbit cannot
leave `N` and come back (`SymplecticGeometry.exists_mem_nhds_forall_abs_lt_of_negGradientFlow_mem`).
-/
theorem exists_mem_nhds_forall_eq_zero_of_apply_negGradientFlow_mem_of_isCompl
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {pr : M → W} {z : M} (hpr : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, W) 1 pr z)
    {K : Submodule ℝ W} (hzK : pr z ∈ K)
    (hw : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      mvfderiv 𝓘(ℝ, E) pr z (-mgradient 𝓘(ℝ, E) f z) ≠ 0)
    (hK : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      IsCompl (ℝ ∙ mvfderiv 𝓘(ℝ, E) pr z (-mgradient 𝓘(ℝ, E) f z)) K) :
    ∃ N ∈ 𝓝 z, ∀ p ∈ N, ∀ s, negGradientFlow g hf s p ∈ N → pr p ∈ K →
      pr (negGradientFlow g hf s p) ∈ K → s = 0 := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  -- A small orbit segment near `z` meets the slice at most once.
  obtain ⟨ε, hε, U, hU, hzU, hτ⟩ := Flow.exists_forall_eq_zero_of_apply_flow_mem_of_isCompl
    (contMDiff_neg_mgradient_one hf) (flowOf_neg_mgradient_eq_negGradientFlow g hf) hpr hzK hw hK
  -- The field does not vanish at `z`, so two points of one orbit near `z` are joined by a small
  -- time.
  have hcrit : z ∉ criticalPoints 𝓘(ℝ, E) f := fun hc ↦ hw (by
    rw [mgradient_eq_zero_iff.2 (mem_criticalPoints.1 hc), neg_zero, map_zero])
  obtain ⟨V, hV, hVε⟩ := exists_mem_nhds_forall_abs_lt_of_negGradientFlow_mem g hf hcrit hε
  exact ⟨U ∩ V, inter_mem (hU.mem_nhds hzU) hV, fun p hp s hs hpK hsK ↦
    hτ p hp.1 hpK s (hVε p hp.2 s hs.2) hsK⟩

/-- **Isolated critical points are isolated rest points.** If no critical point of `f` other than
`q` lies near `q`, then no rest point of the negative gradient flow other than `q` lies near
`q`. -/
theorem eventually_forall_negGradientFlow_eq_self_imp_eq (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {q : M} (hq : ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q) :
    ∀ᶠ y in 𝓝 q, (∀ t, negGradientFlow g hf t y = y) → y = q :=
  hq.mono fun _ h h' ↦ h ((forall_negGradientFlow_eq_self_iff g hf).1 h')

/-- **If the critical points of `f` are isolated, so are the rest points of the negative gradient
flow**: near each rest point `q` lies no other rest point. -/
theorem forall_eventually_forall_negGradientFlow_eq_self_imp_eq
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q)
    (q : M) (hq : ∀ t, negGradientFlow g hf t q = q) :
    ∀ᶠ y in 𝓝 q, (∀ t, negGradientFlow g hf t y = y) → y = q :=
  eventually_forall_negGradientFlow_eq_self_imp_eq g hf
    (hisol q ((forall_negGradientFlow_eq_self_iff g hf).1 hq))

/-- **The source of a trajectory of the negative gradient flow is critical**: a point `x` whose
unstable set for the flow contains some point is a rest point of the flow, hence a critical point
of `f`. -/
theorem mem_criticalPoints_of_mem_unstableSet_negGradientFlow (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {x y : M} (hy : y ∈ (negGradientFlow g hf).unstableSet x) : x ∈ criticalPoints 𝓘(ℝ, E) f :=
  (forall_negGradientFlow_eq_self_iff g hf).1 (Flow.fixed_of_mem_unstableSet hy)

/-- **The target of a trajectory of the negative gradient flow is critical**: a point `x` whose
stable set for the flow contains some point is a rest point of the flow, hence a critical point
of `f`. -/
theorem mem_criticalPoints_of_mem_stableSet_negGradientFlow (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {x y : M} (hy : y ∈ (negGradientFlow g hf).stableSet x) : x ∈ criticalPoints 𝓘(ℝ, E) f :=
  (forall_negGradientFlow_eq_self_iff g hf).1 (Flow.fixed_of_mem_stableSet hy)

/-- **Every point of a chain of gradient trajectories is critical**: for points
`c 0, …, c (k + 1)` and `z j ∈ W^u(c j) ∩ W^s(c (j + 1))` for the negative gradient flow, each
`c i` is a critical point of `f`, as the source or the target of a trajectory `z j`. The chain has
at least one trajectory: a single point need not be critical. -/
theorem mem_criticalPoints_of_chain (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {k : ℕ}
    {c : Fin (k + 2) → M} {z : Fin (k + 1) → M}
    (hz : ∀ j : Fin (k + 1), z j ∈ (negGradientFlow g hf).unstableSet (c j.castSucc) ∩
      (negGradientFlow g hf).stableSet (c j.succ)) (i : Fin (k + 2)) :
    c i ∈ criticalPoints 𝓘(ℝ, E) f :=
  (forall_negGradientFlow_eq_self_iff g hf).1 (Flow.fixed_of_chain hz i)

/-- **A point along whose orbit `f` is constant is critical**: it is a rest point of the negative
gradient flow, and those are the critical points of `f`. -/
theorem mem_criticalPoints_of_forall_apply_negGradientFlow_eq (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {y : M} (hy : ∀ t, f (negGradientFlow g hf t y) = f y) : y ∈ criticalPoints 𝓘(ℝ, E) f :=
  (forall_negGradientFlow_eq_self_iff g hf).1
    (negGradientFlow_apply_eq_self_of_forall_apply_eq g hf hy)

/-- For a `C^(n+1)` function `f`, `1 ≤ n`, the negative gradient flow of `f` is jointly `C^n` in
the time and the point. -/
theorem contMDiff_negGradientFlow_uncurry (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {n : ℕ∞}
    (hn : 1 ≤ n) (hfn : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (n + 1) f) :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) n (fun p : ℝ × M ↦ negGradientFlow g hf p.1 p.2) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  rw [negGradientFlow]
  exact contMDiff_globalFlow_uncurry _ hn (contMDiff_neg_mgradient hfn)

/-- For a `C^(n+1)` function `f`, `1 ≤ n`, each time map of the negative gradient flow of `f` is
`C^n`. -/
theorem contMDiff_negGradientFlow_apply (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {n : ℕ∞} (hn : 1 ≤ n)
    (hfn : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (n + 1) f) (t : ℝ) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) n (negGradientFlow g hf t) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  rw [negGradientFlow]
  exact contMDiff_globalFlow_apply _ hn (contMDiff_neg_mgradient hfn) t

variable {g}

/-! ### Adapted negative gradients -/

/-- For any proof `hX` that `-∇f` is an adapted pseudo-gradient, the flow `hX.flow` of that
pseudo-gradient is the negative gradient flow. The statement assumes nothing more of the metric;
when `f` is smooth and `g` is Euclidean in a Morse chart at each critical point, one such proof is
`TauCeti.isAdaptedPseudoGradient_neg_mgradient`. -/
theorem _root_.TauCeti.IsAdaptedPseudoGradient.flow_eq_negGradientFlow
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ hX : IsAdaptedPseudoGradient f (fun y ↦ -mgradient 𝓘(ℝ, E) f y),
      hX.flow = negGradientFlow g hf := by
  intro hX
  ext t y
  rw [hX.flow_apply, negGradientFlow_apply, Pi.neg_def]

/-! ### Rescaling the function -/

/-- Multiplying `f` by a constant `c` changes the negative gradient flow by the time change `c`:
the flow of `c • f` at time `t` is the flow of `f` at time `c * t`. -/
theorem negGradientFlow_smul (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c : ℝ}
    (hcf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 (c • f)) :
    negGradientFlow g hcf = (negGradientFlow g hf).timeChange c := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  ext t y
  have hγ : IsMIntegralCurve (fun s ↦ (negGradientFlow g hf).timeChange c s y)
      (-mgradient 𝓘(ℝ, E) (c • f)) := by
    rw [mgradient_smul, ← smul_neg]
    simpa only [Flow.timeChange_apply, Function.comp_def, mul_comm _ c] using
      (isMIntegralCurve_negGradientFlow g hf y).comp_mul c
  have h := globalFlow_eq_of_isMIntegralCurve (contMDiff_neg_mgradient_one hcf)
    (isCompleteVectorField_of_compactSpace (contMDiff_neg_mgradient_one hcf)) hγ t
  rw [Flow.map_zero_apply] at h
  rw [← h, negGradientFlow]

/-! ### Reversing the function -/

/-- The negative gradient flow of `-f` is the negative gradient flow of `f` run backwards, by
`TauCeti.globalFlow_neg`, since the negative gradient of `-f` is the gradient of `f`. -/
theorem negGradientFlow_neg (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    (hf' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 (-f)) :
    negGradientFlow g hf' = (negGradientFlow g hf).reverse := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hneg : -mgradient 𝓘(ℝ, E) (-f) = -(-mgradient 𝓘(ℝ, E) f) :=
    congrArg Neg.neg mgradient_neg'
  -- The field may be rewritten only together with the proofs that `globalFlow` takes.
  have key (w : (x : M) → TangentSpace 𝓘(ℝ, E) x) (hw hcw) (h : w = -(-mgradient 𝓘(ℝ, E) f)) :
      globalFlow w hw hcw = (negGradientFlow g hf).reverse := by
    subst h
    rw [negGradientFlow]
    exact globalFlow_neg _ _ _ _
  rw [negGradientFlow]
  exact key _ _ _ hneg

/-! ### Stable sets of sets -/

/-- Tau Ceti's stable set `TauCeti.negGradientStableSet` of a set `C` for the negative gradient of
`f` is the union of the stable sets of the points of `C` for the negative gradient flow. -/
theorem negGradientStableSet_eq_biUnion_stableSet (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    (C : Set M) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    negGradientStableSet 𝓘(ℝ, E) f C = ⋃ p ∈ C, (negGradientFlow g hf).stableSet p := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hc := isCompleteVectorField_of_compactSpace (contMDiff_neg_mgradient_one hf)
  ext x
  simp [Flow.mem_stableSet, negGradientFlow_apply, hc.maximalIntegralCurveInterval_eq_univ x]

end SymplecticGeometry

end
