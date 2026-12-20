/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.GradientFlow
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Gradient
public import TauCeti.Geometry.Manifold.Morse.Stable.Transversality
public import SymplecticGeometry.Geometry.Manifold.Riemannian.Gradient.Basic
import SymplecticGeometry.Dynamics.Flow.Stable
import SymplecticGeometry.Dynamics.Flow.StrictLyapunov.Basic
import SymplecticGeometry.Geometry.Manifold.Flow.Basic
import TauCeti.Geometry.Manifold.Morse.Trajectory
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Morse–Smale negative gradients

Let `M` be a compact boundaryless manifold modelled on a finite-dimensional space `E`, `g` a smooth
Riemannian metric on `M` and `f` a `C²` function. The negative gradient `-∇f` of `f` for `g` is
a `C¹` vector field (`Bundle.ContMDiffRiemannianMetric.contMDiff_neg_mgradient`), complete since
`M` is compact (`TauCeti.isCompleteVectorField_of_compactSpace`), so it has a global flow
(`TauCeti.globalFlow`). This file states the Morse–Smale condition for that flow, for any metric.

Tau Ceti states the Morse–Smale condition (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`) for an
adapted pseudo-gradient, which near each critical point is the linear field of a Morse chart. The
negative gradient of `f` is in general not one; it is one when the metric is Euclidean in a
Morse chart at each critical point (`TauCeti.isAdaptedPseudoGradient_neg_mgradient`). The
predicate here asks the same transversality of the flow of `-∇f` and assumes no such adaptedness.

## Main declarations

* `SymplecticGeometry.negGradientFlow g hf`: the global flow of the negative gradient of a `C²`
  function `f` for the metric `g`, with `SymplecticGeometry.negGradientFlow_apply`; it is the
  maximal flow `flowOf` of `-∇f` (`SymplecticGeometry.flowOf_neg_mgradient_eq_negGradientFlow`).
  It fixes the critical points of `f` (`SymplecticGeometry.negGradientFlow_eq_self`), and `f`
  decreases along its orbits, strictly along those that are not rest points
  (`SymplecticGeometry.strictAnti_negGradientFlow`, by Tau Ceti's
  `IsMIntegralCurve.strictAnti_comp_neg_mgradient`), so it is a strict Lyapunov function of the
  flow (`SymplecticGeometry.antitone_negGradientFlow`,
  `SymplecticGeometry.negGradientFlow_apply_eq_self_of_forall_apply_eq`); in particular a point
  whose orbit converges to the same point `x` in both time directions is `x`
  (`SymplecticGeometry.eq_of_mem_unstableSet_inter_stableSet_negGradientFlow`). Its rest points are
  the critical points (`SymplecticGeometry.forall_negGradientFlow_eq_self_iff`), so they are
  isolated when the critical points are
  (`SymplecticGeometry.eventually_forall_negGradientFlow_eq_self_imp_eq`,
  `SymplecticGeometry.forall_eventually_forall_negGradientFlow_eq_self_imp_eq`), and near a point
  that is not critical each orbit meets a level at most once
  (`SymplecticGeometry.eventually_subsingleton_negGradientFlow_eq`); a point along
  whose orbit `f` is constant is critical
  (`SymplecticGeometry.mem_criticalPoints_of_forall_apply_negGradientFlow_eq`). Its time maps
  are `C^n` when `f` is `C^(n+1)` (`SymplecticGeometry.contMDiff_negGradientFlow_apply`).
* `SymplecticGeometry.IsMorseSmaleGradient g f`: `f` is smooth, and for all critical points `a`
  and `b` of `f`, at each point `y` of the unstable set of `a` and the stable set of `b` for the
  flow of `-∇f`, the spans of the tangent cones of these two sets span the tangent space at `y`.
* `TauCeti.MorseChart.IsEuclidean.restr_of_inner_eq`: a Morse chart in which a metric is
  Euclidean, restricted to an open set on which a second metric agrees with the first, is
  Euclidean for the second metric.
* `SymplecticGeometry.isMorseSmaleGradient_iff_isMorseSmale`: if `g` is Euclidean in a Morse chart
  at each critical point of `f`, the predicate is Tau Ceti's Morse–Smale condition for the adapted
  pseudo-gradient `-∇f`.
* `SymplecticGeometry.IsMorseSmaleGradient.of_manifoldMorseIndex_eq_zero_or_eq_finrank`: for such a
  metric, a Morse function whose critical points all have index `0` or `dim M` satisfies the
  predicate, by Tau Ceti's
  `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.of_manifoldMorseIndex_eq_zero_or_eq_finrank`.
* `SymplecticGeometry.isMorseSmaleGradient_smul_iff`: the predicate is unchanged when `f` is
  multiplied by a positive constant, since the flow is then the time change
  `Flow.timeChange` by that constant (`SymplecticGeometry.negGradientFlow_smul`).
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

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 2 (the
  Smale condition for pseudo-gradient fields, and gradients for metrics adapted to Morse charts).
-/

public section

open Bundle Filter Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace TauCeti.MorseChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {f : M → ℝ} {x : M}

/-- **Euclidean Morse charts under a change of metric.** Let `φ` be a Morse chart of `f` at `x`
in which the metric `g₀` is Euclidean, and let `s` be an open set containing `x` on which the
metric `g` has the same inner products as `g₀`. Then `g` is Euclidean in the restriction of `φ`
to `s`. -/
theorem IsEuclidean.restr_of_inner_eq
    (g₀ g : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y))
    {φ : MorseChart E f x} (hφ : letI := g₀; φ.IsEuclidean) {s : Set M} (hs : IsOpen s)
    (hx : x ∈ s)
    (hg : ∀ y ∈ s, ∀ v w : TangentSpace 𝓘(ℝ, E) y, g.g.inner y v w = g₀.g.inner y v w) :
    letI := g; (φ.restr hs hx).IsEuclidean := by
  let := g
  refine (φ.restr hs hx).isEuclidean_iff.2 fun y hy v w ↦ ?_
  rw [restr_source] at hy
  rw [restr_toChart, OpenPartialHomeomorph.restr_apply, restr_coord,
    RiemannianMetric.inner_riemannianBundle, hg y hy.2 v w]
  let := g₀
  rw [← RiemannianMetric.inner_riemannianBundle]
  exact hφ.inner_eq hy.1 v w

end TauCeti.MorseChart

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
  globalFlow (-mgradient 𝓘(ℝ, E) f) (g.contMDiff_neg_mgradient hf)
    (isCompleteVectorField_of_compactSpace (g.contMDiff_neg_mgradient hf))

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
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  rw [negGradientFlow_apply, maximalIntegralCurve_neg_mgradient_eq_self hf hp]

/-- **`f` strictly decreases along an orbit of its negative gradient flow that is not a rest
point.** -/
theorem strictAnti_negGradientFlow (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {x : M}
    (hx : ∃ t, negGradientFlow g hf t x ≠ x) :
    StrictAnti fun t ↦ f (negGradientFlow g hf t x) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  -- A critical point is a rest point, so `x` is not one.
  have hx₀ : negGradientFlow g hf 0 x ∉ criticalPoints 𝓘(ℝ, E) f := fun hc ↦ by
    obtain ⟨s, hs⟩ := hx
    rw [Flow.map_zero_apply] at hc
    exact hs (negGradientFlow_eq_self g hf hc s)
  exact (isMIntegralCurve_negGradientFlow g hf x).strictAnti_comp_neg_mgradient hf hx₀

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
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  -- `f` would drop strictly along the orbit of `p`, which is constant.
  have := (isMIntegralCurve_negGradientFlow g hf p).strictAnti_comp_neg_mgradient hf
    (by rwa [Flow.map_zero_apply]) zero_lt_one
  simp only [h] at this
  exact lt_irrefl _ this

/-- **Orbits near a point that is not critical cross each level at most once.** If `x` is not a
critical point of `f`, then for every point `y` near `x` the orbit of `y` under the negative
gradient flow meets the level `{f = a}` at most once. -/
theorem eventually_subsingleton_negGradientFlow_eq (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {x : M}
    (hxc : x ∉ criticalPoints 𝓘(ℝ, E) f) (a : ℝ) :
    ∀ᶠ y in 𝓝 x, {t | f (negGradientFlow g hf t y) = a}.Subsingleton := by
  have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  -- Near `x` there is no critical point, and `f` strictly decreases along the orbit of each
  -- point that is not critical.
  filter_upwards [(isClosed_criticalPoints (hf.of_le one_le_two)).isOpen_compl.mem_nhds hxc]
    with y hy
  have hanti := strictAnti_negGradientFlow g hf
    (not_forall.1 (mt (forall_negGradientFlow_eq_self_iff g hf).1 hy))
  exact fun s hs t ht ↦ hanti.injective (hs.trans ht.symm)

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

/-- **A point along whose orbit `f` is constant is critical**: it is a rest point of the negative
gradient flow, and those are the critical points of `f`. -/
theorem mem_criticalPoints_of_forall_apply_negGradientFlow_eq (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {y : M} (hy : ∀ t, f (negGradientFlow g hf t y) = f y) : y ∈ criticalPoints 𝓘(ℝ, E) f :=
  (forall_negGradientFlow_eq_self_iff g hf).1
    (negGradientFlow_apply_eq_self_of_forall_apply_eq g hf hy)

/-- For a `C^(n+1)` function `f`, `1 ≤ n`, each time map of the negative gradient flow of `f` is
`C^n`. -/
theorem contMDiff_negGradientFlow_apply (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {n : ℕ∞} (hn : 1 ≤ n)
    (hfn : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (n + 1) f) (t : ℝ) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) n (negGradientFlow g hf t) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hle : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, E) n E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) hle
  have : IsManifold 𝓘(ℝ, E) n M := IsManifold.of_le (n := ∞) hle
  have : IsManifold 𝓘(ℝ, E) (n + 1) M :=
    IsManifold.of_le (n := ∞) (by exact_mod_cast (le_top : n + 1 ≤ ⊤))
  rw [negGradientFlow]
  exact contMDiff_globalFlow_apply _ hn (contMDiff_neg_mgradient hfn) t

/-- **The negative gradient flow of `f` is Morse–Smale** for the metric `g`: `f` is smooth, and
for all critical points `a` and `b` of `f` and each point `y` of the unstable set of `a` and of
the stable set of `b` for the flow of `-∇f`, the spans of the tangent cones of these two sets at
`y` together are the whole tangent space at `y`. This is the condition of Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale` for the flow of `-∇f`, which need not be an
adapted pseudo-gradient. -/
def IsMorseSmaleGradient (f : M → ℝ) : Prop :=
  ∃ hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f,
    ∀ ⦃a b y : M⦄, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f a = 0 → mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f b = 0 →
      y ∈ (negGradientFlow g (hf.of_le (by simp))).unstableSet a ∩
        (negGradientFlow g (hf.of_le (by simp))).stableSet b →
      Submodule.span ℝ
          (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g (hf.of_le (by simp))).unstableSet a) y) ⊔
        Submodule.span ℝ
          (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g (hf.of_le (by simp))).stableSet b) y) = ⊤

/-- The defining property of `IsMorseSmaleGradient`. -/
theorem isMorseSmaleGradient_def :
    IsMorseSmaleGradient g f ↔ ∃ hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f,
      ∀ ⦃a b y : M⦄, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f a = 0 → mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f b = 0 →
        y ∈ (negGradientFlow g (hf.of_le (by simp))).unstableSet a ∩
          (negGradientFlow g (hf.of_le (by simp))).stableSet b →
        Submodule.span ℝ
            (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g (hf.of_le (by simp))).unstableSet a) y) ⊔
          Submodule.span ℝ
            (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g (hf.of_le (by simp))).stableSet b) y) = ⊤ :=
  (Iff.rfl)

variable {g}

/-- A function whose negative gradient is Morse–Smale is smooth. -/
theorem IsMorseSmaleGradient.contMDiff (h : IsMorseSmaleGradient g f) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f :=
  ((isMorseSmaleGradient_def g).1 h).1

/-- For a smooth function `f`, the Morse–Smale condition of its negative gradient is the
transversality of the unstable and stable sets of its critical points for the flow of `-∇f`; the
flow may be given by any proof `hf₂` that `f` is `C²`. -/
theorem isMorseSmaleGradient_iff (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f)
    (hf₂ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) :
    IsMorseSmaleGradient g f ↔
      ∀ ⦃a b y : M⦄, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f a = 0 → mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f b = 0 →
        y ∈ (negGradientFlow g hf₂).unstableSet a ∩ (negGradientFlow g hf₂).stableSet b →
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf₂).unstableSet a) y) ⊔
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf₂).stableSet b) y) = ⊤ :=
  by rw [isMorseSmaleGradient_def]; exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hf, h⟩⟩

/-- **The pointwise elimination rule for `IsMorseSmaleGradient`.** At a point `y` of the unstable
set of a critical point `a` and of the stable set of a critical point `b`, the tangent cones of the
two sets span the tangent space. -/
theorem IsMorseSmaleGradient.span_mtangentConeAt_sup_eq_top (h : IsMorseSmaleGradient g f)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {a b y : M} (ha : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f a = 0)
    (hb : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f b = 0)
    (hy : y ∈ (negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet a) y) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet b) y) = ⊤ :=
  (isMorseSmaleGradient_iff h.contMDiff hf).1 h ha hb hy

/-! ### Comparison with Tau Ceti's Morse–Smale condition -/

/-- If the metric is Euclidean in a Morse chart at each critical point, so that `-∇f` is an
adapted pseudo-gradient, the flow of that pseudo-gradient is the negative gradient flow. -/
theorem _root_.TauCeti.IsAdaptedPseudoGradient.flow_eq_negGradientFlow
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ hX : IsAdaptedPseudoGradient f (fun y ↦ -mgradient 𝓘(ℝ, E) f y),
      hX.flow = negGradientFlow g hf := by
  intro hX
  ext t y
  rw [hX.flow_apply, negGradientFlow_apply, Pi.neg_def]

/-- **The Morse–Smale condition for adapted negative gradients.** If the metric `g` is Euclidean in
a Morse chart at each critical point of the smooth function `f`, so that `-∇f` is an adapted
pseudo-gradient (`TauCeti.isAdaptedPseudoGradient_neg_mgradient`), then the negative gradient of
`f` is Morse–Smale exactly when it is so as an adapted pseudo-gradient. -/
theorem isMorseSmaleGradient_iff_isMorseSmale (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f)
    (hφ : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0 → ∃ φ : MorseChart E f x, φ.IsEuclidean) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    IsMorseSmaleGradient g f ↔ (isAdaptedPseudoGradient_neg_mgradient hf hφ).IsMorseSmale := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hf₂ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f := hf.of_le (by simp)
  rw [isMorseSmaleGradient_iff hf hf₂,
    ← (isAdaptedPseudoGradient_neg_mgradient hf hφ).flow_eq_negGradientFlow hf₂]
  exact ⟨IsAdaptedPseudoGradient.IsMorseSmale.of_forall,
    fun h _ _ _ _ _ hy ↦ h.span_mtangentConeAt_sup_eq_top hy⟩

/-- **Extremal indices give Morse–Smale negative gradients.** If the metric `g` is Euclidean in a
Morse chart at each critical point of the Morse function `f`, and each critical point has index
`0` or `dim M`, then the negative gradient of `f` is Morse–Smale, by Tau Ceti's sufficient
condition for adapted pseudo-gradients
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.of_manifoldMorseIndex_eq_zero_or_eq_finrank`). -/
theorem IsMorseSmaleGradient.of_manifoldMorseIndex_eq_zero_or_eq_finrank
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) (hmorse : IsMorse 𝓘(ℝ, E) f)
    (hφ : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0 → ∃ φ : MorseChart E f x, φ.IsEuclidean)
    (hind : ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0 →
      manifoldMorseIndex 𝓘(ℝ, E) f x = 0 ∨
        manifoldMorseIndex 𝓘(ℝ, E) f x = Module.finrank ℝ E) :
    IsMorseSmaleGradient g f :=
  (isMorseSmaleGradient_iff_isMorseSmale hf hφ).2
    (IsAdaptedPseudoGradient.IsMorseSmale.of_manifoldMorseIndex_eq_zero_or_eq_finrank hmorse hind)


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
  have h := globalFlow_eq_of_isMIntegralCurve (g.contMDiff_neg_mgradient hcf)
    (isCompleteVectorField_of_compactSpace (g.contMDiff_neg_mgradient hcf)) hγ t
  rw [Flow.map_zero_apply] at h
  rw [← h, negGradientFlow]

/-- **The Morse–Smale condition is invariant under positive rescaling of the function.** For
`c > 0`, the negative gradient of `c • f` is Morse–Smale exactly when that of `f` is. -/
theorem isMorseSmaleGradient_smul_iff {c : ℝ} (hc : 0 < c) :
    IsMorseSmaleGradient g (c • f) ↔ IsMorseSmaleGradient g f := by
  have hsmul {n : WithTop ℕ∞} {f' : M → ℝ} (h : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) n f') (a : ℝ) :
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) n (a • f') :=
    by rw [Pi.smul_def]; exact (contDiff_const_smul a).contMDiff.comp h
  have key (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) :
      IsMorseSmaleGradient g (c • f) ↔ IsMorseSmaleGradient g f := by
    have hf₂ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f := hf.of_le (by simp)
    have hcrit (x : M) :
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (c • f) x = 0 ↔ mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0 := by
      rw [← mvfderiv_eq_zero_iff, ← mvfderiv_eq_zero_iff, mvfderiv_const_smul_field,
        smul_eq_zero, or_iff_right hc.ne']
    simp only [isMorseSmaleGradient_iff hf hf₂, isMorseSmaleGradient_iff (hsmul hf c) (hsmul hf₂ c),
      hcrit, negGradientFlow_smul hf₂ (hsmul hf₂ c), Flow.stableSet_timeChange _ hc,
      Flow.unstableSet_timeChange _ hc]
  refine ⟨fun h ↦ (key ?_).1 h, fun h ↦ (key h.contMDiff).2 h⟩
  simpa only [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] using hsmul h.contMDiff c⁻¹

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
  have hc := isCompleteVectorField_of_compactSpace (g.contMDiff_neg_mgradient hf)
  ext x
  simp [Flow.mem_stableSet, negGradientFlow_apply, hc.maximalIntegralCurveInterval_eq_univ x]

end SymplecticGeometry

end
