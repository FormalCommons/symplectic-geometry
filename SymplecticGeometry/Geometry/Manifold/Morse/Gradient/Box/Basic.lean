/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Basic
public import SymplecticGeometry.Geometry.Manifold.CenteredExtChartAt
public import TauCeti.Geometry.Manifold.VectorField.Chart.Derivative
public import TauCeti.Geometry.Manifold.RegularValue
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Topology.Algebra.Module.Equiv.Submodule
import SymplecticGeometry.Analysis.Calculus.ProjectionGraph
import SymplecticGeometry.Analysis.Normed.Group.Prod
import SymplecticGeometry.LinearAlgebra.Prod
public import SymplecticGeometry.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.StableManifold
import SymplecticGeometry.Geometry.Manifold.Morse.Linearization
import SymplecticGeometry.Dynamics.Flow.Reverse
import SymplecticGeometry.Topology.MetricSpace.Pseudo.Constructions
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.IdempotentRange

/-!
# A chart at a critical point straightening the local stable and unstable sets

Let `M` be a compact boundaryless manifold modelled on a finite-dimensional real space `E`, `g` a
smooth Riemannian metric on `M`, `f` a `C^(n+1)` function with `1 ≤ n < ∞`, and `a` a
nondegenerate critical point of `f`. Let `A` be the chart derivative at `a` of `-∇f`, and `P` a
projection giving an exponential dichotomy of `A`, as
`TauCeti.IsManifoldNondegenerateCriticalPoint.exists_projection_exponential_bounds_neg_mgradient`
provides. No assumption is made on `g` near `a`.

This file gives a chart `q` of the maximal `C^n` atlas at `a`, with `q a = 0` and derivative the
identity at `a` when read in the extended chart at `a`, and radii `0 < ρ ≤ r`, such that for a
point `z` of the closed ball of radius `ρ`, the forward orbit of `q.symm z` under the flow of
`-∇f` stays in `q.symm '' closedBall 0 r` exactly when `z` lies in the range of `P`, and its
backward orbit stays there exactly when `P z = 0`. Likewise `q.symm z` lies in the stable set of
`a` exactly when `z` lies in the range of `P`, and in the unstable set exactly when `P z = 0`. The
local stable and unstable sets are thus straightened at once onto the two factors of
`E = range P ⊕ ker P`.

The construction has two steps.

* The library's `SymplecticGeometry.exists_negGradientFlow_mem_iff_eq_add_localStableGraph`
  (`SymplecticGeometry.Geometry.Manifold.Morse.Gradient.StableManifold`): read in the centred
  chart `κ` at `a`, the points near `a` whose forward orbit stays in a set `S` squeezed between
  a small chart ball and a fixed larger one are those of a `C^n` graph `w ↦ w + G w` over the
  range of `P`. Applied to `-f` and `1 - P`
  (`SymplecticGeometry.vectorFieldChartDerivative_neg_mgradient_neg_and_one_sub`), it gives the
  unstable graph, since the flow for `-f` is the flow for `f` reversed
  (`SymplecticGeometry.negGradientFlow_neg`).
* With the stable graph `G_s` and the unstable graph `G_u`, the map
  `Φ z = z + G_s (P z) + G_u ((1 - P) z)` is `C^n` near `0` with derivative the identity at `0`,
  so it is a local diffeomorphism `Θ` by the inverse function theorem
  (`ContinuousLinearMap.exists_openPartialHomeomorph_add_comp_add_comp`). The chart is `κ`
  followed by `Θ⁻¹`. It sends the stable graph onto the range of `P` and the unstable graph onto
  the kernel of `P`.

## Main declarations

* `SymplecticGeometry.exists_mem_maximalAtlas_negGradientFlow_mem_iff`: the chart straightening
  both local invariant sets.
* `SymplecticGeometry.NegGradientBoxChart`: a box chart at a critical point, bundling the chart
  derivative `A` of `-∇f`, an exponential dichotomy `P` of it, and a chart of the maximal `C²`
  atlas straightening the local stable and unstable sets onto the range and the kernel of `P`;
  with `NegGradientBoxChart.stable` and `NegGradientBoxChart.unstable`, the images of that range
  and kernel in the tangent space at the critical point, which are complements
  (`NegGradientBoxChart.isCompl_stable_unstable`); and `NegGradientBoxChart.read`, the point
  of `M` that the chart reads as a pair `(x, y)` of `B.stable × B.unstable`, the image of `x + y`
  (`NegGradientBoxChart.addL`) under the inverse of the chart, which is `C²` wherever `B.addL`
  lands in the target of the chart (`NegGradientBoxChart.contMDiffAt_read`). Since the two
  subspaces are complements, `B.addL` is a continuous linear equivalence
  `(B.stable × B.unstable) ≃L[ℝ] E`
  (`NegGradientBoxChart.addLEquiv`, `NegGradientBoxChart.coe_addLEquiv`), so it is injective
  and surjective (`NegGradientBoxChart.addL_injective`, `NegGradientBoxChart.addL_surjective`).
* `SymplecticGeometry.NegGradientBoxChart.tangentChart`: the chart `B.q` followed by the inverse
  of Mathlib's `tangentSpaceCastModel` at `c`, a partial homeomorphism from `M` to the tangent
  space at `c` whose inverse sends `x.1 + x.2` to `B.read x`
  (`NegGradientBoxChart.tangentChart_symm_add`); `B.addL` sends a pair to the chart value
  `B.q p` exactly when its sum is the value of `p` under this chart
  (`NegGradientBoxChart.addL_eq_q_iff`).
* `SymplecticGeometry.NegGradientBoxChart.eventually_addL_mem_target`: `B.addL` maps every small
  box of `B.stable × B.unstable` into the target of the chart `B.q`.
* `SymplecticGeometry.NegGradientBoxChart.stableEquivRange` and
  `SymplecticGeometry.NegGradientBoxChart.unstableEquivKer`: the stable and unstable subspaces
  at `c` identified with the range and the kernel of `P` in the model space; through them,
  `B.addL` adds the images in the range and the kernel of `P`
  (`NegGradientBoxChart.addL_apply_eq_add`), so a point read in `B.stable × B.unstable` or in
  `range P × ker P` is the same point of `M` (`NegGradientBoxChart.read_eq_symm_add`).
* `SymplecticGeometry.NegGradientBoxChart.addLEquiv_symm_apply`: the inverse of
  `B.addLEquiv` sends `v` to `P v` and `v - P v`, read in the stable and unstable subspaces.
* `SymplecticGeometry.NegGradientBoxChart.rangeProdKerEquiv`: the model space `E` split as
  `range P × ker P`, a continuous linear equivalence built from
  `Submodule.prodEquivOfIsTopCompl`; its inverse sends the sum `B.addL x` to the images of `x.1`
  and `x.2` in the range and the kernel of `P`
  (`NegGradientBoxChart.rangeProdKerEquiv_symm_addL`).
* `SymplecticGeometry.NegGradientBoxChart.forall_prodMk_mem_comap_iff_forall_addL_mem`: a
  graph `B.unstable → B.stable`, read through `B.addL`, and the graph `ker P → range P` that it
  induces, read in `range P × ker P`, lie in the same subspaces of `E`.
* `SymplecticGeometry.NegGradientBoxChart.transportedTangent`: for a second box chart `B'`, the
  image of `ker B.P` under the derivative of the transition `B'.q ∘ φ T ∘ B.q.symm`, read in
  `range B'.P × ker B'.P` (`NegGradientBoxChart.mem_transportedTangent_iff`).
* `SymplecticGeometry.NegGradientBoxChart.readStable`: the stable coordinate of a point of `M`,
  `P (B.q x)` read back in `B.stable`; it recovers the stable part of a point read by the chart
  (`NegGradientBoxChart.readStable_read`), vanishes at the critical point
  (`NegGradientBoxChart.readStable_self`), and is continuous on the source of the chart
  (`NegGradientBoxChart.continuousOn_readStable`), and `C²` there
  (`NegGradientBoxChart.contMDiffOn_readStable`), where it is a submersion
  (`NegGradientBoxChart.isRegularPoint_readStable`); read in the range of `P`, it is the range
  component of the chart value (`NegGradientBoxChart.stableEquivRange_readStable_eq_fst`); a
  point of the source whose chart value lies in the range of `P` is read as its stable
  coordinate paired with `0`
  (`NegGradientBoxChart.read_readStable_zero`), with chart value `B.addL` of that pair
  (`NegGradientBoxChart.addL_readStable_zero`).
* `SymplecticGeometry.NegGradientBoxChart.readUnstable`: the unstable coordinate of a point of
  `M`, `B.q x - P (B.q x)` read back in `B.unstable`; it recovers the unstable part of a point
  read by the chart (`NegGradientBoxChart.readUnstable_read`), and is continuous on the source of
  the chart (`NegGradientBoxChart.continuousOn_readUnstable`), and `C²` there
  (`NegGradientBoxChart.contMDiffOn_unstableEquivKer_readUnstable`), read in the kernel of `P`,
  and in the unstable space itself (`NegGradientBoxChart.contMDiffOn_readUnstable`), where it is
  a submersion (`NegGradientBoxChart.isRegularPoint_readUnstable`);
  with the stable coordinate it reads every point of the source back
  (`NegGradientBoxChart.read_readStable_readUnstable`); near a point that the chart reads, both
  coordinates are near those of the point
  (`NegGradientBoxChart.tendsto_readStable_readUnstable_read`), and every point lies in the
  source (`NegGradientBoxChart.eventually_mem_source_and_mem`).
* `SymplecticGeometry.NegGradientBoxChart.eventually_negGradientFlow_mem_box_of_tendsto`: a
  forward orbit that converges to the critical point eventually lies in the source of the chart,
  in the stable set read as the range of `P`, and in the open box of every radius, where the
  chart reads it as `(readStable (φ t x), 0)`.
* `SymplecticGeometry.NegGradientBoxChart.StableSetOnFactor` and
  `SymplecticGeometry.NegGradientBoxChart.UnstableSetOnFactor`: the points of the box of a given
  radius whose reading lies in the stable, resp. unstable, set of `c` lie on the stable, resp.
  unstable, factor; this holds in every smaller box (`NegGradientBoxChart.StableSetOnFactor.mono`,
  `NegGradientBoxChart.UnstableSetOnFactor.mono`), and in a box that the chart sends into a set
  on which it reads the stable set in the range of `P`, resp. the unstable set in its kernel
  (`NegGradientBoxChart.stableSetOnFactor_of_mapsTo`,
  `NegGradientBoxChart.unstableSetOnFactor_of_mapsTo`).
* `SymplecticGeometry.NegGradientBoxChart.ReadsFlowOn`: a map on the product of the two factors
  reads the negative gradient flow forward on the box of a given radius, along the orbits that
  stay in it; it does so in every smaller box (`NegGradientBoxChart.ReadsFlowOn.mono`).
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
* `SymplecticGeometry.nonempty_negGradientBoxChart`: a `C³` function has a box chart at each of
  its nondegenerate critical points.

## Implementation notes

The second step replaces the graph chart `ContinuousLinearMap.exists_projectionGraphChart_ball`,
which straightens one graph, by the inverse of a map that adds both graphs, which comes from the
inverse function theorem.

## References

* [A. Banyaga and D. Hurtubise, *Lectures on Morse Homology*][BanyagaHurtubise2004], Chapter 4
  (the stable manifold theorem for the gradient flow of a Morse function).
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2 (charts near the critical points, there for a metric that
  is Euclidean in Morse coordinates; here for any metric).
-/

public section

open Bundle Filter Function Metric Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff Manifold NNReal

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ}

omit [FiniteDimensional ℝ E] in
/-- A step of `exists_mem_maximalAtlas_negGradientFlow_mem_iff`: let `P` and `Q` be continuous
linear maps with `P + Q = 1` and `P` idempotent, `G₁` with values in the kernel of `P`, `G₂`
vanishing at `0`, and `Θ` an open partial homeomorphism with `Θ z = z + G₁ (P z) + G₂ (Q z)`. For
a point `z` of the source of `Θ` with `‖P z‖ < ρ` and `P (Θ z)` in the source of `Θ`, the point
`Θ z` lies on the graph of `G₁` over the range of `P` exactly when `z` lies in the range of `P`. -/
private theorem exists_eq_add_iff_mem_range {P Q : E →L[ℝ] E} (hP : IsIdempotentElem P)
    (hPQ : ∀ v, P v + Q v = v) {G₁ G₂ : E → E} (hPG₁ : ∀ v, P (G₁ v) = 0) (hG₂0 : G₂ 0 = 0)
    {Θ : OpenPartialHomeomorph E E} (hΘ : ∀ z, Θ z = z + G₁ (P z) + G₂ (Q z)) {z : E}
    (hz : z ∈ Θ.source) {ρ : ℝ} (hzρ : ‖P z‖ < ρ) (hPΘ : P (Θ z) ∈ Θ.source) :
    (∃ w ∈ range P ∩ closedBall 0 ρ, Θ z = w + G₁ w) ↔ z ∈ range P := by
  have hPz {v : E} (hv : v ∈ range P) : P v = v :=
    ContinuousLinearMap.IsIdempotentElem.apply_coe_range hP ⟨v, LinearMap.mem_range.2 hv⟩
  have hQz {v : E} (hv : v ∈ range P) : Q v = 0 := by simpa [hPz hv] using hPQ v
  constructor
  · rintro ⟨w, hw, hwz⟩
    have hPw : P (Θ z) = w := by rw [hwz, map_add, hPG₁, add_zero, hPz hw.1]
    have : w = z := Θ.injOn (hPw ▸ hPΘ) hz (by rw [hwz, hΘ, hPz hw.1, hQz hw.1, hG₂0, add_zero])
    exact this ▸ hw.1
  · intro hzP
    exact ⟨z, ⟨hzP, mem_closedBall_zero_iff.2 (hPz hzP ▸ hzρ.le)⟩,
      by rw [hΘ, hPz hzP, hQz hzP, hG₂0, add_zero]⟩

/-- **A chart at a critical point straightening the local stable and unstable sets.** Let `g` be
a smooth Riemannian metric on a compact boundaryless manifold, `1 ≤ n < ∞`, `f` a `C^(n+1)`
function, `a` a nondegenerate critical point of `f`, `A` the chart derivative at `a` of `-∇f` and
`P` a projection commuting with `A` such that `exp (t • A)` contracts the range of `P`
exponentially forward in time and the kernel of `P` exponentially backward in time. Then there
are a chart `q` of the maximal `C^n` atlas with `a` in its source, `q a = 0`, and derivative the
identity at `a` when read in the extended chart at `a`, and radii `0 < ρ ≤ r`, with the closed
ball of radius `r` inside the target of `q`, such that for every `z` with `‖z‖ ≤ ρ`:

* the forward orbit of `q.symm z` under the flow of `-∇f` stays in `q.symm '' closedBall 0 r` if
  and only if `z` lies in the range of `P`;
* its backward orbit stays there if and only if `P z = 0`;
* `q.symm z` lies in the stable set of `a` if and only if `z` lies in the range of `P`, and in
  the unstable set of `a` if and only if `P z = 0`. -/
theorem exists_mem_maximalAtlas_negGradientFlow_mem_iff (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {n : ℕ} (hn : 1 ≤ n) (hfn : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (n + 1) f) {a : M}
    (ha : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f a) {A P : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) a)
    (hP : IsIdempotentElem P) (hAP : Commute A P) {K α : ℝ≥0} (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E,
      ‖NormedSpace.exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E,
      ‖NormedSpace.exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖) :
    ∃ q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M, a ∈ q.source ∧ q a = 0 ∧
      HasFDerivAt (q ∘ (extChartAt 𝓘(ℝ, E) a).symm) (ContinuousLinearMap.id ℝ E)
        (extChartAt 𝓘(ℝ, E) a a) ∧
      ∃ ρ > 0, ∃ r ≥ ρ, closedBall (0 : E) r ⊆ q.target ∧ ∀ z ∈ closedBall (0 : E) ρ,
        ((∀ t, 0 ≤ t → negGradientFlow g hf t (q.symm z) ∈ q.symm '' closedBall 0 r) ↔
          z ∈ range P) ∧
        ((∀ t, t ≤ 0 → negGradientFlow g hf t (q.symm z) ∈ q.symm '' closedBall 0 r) ↔
          P z = 0) ∧
        (q.symm z ∈ Flow.stableSet (negGradientFlow g hf) a ↔ z ∈ range P) ∧
        (q.symm z ∈ Flow.unstableSet (negGradientFlow g hf) a ↔ P z = 0) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  set e := extChartAt 𝓘(ℝ, E) a
  set κ := centeredExtChartAt 𝓘(ℝ, E) a with hκ
  set Q : E →L[ℝ] E := 1 - P with hQ
  -- The local stable graph, and the local unstable graph as the stable graph for `-f`.
  obtain ⟨ρs, hρs, Gs, -, hGs0, hPGs, -, hGsd, hGsn, -, ⟨ζs, hζs, hWs⟩, Rs, hRs, hSs⟩ :=
    exists_negGradientFlow_mem_iff_eq_add_localStableGraph g hf hn hfn ha hA hP hAP hα hs hu
  obtain ⟨hA', hQ', hAQ, hs', hu'⟩ :=
    vectorFieldChartDerivative_neg_mgradient_neg_and_one_sub g hA hP hAP hs hu
  obtain ⟨ρu, hρu, Gu, -, hGu0, hQGu, -, hGud, hGun, -, ⟨ζu, hζu, hWu⟩, Ru, hRu, hSu⟩ :=
    exists_negGradientFlow_mem_iff_eq_add_localStableGraph g hf.neg hn hfn.neg ha.neg hA'
      hQ' hAQ hα hs' hu'
  have hPQ (v : E) : P v + Q v = v := by simp [hQ]
  have hQz {v : E} (hv : v ∈ range Q) : Q v = v :=
    ContinuousLinearMap.IsIdempotentElem.apply_coe_range hQ' ⟨v, LinearMap.mem_range.2 hv⟩
  -- The map adding both graphs, a local diffeomorphism near `0` tangent to the identity.
  obtain ⟨Θ, hΘz, h0Θ, hΘs, hΘn, hΘsymm, hΘd⟩ :=
    P.exists_openPartialHomeomorph_add_comp_add_comp Q (by exact_mod_cast hn) hρs hρu
      (fun v hv ↦ hGsn v (ball_subset_closedBall hv))
      (fun v hv ↦ hGun v (ball_subset_closedBall hv))
      hGsd hGud
  have hΘ0 : Θ 0 = 0 := by simp [hΘz, hGs0, hGu0]
  have hΘs0 : Θ.symm 0 = 0 := by simpa [hΘ0] using Θ.left_inv h0Θ
  have h0t : (0 : E) ∈ Θ.target := hΘ0 ▸ Θ.map_source h0Θ
  -- The chart: the centred chart at `a` followed by the inverse of `Θ`.
  set q := κ.trans Θ.symm with hq
  have hqm : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M :=
    TauCeti.trans_mem_maximalAtlas_of_contDiffAt (centeredExtChartAt_mem_maximalAtlas a) hΘsymm
      (by simpa only [OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.symm_target]
        using hΘn)
  have hκa : κ a = 0 := centeredExtChartAt_self _ a
  have haq : a ∈ q.source := by
    rw [hq, OpenPartialHomeomorph.trans_source]
    exact ⟨mem_centeredExtChartAt_source _ a, by simpa [hκa] using h0t⟩
  have hqa : q a = 0 := by simp [hq, hκa, hΘs0]
  have hqsymm (z : E) : q.symm z = κ.symm (Θ z) := by simp [hq]
  have hqt : q.target = Θ.source ∩ Θ ⁻¹' κ.target := by simp [hq]
  -- The derivative at `a`, read in the extended chart.
  have hd : HasFDerivAt (q ∘ e.symm) (ContinuousLinearMap.id ℝ E) (e a) := by
    have hΘd : HasFDerivAt Θ.symm (ContinuousLinearMap.id ℝ E) 0 := by
      have := Θ.hasFDerivAt_symm h0t (f' := ContinuousLinearEquiv.refl ℝ E)
        (by rw [hΘs0, ContinuousLinearEquiv.coe_refl]; exact hΘd)
      simpa using this
    have hsub : HasFDerivAt (fun v ↦ v - e a) (ContinuousLinearMap.id ℝ E) (e a) :=
      (hasFDerivAt_id _).sub_const _
    have := HasFDerivAt.comp (f := fun v ↦ v - e a) (e a)
      (show HasFDerivAt Θ.symm (ContinuousLinearMap.id ℝ E) ((fun v ↦ v - e a) (e a)) by
        simpa using hΘd) hsub
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, E)) a] with v hv
    simp only [comp_apply, hq, OpenPartialHomeomorph.coe_trans, hκ, centeredExtChartAt_apply]
    rw [e.right_inv hv]
  -- Radii: `δ` inside the source of `Θ`, and `r` with `Θ (closedBall 0 r)` small.
  obtain ⟨δ, hδ, hδΘ⟩ := Metric.isOpen_iff.1 Θ.open_source 0 h0Θ
  have hsmall (L : E →L[ℝ] E) {v : E} (hv : ‖v‖ < δ / (‖L‖ + 1)) : ‖L v‖ < δ :=
    calc ‖L v‖ ≤ ‖L‖ * ‖v‖ := L.le_opNorm v
      _ ≤ (‖L‖ + 1) * ‖v‖ := by gcongr; linarith
      _ < δ := by rwa [← lt_div_iff₀' (by positivity)]
  set μ := min (min Rs Ru) (min (δ / (‖P‖ + 1)) (δ / (‖Q‖ + 1)))
  have hμ : 0 < μ := lt_min (lt_min hRs hRu) (lt_min (by positivity) (by positivity))
  have hκt : κ.target ∈ 𝓝 (0 : E) := κ.open_target.mem_nhds (hκa ▸ κ.map_source
    (mem_centeredExtChartAt_source _ a))
  obtain ⟨r₁, hr₁, hr₁V⟩ := Metric.mem_nhds_iff.1 ((Θ.continuousAt h0Θ).preimage_mem_nhds
    (by rw [hΘ0]; exact inter_mem hκt (ball_mem_nhds 0 hμ)))
  set r := min (r₁ / 2) (δ / 2)
  have hr : 0 < r := lt_min (half_pos hr₁) (half_pos hδ)
  have hrb {z : E} (hz : z ∈ closedBall (0 : E) r) :
      z ∈ Θ.source ∧ Θ z ∈ κ.target ∧ ‖Θ z‖ < μ := by
    have hz' := mem_closedBall_zero_iff.1 hz
    have h1 := hr₁V (mem_ball_zero_iff.2 (hz'.trans_lt ((min_le_left _ _).trans_lt
      (half_lt_self hr₁))))
    exact ⟨hδΘ (mem_ball_zero_iff.2 (hz'.trans_lt ((min_le_right _ _).trans_lt
      (half_lt_self hδ)))), h1.1, mem_ball_zero_iff.1 h1.2⟩
  have hrt : closedBall (0 : E) r ⊆ q.target := fun z hz ↦ by
    rw [hqt]
    exact ⟨(hrb hz).1, (hrb hz).2.1⟩
  set S := q.symm '' closedBall 0 r
  have hSR {R : ℝ} (hR : μ ≤ R) : S ⊆ κ.symm '' closedBall 0 R := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨Θ z, mem_closedBall_zero_iff.2 ((hrb hz).2.2.le.trans hR), (hqsymm z).symm⟩
  have hSδ : ∃ δ > 0, ∀ y ∈ κ.source, ‖κ y‖ < δ → y ∈ S := by
    obtain ⟨δ₂, hδ₂, hδ₂V⟩ := Metric.mem_nhds_iff.1 (inter_mem (Θ.open_target.mem_nhds h0t)
      ((Θ.continuousAt_symm h0t).preimage_mem_nhds (by rw [hΘs0]; exact ball_mem_nhds 0 hr)))
    refine ⟨δ₂, hδ₂, fun y hy hyδ ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hδ₂V (mem_ball_zero_iff.2 hyδ)
    exact ⟨Θ.symm (κ y), ball_subset_closedBall h2, by
      rw [hqsymm, Θ.right_inv h1, κ.left_inv hy]⟩
  obtain ⟨ηs, hηs, hSs⟩ := hSs S (hSR ((min_le_left _ _).trans (min_le_left _ _))) hSδ
  obtain ⟨ηu, hηu, hSu⟩ := hSu S (hSR ((min_le_left _ _).trans (min_le_right _ _))) hSδ
  obtain ⟨ρ₁, hρ₁, hρ₁V⟩ := Metric.mem_nhds_iff.1 ((Θ.continuousAt h0Θ).preimage_mem_nhds
    (by rw [hΘ0]; exact ball_mem_nhds 0 (lt_min (lt_min hηs hηu) (lt_min hζs hζu))))
  set ρ := min (ρ₁ / 2) r
  have hρ : 0 < ρ := lt_min (half_pos hρ₁) hr
  refine ⟨q, hqm, haq, hqa, hd, ρ, hρ, r, min_le_right _ _, hrt, fun z hz ↦ ?_⟩
  have hzr : z ∈ closedBall (0 : E) r := closedBall_subset_closedBall (min_le_right _ _) hz
  obtain ⟨hzΘ, hzκ, hzμ⟩ := hrb hzr
  have hzs := hΘs hzΘ
  have hy : q.symm z ∈ κ.source := by rw [hqsymm]; exact κ.map_target hzκ
  have hκy : κ (q.symm z) = Θ z := by rw [hqsymm, κ.right_inv hzκ]
  have hzηζ : ‖Θ z‖ < min (min ηs ηu) (min ζs ζu) := mem_ball_zero_iff.1 (hρ₁V
    (mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).trans_lt
      ((min_le_left _ _).trans_lt (half_lt_self hρ₁)))))
  have hzη : ‖Θ z‖ < min ηs ηu := hzηζ.trans_le (min_le_left _ _)
  have hzζ : ‖Θ z‖ < min ζs ζu := hzηζ.trans_le (min_le_right _ _)
  have hμP : ‖Θ z‖ < δ / (‖P‖ + 1) :=
    hzμ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hμQ : ‖Θ z‖ < δ / (‖Q‖ + 1) :=
    hzμ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  -- The confinement and the membership in the stable set are both read off the stable graph,
  -- and likewise for the unstable graph.
  have hstab : (∃ w ∈ range P ∩ closedBall 0 ρs, κ (q.symm z) = w + Gs w) ↔ z ∈ range P := by
    rw [hκy]
    exact exists_eq_add_iff_mem_range hP hPQ hPGs hGu0 hΘz hzΘ hzs.1
      (hδΘ (mem_ball_zero_iff.2 (hsmall P hμP)))
  have hunst : (∃ w ∈ range Q ∩ closedBall 0 ρu, κ (q.symm z) = w + Gu w) ↔ P z = 0 := by
    rw [hκy, exists_eq_add_iff_mem_range hQ' (fun v ↦ by rw [add_comm, hPQ]) hQGu hGs0
        (fun v ↦ by rw [hΘz, add_right_comm]) hzΘ hzs.2
        (hδΘ (mem_ball_zero_iff.2 (hsmall Q hμQ)))]
    constructor
    · intro hzQ
      simpa [hQz hzQ] using hPQ z
    · intro hzP
      exact ⟨z, by simp [hzP]⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hSs _ hy (hκy ▸ hzη.trans_le (min_le_left _ _))]
    exact hstab
  · have hrev : (∀ t, t ≤ 0 → negGradientFlow g hf t (q.symm z) ∈ S) ↔
        ∀ t, 0 ≤ t → negGradientFlow g hf.neg t (q.symm z) ∈ S := by
      rw [negGradientFlow_neg hf hf.neg, Flow.forall_nonneg_reverse_apply_mem_iff]
    rw [hrev, hSu _ hy (hκy ▸ hzη.trans_le (min_le_right _ _)), ← hQ]
    exact hunst
  · rw [hWs _ hy (hκy ▸ hzζ.trans_le (min_le_left _ _))]
    exact hstab
  · rw [← Flow.stableSet_reverse, ← negGradientFlow_neg hf hf.neg,
      hWu _ hy (hκy ▸ hzζ.trans_le (min_le_right _ _)), ← hQ]
    exact hunst

/-- **A box chart at a critical point** `c` of a `C²` function `f`, for the negative gradient flow
of the metric `g`: the chart derivative `A` of `-∇f` at `c`, a projection `P` commuting with `A`
such that, for some constants `K` and `α > 0`, `exp (t • A)` contracts the range of `P` at rate `α`
forward in time and the kernel of `P` backward in time, with constant `K`, and a chart `q` of the
maximal `C²` atlas with `c` in its source, `q c = 0`, derivative the identity at `c` when read in
the extended chart at `c`, such that for some radii `ρ, r > 0` and `‖z‖ ≤ ρ` the forward orbit of
`q.symm z` stays in `q.symm '' closedBall 0 r` exactly when `z` lies in the range of `P`, and its
backward orbit exactly when `P z = 0`. The constants and the radii are not part of the data. Such
charts exist at every nondegenerate critical point of a `C³` function
(`nonempty_negGradientBoxChart`). -/
@[ext]
structure NegGradientBoxChart (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (c : M) where
  /-- The chart derivative of `-∇f` at `c`. -/
  A : E →L[ℝ] E
  /-- The projection onto the stable directions of `A`, along the unstable ones. -/
  P : E →L[ℝ] E
  /-- The chart. -/
  q : OpenPartialHomeomorph M E
  coe_A : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) c
  isIdempotentElem_P : IsIdempotentElem P
  commute_A_P : Commute A P
  exists_dichotomy : ∃ K α : ℝ≥0, 0 < α ∧
    (∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖NormedSpace.exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖) ∧
    ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖NormedSpace.exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖
  mem_maximalAtlas : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M
  mem_source : c ∈ q.source
  apply_self : q c = 0
  hasFDerivAt : HasFDerivAt (q ∘ (extChartAt 𝓘(ℝ, E) c).symm) (ContinuousLinearMap.id ℝ E)
    (extChartAt 𝓘(ℝ, E) c c)
  exists_negGradientFlow_mem_iff : ∃ ρ > 0, ∃ r > 0, ∀ z ∈ closedBall (0 : E) ρ,
    ((∀ t, 0 ≤ t → negGradientFlow g hf t (q.symm z) ∈ q.symm '' closedBall 0 r) ↔
      z ∈ range P) ∧
    ((∀ t, t ≤ 0 → negGradientFlow g hf t (q.symm z) ∈ q.symm '' closedBall 0 r) ↔ P z = 0)

namespace NegGradientBoxChart

variable {g} {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {c : M} (B : NegGradientBoxChart g hf c)

/-- The chart of a box chart lies in the maximal `C¹` atlas of `M`. -/
theorem mem_maximalAtlas_one : B.q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M :=
  IsManifold.maximalAtlas_subset_of_le (by norm_num) B.mem_maximalAtlas

/-- The stable subspace of a box chart: the range of its projection `P`, in the tangent space at
the critical point. -/
noncomputable def stable : Submodule ℝ (TangentSpace 𝓘(ℝ, E) c) :=
  B.P.range.map ((tangentSpaceCastModel 𝓘(ℝ, E) c).symm : E →ₗ[ℝ] _)

/-- The unstable subspace of a box chart: the kernel of its projection `P`, in the tangent space
at the critical point. -/
noncomputable def unstable : Submodule ℝ (TangentSpace 𝓘(ℝ, E) c) :=
  B.P.ker.map ((tangentSpaceCastModel 𝓘(ℝ, E) c).symm : E →ₗ[ℝ] _)

theorem stable_def :
    B.stable = B.P.range.map ((tangentSpaceCastModel 𝓘(ℝ, E) c).symm : E →ₗ[ℝ] _) := (rfl)

theorem unstable_def :
    B.unstable = B.P.ker.map ((tangentSpaceCastModel 𝓘(ℝ, E) c).symm : E →ₗ[ℝ] _) := (rfl)

/-- A tangent vector at the critical point lies in the stable subspace of a box chart exactly when
its reading in the model space lies in the range of the projection `P`. -/
theorem mem_stable_iff {v : TangentSpace 𝓘(ℝ, E) c} :
    v ∈ B.stable ↔ tangentSpaceCastModel 𝓘(ℝ, E) c v ∈ range B.P := by
  simp [stable_def]

/-- A tangent vector at the critical point lies in the unstable subspace of a box chart exactly
when the projection `P` kills its reading in the model space. -/
theorem mem_unstable_iff {v : TangentSpace 𝓘(ℝ, E) c} :
    v ∈ B.unstable ↔ B.P (tangentSpaceCastModel 𝓘(ℝ, E) c v) = 0 := by
  simp [unstable_def]

/-- The stable and unstable subspaces of a box chart are complements. -/
theorem isCompl_stable_unstable : IsCompl B.stable B.unstable := by
  rw [stable_def, unstable_def]
  exact Submodule.isCompl_map (tangentSpaceCastModel 𝓘(ℝ, E) c).symm.toLinearEquiv
    (ContinuousLinearMap.IsIdempotentElem.isCompl B.isIdempotentElem_P)

/-- The continuous linear map `(x, y) ↦ x + y` from `B.stable × B.unstable` to the model space
`E`, through which the chart `B.q` reads a pair of a stable and an unstable vector at `c`. -/
noncomputable def addL :
    B.stable × B.unstable →L[ℝ] E :=
  (tangentSpaceCastModel 𝓘(ℝ, E) c).toContinuousLinearMap.comp
    (B.stable.subtypeL.coprod B.unstable.subtypeL)

theorem addL_apply (x : B.stable × B.unstable) :
    B.addL x = tangentSpaceCastModel 𝓘(ℝ, E) c ((x.1 : TangentSpace 𝓘(ℝ, E) c) + x.2) := by
  simp [addL]

/-- `B.addL x = v` exactly when the sum `x.1 + x.2` in the tangent space at `c` is the vector `v`
of the model space read in that tangent space. -/
theorem addL_eq_iff {x : B.stable × B.unstable} {v : E} :
    B.addL x = v ↔
      (x.1 : TangentSpace 𝓘(ℝ, E) c) + x.2 = (tangentSpaceCastModel 𝓘(ℝ, E) c).symm v := by
  rw [addL_apply, ContinuousLinearEquiv.eq_symm_apply]

/-- The map `B.addL` as a continuous linear equivalence `(B.stable × B.unstable) ≃L[ℝ] E`:
since the stable and unstable subspaces of a box chart are complements, every vector of the model
space is read as `x + y` for exactly one pair of a stable vector `x` and an unstable vector `y` at
the critical point. -/
noncomputable def addLEquiv : (B.stable × B.unstable) ≃L[ℝ] E :=
  (B.stable.prodEquivOfIsCompl B.unstable B.isCompl_stable_unstable).toContinuousLinearEquiv.trans
    (tangentSpaceCastModel 𝓘(ℝ, E) c)

@[simp]
theorem coe_addLEquiv : (B.addLEquiv : B.stable × B.unstable →L[ℝ] E) = B.addL := by
  ext x <;> simp [addLEquiv, addL_apply]

@[simp]
theorem addLEquiv_apply (x : B.stable × B.unstable) : B.addLEquiv x = B.addL x := by
  rw [← coe_addLEquiv, ContinuousLinearEquiv.coe_coe]

/-- The inverse of `B.addLEquiv` recovers a pair of a stable and an unstable vector from its sum
`B.addL x`. -/
@[simp]
theorem addLEquiv_symm_addL (x : B.stable × B.unstable) : B.addLEquiv.symm (B.addL x) = x := by
  rw [← addLEquiv_apply, ContinuousLinearEquiv.symm_apply_apply]

/-- Summing the two parts that the inverse of `B.addLEquiv` gives for `v` returns `v`. -/
@[simp]
theorem addL_addLEquiv_symm (v : E) : B.addL (B.addLEquiv.symm v) = v := by
  rw [← addLEquiv_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- The map `B.addL` is injective, since `B.stable` and `B.unstable` are complements. -/
theorem addL_injective : Function.Injective B.addL := by
  simpa [← coe_addLEquiv] using B.addLEquiv.injective

/-- The map `B.addL` is surjective: every vector of the model space is the sum of a stable and an
unstable vector at the critical point. -/
theorem addL_surjective : Function.Surjective B.addL := by
  simpa [← coe_addLEquiv] using B.addLEquiv.surjective

/-- The point of `M` that the box chart `B` reads as `y ∈ B.stable × B.unstable`: the image of
`B.addL y` under the inverse of the chart `B.q`. -/
noncomputable def read (y : B.stable × B.unstable) : M :=
  B.q.symm (B.addL y)

theorem read_def (y : B.stable × B.unstable) : B.read y = B.q.symm (B.addL y) := (rfl)

/-- **The chart of a box chart read in the tangent space.** The chart `B.q` of a box chart `B`
at `c`, followed by the inverse `ι` of Mathlib's `tangentSpaceCastModel` at `c`, which reads a
vector of the model space `E` in the tangent space at `c`. It is a partial homeomorphism from `M`
to the tangent space at `c`, in which `B.stable` and `B.unstable` lie, with the source of
`B.q`. -/
noncomputable def tangentChart : OpenPartialHomeomorph M (TangentSpace 𝓘(ℝ, E) c) :=
  B.q.transHomeomorph (tangentSpaceCastModel 𝓘(ℝ, E) c).symm.toHomeomorph

theorem tangentChart_def :
    B.tangentChart = B.q.transHomeomorph (tangentSpaceCastModel 𝓘(ℝ, E) c).symm.toHomeomorph :=
  (rfl)

@[simp]
theorem tangentChart_apply (x : M) :
    B.tangentChart x = (tangentSpaceCastModel 𝓘(ℝ, E) c).symm (B.q x) := by
  simp [tangentChart_def]

@[simp]
theorem tangentChart_symm_apply (v : TangentSpace 𝓘(ℝ, E) c) :
    B.tangentChart.symm v = B.q.symm (tangentSpaceCastModel 𝓘(ℝ, E) c v) := by
  simp [tangentChart_def, ContinuousLinearEquiv.coe_toHomeomorph]

@[simp]
theorem tangentChart_source : B.tangentChart.source = B.q.source := by
  simp [tangentChart_def]

/-- The inverse of `B.tangentChart` reads the sum `x.1 + x.2` as the point `B.read x`. -/
theorem tangentChart_symm_add (x : B.stable × B.unstable) :
    B.tangentChart.symm ((x.1 : TangentSpace 𝓘(ℝ, E) c) + x.2) = B.read x := by
  rw [tangentChart_symm_apply, read_def, addL_apply]

/-- A pair `y` of `B.stable × B.unstable` is read by `B.addL` as the chart value `B.q p` of a
point `p` exactly when the sum `y.1 + y.2` is the value of `p` under `B.tangentChart`. -/
theorem addL_eq_q_iff {y : B.stable × B.unstable} {p : M} :
    B.addL y = B.q p ↔ (y.1 : TangentSpace 𝓘(ℝ, E) c) + y.2 = B.tangentChart p := by
  rw [addL_eq_iff, tangentChart_apply]

/-- A pair that `B.addL` maps into the target of the chart `B.q` reads as a point of its source. -/
theorem read_mem_source {y : B.stable × B.unstable} (hy : B.addL y ∈ B.q.target) :
    B.read y ∈ B.q.source := by
  rw [read_def]
  exact B.q.map_target hy

/-- The chart `B.q` sends the reading of a pair that `B.addL` maps into its target back to the
image of the pair under `B.addL`. -/
theorem apply_read {y : B.stable × B.unstable} (hy : B.addL y ∈ B.q.target) :
    B.q (B.read y) = B.addL y := by
  rw [read_def, B.q.right_inv hy]

/-- A pair that `B.addL` maps to the image under the chart `B.q` of a point `p` of its source
reads as `p`. -/
theorem read_eq_of_addL_eq_apply {y : B.stable × B.unstable} {p : M} (hp : p ∈ B.q.source)
    (h : B.addL y = B.q p) : B.read y = p := by
  rw [read_def, h, B.q.left_inv hp]

/-- A box chart reads the origin as its critical point. -/
@[simp]
theorem read_zero : B.read 0 = c :=
  B.read_eq_of_addL_eq_apply B.mem_source (by rw [map_zero, B.apply_self])

/-- The reading of a box chart is continuous on every set that `B.addL` maps into the target of
the chart `B.q`. -/
theorem continuousOn_read {s : Set (B.stable × B.unstable)} (hs : MapsTo B.addL s B.q.target) :
    ContinuousOn B.read s := by
  rw [show B.read = B.q.symm ∘ B.addL from funext B.read_def]
  exact B.q.continuousOn_symm.comp B.addL.continuous.continuousOn hs

/-- The reading of a box chart is `C²` at every pair that `B.addL` maps into the target of the
chart `B.q`, for the norms that a `RiemannianBundle` instance gives the stable and unstable
spaces. -/
theorem contMDiffAt_read [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {y : B.stable × B.unstable} (hy : B.addL y ∈ B.q.target) :
    ContMDiffAt 𝓘(ℝ, B.stable × B.unstable) 𝓘(ℝ, E) 2 B.read y := by
  rw [show B.read = B.q.symm ∘ B.addL from funext B.read_def]
  exact (contMDiffAt_symm_of_mem_maximalAtlas B.mem_maximalAtlas hy).comp y
    B.addL.contDiff.contMDiff.contMDiffAt

/-- The reading of a box chart is injective on every set that `B.addL` maps into the target of
the chart `B.q`. -/
theorem injOn_read {s : Set (B.stable × B.unstable)} (hs : MapsTo B.addL s B.q.target) :
    InjOn B.read s := by
  rw [show B.read = B.q.symm ∘ B.addL from funext B.read_def]
  exact B.q.symm.injOn.comp B.addL_injective.injOn (B.q.symm_source ▸ hs)

/-- A pair that `B.addL` maps into the target of the chart `B.q` is recovered from the chart value
of the point that it reads. -/
theorem addLEquiv_symm_q_read {y : B.stable × B.unstable} (hy : B.addL y ∈ B.q.target) :
    B.addLEquiv.symm (B.q (B.read y)) = y := by
  rw [B.apply_read hy, addLEquiv_symm_addL]

/-- Recovering a pair from the point that it reads is continuous: for `B.addL y` in the target of
the chart `B.q`, the map `x ↦ B.addLEquiv.symm (B.q x)` tends to `y` at `B.read y`. -/
theorem tendsto_addLEquiv_symm_q_read {y : B.stable × B.unstable} (hy : B.addL y ∈ B.q.target) :
    Tendsto (fun x ↦ B.addLEquiv.symm (B.q x)) (𝓝 (B.read y)) (𝓝 y) := by
  simpa only [Function.comp_def, B.addLEquiv_symm_q_read hy] using
    (B.addLEquiv.symm.continuous.continuousAt.comp
      (B.q.continuousAt (B.read_mem_source hy))).tendsto

/-- **Pairs read ever closer to the reading of a pair tend to it.** Let `B.addL y` and, eventually
along a filter, the sums `B.addL (w a)` lie in the target of the chart of the box chart `B`. If the
points `B.read (w a)` tend to `B.read y`, then `w a` tends to `y`. -/
theorem tendsto_of_tendsto_read {α : Type*} {l : Filter α} {y : B.stable × B.unstable}
    (hy : B.addL y ∈ B.q.target) {w : α → B.stable × B.unstable}
    (hw : ∀ᶠ a in l, B.addL (w a) ∈ B.q.target)
    (h : Tendsto (fun a ↦ B.read (w a)) l (𝓝 (B.read y))) : Tendsto w l (𝓝 y) := by
  refine ((B.tendsto_addLEquiv_symm_q_read hy).comp h).congr' ?_
  filter_upwards [hw] with a ha
  rw [Function.comp_apply, B.addLEquiv_symm_q_read ha]

/-- **Pairs read ever closer to the critical point tend to `0`.** Let `w a` be pairs whose sum
`B.addL (w a)` eventually lies in the target of the chart of the box chart `B`. If the points
`B.read (w a)` tend to the critical point `c` along a filter, then `w a` tends to `0`. -/
theorem tendsto_nhds_zero_of_tendsto_read {α : Type*} {l : Filter α}
    {w : α → B.stable × B.unstable} (hw : ∀ᶠ a in l, B.addL (w a) ∈ B.q.target)
    (h : Tendsto (fun a ↦ B.read (w a)) l (𝓝 c)) : Tendsto w l (𝓝 0) :=
  B.tendsto_of_tendsto_read (by rw [map_zero, ← B.apply_self]; exact B.q.map_source B.mem_source)
    hw (by rwa [read_zero])

/-- Let the chart of a box chart read its closed box of radius `r`. If a point `(y, w)` of that
box reads as a point `(z, 0)` of the stable axis in the box, then `w = 0`. -/
theorem eq_zero_of_read_eq_read_mk_zero
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] {r : ℝ}
    (hs : MapsTo B.addL (closedBall (0 : B.stable) r ×ˢ closedBall (0 : B.unstable) r)
      B.q.target)
    {y z : B.stable} {w : B.unstable} (hy : y ∈ closedBall 0 r) (hw : w ∈ closedBall 0 r)
    (hz : z ∈ closedBall 0 r) (h : B.read (y, w) = B.read (z, 0)) : w = 0 :=
  congrArg Prod.snd <| B.injOn_read hs ⟨hy, hw⟩
    (Prod.mk_zero_mem_closedBall_prod_iff.2 (mem_closedBall_zero_iff.1 hz)) h

/-- **Small boxes lie in the target of a box chart**: for every small `δ > 0`, the map `B.addL`,
`x ↦ x.1 + x.2`, maps the box `‖x.1‖, ‖x.2‖ ≤ δ` of `B.stable × B.unstable` into the target of
the chart `B.q`, for the norms that a `RiemannianBundle` instance gives the stable and unstable
spaces. -/
theorem eventually_addL_mem_target [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      MapsTo B.addL (closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ) B.q.target := by
  have h0 : B.addL 0 ∈ B.q.target := by
    rw [map_zero, ← B.apply_self]
    exact B.q.map_source B.mem_source
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1
    (B.addL.continuous.continuousAt.preimage_mem_nhds (B.q.open_target.mem_nhds h0))
  filter_upwards [Ioo_mem_nhdsGT hr] with δ hδ x hx
  refine hrt (mem_ball_zero_iff.2 ?_)
  rw [Prod.norm_def]
  exact (max_le (mem_closedBall_zero_iff.1 hx.1) (mem_closedBall_zero_iff.1 hx.2)).trans_lt hδ.2

/-- The reading `tangentSpaceCastModel` of the stable subspace of a box chart is the range of its
projection `P`. -/
theorem map_stable : B.stable.map (tangentSpaceCastModel 𝓘(ℝ, E) c : _ →ₗ[ℝ] E) =
    LinearMap.range (B.P : E →ₗ[ℝ] E) := by
  ext v
  simp [Submodule.mem_map_equiv, mem_stable_iff]

/-- The reading `tangentSpaceCastModel` of the unstable subspace of a box chart is the kernel of
its projection `P`. -/
theorem map_unstable : B.unstable.map (tangentSpaceCastModel 𝓘(ℝ, E) c : _ →ₗ[ℝ] E) =
    LinearMap.ker (B.P : E →ₗ[ℝ] E) := by
  ext v
  simp [Submodule.mem_map_equiv, mem_unstable_iff]

/-- The stable subspace of a box chart, in the tangent space at the critical point, is identified
with the range of the projection `P` in the model space by `tangentSpaceCastModel`. -/
noncomputable def stableEquivRange :
    B.stable ≃L[ℝ] LinearMap.range (B.P : E →ₗ[ℝ] E) :=
  (tangentSpaceCastModel 𝓘(ℝ, E) c).ofSubmodules _ _ B.map_stable

/-- The unstable subspace of a box chart, in the tangent space at the critical point, is identified
with the kernel of the projection `P` in the model space by `tangentSpaceCastModel`. -/
noncomputable def unstableEquivKer :
    B.unstable ≃L[ℝ] LinearMap.ker (B.P : E →ₗ[ℝ] E) :=
  (tangentSpaceCastModel 𝓘(ℝ, E) c).ofSubmodules _ _ B.map_unstable

@[simp]
theorem coe_stableEquivRange_apply (v : B.stable) :
    (B.stableEquivRange v : E) = tangentSpaceCastModel 𝓘(ℝ, E) c (v : TangentSpace 𝓘(ℝ, E) c) :=
  ContinuousLinearEquiv.ofSubmodules_apply _ _ _

@[simp]
theorem coe_stableEquivRange_symm_apply (v : LinearMap.range (B.P : E →ₗ[ℝ] E)) :
    (B.stableEquivRange.symm v : TangentSpace 𝓘(ℝ, E) c) =
      (tangentSpaceCastModel 𝓘(ℝ, E) c).symm (v : E) :=
  ContinuousLinearEquiv.ofSubmodules_symm_apply _ _ _

@[simp]
theorem coe_unstableEquivKer_apply (v : B.unstable) :
    (B.unstableEquivKer v : E) = tangentSpaceCastModel 𝓘(ℝ, E) c (v : TangentSpace 𝓘(ℝ, E) c) :=
  ContinuousLinearEquiv.ofSubmodules_apply _ _ _

@[simp]
theorem coe_unstableEquivKer_symm_apply (v : LinearMap.ker (B.P : E →ₗ[ℝ] E)) :
    (B.unstableEquivKer.symm v : TangentSpace 𝓘(ℝ, E) c) =
      (tangentSpaceCastModel 𝓘(ℝ, E) c).symm (v : E) :=
  ContinuousLinearEquiv.ofSubmodules_symm_apply _ _ _

/-- A pair of a stable and an unstable vector at the critical point is read by the chart of a box
chart as the sum, in the model space, of their images in the range and the kernel of `P`. -/
theorem addL_apply_eq_add (x : B.stable × B.unstable) :
    B.addL x = (B.stableEquivRange x.1 : E) + B.unstableEquivKer x.2 := by
  simp [addL_apply]

/-- A box chart reads the pair `(0, z)`, for an unstable vector `z`, as the image of `z` in the
kernel of `P`. -/
theorem addL_zero_left (z : B.unstable) : B.addL (0, z) = (B.unstableEquivKer z : E) := by
  rw [addL_apply_eq_add, map_zero, Submodule.coe_zero, zero_add]

/-- A box chart reads the pair `(w, 0)`, for a stable vector `w`, as the image of `w` in the
range of `P`. -/
theorem addL_zero_right (w : B.stable) : B.addL (w, 0) = (B.stableEquivRange w : E) := by
  rw [addL_apply_eq_add, map_zero, Submodule.coe_zero, add_zero]

/-- The point of `M` that a box chart reads as `x ∈ B.stable × B.unstable` is the image, under the
inverse of the chart, of the sum in the model space of the images of `x.1` in the range and of
`x.2` in the kernel of `P`. -/
theorem read_eq_symm_add (x : B.stable × B.unstable) :
    B.read x = B.q.symm ((B.stableEquivRange x.1 : E) + B.unstableEquivKer x.2) := by
  rw [read_def, addL_apply_eq_add]

/-- The point of `M` that a box chart reads as the point `(0, z)` of the unstable subspace is the
image, under the inverse of the chart, of the image of `z` in the kernel of `P`. -/
theorem read_zero_left (z : B.unstable) : B.read (0, z) = B.q.symm (B.unstableEquivKer z) := by
  rw [read_def, addL_zero_left]

/-- The point of `M` that a box chart reads as the point `(w, 0)` of the stable subspace is the
image, under the inverse of the chart, of the image of `w` in the range of `P`. -/
theorem read_zero_right (w : B.stable) : B.read (w, 0) = B.q.symm (B.stableEquivRange w) := by
  rw [read_def, addL_zero_right]

/-- **The exit coordinate of a broken trajectory between two boxes.** Let the time-`T` map of the
negative gradient flow carry the point of the unstable subspace of `B` with coordinate `z` to the
point `z'` of the stable subspace of `B'`, and let `B.addL (0, z)` and `B.addL (0, v)` lie in the
target of the chart of `B`. If the time-`T` map also carries the point that `B` reads as `(0, v)`
to the point that `B'` reads as `(w₀, 0)`, where `w₀` is the stable vector with value `z'`, then
`v = z`. -/
theorem eq_of_negGradientFlow_read_eq {c' : M} (B' : NegGradientBoxChart g hf c') {T : ℝ}
    {z v : B.unstable} (hz : B.addL (0, z) ∈ B.q.target) (hv : B.addL (0, v) ∈ B.q.target)
    {z' : E} (hPz' : z' ∈ range B'.P)
    (hT : negGradientFlow g hf T (B.q.symm (B.unstableEquivKer z)) = B'.q.symm z')
    (hflow : negGradientFlow g hf T (B.read (0, v)) =
      B'.read (B'.stableEquivRange.symm ⟨z', hPz'⟩, 0)) : v = z := by
  have hs : MapsTo B.addL {(0, v), (0, z)} B.q.target := by
    rintro _ (rfl | rfl) <;> assumption
  refine (Prod.mk.inj (B.injOn_read hs (Or.inl rfl) (Or.inr rfl)
    (((negGradientFlow g hf).toHomeomorph T).injective ?_))).2
  rw [Flow.toHomeomorph_apply, Flow.toHomeomorph_apply, hflow, B'.read_zero_right,
    ContinuousLinearEquiv.apply_symm_apply, read_zero_left, hT]

/-- **A short time of the flow moves the coordinates of the points of a compact set of a box chart
only a little, uniformly.** Let `K` be a compact set of pairs that `B.addL` maps into the target
of the chart of `B`, and let `ε > 0`. Then for every time `t` close enough to `0`, every `w₀ ∈ K`,
and every `w` with `B.addL w` in that target which `B` reads as the image of `B.read w₀` under the
negative gradient flow for the time `t`, we have `‖w - w₀‖ < ε`. -/
theorem eventually_forall_norm_sub_lt_of_read_eq_negGradientFlow
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] {K : Set (B.stable × B.unstable)}
    (hK : IsCompact K) (hKt : MapsTo B.addL K B.q.target) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ w₀ ∈ K, ∀ w : B.stable × B.unstable, B.addL w ∈ B.q.target →
      B.read w = negGradientFlow g hf t (B.read w₀) → ‖w - w₀‖ < ε := by
  refine hK.eventually_forall_of_forall_eventually fun w₀ hw₀ ↦ ?_
  -- The coordinates of the image of `B.read w₁` under the flow for the time `t`, as a function
  -- of `(t, w₁)`, are continuous at `(0, w₀)`, where they are `w₀`.
  have hφ : ContinuousAt (fun p : ℝ × (B.stable × B.unstable) ↦
      negGradientFlow g hf p.1 (B.read p.2)) (0, w₀) := by
    have hread : ContinuousAt B.read w₀ :=
      (B.continuousOn_read (s := B.addL ⁻¹' B.q.target) fun _ h ↦ h).continuousAt
        ((B.q.open_target.preimage B.addL.continuous).mem_nhds (hKt hw₀))
    exact (negGradientFlow g hf).cont'.continuousAt.comp
      (continuousAt_fst.prodMk (ContinuousAt.comp (x := ((0 : ℝ), w₀)) hread continuousAt_snd))
  have hφ₀ : Tendsto (fun p : ℝ × (B.stable × B.unstable) ↦
      negGradientFlow g hf p.1 (B.read p.2)) (𝓝 (0, w₀)) (𝓝 (B.read w₀)) := by
    simpa only [Flow.map_zero_apply] using hφ.tendsto
  have hFc : Tendsto (fun p : ℝ × (B.stable × B.unstable) ↦
      B.addLEquiv.symm (B.q (negGradientFlow g hf p.1 (B.read p.2)))) (𝓝 (0, w₀)) (𝓝 w₀) :=
    (B.tendsto_addLEquiv_symm_q_read (hKt hw₀)).comp hφ₀
  have hε2 : 0 < ε / 2 := half_pos hε
  filter_upwards [hFc.eventually (ball_mem_nhds _ hε2),
    continuous_snd.continuousAt.eventually (ball_mem_nhds w₀ hε2)] with p hp hp₂ w hw hread
  rw [← hread, B.addLEquiv_symm_q_read hw] at hp
  rw [← dist_eq_norm]
  linarith [dist_triangle_right w p.2 w₀, mem_ball.1 hp₂]

/-- **A short time of the flow moves the coordinates of a point of a box chart only a little.**
Let `B.addL w₀` lie in the target of the chart of `B`, and let `ε > 0`. Then for every time `t`
close enough to `0`, every `w` with `B.addL w` in that target which `B` reads as the image of
`B.read w₀` under the negative gradient flow for the time `t` satisfies `‖w - w₀‖ < ε`. -/
theorem eventually_norm_sub_lt_of_read_eq_negGradientFlow
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] {w₀ : B.stable × B.unstable}
    (hw₀ : B.addL w₀ ∈ B.q.target) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ w : B.stable × B.unstable, B.addL w ∈ B.q.target →
      B.read w = negGradientFlow g hf t (B.read w₀) → ‖w - w₀‖ < ε := by
  filter_upwards [B.eventually_forall_norm_sub_lt_of_read_eq_negGradientFlow isCompact_singleton
    (mapsTo_singleton.2 hw₀) hε] with t ht using ht w₀ rfl

/-- The stable coordinate of a point `x` of `M` in a box chart: the vector of the stable subspace
at the critical point whose reading in the model space is the projection `P (B.q x)` of the chart
value of `x` onto the range of `P`. -/
noncomputable def readStable (x : M) :
    B.stable :=
  B.stableEquivRange.symm ⟨B.P (B.q x), LinearMap.mem_range_self _ _⟩

theorem readStable_def (x : M) :
    B.readStable x = B.stableEquivRange.symm ⟨B.P (B.q x), LinearMap.mem_range_self _ _⟩ := (rfl)

/-- The stable coordinate of `x` in a box chart, as a vector of the tangent space at the critical
point, is the projection `P (B.q x)` read in that tangent space. -/
@[simp]
theorem coe_readStable (x : M) :
    (B.readStable x : TangentSpace 𝓘(ℝ, E) c) =
      (tangentSpaceCastModel 𝓘(ℝ, E) c).symm (B.P (B.q x)) := by
  rw [readStable_def, coe_stableEquivRange_symm_apply]

/-- The image of the stable coordinate of `x` in the range of `P` is the projection `P (B.q x)` of
the chart value of `x`. -/
@[simp]
theorem stableEquivRange_readStable (x : M) :
    B.stableEquivRange (B.readStable x) = ⟨B.P (B.q x), LinearMap.mem_range_self _ _⟩ := by
  rw [readStable_def, ContinuousLinearEquiv.apply_symm_apply]

/-- The projection `P` of a box chart sends the sum `B.addL x` of a stable and an unstable vector
to the image of the stable vector `x.1` in the range of `P`. -/
theorem P_addL (x : B.stable × B.unstable) : B.P (B.addL x) = B.stableEquivRange x.1 := by
  have h2 : B.P (B.unstableEquivKer x.2 : E) = 0 := (B.unstableEquivKer x.2).property
  rw [addL_apply_eq_add, map_add,
    ContinuousLinearMap.IsIdempotentElem.apply_coe_range B.isIdempotentElem_P, h2, add_zero]

/-- A box chart reads a pair `y` of a stable and an unstable vector in the range of its projection
`P` exactly when the unstable vector `y.2` vanishes. -/
theorem addL_mem_range_iff (y : B.stable × B.unstable) : B.addL y ∈ range B.P ↔ y.2 = 0 := by
  constructor
  · rintro ⟨w, hw⟩
    have hP : B.P (B.addL y) = B.addL (y.1, 0) := by
      rw [P_addL, addL_zero_right]
    rw [← hw, ContinuousLinearMap.IsIdempotentElem.apply_apply B.isIdempotentElem_P, hw] at hP
    exact congrArg Prod.snd (B.addL_injective hP)
  · intro hy
    obtain ⟨w, hw⟩ := LinearMap.mem_range.1 (B.stableEquivRange y.1).property
    refine ⟨w, ?_⟩
    rw [← Prod.mk.eta (p := y), hy, addL_zero_right, ← hw, ContinuousLinearMap.coe_coe]

/-- The projection `P` of a box chart vanishes on the sum `B.addL y` of a stable and an unstable
vector exactly when the stable vector `y.1` vanishes. -/
theorem P_addL_eq_zero_iff (y : B.stable × B.unstable) : B.P (B.addL y) = 0 ↔ y.1 = 0 := by
  rw [P_addL, Submodule.coe_eq_zero, map_eq_zero_iff _ B.stableEquivRange.injective]

/-- The inverse of `B.addLEquiv` splits a vector `v` of the model space into its projection
`P v` onto the range of `P`, read in the stable subspace, and `v - P v` in the kernel of `P`, read
in the unstable subspace. -/
theorem addLEquiv_symm_apply (v : E) :
    B.addLEquiv.symm v =
      (B.stableEquivRange.symm ⟨B.P v, LinearMap.mem_range_self _ _⟩,
        B.unstableEquivKer.symm ⟨v - B.P v,
          ContinuousLinearMap.IsIdempotentElem.sub_apply_mem_ker B.isIdempotentElem_P v⟩) := by
  rw [ContinuousLinearEquiv.symm_apply_eq, addLEquiv_apply, addL_apply_eq_add]
  simp

/-- The stable component of the inverse of `B.addLEquiv`: the projection `P v`, read in the
stable subspace. -/
@[simp]
theorem coe_addLEquiv_symm_apply_fst (v : E) :
    ((B.addLEquiv.symm v).1 : TangentSpace 𝓘(ℝ, E) c) =
      (tangentSpaceCastModel 𝓘(ℝ, E) c).symm (B.P v) := by
  simp [addLEquiv_symm_apply]

/-- The unstable component of the inverse of `B.addLEquiv`: the vector `v - P v`, read in the
unstable subspace. -/
@[simp]
theorem coe_addLEquiv_symm_apply_snd (v : E) :
    ((B.addLEquiv.symm v).2 : TangentSpace 𝓘(ℝ, E) c) =
      (tangentSpaceCastModel 𝓘(ℝ, E) c).symm (v - B.P v) := by
  simp [addLEquiv_symm_apply]

/-- The model space `E` of a box chart, split as the product of the range and the kernel of the
projection `P`: the continuous linear equivalence that sends `(x, y)` to `x + y`, whose inverse
sends `v` to `(P v, v - P v)` (`NegGradientBoxChart.rangeProdKerEquiv_symm_apply`). -/
noncomputable def rangeProdKerEquiv :
    (LinearMap.range (B.P : E →ₗ[ℝ] E) × LinearMap.ker (B.P : E →ₗ[ℝ] E)) ≃L[ℝ] E :=
  Submodule.prodEquivOfIsTopCompl _ _
    (ContinuousLinearMap.IsIdempotentElem.isTopCompl B.isIdempotentElem_P)

theorem rangeProdKerEquiv_def :
    B.rangeProdKerEquiv = Submodule.prodEquivOfIsTopCompl _ _
      (ContinuousLinearMap.IsIdempotentElem.isTopCompl B.isIdempotentElem_P) := (rfl)

@[simp]
theorem rangeProdKerEquiv_apply
    (x : LinearMap.range (B.P : E →ₗ[ℝ] E) × LinearMap.ker (B.P : E →ₗ[ℝ] E)) :
    B.rangeProdKerEquiv x = (x.1 : E) + x.2 :=
  Submodule.prodEquivOfIsTopCompl_apply _ _

/-- The inverse of the splitting `B.rangeProdKerEquiv` sends `v` to its projection `P v` onto the
range of `P` and to `v - P v` in the kernel of `P`. -/
theorem rangeProdKerEquiv_symm_apply (v : E) :
    B.rangeProdKerEquiv.symm v =
      (⟨B.P v, LinearMap.mem_range_self _ _⟩, ⟨v - B.P v,
        ContinuousLinearMap.IsIdempotentElem.sub_apply_mem_ker B.isIdempotentElem_P v⟩) := by
  rw [ContinuousLinearEquiv.symm_apply_eq, rangeProdKerEquiv_apply, add_sub_cancel]

/-- The inverse of the splitting `B.rangeProdKerEquiv` sends a vector of the range of `P` to that
vector paired with `0`. -/
@[simp]
theorem rangeProdKerEquiv_symm_apply_range (v : LinearMap.range (B.P : E →ₗ[ℝ] E)) :
    B.rangeProdKerEquiv.symm v = (v, 0) := by
  rw [ContinuousLinearEquiv.symm_apply_eq, rangeProdKerEquiv_apply, Submodule.coe_zero, add_zero]

/-- The inverse of the splitting `B.rangeProdKerEquiv` sends a vector of the kernel of `P` to `0`
paired with that vector. -/
@[simp]
theorem rangeProdKerEquiv_symm_apply_ker (v : LinearMap.ker (B.P : E →ₗ[ℝ] E)) :
    B.rangeProdKerEquiv.symm v = (0, v) := by
  rw [ContinuousLinearEquiv.symm_apply_eq, rangeProdKerEquiv_apply, Submodule.coe_zero, zero_add]

/-- The splitting `B.rangeProdKerEquiv` reads the images in the range and the kernel of `P` of a
stable and an unstable vector at the critical point as their sum `B.addL x`. -/
theorem rangeProdKerEquiv_stableEquivRange_unstableEquivKer (x : B.stable × B.unstable) :
    B.rangeProdKerEquiv (B.stableEquivRange x.1, B.unstableEquivKer x.2) = B.addL x := by
  rw [rangeProdKerEquiv_apply, addL_apply_eq_add]

/-- The inverse of the splitting `B.rangeProdKerEquiv` sends the sum `B.addL x` of a stable and an
unstable vector at the critical point to their images in the range and the kernel of `P`. -/
@[simp]
theorem rangeProdKerEquiv_symm_addL (x : B.stable × B.unstable) :
    B.rangeProdKerEquiv.symm (B.addL x) = (B.stableEquivRange x.1, B.unstableEquivKer x.2) := by
  rw [ContinuousLinearEquiv.symm_apply_eq, rangeProdKerEquiv_stableEquivRange_unstableEquivKer]

/-- A pair `x ∈ range P × ker P` lies in the pullback of a subspace `W` of the model space along
the splitting `B.rangeProdKerEquiv` exactly when `x.1 + x.2` lies in `W`. -/
theorem mem_comap_rangeProdKerEquiv_iff {W : Submodule ℝ E}
    {x : LinearMap.range (B.P : E →ₗ[ℝ] E) × LinearMap.ker (B.P : E →ₗ[ℝ] E)} :
    x ∈ W.comap (B.rangeProdKerEquiv.toLinearEquiv : _ →ₗ[ℝ] E) ↔ (x.1 : E) + x.2 ∈ W := by
  rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv,
    rangeProdKerEquiv_apply]

/-- **The transported tangent space.** For a box chart `B'` at `c'`, a time `T` and a point `z` of
the model space, the image of the unstable directions `ker B.P` of `B` under the derivative at `z`
of the transition `B'.q ∘ φ T ∘ B.q.symm` of the negative gradient flow `φ`, read in the splitting
`range B'.P × ker B'.P` of the model space of `B'`. When `z` reads a point of the unstable set of
`c` near `c`, it is the tangent space of that set carried by `φ T` into the chart of `B'`. -/
noncomputable def transportedTangent {c' : M} (B' : NegGradientBoxChart g hf c') (T : ℝ) (z : E) :
    Submodule ℝ (LinearMap.range (B'.P : E →ₗ[ℝ] E) × LinearMap.ker (B'.P : E →ₗ[ℝ] E)) :=
  ((LinearMap.ker (B.P : E →ₗ[ℝ] E)).map
    (fderiv ℝ (B'.q ∘ negGradientFlow g hf T ∘ B.q.symm) z : E →ₗ[ℝ] E)).comap
    (B'.rangeProdKerEquiv.toLinearEquiv : _ →ₗ[ℝ] E)

theorem transportedTangent_def {c' : M} (B' : NegGradientBoxChart g hf c') (T : ℝ) (z : E) :
    B.transportedTangent B' T z = ((LinearMap.ker (B.P : E →ₗ[ℝ] E)).map
      (fderiv ℝ (B'.q ∘ negGradientFlow g hf T ∘ B.q.symm) z : E →ₗ[ℝ] E)).comap
      (B'.rangeProdKerEquiv.toLinearEquiv : _ →ₗ[ℝ] E) := (rfl)

/-- A pair `x ∈ range B'.P × ker B'.P` lies in the transported tangent space exactly when
`x.1 + x.2` lies in the image of `ker B.P` under the derivative at `z` of the transition
`B'.q ∘ φ T ∘ B.q.symm`. -/
theorem mem_transportedTangent_iff {c' : M} {B' : NegGradientBoxChart g hf c'} {T : ℝ} {z : E}
    {x : LinearMap.range (B'.P : E →ₗ[ℝ] E) × LinearMap.ker (B'.P : E →ₗ[ℝ] E)} :
    x ∈ B.transportedTangent B' T z ↔ (x.1 : E) + x.2 ∈ (LinearMap.ker (B.P : E →ₗ[ℝ] E)).map
      (fderiv ℝ (B'.q ∘ negGradientFlow g hf T ∘ B.q.symm) z : E →ₗ[ℝ] E) := by
  rw [transportedTangent_def, mem_comap_rangeProdKerEquiv_iff]

/-- The point `B.addL (τ u, u)` of the graph of `τ : B.unstable →L[ℝ] B.stable` is the sum in the
model space of `w = B.unstableEquivKer u`, in the kernel of `P`, and of the value at `w` of the map
`ker P →L[ℝ] range P` that `τ` induces through `B.unstableEquivKer` and `B.stableEquivRange`. -/
theorem addL_apply_prodMk_self (τ : B.unstable →L[ℝ] B.stable) (u : B.unstable) :
    B.addL (τ u, u) =
      (B.unstableEquivKer.arrowCongr B.stableEquivRange τ (B.unstableEquivKer u) : E) +
        B.unstableEquivKer u := by
  rw [addL_apply_eq_add, ContinuousLinearEquiv.arrowCongr_apply,
    ContinuousLinearEquiv.symm_apply_apply]

/-- **Graphs in the two splittings of the model space of a box chart.** Let
`τ : B.unstable →L[ℝ] B.stable`, and let `σ : ker P →L[ℝ] range P` be the map that it induces
through `B.unstableEquivKer` and `B.stableEquivRange`. A subspace `W` of `E`, pulled back to
`range P × ker P` along the splitting `B.rangeProdKerEquiv`, contains every pair `(σ w, w)` exactly
when `W` contains every point `B.addL (τ u, u)`. -/
theorem forall_prodMk_mem_comap_iff_forall_addL_mem (τ : B.unstable →L[ℝ] B.stable)
    (W : Submodule ℝ E) :
    (∀ w, (B.unstableEquivKer.arrowCongr B.stableEquivRange τ w, w) ∈
      W.comap (B.rangeProdKerEquiv.toLinearEquiv : _ →ₗ[ℝ] E)) ↔ ∀ u, B.addL (τ u, u) ∈ W := by
  simp only [mem_comap_rangeProdKerEquiv_iff, addL_apply_prodMk_self]
  exact ⟨fun h u ↦ h _, fun h w ↦ by simpa using h (B.unstableEquivKer.symm w)⟩

/-- **The stable coordinate inverts the reading of a box chart**: the point `B.read y` has stable
coordinate `y.1`, for every `y` whose sum `B.addL y` lies in the target of the chart `B.q`. -/
theorem readStable_read
    {y : B.stable × B.unstable} (hy : B.addL y ∈ B.q.target) : B.readStable (B.read y) = y.1 := by
  rw [readStable_def, ContinuousLinearEquiv.symm_apply_eq, B.apply_read hy]
  exact Subtype.ext (B.P_addL y)

/-- The critical point has stable coordinate `0` in a box chart. -/
@[simp]
theorem readStable_self : B.readStable c = 0 := by
  ext
  simp [B.apply_self]

/-- For a point `x` whose chart value lies in the range of `P`, that chart value, read as a
stable vector, is the stable coordinate of `x`. -/
theorem stableEquivRange_symm_mk_eq_readStable {x : M} (hP : B.q x ∈ range B.P) :
    B.stableEquivRange.symm ⟨B.q x, hP⟩ = B.readStable x := by
  rw [readStable_def]
  congr 2
  exact (ContinuousLinearMap.IsIdempotentElem.apply_coe_range B.isIdempotentElem_P ⟨_, hP⟩).symm

/-- A point `x` whose chart value lies in the range of `P` has chart value `B.addL` of its stable
coordinate paired with `0`. -/
theorem addL_readStable_zero {x : M} (hP : B.q x ∈ range B.P) :
    B.addL (B.readStable x, 0) = B.q x := by
  rw [addL_zero_right, stableEquivRange_readStable]
  exact ContinuousLinearMap.IsIdempotentElem.apply_coe_range B.isIdempotentElem_P ⟨_, hP⟩

/-- A point `x` of the source of a box chart whose chart value lies in the range of `P` is the
point that the chart reads as its stable coordinate paired with `0`. -/
theorem read_readStable_zero {x : M} (hx : x ∈ B.q.source) (hP : B.q x ∈ range B.P) :
    B.read (B.readStable x, 0) = x := by
  rw [read_def, B.addL_readStable_zero hP, B.q.left_inv hx]

/-- The stable coordinate of a box chart is continuous on the source of the chart `B.q`. -/
theorem continuousOn_readStable :
    ContinuousOn B.readStable B.q.source :=
  (B.stableEquivRange.symm.continuous.comp (B.P.continuous.subtype_mk
    fun _ ↦ LinearMap.mem_range_self _ _)).comp_continuousOn
    B.q.continuousOn

/-- Read in the range of `P`, the stable coordinate of `x` is the range component of the chart
value of `x` in the splitting `B.rangeProdKerEquiv` of the model space. -/
theorem stableEquivRange_readStable_eq_fst (x : M) :
    B.stableEquivRange (B.readStable x) = (B.rangeProdKerEquiv.symm (B.q x)).1 := by
  rw [stableEquivRange_readStable, rangeProdKerEquiv_symm_apply]

/-- The stable coordinate of a box chart is `C²` on the source of the chart `B.q`: there it is
the range component of the chart value, read back in the stable subspace. -/
theorem contMDiffOn_readStable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, B.stable) 2 B.readStable B.q.source :=
  ((B.stableEquivRange.symm.contDiff.comp (contDiff_fst.comp
    B.rangeProdKerEquiv.symm.contDiff)).contMDiff.comp_contMDiffOn
    (contMDiffOn_of_mem_maximalAtlas B.mem_maximalAtlas)).congr fun x _ ↦
    B.stableEquivRange.eq_symm_apply.2 (B.stableEquivRange_readStable_eq_fst x)

/-- The stable coordinate of a box chart is `C¹` at every point of the source of the chart
`B.q`. -/
theorem contMDiffAt_readStable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] {x : M}
    (hx : x ∈ B.q.source) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, B.stable) 1 B.readStable x :=
  (B.contMDiffOn_readStable.of_le one_le_two).contMDiffAt (B.q.open_source.mem_nhds hx)

/-- **The stable coordinate is a submersion.** At a point `B.read y` of the source of the chart,
the stable coordinate is regular: its derivative is onto the stable space, since the stable
coordinate of `B.read (x, y.2)` is `x` for `x` near `y.1`. The norm on the stable space is any
that a `RiemannianBundle` instance gives. -/
theorem isRegularPoint_readStable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {y : B.stable × B.unstable} (hy : B.addL y ∈ B.q.target) :
    IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ, B.stable) B.readStable (B.read y) := by
  have hev : ∀ᶠ x in 𝓝 y.1, B.addL (x, y.2) ∈ B.q.target :=
    ((B.addL.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt.preimage_mem_nhds
      (B.q.open_target.mem_nhds hy))
  exact isRegularPoint_of_comp_eventuallyEq_id
    ((B.contMDiffAt_readStable (B.read_mem_source hy)).mdifferentiableAt one_ne_zero)
    (((B.contMDiffAt_read hy).comp y.1
      (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt).mdifferentiableAt two_ne_zero)
    (by filter_upwards [hev] with x hx; exact B.readStable_read hx)

/-- The unstable coordinate of a point `x` of `M` in a box chart: the vector of the unstable
subspace at the critical point whose reading in the model space is the part `B.q x - P (B.q x)`
of the chart value of `x` in the kernel of `P`. -/
noncomputable def readUnstable (x : M) :
    B.unstable :=
  B.unstableEquivKer.symm ⟨B.q x - B.P (B.q x),
    ContinuousLinearMap.IsIdempotentElem.sub_apply_mem_ker B.isIdempotentElem_P _⟩

theorem readUnstable_def (x : M) :
    B.readUnstable x = B.unstableEquivKer.symm ⟨B.q x - B.P (B.q x),
      ContinuousLinearMap.IsIdempotentElem.sub_apply_mem_ker B.isIdempotentElem_P _⟩ := (rfl)

/-- The unstable coordinate of `x` in a box chart, as a vector of the tangent space at the
critical point, is `B.q x - P (B.q x)` read in that tangent space. -/
@[simp]
theorem coe_readUnstable (x : M) :
    (B.readUnstable x : TangentSpace 𝓘(ℝ, E) c) =
      (tangentSpaceCastModel 𝓘(ℝ, E) c).symm (B.q x - B.P (B.q x)) := by
  rw [readUnstable_def, coe_unstableEquivKer_symm_apply]

/-- The image of the unstable coordinate of `x` in the kernel of `P` is the part
`B.q x - P (B.q x)` of the chart value of `x`. -/
@[simp]
theorem unstableEquivKer_readUnstable (x : M) :
    B.unstableEquivKer (B.readUnstable x) = ⟨B.q x - B.P (B.q x),
      ContinuousLinearMap.IsIdempotentElem.sub_apply_mem_ker B.isIdempotentElem_P _⟩ := by
  rw [readUnstable_def, ContinuousLinearEquiv.apply_symm_apply]

/-- The inverse of `B.addLEquiv` splits the chart value of `x` into the stable and the unstable
coordinates of `x`. -/
theorem addLEquiv_symm_q (x : M) :
    B.addLEquiv.symm (B.q x) = (B.readStable x, B.readUnstable x) := by
  rw [addLEquiv_symm_apply, readStable_def, readUnstable_def]

/-- A point `x` of the source of a box chart is the point that the chart reads as the pair of its
stable and unstable coordinates. -/
theorem read_readStable_readUnstable {x : M} (hx : x ∈ B.q.source) :
    B.read (B.readStable x, B.readUnstable x) = x :=
  B.read_eq_of_addL_eq_apply hx (by rw [← addLEquiv_symm_q, addL_addLEquiv_symm])

/-- **The two coordinates of a box chart are continuous at a point it reads.** For every `y`
whose sum `B.addL y` lies in the target of the chart `B.q`, the stable and unstable coordinates
of a point tend to `y` as the point tends to `B.read y`. -/
theorem tendsto_readStable_readUnstable_read {y : B.stable × B.unstable}
    (hy : B.addL y ∈ B.q.target) :
    Tendsto (fun x ↦ (B.readStable x, B.readUnstable x)) (𝓝 (B.read y)) (𝓝 y) := by
  simpa only [addLEquiv_symm_q] using B.tendsto_addLEquiv_symm_q_read hy

/-- **Near a point that a box chart reads, the coordinates stay near.** For every `y` whose sum
`B.addL y` lies in the target of the chart `B.q`, and every neighbourhood `U` of `y`, every point
near `B.read y` lies in the source of `B.q` and has its pair of stable and unstable coordinates
in `U`. -/
theorem eventually_mem_source_and_mem {y : B.stable × B.unstable}
    (hy : B.addL y ∈ B.q.target) {U : Set (B.stable × B.unstable)} (hU : U ∈ 𝓝 y) :
    ∀ᶠ p in 𝓝 (B.read y), p ∈ B.q.source ∧ (B.readStable p, B.readUnstable p) ∈ U :=
  (B.q.open_source.eventually_mem (B.read_mem_source hy)).and
    (B.tendsto_readStable_readUnstable_read hy hU)

/-- **The unstable coordinate inverts the reading of a box chart**: the point `B.read y` has
unstable coordinate `y.2`, for every `y` whose sum `B.addL y` lies in the target of the chart
`B.q`. -/
theorem readUnstable_read {y : B.stable × B.unstable} (hy : B.addL y ∈ B.q.target) :
    B.readUnstable (B.read y) = y.2 := by
  simpa [addLEquiv_symm_q] using congrArg Prod.snd (B.addLEquiv_symm_q_read hy)

/-- The critical point has unstable coordinate `0` in a box chart. -/
@[simp]
theorem readUnstable_self : B.readUnstable c = 0 := by
  ext
  simp [B.apply_self]

/-- The unstable coordinate of a box chart is continuous on the source of the chart `B.q`. -/
theorem continuousOn_readUnstable :
    ContinuousOn B.readUnstable B.q.source :=
  (B.unstableEquivKer.symm.continuous.comp ((continuous_id.sub B.P.continuous).subtype_mk
    fun _ ↦ ContinuousLinearMap.IsIdempotentElem.sub_apply_mem_ker
      B.isIdempotentElem_P _)).comp_continuousOn B.q.continuousOn

/-- Read in the kernel of `P`, the unstable coordinate of `x` is the kernel component of the chart
value of `x` in the splitting `B.rangeProdKerEquiv` of the model space. -/
theorem unstableEquivKer_readUnstable_eq_snd (x : M) :
    B.unstableEquivKer (B.readUnstable x) = (B.rangeProdKerEquiv.symm (B.q x)).2 := by
  rw [unstableEquivKer_readUnstable, rangeProdKerEquiv_symm_apply]

/-- The unstable coordinate of a box chart, read in the kernel of `P`, is `C²` on the source of
the chart `B.q`: there it is the kernel component of the chart value. -/
theorem contMDiffOn_unstableEquivKer_readUnstable :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, LinearMap.ker (B.P : E →ₗ[ℝ] E)) 2
      (fun x ↦ B.unstableEquivKer (B.readUnstable x)) B.q.source := by
  simp only [unstableEquivKer_readUnstable_eq_snd]
  exact ((ContinuousLinearMap.snd ℝ _ _).contDiff.comp
    B.rangeProdKerEquiv.symm.contDiff).contMDiff.comp_contMDiffOn
    (contMDiffOn_of_mem_maximalAtlas B.mem_maximalAtlas)

/-- The unstable coordinate of a box chart is `C²` on the source of the chart `B.q`: read in the
kernel of `P` it is the kernel component of the chart value, and the identification
`B.unstableEquivKer` is a continuous linear equivalence. -/
theorem contMDiffOn_readUnstable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, B.unstable) 2 B.readUnstable B.q.source :=
  (B.unstableEquivKer.symm.contDiff.contMDiff.comp_contMDiffOn
    B.contMDiffOn_unstableEquivKer_readUnstable).congr fun x _ ↦
    (B.unstableEquivKer.symm_apply_apply (B.readUnstable x)).symm

/-- The unstable coordinate of a box chart is `C¹` at every point of the source of the chart
`B.q`. -/
theorem contMDiffAt_readUnstable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] {x : M}
    (hx : x ∈ B.q.source) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, B.unstable) 1 B.readUnstable x :=
  (B.contMDiffOn_readUnstable.of_le one_le_two).contMDiffAt (B.q.open_source.mem_nhds hx)

/-- **The unstable coordinate is a submersion.** At a point `B.read y` of the source of the
chart, the unstable coordinate is regular: its derivative is onto the unstable space, since the
unstable coordinate of `B.read (y.1, x)` is `x` for `x` near `y.2`. The norm on the unstable space
is any that a `RiemannianBundle` instance gives. -/
theorem isRegularPoint_readUnstable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {y : B.stable × B.unstable} (hy : B.addL y ∈ B.q.target) :
    IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ, B.unstable) B.readUnstable (B.read y) := by
  have hev : ∀ᶠ x in 𝓝 y.2, B.addL (y.1, x) ∈ B.q.target :=
    ((B.addL.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt.preimage_mem_nhds
      (B.q.open_target.mem_nhds hy))
  exact isRegularPoint_of_comp_eventuallyEq_id
    ((B.contMDiffAt_readUnstable (B.read_mem_source hy)).mdifferentiableAt one_ne_zero)
    (((B.contMDiffAt_read hy).comp y.2
      (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt).mdifferentiableAt two_ne_zero)
    (by filter_upwards [hev] with x hx; exact B.readUnstable_read hx)

/-- **An orbit converging to the critical point eventually reads in every open box.** Let the
forward orbit of `x` under the negative gradient flow `φ` converge to the critical point `c` of
the box chart `B`, and let `ρ > 0` be a radius such that every point of the closed ball of radius
`ρ` whose image under the inverse of the chart lies in the stable set of `c` is in the range of
`P`. Then for every `δ > 0`, from some time on, the point `φ t x` lies in the source of the chart,
its chart value has norm less than `min δ ρ` and lies in the range of `P`, its stable coordinate
`B.readStable (φ t x)` has norm less than `δ`, and it is the point that `B` reads as
`(B.readStable (φ t x), 0)`. -/
theorem eventually_negGradientFlow_mem_box_of_tendsto
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] {ρ : ℝ} (hρ : 0 < ρ)
    (hS : ∀ w ∈ closedBall (0 : E) ρ,
      B.q.symm w ∈ Flow.stableSet (negGradientFlow g hf) c → w ∈ range B.P)
    {x : M} (hx : Tendsto (fun t ↦ negGradientFlow g hf t x) atTop (𝓝 c)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in atTop, negGradientFlow g hf t x ∈ B.q.source ∧
      ‖B.q (negGradientFlow g hf t x)‖ < min δ ρ ∧ B.q (negGradientFlow g hf t x) ∈ range B.P ∧
      ‖B.readStable (negGradientFlow g hf t x)‖ < δ ∧
      B.read (B.readStable (negGradientFlow g hf t x), 0) = negGradientFlow g hf t x := by
  set φ := negGradientFlow g hf
  have hsrc : ∀ᶠ t in atTop, φ t x ∈ B.q.source :=
    hx (B.q.open_source.mem_nhds B.mem_source)
  -- The chart value of the orbit tends to `B.q c = 0`, and its stable coordinate to `0`.
  have hq : Tendsto (fun t ↦ B.q (φ t x)) atTop (𝓝 0) := by
    rw [← B.apply_self]
    exact ((B.q.continuousAt B.mem_source).tendsto).comp hx
  have hball : ∀ᶠ t in atTop, ‖B.q (φ t x)‖ < min δ ρ :=
    (by simpa using hq.norm : Tendsto (fun t ↦ ‖B.q (φ t x)‖) atTop (𝓝 0)).eventually_lt_const
      (lt_min hδ hρ)
  have hrs : Tendsto (fun t ↦ B.readStable (φ t x)) atTop (𝓝 0) := by
    rw [← B.readStable_self]
    exact ((B.continuousOn_readStable.continuousAt
      (B.q.open_source.mem_nhds B.mem_source)).tendsto).comp hx
  have hbox : ∀ᶠ t in atTop, ‖B.readStable (φ t x)‖ < δ :=
    (by simpa using hrs.norm :
      Tendsto (fun t ↦ ‖B.readStable (φ t x)‖) atTop (𝓝 0)).eventually_lt_const hδ
  filter_upwards [hsrc, hball, hbox] with t hts htb hte
  have hP : B.q (φ t x) ∈ range B.P := by
    refine hS _ (mem_closedBall_zero_iff.2 (htb.le.trans (min_le_right _ _))) ?_
    rw [B.q.left_inv hts]
    exact (Flow.apply_mem_stableSet_iff φ t).2 (Flow.mem_stableSet.2 hx)
  exact ⟨hts, htb, hP, hte, B.read_readStable_zero hts hP⟩

section RiemannianBundle

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- If `B.addL` maps the box of radius `r` into the target of the chart `B.q`, it maps there each
point `(0, y)` of the unstable factor with `‖y‖ ≤ r`. -/
theorem addL_zero_left_mem_target {r : ℝ}
    (hread : MapsTo B.addL (closedBall (0 : B.stable) r ×ˢ closedBall (0 : B.unstable) r)
      B.q.target)
    {y : B.unstable} (hy : ‖y‖ ≤ r) : B.addL (0, y) ∈ B.q.target :=
  hread (Prod.zero_mk_mem_closedBall_prod_iff.2 hy)

/-- If `B.addL` maps the box of radius `r` into the target of the chart `B.q`, it maps there each
point `(x, 0)` of the stable factor with `‖x‖ ≤ r`. -/
theorem addL_zero_right_mem_target {r : ℝ}
    (hread : MapsTo B.addL (closedBall (0 : B.stable) r ×ˢ closedBall (0 : B.unstable) r)
      B.q.target)
    {x : B.stable} (hx : ‖x‖ ≤ r) : B.addL (x, 0) ∈ B.q.target :=
  hread (Prod.mk_zero_mem_closedBall_prod_iff.2 hx)

/-- The box chart `B` **reads the stable set of `c` on its stable factor** in its box of radius
`r`: every point `y` of the closed box of radius `r` whose reading `B.read y` lies in the stable
set of `c` has unstable coordinate `y.2 = 0`. -/
def StableSetOnFactor (r : ℝ) : Prop :=
  ∀ y ∈ closedBall (0 : B.stable) r ×ˢ closedBall (0 : B.unstable) r,
    B.read y ∈ (negGradientFlow g hf).stableSet c → y.2 = 0

/-- The box chart `B` **reads the unstable set of `c` on its unstable factor** in its box of
radius `r`: every point `y` of the closed box of radius `r` whose reading `B.read y` lies in the
unstable set of `c` has stable coordinate `y.1 = 0`. -/
def UnstableSetOnFactor (r : ℝ) : Prop :=
  ∀ y ∈ closedBall (0 : B.stable) r ×ˢ closedBall (0 : B.unstable) r,
    B.read y ∈ (negGradientFlow g hf).unstableSet c → y.1 = 0

theorem stableSetOnFactor_def (r : ℝ) :
    B.StableSetOnFactor r ↔ ∀ y ∈ closedBall (0 : B.stable) r ×ˢ closedBall (0 : B.unstable) r,
      B.read y ∈ (negGradientFlow g hf).stableSet c → y.2 = 0 :=
  Iff.rfl

theorem unstableSetOnFactor_def (r : ℝ) :
    B.UnstableSetOnFactor r ↔ ∀ y ∈ closedBall (0 : B.stable) r ×ˢ closedBall (0 : B.unstable) r,
      B.read y ∈ (negGradientFlow g hf).unstableSet c → y.1 = 0 :=
  Iff.rfl

variable {B} in
/-- If `B` reads the stable set of `c` on its stable factor in its box of radius `r`, it does so in
its box of every radius `r' ≤ r`. -/
theorem StableSetOnFactor.mono {r r' : ℝ} (h : B.StableSetOnFactor r) (hr : r' ≤ r) :
    B.StableSetOnFactor r' := fun y hy ↦
  h y (closedBall_prod_closedBall_subset_of_le hr hy)

variable {B} in
/-- If `B` reads the unstable set of `c` on its unstable factor in its box of radius `r`, it does
so in its box of every radius `r' ≤ r`. -/
theorem UnstableSetOnFactor.mono {r r' : ℝ} (h : B.UnstableSetOnFactor r) (hr : r' ≤ r) :
    B.UnstableSetOnFactor r' := fun y hy ↦
  h y (closedBall_prod_closedBall_subset_of_le hr hy)

/-- A map `Ψ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ` **reads the negative gradient flow `φ` forward on the box of
radius `ρ`** of the box chart `B` if, for every `t ≥ 0` and every `y` whose orbit under `Ψ` stays
in the closed box of radius `ρ` over `[0, t]`, `φ t (B.read y) = B.read (Ψ t y)`. Times `t < 0`
are left out: for them `[0, t]` is empty, and the condition on the orbit would be void. -/
def ReadsFlowOn (ρ : ℝ) (Ψ : ℝ → B.stable × B.unstable → B.stable × B.unstable) : Prop :=
  ∀ t y, 0 ≤ t →
    (∀ u ∈ Icc 0 t, Ψ u y ∈ closedBall (0 : B.stable) ρ ×ˢ closedBall (0 : B.unstable) ρ) →
      negGradientFlow g hf t (B.read y) = B.read (Ψ t y)

theorem readsFlowOn_def (ρ : ℝ) (Ψ : ℝ → B.stable × B.unstable → B.stable × B.unstable) :
    B.ReadsFlowOn ρ Ψ ↔ ∀ t y, 0 ≤ t →
      (∀ u ∈ Icc 0 t, Ψ u y ∈ closedBall (0 : B.stable) ρ ×ˢ closedBall (0 : B.unstable) ρ) →
        negGradientFlow g hf t (B.read y) = B.read (Ψ t y) :=
  Iff.rfl

variable {B} in
/-- If `Ψ` reads the flow forward on the box of radius `ρ`, then the flow for a time `t ≥ 0` sends
the reading of a point `y`, whose orbit under `Ψ` stays in that box over `[0, t]`, to the reading
of `Ψ t y`. -/
theorem ReadsFlowOn.negGradientFlow_read_eq {ρ : ℝ}
    {Ψ : ℝ → B.stable × B.unstable → B.stable × B.unstable} (h : B.ReadsFlowOn ρ Ψ) {t : ℝ}
    {y : B.stable × B.unstable} (ht : 0 ≤ t)
    (hy : ∀ u ∈ Icc 0 t, Ψ u y ∈ closedBall (0 : B.stable) ρ ×ˢ closedBall (0 : B.unstable) ρ) :
    negGradientFlow g hf t (B.read y) = B.read (Ψ t y) :=
  h t y ht hy

variable {B} in
/-- If `Ψ` reads the flow forward on the box of radius `ρ`, it does so on the box of every radius
`ρ' ≤ ρ`: the reading is asked only along orbits that stay in the smaller box. -/
theorem ReadsFlowOn.mono {ρ ρ' : ℝ} {Ψ : ℝ → B.stable × B.unstable → B.stable × B.unstable}
    (h : B.ReadsFlowOn ρ Ψ) (hρ : ρ' ≤ ρ) : B.ReadsFlowOn ρ' Ψ := fun t y ht hy ↦
  h t y ht fun u hu ↦ closedBall_prod_closedBall_subset_of_le hρ (hy u hu)

/-- **The stable set on the stable factor, from the chart.** If every point `w` of a set `s`
with `B.q.symm w` in the stable set of `c` lies in the range of `P`, and `B.addL` maps the box of
radius `r` into `s`, then `B` reads the stable set of `c` on its stable factor in its box of
radius `r`. -/
theorem stableSetOnFactor_of_mapsTo {s : Set E} {r : ℝ}
    (hr : MapsTo B.addL (closedBall (0 : B.stable) r ×ˢ closedBall (0 : B.unstable) r) s)
    (hS : ∀ w ∈ s, B.q.symm w ∈ (negGradientFlow g hf).stableSet c → w ∈ range B.P) :
    B.StableSetOnFactor r := fun y hy hs ↦
  (B.addL_mem_range_iff y).1 (hS _ (hr hy) (by rwa [← read_def]))

/-- **The unstable set on the unstable factor, from the chart.** If `P` vanishes at every point
`w` of a set `s` with `B.q.symm w` in the unstable set of `c`, and `B.addL` maps the box of radius
`r` into `s`, then `B` reads the unstable set of `c` on its unstable factor in its box of radius
`r`. -/
theorem unstableSetOnFactor_of_mapsTo {s : Set E} {r : ℝ}
    (hr : MapsTo B.addL (closedBall (0 : B.stable) r ×ˢ closedBall (0 : B.unstable) r) s)
    (hU : ∀ w ∈ s, B.q.symm w ∈ (negGradientFlow g hf).unstableSet c → B.P w = 0) :
    B.UnstableSetOnFactor r := fun y hy hu ↦
  (B.P_addL_eq_zero_iff y).1 (hU _ (hr hy) (by rwa [← read_def]))

variable {B} in
/-- If `B` reads the stable set of `c` on its stable factor in its box of radius `r`, a point of
that box whose reading lies in the stable set has unstable coordinate `0`. -/
theorem StableSetOnFactor.snd_eq_zero {r : ℝ} (h : B.StableSetOnFactor r)
    {y : B.stable × B.unstable}
    (hy : y ∈ closedBall (0 : B.stable) r ×ˢ closedBall (0 : B.unstable) r)
    (hs : B.read y ∈ (negGradientFlow g hf).stableSet c) : y.2 = 0 :=
  (B.stableSetOnFactor_def r).1 h y hy hs

variable {B} in
/-- If `B` reads the unstable set of `c` on its unstable factor in its box of radius `r`, a point
of that box whose reading lies in the unstable set has stable coordinate `0`. -/
theorem UnstableSetOnFactor.fst_eq_zero {r : ℝ} (h : B.UnstableSetOnFactor r)
    {y : B.stable × B.unstable}
    (hy : y ∈ closedBall (0 : B.stable) r ×ˢ closedBall (0 : B.unstable) r)
    (hu : B.read y ∈ (negGradientFlow g hf).unstableSet c) : y.1 = 0 :=
  (B.unstableSetOnFactor_def r).1 h y hy hu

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
    (hU' : ∀ y ∈ closedBall (0 : B.unstable) r₁,
      B.read (0, y) ∈ (negGradientFlow g hf).unstableSet c)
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
    exact hU' _ (ball_subset_closedBall hwb.2)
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
    (hS' : ∀ x ∈ closedBall (0 : B.stable) r₁,
      B.read (x, 0) ∈ (negGradientFlow g hf).stableSet c)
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
    exact hS' _ (ball_subset_closedBall hwb.1)
  · obtain ⟨x, hx, rfl⟩ := hw hs
    exact B.readUnstable_read
      (B.addL_zero_right_mem_target hread (mem_closedBall_zero_iff.1 hx))

end RiemannianBundle

end NegGradientBoxChart

/-- **Box charts exist.** A `C³` function `f` has a box chart, for the negative gradient flow of
any smooth metric `g`, at each of its nondegenerate critical points. -/
theorem nonempty_negGradientBoxChart (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    (hf₃ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 3 f) {c : M}
    (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c) :
    Nonempty (NegGradientBoxChart g hf c) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  let A : E →L[ℝ] E :=
    LinearMap.toContinuousLinearMap (vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) c)
  have hA : (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) c :=
    LinearMap.coe_toContinuousLinearMap _
  obtain ⟨P, hP, hAP, K, α, -, hα, hs, hu⟩ :=
    hc.exists_projection_exponential_bounds_neg_mgradient g hA
  obtain ⟨q, hq, hcq, hqc, hqd, ρ, hρ, r, hρr, -, hPq⟩ :=
    exists_mem_maximalAtlas_negGradientFlow_mem_iff g hf (n := 2) (by norm_num) hf₃ hc hA hP hAP
      hα hs hu
  exact ⟨⟨A, P, q, hA, hP, hAP, ⟨K, α, hα, hs, hu⟩, hq, hcq, hqc, hqd,
    ⟨ρ, hρ, r, hρ.trans_le hρr, fun z hz ↦ ⟨(hPq z hz).1, (hPq z hz).2.1⟩⟩⟩⟩

end SymplecticGeometry

end
