/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Dynamics.Flow.Chart
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Basic
import SymplecticGeometry.Geometry.Manifold.IsManifold.Basic

/-!
# The negative gradient flow read on the boxes of a box chart

Let `c` be a critical point of a `C²` function `f`, and `B` a box chart at `c`
(`SymplecticGeometry.NegGradientBoxChart`), with chart `q` and projection `P`. This file reads the
negative gradient flow of `f` on the product `B.stable × B.unstable` of the images of the range
and the kernel of `P` under the inverse `ι` of Mathlib's `tangentSpaceCastModel`, in the tangent
space at `c` with the norm of the metric at `c`, as in
`SymplecticGeometry.exists_hasFDerivAt_prodMap_comp_negGradientFlow_one_comp_symm`, and shows
that it satisfies on every small box the hypotheses on the flow of the continuous-time λ-lemmas
`SymplecticGeometry.exists_forall_flow_lipschitzOnWith` and
`SymplecticGeometry.exists_forall_flow_neg_lipschitzOnWith`
(`SymplecticGeometry.Dynamics.LambdaLemma.Flow`).

This is the case of the negative gradient flow of `Flow.exists_prod_comp_comp_symm_of_isCompl`
(`SymplecticGeometry.Dynamics.Flow.Chart`), which holds for any flow fixing `c` whose time maps,
`|t| ≤ 1`, keep two complementary subspaces near `0`. The time maps of the negative gradient flow
keep `B.stable` and `B.unstable` near `0`, uniformly for times in a compact set
(`SymplecticGeometry.NegGradientBoxChart.eventually_forall_mem_stable` and
`SymplecticGeometry.NegGradientBoxChart.eventually_forall_mem_unstable`), by
`Flow.eventually_forall_comp_comp_symm_mem` and
`Flow.eventually_forall_comp_comp_symm_mem_of_nonpos`.

## Main definitions

* `SymplecticGeometry.NegGradientBoxChart.tangentChart`: the chart `B.q` followed by `ι`, a
  partial homeomorphism from `M` to the tangent space at `c`, through which the negative gradient
  flow is read on `B.stable × B.unstable` as a `Flow.IsBoxRead`.

## Main results

* `SymplecticGeometry.NegGradientBoxChart.eventually_forall_mem_stable` and
  `SymplecticGeometry.NegGradientBoxChart.eventually_forall_mem_unstable`: the time maps in the
  box chart keep the stable and the unstable subspace near `0`.
* `SymplecticGeometry.NegGradientBoxChart.exists_forall_fst_apply_zero_left`: on every small box,
  a map agreeing with a time map in the box chart sends the unstable axis into itself.
* `SymplecticGeometry.NegGradientBoxChart.exists_isBoxRead`: the negative gradient flow is read
  through `B.tangentChart` on every small box of the box chart by one map `Φ`
  (`Flow.IsBoxRead`). Since `Flow.IsBoxRead` extends `SymplecticGeometry.IsBoxLocalFlow`, such a
  `Φ` whose time-`s` maps have the box estimates is a flow on the box forward and backward in
  time (`SymplecticGeometry.IsBoxFlow`, which extends the same structure).
* `SymplecticGeometry.NegGradientBoxChart.addL_apply_of_isBoxRead` and
  `SymplecticGeometry.NegGradientBoxChart.mem_source_and_addL_apply_of_isBoxRead`: the read
  clauses of such a `Φ`, written through `B.addL` and `B.read`.

## References

* [J. Palis and W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7 (the λ-lemma).
-/

public section

open Bundle Filter Function Metric Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ}

namespace NegGradientBoxChart

variable {g} {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {c : M} (B : NegGradientBoxChart g hf c)

/-- **The time maps in a box chart keep the stable subspace near `0`.** Let `B` be a box chart
at a critical point `c`, and `ι = (tangentSpaceCastModel 𝓘(ℝ, E) c).symm`. For every compact
set `K` of times, the time-`t` maps `ι ∘ B.q ∘ φ t ∘ B.q.symm ∘ ι⁻¹`, `t ∈ K`, of the negative
gradient flow `φ` map the points of `B.stable` near `0` into `B.stable`. -/
theorem eventually_forall_mem_stable (hc : c ∈ criticalPoints 𝓘(ℝ, E) f) {K : Set ℝ}
    (hK : IsCompact K) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ᶠ v in 𝓝 (0 : TangentSpace 𝓘(ℝ, E) c), ∀ t ∈ K, v ∈ B.stable →
      (tangentSpaceCastModel 𝓘(ℝ, E) c).symm ((B.q ∘ negGradientFlow g hf t ∘ B.q.symm)
        (tangentSpaceCastModel 𝓘(ℝ, E) c v)) ∈ B.stable := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨ρ, hρ, r, hr, hPq⟩ := B.exists_negGradientFlow_mem_iff
  have h := (negGradientFlow g hf).eventually_forall_comp_comp_symm_mem (A := range B.P)
    (negGradientFlow_eq_self g hf hc) B.mem_source B.apply_self hρ hr (fun z hz ↦ (hPq z hz).1)
    hK
  have hκ : Tendsto (tangentSpaceCastModel 𝓘(ℝ, E) c) (𝓝 0) (𝓝 0) :=
    (tangentSpaceCastModel 𝓘(ℝ, E) c).continuous.tendsto' 0 0 (map_zero _)
  filter_upwards [hκ.eventually h] with v hv t ht hvs
  rw [B.mem_stable_iff, ContinuousLinearEquiv.apply_symm_apply]
  exact hv t ht (B.mem_stable_iff.1 hvs)

/-- **The time maps in a box chart keep the unstable subspace near `0`.** Let `B` be a box chart
at a critical point `c`, and `ι = (tangentSpaceCastModel 𝓘(ℝ, E) c).symm`. For every compact
set `K` of times, the time-`t` maps `ι ∘ B.q ∘ φ t ∘ B.q.symm ∘ ι⁻¹`, `t ∈ K`, of the negative
gradient flow `φ` map the points of `B.unstable` near `0` into `B.unstable`. -/
theorem eventually_forall_mem_unstable (hc : c ∈ criticalPoints 𝓘(ℝ, E) f) {K : Set ℝ}
    (hK : IsCompact K) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ᶠ v in 𝓝 (0 : TangentSpace 𝓘(ℝ, E) c), ∀ t ∈ K, v ∈ B.unstable →
      (tangentSpaceCastModel 𝓘(ℝ, E) c).symm ((B.q ∘ negGradientFlow g hf t ∘ B.q.symm)
        (tangentSpaceCastModel 𝓘(ℝ, E) c v)) ∈ B.unstable := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨ρ, hρ, r, hr, hPq⟩ := B.exists_negGradientFlow_mem_iff
  have h := (negGradientFlow g hf).eventually_forall_comp_comp_symm_mem_of_nonpos
    (B := {z | B.P z = 0}) (negGradientFlow_eq_self g hf hc) B.mem_source B.apply_self hρ hr
    (fun z hz ↦ (hPq z hz).2) hK
  have hκ : Tendsto (tangentSpaceCastModel 𝓘(ℝ, E) c) (𝓝 0) (𝓝 0) :=
    (tangentSpaceCastModel 𝓘(ℝ, E) c).continuous.tendsto' 0 0 (map_zero _)
  filter_upwards [hκ.eventually h] with v hv t ht hvu
  rw [B.mem_unstable_iff, ContinuousLinearEquiv.apply_symm_apply]
  exact hv t ht (B.mem_unstable_iff.1 hvu)

/-- **A map that agrees with the flow in a box chart keeps the unstable axis.** Let `B` be a box
chart at a critical point `c` and `K` a compact set of times. There is `r₀ > 0` such that for
every `r ≤ r₀`, every `s ∈ K` and every
`F : B.stable × B.unstable → B.stable × B.unstable` that agrees on the box of radius `r` with the
time-`s` map of the negative gradient flow `φ` read in the chart,
`B.addL (F p) = B.q (φ s (B.read p))`, the map `F` sends the points `(0, y)` of that box into the
unstable axis: `(F (0, y)).1 = 0`. -/
theorem exists_forall_fst_apply_zero_left (hc : c ∈ criticalPoints 𝓘(ℝ, E) f) {K : Set ℝ}
    (hK : IsCompact K) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∃ r₀ > 0, ∀ r ≤ r₀, ∀ s ∈ K, ∀ F : B.stable × B.unstable → B.stable × B.unstable,
      (∀ p ∈ closedBall (0 : B.stable) r ×ˢ closedBall (0 : B.unstable) r,
        B.addL (F p) = B.q (negGradientFlow g hf s (B.read p))) →
      ∀ y ∈ closedBall (0 : B.unstable) r, (F (0, y)).1 = 0 := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨ε, hε, hεu⟩ := Metric.eventually_nhds_iff.1 (B.eventually_forall_mem_unstable hc hK)
  refine ⟨ε / 2, half_pos hε, fun r hr s hs F hF y hy ↦ ?_⟩
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (mem_closedBall_zero_iff.1 hy)
  have hsum := hF (0, y) ⟨mem_closedBall_self hr0, hy⟩
  rw [addL_eq_iff, read_def, addL_apply, ← eq_sub_iff_add_eq, ZeroMemClass.coe_zero,
    zero_add] at hsum
  have hmem : ((F (0, y)).1 : TangentSpace 𝓘(ℝ, E) c) ∈ B.unstable := by
    rw [hsum]
    refine B.unstable.sub_mem (hεu ?_ s hs y.property) (F (0, y)).2.property
    rw [dist_zero_right, Submodule.norm_coe]
    exact (mem_closedBall_zero_iff.1 hy).trans_lt (hr.trans_lt (half_lt_self hε))
  exact Subtype.ext (Submodule.disjoint_def.1 B.isCompl_stable_unstable.disjoint _
    (F (0, y)).1.property hmem)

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

/-- If `Φ` is the negative gradient flow `φ` read through `B.tangentChart` on the box of radius
`δ` (`Flow.IsBoxRead`), then for `s ∈ [-1, 1]` and `x` in the box,
`B.addL (Φ s x) = B.q (φ s (B.read x))`. -/
theorem addL_apply_of_isBoxRead [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {Φ : ℝ → B.stable × B.unstable → B.stable × B.unstable} {δ : ℝ}
    (h : (negGradientFlow g hf).IsBoxRead B.tangentChart Φ δ) :
    ∀ s ∈ Icc (-1 : ℝ) 1, ∀ x ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ,
      B.addL (Φ s x) = B.q (negGradientFlow g hf s (B.read x)) := fun s hs x hx ↦ by
  rw [addL_eq_q_iff, h.read_apply s hs x hx, comp_apply, comp_apply, tangentChart_symm_add]

/-- If `Φ` is the negative gradient flow `φ` read through `B.tangentChart` on the box of radius
`δ` (`Flow.IsBoxRead`), then at every real time `t` at which `Φ t x` lies in the box, for `x` in
the box, `φ t` keeps `B.read x` in the source of `B.q`, and
`B.addL (Φ t x) = B.q (φ t (B.read x))`. -/
theorem mem_source_and_addL_apply_of_isBoxRead
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {Φ : ℝ → B.stable × B.unstable → B.stable × B.unstable} {δ : ℝ}
    (h : (negGradientFlow g hf).IsBoxRead B.tangentChart Φ δ) :
    ∀ t : ℝ, ∀ x ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ,
      Φ t x ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ →
      negGradientFlow g hf t (B.read x) ∈ B.q.source ∧
        B.addL (Φ t x) = B.q (negGradientFlow g hf t (B.read x)) := fun t x hx hxt ↦ by
  obtain ⟨hmem, heq⟩ := h.mem_source_and_read_apply t x hx hxt
  rw [tangentChart_symm_add, tangentChart_source] at hmem
  rw [comp_apply, comp_apply, tangentChart_symm_add] at heq
  exact ⟨hmem, B.addL_eq_q_iff.2 heq⟩

/-- **The negative gradient flow in a box chart is read on every small box.** Let `c` be a
critical point of a `C²` function `f`, and `B` a box chart at `c`
(`SymplecticGeometry.NegGradientBoxChart`), with chart `q = B.q`: for some radii `ρ, r > 0` and
`‖z‖ ≤ ρ`, the forward orbit of `q.symm z` under the negative gradient flow `φ` stays in
`q.symm '' closedBall 0 r` exactly when `z` lies in the range of `B.P`, and the backward one
exactly when `B.P z = 0`. Let `ι = (tangentSpaceCastModel 𝓘(ℝ, E) c).symm` read a vector of `E`
in the tangent space at `c`, which has the norm of the metric at `c`, and let `Eₛ = B.stable` and
`Eᵤ = B.unstable` be the images under `ι` of the range and the kernel of `B.P`.

Then there is `Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ` that is `φ` read through the chart
`B.tangentChart = ι ∘ q` on the box `closedBall 0 δ ×ˢ closedBall 0 δ` for every small enough
`δ > 0` (`Flow.IsBoxRead`); `SymplecticGeometry.NegGradientBoxChart.addL_apply_of_isBoxRead` and
`SymplecticGeometry.NegGradientBoxChart.mem_source_and_addL_apply_of_isBoxRead` restate its read
clauses as `B.addL (Φ t x) = q (φ t (B.read x))`. Since `SymplecticGeometry.IsBoxFlow`
extends `SymplecticGeometry.IsBoxLocalFlow`, `Φ` is then a flow on each such box
forward and backward in time as soon as its time-`s` maps have the box estimates; this gives the
hypotheses on the flow of `exists_forall_flow_lipschitzOnWith` and
`exists_forall_flow_neg_lipschitzOnWith`. The axis clauses give, for `0 < |s| ≤ 1`, the axis
fields `fst_apply_zero_left` and `snd_apply_zero_right` of the `BoxEstimates` that those theorems
take for `Φ s`, and for `Φ (-s)` of its `Prod.swap` conjugate. -/
theorem exists_isBoxRead (hc : c ∈ criticalPoints 𝓘(ℝ, E) f) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∃ Φ : ℝ → B.stable × B.unstable → B.stable × B.unstable, ∀ᶠ δ in 𝓝[>] 0,
      (negGradientFlow g hf).IsBoxRead B.tangentChart Φ δ := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hq (t : ℝ) (z : TangentSpace 𝓘(ℝ, E) c) :
      (B.tangentChart ∘ negGradientFlow g hf t ∘ B.tangentChart.symm) z =
        (tangentSpaceCastModel 𝓘(ℝ, E) c).symm ((B.q ∘ negGradientFlow g hf t ∘ B.q.symm)
          (tangentSpaceCastModel 𝓘(ℝ, E) c z)) := by
    simp
  exact (negGradientFlow g hf).exists_prod_comp_comp_symm_of_isCompl
    (negGradientFlow_eq_self g hf hc) (q := B.tangentChart) (by simpa using B.mem_source)
    (by simp [B.apply_self]) B.isCompl_stable_unstable
    ((B.eventually_forall_mem_stable hc isCompact_Icc).mono fun z hz t ht hzs ↦ by
      rw [hq]
      exact hz t ht hzs)
    ((B.eventually_forall_mem_unstable hc isCompact_Icc).mono fun z hz t ht hzu ↦ by
      rw [hq]
      exact hz t ht hzu)

end NegGradientBoxChart

end SymplecticGeometry

end
