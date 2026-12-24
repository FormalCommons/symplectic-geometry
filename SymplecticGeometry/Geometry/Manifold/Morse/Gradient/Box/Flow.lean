/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Dynamics.LambdaLemma.BoxFlow
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Basic
import SymplecticGeometry.Dynamics.Flow.Chart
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

* `SymplecticGeometry.NegGradientBoxChart.IsFlowRead B Φ δ`: `Φ` is the negative gradient flow
  read through `B.addL` on the box of radius `δ`: the identity at time `0`, the group law across
  signs, continuity for `|t| ≤ 1`, both axes kept, and agreement with the flow read in the chart.

## Main results

* `SymplecticGeometry.NegGradientBoxChart.eventually_forall_mem_stable` and
  `SymplecticGeometry.NegGradientBoxChart.eventually_forall_mem_unstable`: the time maps in the
  box chart keep the stable and the unstable subspace near `0`.
* `SymplecticGeometry.NegGradientBoxChart.exists_forall_fst_apply_zero_left`: on every small box,
  a map agreeing with a time map in the box chart sends the unstable axis into itself.
* `SymplecticGeometry.NegGradientBoxChart.exists_isFlowRead`: the negative gradient flow is read
  on every small box of the box chart by one map `Φ`.
* `SymplecticGeometry.NegGradientBoxChart.IsFlowRead.isBoxFlow`: with the box estimates of its
  time-`s` maps, such a `Φ` is a flow on the box forward and backward in time
  (`SymplecticGeometry.IsBoxFlow`), which gives the semiflows and the continuity that
  `SymplecticGeometry.exists_forall_flow_lipschitzOnWith` and
  `SymplecticGeometry.exists_forall_flow_neg_lipschitzOnWith` take.

## References

* [J. Palis and W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7 (the λ-lemma).
-/

public section

open Bundle Filter Function Metric Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff Manifold NNReal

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

/-- **The negative gradient flow read on a box of a box chart.** Let `B` be a box chart at a
critical point `c` (`SymplecticGeometry.NegGradientBoxChart`), with chart `q = B.q`, and `φ` the
negative gradient flow. Then `B.IsFlowRead Φ δ` says that `Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ`, for
`Eₛ = B.stable` and `Eᵤ = B.unstable`, is `φ` read through `B.addL` on the box
`closedBall 0 δ ×ˢ closedBall 0 δ`: `Φ 0` is the identity there; `Φ (a + b) x = Φ a (Φ b x)` for
all real `a`, `b` whenever `Φ b x` lies in the box; `(t, x) ↦ Φ t x` is continuous on `[-1, 1]`
times the box; for `s ∈ [-1, 1]`, `Φ s` maps the points of the box on each axis into that axis,
and `B.addL (Φ s x) = q (φ s (B.read x))`; and at every real time `t` at which `Φ t x` lies in
the box, `φ t` keeps `B.read x` in the source of `q`, and `B.addL (Φ t x) = q (φ t (B.read x))`.
-/
structure IsFlowRead [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (Φ : ℝ → B.stable × B.unstable → B.stable × B.unstable) (δ : ℝ) : Prop where
  /-- `Φ 0` is the identity on the box. -/
  map_zero : ∀ x ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ, Φ 0 x = x
  /-- The group law for all real times, at points whose image at the inner time is in the box. -/
  map_add : ∀ a b : ℝ, ∀ x ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ,
    Φ b x ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ →
    Φ (a + b) x = Φ a (Φ b x)
  /-- Joint continuity for times in `[-1, 1]`. -/
  continuousOn : ContinuousOn (fun p : ℝ × (B.stable × B.unstable) ↦ Φ p.1 p.2)
    (Icc (-1) 1 ×ˢ (closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ))
  /-- The time-`s` maps, `s ∈ [-1, 1]`, keep the unstable axis. -/
  fst_apply_zero_left : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ y ∈ closedBall (0 : B.unstable) δ,
    (Φ s (0, y)).1 = 0
  /-- The time-`s` maps, `s ∈ [-1, 1]`, keep the stable axis. -/
  snd_apply_zero_right : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ x ∈ closedBall (0 : B.stable) δ,
    (Φ s (x, 0)).2 = 0
  /-- The time-`s` maps, `s ∈ [-1, 1]`, are those of the flow read through `B.addL`. -/
  addL_apply : ∀ s ∈ Icc (-1 : ℝ) 1,
    ∀ x ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ,
      B.addL (Φ s x) = B.q (negGradientFlow g hf s (B.read x))
  /-- At every time at which `Φ` keeps a point in the box, the flow stays in the source of the
  chart and `Φ` is the flow read through `B.addL`. -/
  mem_source_and_addL_apply : ∀ t : ℝ,
    ∀ x ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ,
      Φ t x ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ →
      negGradientFlow g hf t (B.read x) ∈ B.q.source ∧
        B.addL (Φ t x) = B.q (negGradientFlow g hf t (B.read x))

namespace IsFlowRead

variable {B} [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {Φ : ℝ → B.stable × B.unstable → B.stable × B.unstable} {δ : ℝ}

/-- **The negative gradient flow read on a box is a flow on the box.** If `Φ` is the negative
gradient flow read on the box of radius `δ` of a box chart and its time-`s` maps, `0 < s ≤ 1`,
have the box estimates for some slope bound, then `Φ` is a flow on that box forward and backward
in time (`SymplecticGeometry.IsBoxFlow`). -/
theorem isBoxFlow (h : B.IsFlowRead Φ δ) (hS : ∃ S : ℝ≥0, FlowBoxEstimates Φ δ S) :
    IsBoxFlow Φ δ where
  map_zero := h.map_zero
  exists_flowBoxEstimates := hS
  continuousOn := h.continuousOn.mono (prod_mono (Icc_subset_Icc (by norm_num) le_rfl) subset_rfl)
  continuousOn_neg := h.continuousOn.comp (continuous_fst.neg.prodMk continuous_snd).continuousOn
    fun p hp ↦ ⟨by simp only [Pi.neg_apply, mem_Icc]; constructor <;> linarith [hp.1.1, hp.1.2],
      hp.2⟩
  map_add := h.map_add
  snd_apply_neg_eq_zero := fun s hs ⟨x, y⟩ hq hy ↦ by
    dsimp only at hy; subst hy
    exact h.snd_apply_zero_right (-s) ⟨neg_le_neg hs.2, by linarith [hs.1]⟩ x hq.1
  fst_apply_neg_eq_zero := fun s hs ⟨x, y⟩ hq hx ↦ by
    dsimp only at hx; subst hx
    exact h.fst_apply_zero_left (-s) ⟨neg_le_neg hs.2, by linarith [hs.1]⟩ y hq.2

/-- The negative gradient flow read on a box is read on every smaller box. -/
theorem mono (h : B.IsFlowRead Φ δ) {δ' : ℝ} (hδ : δ' ≤ δ) : B.IsFlowRead Φ δ' :=
  have hsub : closedBall (0 : B.stable) δ' ×ˢ closedBall (0 : B.unstable) δ' ⊆
      closedBall 0 δ ×ˢ closedBall 0 δ :=
    prod_mono (closedBall_subset_closedBall hδ) (closedBall_subset_closedBall hδ)
  { map_zero := fun x hx ↦ h.map_zero x (hsub hx)
    map_add := fun a b x hx hb ↦ h.map_add a b x (hsub hx) (hsub hb)
    continuousOn := h.continuousOn.mono (prod_mono subset_rfl hsub)
    fst_apply_zero_left := fun s hs y hy ↦
      h.fst_apply_zero_left s hs y (closedBall_subset_closedBall hδ hy)
    snd_apply_zero_right := fun s hs x hx ↦
      h.snd_apply_zero_right s hs x (closedBall_subset_closedBall hδ hx)
    addL_apply := fun s hs x hx ↦ h.addL_apply s hs x (hsub hx)
    mem_source_and_addL_apply := fun t x hx hxt ↦
      h.mem_source_and_addL_apply t x (hsub hx) (hsub hxt) }

end IsFlowRead

/-- **The negative gradient flow in a box chart is read on every small box.** Let `c` be a
critical point of a `C²` function `f`, and `B` a box chart at `c`
(`SymplecticGeometry.NegGradientBoxChart`), with chart `q = B.q`: for some radii `ρ, r > 0` and
`‖z‖ ≤ ρ`, the forward orbit of `q.symm z` under the negative gradient flow `φ` stays in
`q.symm '' closedBall 0 r` exactly when `z` lies in the range of `B.P`, and the backward one
exactly when `B.P z = 0`. Let `ι = (tangentSpaceCastModel 𝓘(ℝ, E) c).symm` read a vector of `E`
in the tangent space at `c`, which has the norm of the metric at `c`, and let `Eₛ = B.stable` and
`Eᵤ = B.unstable` be the images under `ι` of the range and the kernel of `B.P`.

Then there is `Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ` that is `φ` read through `B.addL` on the box
`closedBall 0 δ ×ˢ closedBall 0 δ` for every small enough `δ > 0`
(`SymplecticGeometry.NegGradientBoxChart.IsFlowRead`). By
`SymplecticGeometry.NegGradientBoxChart.IsFlowRead.isBoxFlow`, `Φ` is then a flow on each such box
forward and backward in time as soon as its time-`s` maps have the box estimates; this gives the
hypotheses on the flow of `exists_forall_flow_lipschitzOnWith` and
`exists_forall_flow_neg_lipschitzOnWith`. The axis clauses give, for `0 < |s| ≤ 1`, the axis
fields `fst_apply_zero_left` and `snd_apply_zero_right` of the `BoxEstimates` that those theorems
take for `Φ s`, and for `Φ (-s)` of its `Prod.swap` conjugate. -/
theorem exists_isFlowRead (hc : c ∈ criticalPoints 𝓘(ℝ, E) f) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∃ Φ : ℝ → B.stable × B.unstable → B.stable × B.unstable, ∀ᶠ δ in 𝓝[>] 0,
      B.IsFlowRead Φ δ := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  set φ := negGradientFlow g hf
  -- The tangent space at `c` is `E` with the norm of `g` at `c`; read `q` there through `ι`.
  let ι : E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) c := (tangentSpaceCastModel 𝓘(ℝ, E) c).symm
  let q' := B.q.transHomeomorph ι.toHomeomorph
  have hq' (t : ℝ) (z : TangentSpace 𝓘(ℝ, E) c) :
      (q' ∘ φ t ∘ q'.symm) z = ι ((B.q ∘ φ t ∘ B.q.symm) (ι.symm z)) := by
    simp [q', ContinuousLinearEquiv.coe_toHomeomorph]
  obtain ⟨Φ, hΦ⟩ := φ.exists_prod_comp_comp_symm_of_isCompl (negGradientFlow_eq_self g hf hc)
    (q := q') (by simpa [q'] using B.mem_source)
    (by simp [q', B.apply_self, ContinuousLinearEquiv.coe_toHomeomorph]) B.isCompl_stable_unstable
    ((B.eventually_forall_mem_stable hc isCompact_Icc).mono fun z hz t ht hzs ↦ by
      rw [hq', ContinuousLinearEquiv.symm_symm]
      exact hz t ht hzs)
    ((B.eventually_forall_mem_unstable hc isCompact_Icc).mono fun z hz t ht hzu ↦ by
      rw [hq', ContinuousLinearEquiv.symm_symm]
      exact hz t ht hzu)
  -- Both identities of `hΦ` read `Φ` through `q'`; restate them through `B.addL` and `B.read`.
  have hread {t : ℝ} {x : B.stable × B.unstable}
      (h : ((Φ t x).1 : TangentSpace 𝓘(ℝ, E) c) + (Φ t x).2 = (q' ∘ φ t ∘ q'.symm) (x.1 + x.2)) :
      B.addL (Φ t x) = B.q (φ t (B.read x)) := by
    rw [addL_eq_iff, h, hq']
    simp [ι, read_def, addL_apply]
  refine ⟨Φ, hΦ.mono fun δ ⟨h₀, hadd, hcont, h₁, h₂, h₃, h₄⟩ ↦
    ⟨h₀, hadd, hcont, h₁, h₂, fun s hs x hx ↦ hread (h₃ s hs x hx), fun t x hx hxt ↦ ?_⟩⟩
  obtain ⟨hmem, heq⟩ := h₄ t x hx hxt
  exact ⟨by simpa [q', ι, read_def, addL_apply] using hmem, hread heq⟩

end NegGradientBoxChart

end SymplecticGeometry

end
