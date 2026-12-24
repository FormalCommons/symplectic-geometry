/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Basic
import SymplecticGeometry.Dynamics.Flow.Chart
import SymplecticGeometry.Geometry.Manifold.IsManifold.Basic

/-!
# The negative gradient flow in the box chart as a semiflow on the box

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

This is the case of the negative gradient flow of `Flow.exists_semiflow_prod_of_isCompl`
(`SymplecticGeometry.Dynamics.Flow.Chart`), which holds for any flow fixing `c` whose time maps,
`|t| ≤ 1`, keep two complementary subspaces near `0`. The time maps of the negative gradient flow
keep `B.stable` and `B.unstable` near `0`, uniformly for times in a compact set
(`SymplecticGeometry.NegGradientBoxChart.eventually_forall_mem_stable` and
`SymplecticGeometry.NegGradientBoxChart.eventually_forall_mem_unstable`), by
`Flow.eventually_forall_comp_comp_symm_mem` and
`Flow.eventually_forall_comp_comp_symm_mem_of_nonpos`.

## Main results

* `SymplecticGeometry.NegGradientBoxChart.eventually_forall_mem_stable` and
  `SymplecticGeometry.NegGradientBoxChart.eventually_forall_mem_unstable`: the time maps in the
  box chart keep the stable and the unstable subspace near `0`.
* `SymplecticGeometry.NegGradientBoxChart.exists_forall_fst_apply_zero_left`: on every small box,
  a map agreeing with a time map in the box chart sends the unstable axis into itself.
* `SymplecticGeometry.exists_semiflow_prod_comp_negGradientFlow_comp_symm`: the negative gradient
  flow in the box chart is, on every small box, the identity at time `0` and satisfies the group
  law across signs, from which `SymplecticGeometry.isBoxSemiflow_and_isBoxSemiflow_neg` gives the
  semiflows that `SymplecticGeometry.exists_forall_flow_lipschitzOnWith` and
  `SymplecticGeometry.exists_forall_flow_neg_lipschitzOnWith` take; it is continuous there for
  `|t| ≤ 1`, and its time maps keep both axes, as the axis fields of their
  `SymplecticGeometry.BoxEstimates` ask.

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

end NegGradientBoxChart

/-- **The negative gradient flow in the box chart is a semiflow on every small box.** Let `c` be
a critical point of a `C²` function `f`, and `B` a box chart at `c`
(`SymplecticGeometry.NegGradientBoxChart`), with chart `q = B.q`: for some radii `ρ, r > 0` and
`‖z‖ ≤ ρ`, the forward orbit of `q.symm z` under the negative gradient flow `φ` stays in
`q.symm '' closedBall 0 r` exactly when `z` lies in the range of `B.P`, and the backward one
exactly when `B.P z = 0`. Let
`ι = (tangentSpaceCastModel 𝓘(ℝ, E) c).symm` read a vector of `E` in the tangent space at `c`,
which has the norm of the metric at `c`, and let `Eₛ = B.stable` and `Eᵤ = B.unstable` be the
images under `ι` of the range and the kernel of `B.P`.

Then there is `Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ` such that on the box `closedBall 0 δ ×ˢ closedBall 0 δ`,
for every small enough `δ > 0`: `Φ 0` is the identity on the box; `(t, x) ↦ Φ t x` and
`(t, x) ↦ Φ (-t) x` are continuous on `[0, 1]` times the box; for `s ∈ [-1, 1]`, `Φ s` maps the
points of the box on each axis into that axis; `Φ s` is the time-`s` map `q ∘ φ s ∘ q.symm` read
through `B.addL`, where `B.addL x = ι.symm (x.1 + x.2)`: `B.addL (Φ s x) = q (φ s (B.read x))`,
with `B.read x = q.symm (B.addL x)`; and at every real time `t` at which `Φ t x` lies in the box,
`φ t` keeps `B.read x` in the source of `q`, and `B.addL (Φ t x) = q (φ t (B.read x))`; and
for all real times `a` and `b`, of either sign, `Φ (a + b) x = Φ a (Φ b x)` whenever `Φ b x` lies
in the box. The first and the last are the hypotheses `h₀` and `hadd` of
`isBoxSemiflow_and_isBoxSemiflow_neg`, so `Φ` and `t ↦ Φ (-t)` are semiflows on the box
(`SymplecticGeometry.IsBoxSemiflow`); with the two continuity statements, this gives the
hypotheses on the flow of `exists_forall_flow_lipschitzOnWith` and
`exists_forall_flow_neg_lipschitzOnWith`. The two axis properties give, for `0 < |s| ≤ 1`, the
axis fields `fst_apply_zero_left` and `snd_apply_zero_right` of the `BoxEstimates` that those
theorems take for `Φ s`, and for `Φ (-s)` of its `Prod.swap` conjugate. -/
theorem exists_semiflow_prod_comp_negGradientFlow_comp_symm (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {c : M} (hc : c ∈ criticalPoints 𝓘(ℝ, E) f) (B : NegGradientBoxChart g hf c) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∃ Φ : ℝ → B.stable × B.unstable → B.stable × B.unstable, ∀ᶠ δ in 𝓝[>] 0,
      (∀ x ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ, Φ 0 x = x) ∧
      ContinuousOn (fun p : ℝ × (B.stable × B.unstable) ↦ Φ p.1 p.2)
        (Icc 0 1 ×ˢ (closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ)) ∧
      ContinuousOn (fun p : ℝ × (B.stable × B.unstable) ↦ Φ (-p.1) p.2)
        (Icc 0 1 ×ˢ (closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ)) ∧
      (∀ s ∈ Icc (-1 : ℝ) 1, ∀ y ∈ closedBall (0 : B.unstable) δ, (Φ s (0, y)).1 = 0) ∧
      (∀ s ∈ Icc (-1 : ℝ) 1, ∀ x ∈ closedBall (0 : B.stable) δ, (Φ s (x, 0)).2 = 0) ∧
      (∀ s ∈ Icc (-1 : ℝ) 1, ∀ x ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ,
        B.addL (Φ s x) = B.q (negGradientFlow g hf s (B.read x))) ∧
      (∀ t : ℝ, ∀ x ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ,
        Φ t x ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ →
        negGradientFlow g hf t (B.read x) ∈ B.q.source ∧
          B.addL (Φ t x) = B.q (negGradientFlow g hf t (B.read x))) ∧
      ∀ a b : ℝ, ∀ x ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ,
        Φ b x ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ →
        Φ (a + b) x = Φ a (Φ b x) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  set φ := negGradientFlow g hf
  -- The tangent space at `c` is `E` with the norm of `g` at `c`; read `q` there through `ι`.
  let ι : E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) c := (tangentSpaceCastModel 𝓘(ℝ, E) c).symm
  let q' := B.q.transHomeomorph ι.toHomeomorph
  have hq' (t : ℝ) (z : TangentSpace 𝓘(ℝ, E) c) :
      (q' ∘ φ t ∘ q'.symm) z = ι ((B.q ∘ φ t ∘ B.q.symm) (ι.symm z)) := by
    simp [q', ContinuousLinearEquiv.coe_toHomeomorph]
  obtain ⟨Φ, hΦ⟩ := φ.exists_semiflow_prod_of_isCompl (negGradientFlow_eq_self g hf hc) (q := q')
    (by simpa [q'] using B.mem_source)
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
    rw [NegGradientBoxChart.addL_eq_iff, h, hq']
    simp [ι, NegGradientBoxChart.read_def, NegGradientBoxChart.addL_apply]
  refine ⟨Φ, hΦ.mono fun δ ⟨h₀, hadd, hcont, h₁, h₂, h₃, h₄⟩ ↦ ⟨h₀,
    hcont.mono (prod_mono (Icc_subset_Icc (by norm_num) le_rfl) subset_rfl),
    hcont.comp (continuous_fst.neg.prodMk continuous_snd).continuousOn fun p hp ↦
      ⟨by simp only [Pi.neg_apply, mem_Icc]; constructor <;> linarith [hp.1.1, hp.1.2], hp.2⟩,
    h₁, h₂, fun s hs x hx ↦ hread (h₃ s hs x hx), fun t x hx hxt ↦ ?_, hadd⟩⟩
  obtain ⟨hmem, heq⟩ := h₄ t x hx hxt
  exact ⟨by simpa [q', ι, NegGradientBoxChart.read_def, NegGradientBoxChart.addL_apply] using hmem,
    hread heq⟩

end SymplecticGeometry

end
