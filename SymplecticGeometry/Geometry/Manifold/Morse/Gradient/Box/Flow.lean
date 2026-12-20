/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Dynamics.Flow.BoxSemiflow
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
keep the range and the kernel of `P` near `0`, uniformly in `|t| ≤ 1`, by
`Flow.eventually_forall_comp_comp_symm_mem` and
`Flow.eventually_forall_comp_comp_symm_mem_of_nonpos`.

## Main results

* `SymplecticGeometry.exists_semiflow_prod_comp_negGradientFlow_comp_symm`: the negative gradient
  flow in the box chart satisfies, on every small box, the hypotheses on the flow of
  `SymplecticGeometry.exists_forall_flow_lipschitzOnWith` and
  `SymplecticGeometry.exists_forall_flow_neg_lipschitzOnWith`, and its time maps keep both axes,
  as the axis fields of their `SymplecticGeometry.BoxEstimates` ask.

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
for every small enough `δ > 0`: `Φ` and `t ↦ Φ (-t)` are semiflows on the box
(`SymplecticGeometry.IsBoxSemiflow`); `(t, x) ↦ Φ t x` and `(t, x) ↦ Φ (-t) x` are continuous
on `[0, 1]` times the box; for `s ∈ [-1, 1]`, `Φ s` maps the points of the box on each axis into
that axis; `(Φ s x).1 + (Φ s x).2` is the image of `x.1 + x.2` under the time-`s` map
`q ∘ φ s ∘ q.symm` read through `ι`, that is, `ι ((q ∘ φ s ∘ q.symm) (ι.symm (x.1 + x.2)))`;
and the same holds at every real time `t` at which `Φ t x` lies in the box, where moreover
`φ t` keeps `q.symm (ι.symm (x.1 + x.2))` in the source of `q`.
The first four give the hypotheses on the flow of `exists_forall_flow_lipschitzOnWith` and
`exists_forall_flow_neg_lipschitzOnWith`. The two axis properties give, for `0 < |s| ≤ 1`, the
axis fields `fst_apply_zero_left` and `snd_apply_zero_right` of the `BoxEstimates` that those
theorems take for `Φ s`, and for `Φ (-s)` of its `Prod.swap` conjugate. -/
theorem exists_semiflow_prod_comp_negGradientFlow_comp_symm (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {c : M} (hc : c ∈ criticalPoints 𝓘(ℝ, E) f) (B : NegGradientBoxChart g hf c) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∃ Φ : ℝ → B.stable × B.unstable → B.stable × B.unstable, ∀ᶠ δ in 𝓝[>] 0,
      IsBoxSemiflow Φ δ ∧ IsBoxSemiflow (fun t ↦ Φ (-t)) δ ∧
      ContinuousOn (fun p : ℝ × (B.stable × B.unstable) ↦ Φ p.1 p.2)
        (Icc 0 1 ×ˢ (closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ)) ∧
      ContinuousOn (fun p : ℝ × (B.stable × B.unstable) ↦ Φ (-p.1) p.2)
        (Icc 0 1 ×ˢ (closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ)) ∧
      (∀ s ∈ Icc (-1 : ℝ) 1, ∀ y ∈ closedBall (0 : B.unstable) δ, (Φ s (0, y)).1 = 0) ∧
      (∀ s ∈ Icc (-1 : ℝ) 1, ∀ x ∈ closedBall (0 : B.stable) δ, (Φ s (x, 0)).2 = 0) ∧
      (∀ s ∈ Icc (-1 : ℝ) 1, ∀ x ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ,
        ((Φ s x).1 : TangentSpace 𝓘(ℝ, E) c) + (Φ s x).2 =
          (tangentSpaceCastModel 𝓘(ℝ, E) c).symm ((B.q ∘ negGradientFlow g hf s ∘ B.q.symm)
            (tangentSpaceCastModel 𝓘(ℝ, E) c
              ((x.1 : TangentSpace 𝓘(ℝ, E) c) + (x.2 : TangentSpace 𝓘(ℝ, E) c))))) ∧
      ∀ t : ℝ, ∀ x ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ,
        Φ t x ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ →
        negGradientFlow g hf t (B.q.symm (tangentSpaceCastModel 𝓘(ℝ, E) c
            ((x.1 : TangentSpace 𝓘(ℝ, E) c) + x.2))) ∈ B.q.source ∧
          ((Φ t x).1 : TangentSpace 𝓘(ℝ, E) c) + (Φ t x).2 =
            (tangentSpaceCastModel 𝓘(ℝ, E) c).symm ((B.q ∘ negGradientFlow g hf t ∘ B.q.symm)
              (tangentSpaceCastModel 𝓘(ℝ, E) c ((x.1 : TangentSpace 𝓘(ℝ, E) c) + x.2))) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨ρ, hρ, r, hr, hPq⟩ := B.exists_negGradientFlow_mem_iff
  set φ := negGradientFlow g hf
  -- The tangent space at `c` is `E` with the norm of `g` at `c`; read `q` there through `ι`.
  let ι : E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) c := (tangentSpaceCastModel 𝓘(ℝ, E) c).symm
  let q' := B.q.transHomeomorph ι.toHomeomorph
  have hq' (t : ℝ) (z : TangentSpace 𝓘(ℝ, E) c) :
      (q' ∘ φ t ∘ q'.symm) z = ι ((B.q ∘ φ t ∘ B.q.symm) (ι.symm z)) := by
    simp [q', ContinuousLinearEquiv.coe_toHomeomorph]
  -- Membership in `B.stable` and `B.unstable`, read in `E` through `ι`.
  have hmemₛ (z : TangentSpace 𝓘(ℝ, E) c) : z ∈ B.stable ↔ ι.symm z ∈ range B.P := by
    simp [B.stable_def, ι]
  have hmemᵤ (z : TangentSpace 𝓘(ℝ, E) c) : z ∈ B.unstable ↔ ι.symm z ∈ {z | B.P z = 0} := by
    simp [B.unstable_def, ι]
  have hax₁ := φ.eventually_forall_comp_comp_symm_mem (A := range B.P)
    (negGradientFlow_eq_self g hf hc) B.mem_source B.apply_self hρ hr (fun z hz ↦ (hPq z hz).1)
    isCompact_Icc (K := Icc (-1) 1)
  have hax₂ := φ.eventually_forall_comp_comp_symm_mem_of_nonpos (B := {z | B.P z = 0})
    (negGradientFlow_eq_self g hf hc) B.mem_source B.apply_self hρ hr (fun z hz ↦ (hPq z hz).2)
    isCompact_Icc (K := Icc (-1) 1)
  have hι : Tendsto ι.symm (𝓝 0) (𝓝 0) := ι.symm.continuous.tendsto' 0 0 (map_zero _)
  obtain ⟨Φ, hΦ⟩ := φ.exists_semiflow_prod_of_isCompl (negGradientFlow_eq_self g hf hc) (q := q')
    (by simpa [q'] using B.mem_source)
    (by simp [q', B.apply_self, ContinuousLinearEquiv.coe_toHomeomorph]) B.isCompl_stable_unstable
    ((hι.eventually hax₁).mono fun z hz t ht hzs ↦ by
      rw [hmemₛ, hq', ι.symm_apply_apply]
      exact hz t ht ((hmemₛ z).1 hzs))
    ((hι.eventually hax₂).mono fun z hz t ht hzu ↦ by
      rw [hmemᵤ, hq', ι.symm_apply_apply]
      exact hz t ht ((hmemᵤ z).1 hzu))
  refine ⟨Φ, hΦ.mono fun δ ⟨h₀, hadd, hcont, h₁, h₂, h₃, h₄⟩ ↦
    have ⟨hfwd, hbwd⟩ := isBoxSemiflow_and_isBoxSemiflow_neg h₀ hadd
    ⟨hfwd, hbwd,
    hcont.mono (prod_mono (Icc_subset_Icc (by norm_num) le_rfl) subset_rfl),
    hcont.comp (continuous_fst.neg.prodMk continuous_snd).continuousOn fun p hp ↦
      ⟨by simp only [Pi.neg_apply, mem_Icc]; constructor <;> linarith [hp.1.1, hp.1.2], hp.2⟩,
    h₁, h₂, fun s hs x hx ↦ ?_, fun t x hx hxt ↦ ?_⟩⟩
  · rw [h₃ s hs x hx, hq', ContinuousLinearEquiv.symm_symm]
  · obtain ⟨hmem, heq⟩ := h₄ t x hx hxt
    refine ⟨by simpa [q', ι] using hmem, ?_⟩
    rw [heq, hq', ContinuousLinearEquiv.symm_symm]

end SymplecticGeometry

end
