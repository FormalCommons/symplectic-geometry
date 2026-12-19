/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.GradientMorseSmale
import SymplecticGeometry.Dynamics.Flow.Chart
import SymplecticGeometry.Geometry.Manifold.IsManifold.Basic
import Mathlib.LinearAlgebra.Projection

/-!
# The negative gradient flow in the box chart as a semiflow on the box

Let `c` be a critical point of a `C²` function `f`, and `q` a chart at `c` with the properties of
the box chart of `SymplecticGeometry.exists_mem_maximalAtlas_negGradientFlow_mem_iff`, for a
projection `P`. This file reads the negative gradient flow of `f` on the product `Eₛ × Eᵤ` of the
range and the kernel of `P`, in the tangent space at `c` with the norm of the metric at `c`, as in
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
a critical point of a `C²` function `f`, `P` an idempotent, and `q` a partial homeomorphism with
`c` in its source and `q c = 0` such that for `‖z‖ ≤ ρ` the forward orbit of `q.symm z` under the
negative gradient flow `φ` stays in `q.symm '' closedBall 0 r` exactly when `z` lies in the range
of `P`, and the backward one exactly when `P z = 0`, as for the chart of
`exists_mem_maximalAtlas_negGradientFlow_mem_iff`. Let `Eₛ` and `Eᵤ` be the range and the kernel
of `P`, as subspaces of the tangent space at `c` with the norm of the metric at `c`.

Then there is `Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ` such that on the box `closedBall 0 δ ×ˢ closedBall 0 δ`,
for every small enough `δ > 0`: `Φ 0` is the identity; `Φ (a + b) x = Φ a (Φ b x)` and
`Φ (-(a + b)) x = Φ (-a) (Φ (-b) x)` for `a, b ≥ 0` and `x` in the box with `Φ b x`, respectively
`Φ (-b) x`, in the box; `t ↦ Φ t x` and `t ↦ Φ (-t) x` are continuous on `[0, 1]`; for
`s ∈ [-1, 1]`, `Φ s` maps the points of the box on each axis into that axis; and
`(Φ s x).1 + (Φ s x).2` is the image of `x.1 + x.2` under the time-`s` map `q ∘ φ s ∘ q.symm`.
The first five are the hypotheses on the flow of `exists_forall_flow_lipschitzOnWith` and
`exists_forall_flow_neg_lipschitzOnWith`. The two axis properties give, for `0 < |s| ≤ 1`, the
axis fields `fst_apply_zero_left` and `snd_apply_zero_right` of the `BoxEstimates` that those
theorems take for `Φ s`, and for `Φ (-s)` of its `Prod.swap` conjugate. -/
theorem exists_semiflow_prod_comp_negGradientFlow_comp_symm (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {c : M} (hc : c ∈ criticalPoints 𝓘(ℝ, E) f) {P : E →L[ℝ] E} (hP : IsIdempotentElem P)
    {q : OpenPartialHomeomorph M E} (hcq : c ∈ q.source) (hqc : q c = 0)
    {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r)
    (hPq : ∀ z ∈ closedBall (0 : E) ρ,
      ((∀ t, 0 ≤ t → negGradientFlow g hf t (q.symm z) ∈ q.symm '' closedBall 0 r) ↔
        z ∈ range P) ∧
      ((∀ t, t ≤ 0 → negGradientFlow g hf t (q.symm z) ∈ q.symm '' closedBall 0 r) ↔
        P z = 0)) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ (Eₛ Eᵤ : Submodule ℝ (TangentSpace 𝓘(ℝ, E) c)),
      (Eₛ : Set (TangentSpace 𝓘(ℝ, E) c)) = range P →
      (Eᵤ : Set (TangentSpace 𝓘(ℝ, E) c)) = {v | P v = 0} →
      ∃ Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ, ∀ᶠ δ in 𝓝[>] 0,
        (∀ x ∈ closedBall (0 : Eₛ) δ ×ˢ closedBall (0 : Eᵤ) δ, Φ 0 x = x) ∧
        (∀ a ≥ (0 : ℝ), ∀ b ≥ (0 : ℝ), ∀ x ∈ closedBall (0 : Eₛ) δ ×ˢ closedBall (0 : Eᵤ) δ,
          Φ b x ∈ closedBall (0 : Eₛ) δ ×ˢ closedBall (0 : Eᵤ) δ →
            Φ (a + b) x = Φ a (Φ b x)) ∧
        (∀ a ≥ (0 : ℝ), ∀ b ≥ (0 : ℝ), ∀ x ∈ closedBall (0 : Eₛ) δ ×ˢ closedBall (0 : Eᵤ) δ,
          Φ (-b) x ∈ closedBall (0 : Eₛ) δ ×ˢ closedBall (0 : Eᵤ) δ →
            Φ (-(a + b)) x = Φ (-a) (Φ (-b) x)) ∧
        (∀ x ∈ closedBall (0 : Eₛ) δ ×ˢ closedBall (0 : Eᵤ) δ,
          ContinuousOn (fun t ↦ Φ t x) (Icc 0 1)) ∧
        (∀ x ∈ closedBall (0 : Eₛ) δ ×ˢ closedBall (0 : Eᵤ) δ,
          ContinuousOn (fun t ↦ Φ (-t) x) (Icc 0 1)) ∧
        (∀ s ∈ Icc (-1 : ℝ) 1, ∀ y ∈ closedBall (0 : Eᵤ) δ, (Φ s (0, y)).1 = 0) ∧
        (∀ s ∈ Icc (-1 : ℝ) 1, ∀ x ∈ closedBall (0 : Eₛ) δ, (Φ s (x, 0)).2 = 0) ∧
        ∀ s ∈ Icc (-1 : ℝ) 1, ∀ x ∈ closedBall (0 : Eₛ) δ ×ˢ closedBall (0 : Eᵤ) δ,
          ((Φ s x).1 : TangentSpace 𝓘(ℝ, E) c) + (Φ s x).2 =
            (q ∘ negGradientFlow g hf s ∘ q.symm)
              ((x.1 : TangentSpace 𝓘(ℝ, E) c) + (x.2 : TangentSpace 𝓘(ℝ, E) c)) := by
  intro Eₛ Eᵤ hEₛ hEᵤ
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  set φ := negGradientFlow g hf
  -- The tangent space at `c` is `E` with the norm of `g` at `c`; read `q` there.
  let ι : E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) c := (tangentSpaceCastModel 𝓘(ℝ, E) c).symm
  let q' := q.transHomeomorph ι.toHomeomorph
  have hq' (t : ℝ) (z : TangentSpace 𝓘(ℝ, E) c) :
      (q' ∘ φ t ∘ q'.symm) z = (q ∘ φ t ∘ q.symm) z := by
    simp [q', ι, tangentSpaceCastModel_apply, tangentSpaceCastModel_symm_apply]
    -- `simp` leaves the right side folded, since `z` is a tangent vector while `q.symm` takes a
    -- vector of `E`; `rfl` closes it through the definitional equality `TangentSpace _ c = E`.
    rfl
  have hE : IsCompl Eₛ Eᵤ := by
    have h₁ : Eₛ = (P : E →ₗ[ℝ] E).range :=
      SetLike.coe_injective (hEₛ.trans (LinearMap.coe_range _).symm)
    have h₂ : Eᵤ = (P : E →ₗ[ℝ] E).ker := SetLike.coe_injective hEᵤ
    rw [h₁, h₂]
    exact LinearMap.IsIdempotentElem.isCompl
      (ContinuousLinearMap.isIdempotentElem_toLinearMap_iff.2 hP)
  have hax₁ := φ.eventually_forall_comp_comp_symm_mem (A := (Eₛ : Set (TangentSpace 𝓘(ℝ, E) c)))
    (negGradientFlow_eq_self g hf hc) hcq hqc hρ hr
    (by simpa only [hEₛ] using fun z hz ↦ (hPq z hz).1) isCompact_Icc (K := Icc (-1) 1)
  have hax₂ := φ.eventually_forall_comp_comp_symm_mem_of_nonpos
    (B := (Eᵤ : Set (TangentSpace 𝓘(ℝ, E) c))) (negGradientFlow_eq_self g hf hc) hcq hqc hρ hr
    (by simpa only [hEᵤ, mem_ofPred_eq] using fun z hz ↦ (hPq z hz).2) isCompact_Icc
    (K := Icc (-1) 1)
  have hι : Tendsto ι.symm (𝓝 0) (𝓝 0) := ι.symm.continuous.tendsto' 0 0 (map_zero _)
  obtain ⟨Φ, hΦ⟩ := φ.exists_semiflow_prod_of_isCompl (negGradientFlow_eq_self g hf hc) (q := q')
    (by simpa [q'] using hcq) (by simp [q', hqc, ContinuousLinearEquiv.coe_toHomeomorph]) hE
    ((hι.eventually hax₁).mono fun z hz t ht hzs ↦ by
      rw [← SetLike.mem_coe, hq']; exact hz t ht (SetLike.mem_coe.2 hzs))
    ((hι.eventually hax₂).mono fun z hz t ht hzu ↦ by
      rw [← SetLike.mem_coe, hq']; exact hz t ht (SetLike.mem_coe.2 hzu))
  refine ⟨Φ, hΦ.mono fun δ ⟨h₀, hadd, hcont, h₁, h₂, h₃⟩ ↦ ⟨h₀, fun a _ b _ ↦ hadd a b,
    fun a _ b _ x hx hb ↦ by rw [neg_add]; exact hadd _ _ x hx hb,
    fun x hx ↦ (hcont x hx).mono (Icc_subset_Icc (by norm_num) le_rfl),
    fun x hx ↦ (hcont x hx).comp continuous_neg.continuousOn fun t ht ↦
      ⟨by linarith [ht.2], by linarith [ht.1]⟩, h₁, h₂, fun s hs x hx ↦ ?_⟩⟩
  rw [h₃ s hs x hx, hq']

end SymplecticGeometry

end
