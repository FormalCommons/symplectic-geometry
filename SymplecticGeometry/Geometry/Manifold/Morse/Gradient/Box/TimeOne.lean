/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Basic
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.TimeMap
public import TauCeti.Geometry.Manifold.Morse.Index
public import SymplecticGeometry.Dynamics.LambdaLemma.GraphTransform
import SymplecticGeometry.Dynamics.Flow.Chart
import SymplecticGeometry.Dynamics.LambdaLemma.Box
import SymplecticGeometry.Dynamics.LambdaLemma.Splitting
import TauCeti.Dynamics.LambdaLemma.ContDiff
import TauCeti.Analysis.Normed.Operator.Exponential
import SymplecticGeometry.Geometry.Manifold.Morse.Linearization
import SymplecticGeometry.Analysis.Normed.Operator.ExpConj
import TauCeti.Algebra.Module.Equiv.Basic
import SymplecticGeometry.Dynamics.Flow.Reverse
import SymplecticGeometry.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
import SymplecticGeometry.Geometry.Manifold.IsManifold.Basic

/-!
# The time-one map of the negative gradient flow in the box chart

Let `M` be a compact boundaryless manifold modelled on a finite-dimensional real space `E`, `g` a
smooth Riemannian metric on `M`, `f` a `C^(n+1)` function with `1 ≤ n`, and `c` a nondegenerate
critical point of `f` of positive Morse index. Let `A` be the chart derivative at `c` of `-∇f`,
`P` a projection giving an exponential dichotomy of `A`, and `q` a chart such as the box chart of
`SymplecticGeometry.exists_mem_maximalAtlas_negGradientFlow_mem_iff`, in which the local stable
and unstable sets of `c` are the range and the kernel of `P`.

This file reads the time-one map `Φ = q ∘ φ 1 ∘ q.symm` of the negative gradient flow `φ` on the
product `Eₛ × Eᵤ` of the range and the kernel of `P`, carried into the tangent space at `c` by
the inverse `ι` of Mathlib's `tangentSpaceCastModel`, as the map `F` with
`(F (x, y)).1 + (F (x, y)).2 = ι (Φ (ι⁻¹ (x + y)))`, and puts on both factors the norm of the
inner product `g_c` of the metric at `c`. It shows that `F` satisfies every hypothesis of Tau
Ceti's `C¹` λ-lemma `ContDiffAt.exists_graph_mem_image_iterate_lipschitzOnWith_tendstoUniformlyOn`:

* `F` is `C¹` at `0` (`SymplecticGeometry.contDiffAt_comp_negGradientFlow_comp_symm`);
* its derivative at `0` is the product of the restrictions `S` and `T` of `ι ∘ exp A ∘ ι⁻¹` to
  the two factors (`SymplecticGeometry.hasFDerivAt_comp_negGradientFlow_comp_symm`);
* it keeps both axes near `0`
  (`Flow.eventually_forall_comp_comp_symm_mem` and
  `Flow.eventually_forall_comp_comp_symm_mem_of_nonpos`, `SymplecticGeometry.Dynamics.Flow.Chart`);
* `‖S‖₊ < 1` and `1 < ‖T⁻¹‖₊⁻¹` for the norm of `g_c`, since `exp A` contracts the range of `P`
  and `exp (-A)` its kernel by the factor `Real.exp (-α)`
  (`norm_exp_apply_projection_le_neg_mgradient` and
  `norm_exp_neg_apply_sub_projection_le_neg_mgradient`, in the namespace
  `TauCeti.IsManifoldNondegenerateCriticalPoint`).

The tangent space at `c` with the inner product `g_c` is `E` with another norm. The time-one map,
read there through `ι`, is a map of a finite-dimensional normed space with derivative
`ι ∘ exp A ∘ ι⁻¹` at `0`, to which `ContDiffAt.exists_hasFDerivAt_prodMap_of_isIdempotentElem`
(`SymplecticGeometry.Dynamics.LambdaLemma.Splitting`) applies. There `P` and `exp A` are carried
to the tangent space by conjugation with `ι` (`ContinuousLinearEquiv.conjContinuousAlgEquiv`,
`ContinuousLinearEquiv.exp_conjContinuousAlgEquiv_apply`), and `Eₛ` and `Eᵤ` are the range and
the kernel of the conjugate of `P`.

The last bound needs the kernel of `P` to be nonzero, that is, the Morse index of `c` to be
positive: on the zero space, `‖T⁻¹‖₊⁻¹ = 0`.

## Main results

* `SymplecticGeometry.exists_hasFDerivAt_prodMap_comp_negGradientFlow_one_comp_symm`: the time-one
  map in the box chart satisfies the hypotheses of the `C¹` λ-lemma.
* `SymplecticGeometry.exists_graph_mem_image_iterate_comp_negGradientFlow_one_comp_symm`: the
  λ-lemma for the time-one map in the box chart.
* `SymplecticGeometry.exists_box_estimates_comp_negGradientFlow_one_comp_symm`: the time-one map
  in a box chart `B` (`SymplecticGeometry.NegGradientBoxChart`), read on
  `B.stable × B.unstable`, satisfies the box estimates of the λ-lemma in Lipschitz form
  (`ContDiffAt.exists_box_estimates`), with constants chosen from a slope bound and an
  error `ε` as small as wanted against the gap `m - k`.
* `SymplecticGeometry.exists_box_estimates_comp_negGradientFlow_neg_one_comp_symm`: the same for
  the time-`(-1)` map, with the two factors exchanged. It applies the first result above to
  `-f`, whose negative gradient flow is that of `f` reversed, with chart derivative `-A` and
  projection `1 - P`; it needs the Morse index of `c` to be less than `finrank ℝ E`.
* `SymplecticGeometry.NegGradientBoxChart.norm_fst_addLEquiv_symm_q_negGradientFlow_add_le`,
  `SymplecticGeometry.NegGradientBoxChart.norm_fst_addLEquiv_symm_q_negGradientFlow_add_le_pow_mul`:
  along a passage through the box, each unit step multiplies the norm of the stable coordinate of
  the reading by at most the constant `k` of the box estimates of the time-one map, so after `n`
  steps in the box of radius `δ` it is at most `k ^ n * δ`. The proof follows
  `SymplecticGeometry.norm_fst_flow_natCast_add_le`.

## References

* [J. Palis and W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7 (the λ-lemma).
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2 (charts near the critical points).
-/

public section

open Bundle Filter Function Metric NormedSpace Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff Manifold NNReal

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ}

/-- **The time-one map of the negative gradient flow in the box chart satisfies the hypotheses
of the `C¹` λ-lemma.** Let `c` be a nondegenerate critical point of positive Morse index of a
`C^(n+1)` function `f`, `1 ≤ n`, `A` the chart derivative of `-∇f` at `c` for the metric `g`, and
`P` a projection commuting with `A` that gives an exponential dichotomy of `A` with rate `α > 0`.
Let `q` be a chart of the maximal `C^n` atlas as given by
`exists_mem_maximalAtlas_negGradientFlow_mem_iff`: `q c = 0`, the derivative of `q` at `c` read
in the extended chart at `c` is the identity, and for `‖z‖ ≤ ρ` the forward orbit of `q.symm z`
stays in `q.symm '' closedBall 0 r` exactly when `z` lies in the range of `P`, and the backward
one exactly when `P z = 0`.

Let `ι = (tangentSpaceCastModel 𝓘(ℝ, E) c).symm` read a vector of `E` in the tangent space at
`c`, which has the norm of the metric at `c`, and let `Eₛ` and `Eᵤ` be the images under `ι` of
the range and the kernel of `P`. Then the time-one map `Φ = q ∘ φ 1 ∘ q.symm` of the negative
gradient flow, read on `Eₛ × Eᵤ` as the map `F` with
`(F (x, y)).1 + (F (x, y)).2 = ι (Φ (ι⁻¹ (x + y)))`, is `C¹` at `0` and has derivative `S × T` at
`0`, where `S` and `T` are the restrictions of `ι ∘ exp A ∘ ι⁻¹` to `Eₛ` and `Eᵤ`; it maps both
axes to themselves near `0`; and `‖S‖₊ < 1` and `1 < ‖T⁻¹‖₊⁻¹`. These are the hypotheses of
`ContDiffAt.exists_graph_mem_image_iterate_lipschitzOnWith_tendstoUniformlyOn`. -/
theorem exists_hasFDerivAt_prodMap_comp_negGradientFlow_one_comp_symm
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {n : ℕ} (hn : 1 ≤ n)
    (hfn : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (n + 1) f) {c : M}
    (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c)
    (hind : 0 < manifoldMorseIndex 𝓘(ℝ, E) f c) {A P : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) c)
    (hP : IsIdempotentElem P) (hAP : Commute A P) {K α : ℝ≥0} (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    {q : OpenPartialHomeomorph M E} (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M)
    (hcq : c ∈ q.source) (hqc : q c = 0)
    (hqd : HasFDerivAt (q ∘ (extChartAt 𝓘(ℝ, E) c).symm) (ContinuousLinearMap.id ℝ E)
      (extChartAt 𝓘(ℝ, E) c c))
    {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r)
    (hPq : ∀ z ∈ closedBall (0 : E) ρ,
      ((∀ t, 0 ≤ t → negGradientFlow g hf t (q.symm z) ∈ q.symm '' closedBall 0 r) ↔
        z ∈ range P) ∧
      ((∀ t, t ≤ 0 → negGradientFlow g hf t (q.symm z) ∈ q.symm '' closedBall 0 r) ↔
        P z = 0)) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ (Eₛ Eᵤ : Submodule ℝ (TangentSpace 𝓘(ℝ, E) c)),
      Eₛ = P.range.map ((tangentSpaceCastModel 𝓘(ℝ, E) c).symm : E →ₗ[ℝ] _) →
      Eᵤ = P.ker.map ((tangentSpaceCastModel 𝓘(ℝ, E) c).symm : E →ₗ[ℝ] _) →
      ∃ F : Eₛ × Eᵤ → Eₛ × Eᵤ,
        (∀ x : Eₛ, ∀ y : Eᵤ, ((F (x, y)).1 : TangentSpace 𝓘(ℝ, E) c) + (F (x, y)).2 =
          (tangentSpaceCastModel 𝓘(ℝ, E) c).symm ((q ∘ negGradientFlow g hf 1 ∘ q.symm)
            (tangentSpaceCastModel 𝓘(ℝ, E) c ((x : TangentSpace 𝓘(ℝ, E) c) + y)))) ∧
        ContDiffAt ℝ 1 F 0 ∧
        ∃ (S : Eₛ →L[ℝ] Eₛ) (T : Eᵤ ≃L[ℝ] Eᵤ),
          (∀ x : Eₛ, (S x : TangentSpace 𝓘(ℝ, E) c) =
            (tangentSpaceCastModel 𝓘(ℝ, E) c).symm (exp A (tangentSpaceCastModel 𝓘(ℝ, E) c x))) ∧
          (∀ y : Eᵤ, (T y : TangentSpace 𝓘(ℝ, E) c) =
            (tangentSpaceCastModel 𝓘(ℝ, E) c).symm (exp A (tangentSpaceCastModel 𝓘(ℝ, E) c y))) ∧
          HasFDerivAt F (S.prodMap (T : Eᵤ →L[ℝ] Eᵤ)) 0 ∧
          (∀ᶠ y in 𝓝 (0 : Eᵤ), (F (0, y)).1 = 0) ∧ (∀ᶠ x in 𝓝 (0 : Eₛ), (F (x, 0)).2 = 0) ∧
          ‖S‖₊ < 1 ∧ 1 < ‖(T.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹ := by
  intro Eₛ Eᵤ hEₛ hEᵤ
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hcrit := hc.mem_criticalPoints
  -- The tangent space at `c` is `E` with the norm of `g` at `c`.
  let ι : E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) c := (tangentSpaceCastModel 𝓘(ℝ, E) c).symm
  set Φ := q ∘ negGradientFlow g hf 1 ∘ q.symm
  -- `A` and `P` read in the tangent space at `c` through `ι`, and `exp Aᵥ` as a linear
  -- equivalence, with inverse `exp (-Aᵥ)`.
  let Aᵥ : TangentSpace 𝓘(ℝ, E) c →L[ℝ] TangentSpace 𝓘(ℝ, E) c := ι.conjContinuousAlgEquiv A
  let Pᵥ : TangentSpace 𝓘(ℝ, E) c →L[ℝ] TangentSpace 𝓘(ℝ, E) c := ι.conjContinuousAlgEquiv P
  let L : TangentSpace 𝓘(ℝ, E) c ≃L[ℝ] TangentSpace 𝓘(ℝ, E) c := Aᵥ.expEquiv
  have hΦc : ContDiffAt ℝ 1 Φ (ι.symm 0) := by
    rw [map_zero, ← hqc]
    exact (contDiffAt_comp_negGradientFlow_comp_symm g hf hn hfn hq hq 1 hcq
      (by rwa [negGradientFlow_eq_self g hf hcrit])).of_le (by exact_mod_cast hn)
  have hΦd : HasFDerivAt Φ (exp A) (ι.symm 0) := by
    rw [map_zero, ← hqc, ← one_smul ℝ A]
    exact hasFDerivAt_comp_negGradientFlow_comp_symm g hf hcrit hA hcq hqd 1
  have hax₁ := (negGradientFlow g hf).eventually_forall_comp_comp_symm_mem (A := range P)
    (negGradientFlow_eq_self g hf hcrit) hcq hqc hρ hr (fun z hz ↦ (hPq z hz).1)
    isCompact_singleton (K := {1})
  have hax₂ := (negGradientFlow g hf).eventually_forall_comp_comp_symm_mem_of_nonpos
    (B := {z | P z = 0}) (negGradientFlow_eq_self g hf hcrit) hcq hqc hρ hr
    (fun z hz ↦ (hPq z hz).2) isCompact_singleton (K := {1})
  have hι : Tendsto ι.symm (𝓝 0) (𝓝 0) := ι.symm.continuous.tendsto' 0 0 (map_zero _)
  have hEᵤ0 : Eᵤ ≠ ⊥ := hc.ne_bot_of_eq_map_ker_of_neg_mgradient g hA hP hAP hα hs hu hind hEᵤ
  -- `L` and `Pᵥ` are `exp A` and `P` read in the tangent space at `c` through `ι`.
  have hL (v : TangentSpace 𝓘(ℝ, E) c) : L v = ι (exp A (ι.symm v)) := by
    rw [ContinuousLinearMap.expEquiv_apply, ι.exp_conjContinuousAlgEquiv_apply]
  have hLsymm (v : TangentSpace 𝓘(ℝ, E) c) : L.symm v = ι (exp (-A) (ι.symm v)) := by
    rw [ContinuousLinearMap.expEquiv_symm_apply, ← map_neg ι.conjContinuousAlgEquiv,
      ι.exp_conjContinuousAlgEquiv_apply]
  have hPᵥ (v : TangentSpace 𝓘(ℝ, E) c) : Pᵥ v = ι (P (ι.symm v)) :=
    ι.conjContinuousAlgEquiv_apply_apply P v
  have hrange (v : TangentSpace 𝓘(ℝ, E) c) : v ∈ range Pᵥ ↔ ι.symm v ∈ range P := by
    refine ⟨fun ⟨w, hw⟩ ↦ ⟨ι.symm w, by rw [← hw, hPᵥ, ι.symm_apply_apply]⟩, fun ⟨w, hw⟩ ↦
      ⟨ι w, by rw [hPᵥ, ι.symm_apply_apply, hw, ι.apply_symm_apply]⟩⟩
  have hLc : (L : TangentSpace 𝓘(ℝ, E) c →L[ℝ] TangentSpace 𝓘(ℝ, E) c) =
      ι.conjContinuousAlgEquiv (exp A) :=
    (ContinuousLinearMap.coe_expEquiv Aᵥ).trans (ι.exp_conjContinuousAlgEquiv A)
  have hLd : (L : TangentSpace 𝓘(ℝ, E) c →L[ℝ] TangentSpace 𝓘(ℝ, E) c) =
      (ι : E →L[ℝ] TangentSpace 𝓘(ℝ, E) c).comp
        ((exp A).comp (ι.symm : TangentSpace 𝓘(ℝ, E) c →L[ℝ] E)) :=
    ContinuousLinearMap.ext hL
  -- `Eₛ` and `Eᵤ` are the range and the kernel of `Pᵥ`.
  obtain rfl : Eₛ = Pᵥ.range := hEₛ.trans (LinearEquiv.range_conj ι.toLinearEquiv P).symm
  obtain rfl : Eᵤ = Pᵥ.ker := hEᵤ.trans (LinearEquiv.ker_conj ι.toLinearEquiv P).symm
  -- The general statement, for `ι ∘ Φ ∘ ι.symm`.
  obtain ⟨F, hF, hFc, S, T, hS, hT, hFST⟩ :=
    ContDiffAt.exists_hasFDerivAt_prodMap_of_isIdempotentElem (Φ := ι ∘ Φ ∘ ι.symm) (L := L)
    (P := Pᵥ) (ι.contDiff.contDiffAt.comp _ (hΦc.comp _ ι.symm.contDiff.contDiffAt))
    (hLd ▸ (ι : E →L[ℝ] TangentSpace 𝓘(ℝ, E) c).hasFDerivAt.comp _
      (hΦd.comp _ ι.symm.hasFDerivAt))
    (hP.map ι.conjContinuousAlgEquiv)
    (hLc ▸ hAP.exp_left.map ι.conjContinuousAlgEquiv)
    ((hι.eventually (hax₁.mono fun z hz ↦ hz 1 rfl)).mono fun v hv hPv ↦ by
      rw [hrange] at hPv ⊢
      simpa only [Φ, comp_apply, ι.symm_apply_apply] using hv hPv)
    ((hι.eventually (hax₂.mono fun z hz ↦ hz 1 rfl)).mono fun v hv hPv ↦ by
      rw [hPᵥ, ι.map_eq_zero_iff] at hPv ⊢
      simpa only [Φ, comp_apply, ι.symm_apply_apply, mem_ofPred_eq] using hv hPv)
    (Real.exp_lt_one_iff.2 (neg_lt_zero.2 (NNReal.coe_pos.2 hα)))
    (fun v ↦ by
      rw [hPᵥ, hL, ι.symm_apply_apply]
      exact IsManifoldNondegenerateCriticalPoint.norm_exp_apply_projection_le_neg_mgradient g hc hA
        hP hs (ι.symm v))
    (fun v ↦ by
      rw [show v - Pᵥ v = ι (ι.symm v - P (ι.symm v)) by rw [map_sub, ι.apply_symm_apply, hPᵥ],
        hLsymm, ι.symm_apply_apply]
      exact IsManifoldNondegenerateCriticalPoint.norm_exp_neg_apply_sub_projection_le_neg_mgradient
        g hc hA hP hu (ι.symm v))
    hEᵤ0
  exact ⟨F, hF, hFc, S, T, fun x ↦ (hS x).trans (hL x), fun y ↦ (hT y).trans (hL y), hFST⟩

/-- **The λ-lemma for the time-one map of the negative gradient flow in the box chart.** With
the hypotheses and notation of
`exists_hasFDerivAt_prodMap_comp_negGradientFlow_one_comp_symm`, let `F : Eₛ × Eᵤ → Eₛ × Eᵤ` be
the time-one map read on the images `Eₛ` and `Eᵤ` of the range and the kernel of `P` in the
tangent space at `c`, with the norm of the metric at `c`. For every slope bound `σ` there is
`r₀ > 0` such that on every box of radius `r ≤ r₀`, if `g₀` is `σ`-Lipschitz on a ball of radius
`ρ₀ ≤ r` of `Eᵤ` with values in the ball of radius `r` of `Eₛ`, then for every large `k` the
`k`-th image under `F` of the graph of `g₀` contains the graph of a map `G k` on the ball of
radius `r`, the maps `G k` tend to zero uniformly, and their Lipschitz constants tend to zero. -/
theorem exists_graph_mem_image_iterate_comp_negGradientFlow_one_comp_symm
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {n : ℕ} (hn : 1 ≤ n)
    (hfn : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (n + 1) f) {c : M}
    (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c)
    (hind : 0 < manifoldMorseIndex 𝓘(ℝ, E) f c) {A P : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) c)
    (hP : IsIdempotentElem P) (hAP : Commute A P) {K α : ℝ≥0} (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    {q : OpenPartialHomeomorph M E} (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M)
    (hcq : c ∈ q.source) (hqc : q c = 0)
    (hqd : HasFDerivAt (q ∘ (extChartAt 𝓘(ℝ, E) c).symm) (ContinuousLinearMap.id ℝ E)
      (extChartAt 𝓘(ℝ, E) c c))
    {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r)
    (hPq : ∀ z ∈ closedBall (0 : E) ρ,
      ((∀ t, 0 ≤ t → negGradientFlow g hf t (q.symm z) ∈ q.symm '' closedBall 0 r) ↔
        z ∈ range P) ∧
      ((∀ t, t ≤ 0 → negGradientFlow g hf t (q.symm z) ∈ q.symm '' closedBall 0 r) ↔
        P z = 0)) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ (Eₛ Eᵤ : Submodule ℝ (TangentSpace 𝓘(ℝ, E) c)),
      Eₛ = P.range.map ((tangentSpaceCastModel 𝓘(ℝ, E) c).symm : E →ₗ[ℝ] _) →
      Eᵤ = P.ker.map ((tangentSpaceCastModel 𝓘(ℝ, E) c).symm : E →ₗ[ℝ] _) →
      ∃ F : Eₛ × Eᵤ → Eₛ × Eᵤ,
        (∀ x : Eₛ, ∀ y : Eᵤ, ((F (x, y)).1 : TangentSpace 𝓘(ℝ, E) c) + (F (x, y)).2 =
          (tangentSpaceCastModel 𝓘(ℝ, E) c).symm ((q ∘ negGradientFlow g hf 1 ∘ q.symm)
            (tangentSpaceCastModel 𝓘(ℝ, E) c ((x : TangentSpace 𝓘(ℝ, E) c) + y)))) ∧
        ∀ σ : ℝ≥0, ∃ r₀ > 0, ∀ r ∈ Ioc 0 r₀, ∀ {g₀ : Eᵤ → Eₛ} {ρ₀ : ℝ}, 0 < ρ₀ → ρ₀ ≤ r →
          LipschitzOnWith σ g₀ (closedBall 0 ρ₀) → MapsTo g₀ (closedBall 0 ρ₀) (closedBall 0 r) →
          ∃ G : ℕ → Eᵤ → Eₛ,
            (∀ᶠ k in atTop, ∀ z ∈ closedBall (0 : Eᵤ) r,
              (G k z, z) ∈ F^[k] '' ((fun y ↦ (g₀ y, y)) '' closedBall 0 ρ₀)) ∧
            (∀ τ : ℝ≥0, 0 < τ → ∀ᶠ k in atTop, LipschitzOnWith τ (G k) (closedBall 0 r)) ∧
            TendstoUniformlyOn G 0 atTop (closedBall 0 r) := by
  intro Eₛ Eᵤ hEₛ hEᵤ
  obtain ⟨F, hF, hFc, S, T, -, -, hFd, hFs, hFu, hS, hT⟩ :=
    exists_hasFDerivAt_prodMap_comp_negGradientFlow_one_comp_symm g hf hn hfn hc hind hA hP hAP hα
      hs hu hq hcq hqc hqd hρ hr hPq Eₛ Eᵤ hEₛ hEᵤ
  refine ⟨F, hF, fun σ ↦ ?_⟩
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  exact hFc.exists_graph_mem_image_iterate_lipschitzOnWith_tendstoUniformlyOn hFd hFs hFu hS hT σ

/-- **The box estimates of the λ-lemma for the time-one map of the negative gradient flow in the
box chart.** Let `c` be a nondegenerate critical point of positive Morse index of a `C²` function
`f`, and `B` a box chart at `c` (`SymplecticGeometry.NegGradientBoxChart`), with chart `q = B.q`
and chart derivative `A = B.A` of `-∇f` at `c`. Let `ι = (tangentSpaceCastModel 𝓘(ℝ, E) c).symm`,
let `F : B.stable × B.unstable → B.stable × B.unstable` be the time-one map
`q ∘ φ 1 ∘ q.symm` read through `B.addL` on the images `B.stable` and `B.unstable` of the range
and the kernel of `B.P` in the tangent space at `c`, with the norm of the metric at `c`, as in
`exists_hasFDerivAt_prodMap_comp_negGradientFlow_one_comp_symm`:
`B.addL (F p) = q (φ 1 (B.read p))`; and `T` the restriction of
`ι ∘ exp A ∘ ι⁻¹` to `B.unstable`. For every slope bound `σ` and every `ε₀ > 0` there are
constants `k < 1 < m`, `ε ≤ ε₀` with `ε ≤ ε₀ (m - k)`, and `L ≥ σ` with
`m + ε (1 + L) ≤ ‖T⁻¹‖₊⁻¹` and `k L + ε ≤ m L`, and `r₀ > 0`, such that on every box of radius
`0 < r ≤ r₀`, `F` satisfies the box estimates `SymplecticGeometry.SlabBoxEstimates F r k ε T`,
the hypotheses on `F` of `SymplecticGeometry.exists_forall_graphIter_lipschitzOnWith` with
`B = T` and slope bound `L`. -/
theorem exists_box_estimates_comp_negGradientFlow_one_comp_symm
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c : M}
    (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c)
    (hind : 0 < manifoldMorseIndex 𝓘(ℝ, E) f c) (B : NegGradientBoxChart g hf c) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∃ F : B.stable × B.unstable → B.stable × B.unstable,
      (∀ p : B.stable × B.unstable, B.addL (F p) = B.q (negGradientFlow g hf 1 (B.read p))) ∧
      ∃ T : B.unstable ≃L[ℝ] B.unstable,
        (∀ y : B.unstable, (T y : TangentSpace 𝓘(ℝ, E) c) =
          (tangentSpaceCastModel 𝓘(ℝ, E) c).symm (exp B.A (tangentSpaceCastModel 𝓘(ℝ, E) c y))) ∧
        ∀ σ ε₀ : ℝ≥0, 0 < ε₀ → ∃ k m ε L : ℝ≥0, k < 1 ∧ 1 < m ∧ σ ≤ L ∧ ε ≤ ε₀ ∧
          ε ≤ ε₀ * (m - k) ∧
          m + ε * (1 + L) ≤ ‖(T.symm : B.unstable →L[ℝ] B.unstable)‖₊⁻¹ ∧ k * L + ε ≤ m * L ∧
          ∃ r₀ > 0, ∀ r ∈ Ioc 0 r₀, SlabBoxEstimates F r k ε T := by
  obtain ⟨K, α, hα, hs, hu⟩ := B.exists_dichotomy
  obtain ⟨ρ, hρ, r, hr, hPq⟩ := B.exists_negGradientFlow_mem_iff
  obtain ⟨F, hF, hFc, S, T, -, hTA, hFd, hFs, hFu, hS, hT⟩ :=
    exists_hasFDerivAt_prodMap_comp_negGradientFlow_one_comp_symm g hf le_rfl
      (hf.of_le (by norm_num)) hc hind B.coe_A B.isIdempotentElem_P B.commute_A_P hα hs hu
      B.mem_maximalAtlas_one B.mem_source
      B.apply_self B.hasFDerivAt hρ hr hPq _ _ B.stable_def B.unstable_def
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  exact ⟨F, fun p ↦ by
      rw [NegGradientBoxChart.addL_eq_iff, hF, NegGradientBoxChart.read_def,
        NegGradientBoxChart.addL_apply, comp_apply, comp_apply], T, hTA,
    fun σ _ hε₀ ↦ hFc.exists_box_estimates hFd hFs hFu hS hT σ hε₀⟩

/-- **The box estimates of the λ-lemma for the time-`(-1)` map of the negative gradient flow in
the box chart, with the factors exchanged.** With the hypotheses and notation of
`exists_box_estimates_comp_negGradientFlow_one_comp_symm`, except that the Morse index of `c` is
less than `finrank ℝ E` instead of positive, let `F : B.unstable × B.stable → B.unstable × B.stable`
be the time-`(-1)` map `q ∘ φ (-1) ∘ q.symm` read on the images `B.unstable` and `B.stable` of the
kernel and the range of `B.P` in the tangent space at `c`, with the norm of the metric at `c`,
through `B.addL` after exchanging the factors: `B.addL (F p).swap = q (φ (-1) (B.read p.swap))`;
and `S` the restriction of `ι ∘ exp (-A) ∘ ι⁻¹` to `B.stable`. For every slope bound `σ` and
every `ε₀ > 0` there are constants `k < 1 < m`, `ε ≤ ε₀` with `ε ≤ ε₀ (m - k)`, and
`L ≥ σ` with `m + ε (1 + L) ≤ ‖S⁻¹‖₊⁻¹` and `k L + ε ≤ m L`, and `r₀ > 0`, such that
on every box of radius `0 < r ≤ r₀`, `F` satisfies the box estimates
`SymplecticGeometry.SlabBoxEstimates F r k ε S`. These are the estimates on the time-`(-1)` map
that `SymplecticGeometry.exists_forall_flow_neg_lipschitzOnWith` takes, with `B = S`. -/
theorem exists_box_estimates_comp_negGradientFlow_neg_one_comp_symm
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c : M}
    (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f c < Module.finrank ℝ E)
    (B : NegGradientBoxChart g hf c) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∃ F : B.unstable × B.stable → B.unstable × B.stable,
      (∀ p : B.unstable × B.stable,
        B.addL (F p).swap = B.q (negGradientFlow g hf (-1) (B.read p.swap))) ∧
      ∃ S : B.stable ≃L[ℝ] B.stable,
        (∀ x : B.stable, (S x : TangentSpace 𝓘(ℝ, E) c) =
          (tangentSpaceCastModel 𝓘(ℝ, E) c).symm
            (exp (-B.A) (tangentSpaceCastModel 𝓘(ℝ, E) c x))) ∧
        ∀ σ ε₀ : ℝ≥0, 0 < ε₀ → ∃ k m ε L : ℝ≥0, k < 1 ∧ 1 < m ∧ σ ≤ L ∧ ε ≤ ε₀ ∧
          ε ≤ ε₀ * (m - k) ∧
          m + ε * (1 + L) ≤ ‖(S.symm : B.stable →L[ℝ] B.stable)‖₊⁻¹ ∧ k * L + ε ≤ m * L ∧
          ∃ r₀ > 0, ∀ r ∈ Ioc 0 r₀, SlabBoxEstimates F r k ε S := by
  obtain ⟨K, α, hα, hs, hu⟩ := B.exists_dichotomy
  obtain ⟨ρ, hρ, r, hr, hPq⟩ := B.exists_negGradientFlow_mem_iff
  obtain ⟨hA', hQ, hAQ, hs', hu'⟩ :=
    vectorFieldChartDerivative_neg_mgradient_neg_and_one_sub g B.coe_A B.isIdempotentElem_P
      B.commute_A_P hs hu
  have hind' : 0 < manifoldMorseIndex 𝓘(ℝ, E) (-f) c := by
    have := hc.manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
    omega
  -- The negative gradient flow of `-f` is the flow of `f` reversed.
  have hflow (t : ℝ) (x : M) : negGradientFlow g hf.neg t x = negGradientFlow g hf (-t) x := by
    rw [negGradientFlow_neg hf hf.neg, Flow.reverse_apply]
  -- The range of `1 - P` is the kernel of `P`, and its kernel the range of `P`.
  have hker := ContinuousLinearMap.IsIdempotentElem.ker_eq_range_one_sub B.isIdempotentElem_P
  have hran := ContinuousLinearMap.IsIdempotentElem.range_eq_ker_one_sub B.isIdempotentElem_P
  -- The box-chart property of `q` for `-f` and `1 - P` is that for `f` and `P`, halves exchanged.
  have hPq' : ∀ z ∈ closedBall (0 : E) ρ,
      ((∀ t, 0 ≤ t → negGradientFlow g hf.neg t (B.q.symm z) ∈ B.q.symm '' closedBall 0 r) ↔
        z ∈ range (1 - B.P : E →L[ℝ] E)) ∧
      ((∀ t, t ≤ 0 → negGradientFlow g hf.neg t (B.q.symm z) ∈ B.q.symm '' closedBall 0 r) ↔
        (1 - B.P : E →L[ℝ] E) z = 0) := fun z hz ↦ by
    have h₁ : z ∈ range (1 - B.P : E →L[ℝ] E) ↔ B.P z = 0 := by
      simpa using (SetLike.ext_iff.1 hker z).symm
    have h₂ : (1 - B.P : E →L[ℝ] E) z = 0 ↔ z ∈ range B.P := by
      simpa using (SetLike.ext_iff.1 hran z).symm
    rw [negGradientFlow_neg hf hf.neg, Flow.forall_nonneg_reverse_apply_mem_iff,
      Flow.forall_nonpos_reverse_apply_mem_iff, h₁, h₂]
    exact ⟨(hPq z hz).2, (hPq z hz).1⟩
  -- Apply the unbundled time-one lemma to `-f` and `1 - P`, on `B.unstable × B.stable`.
  have hf₁ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ((1 : ℕ) + 1) f := hf.of_le (by norm_num)
  obtain ⟨F, hF, hFc, T, S, -, hSA, hFd, hFs, hFu, hT, hS⟩ :=
    exists_hasFDerivAt_prodMap_comp_negGradientFlow_one_comp_symm g hf.neg le_rfl hf₁.neg hc.neg
      hind' hA' hQ hAQ hα hs' hu'
      B.mem_maximalAtlas_one B.mem_source
      B.apply_self B.hasFDerivAt hρ hr hPq' B.unstable B.stable (hker ▸ B.unstable_def)
      (hran ▸ B.stable_def)
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  refine ⟨F, fun p ↦ ?_, S, hSA, fun σ _ hε₀ ↦ hFc.exists_box_estimates hFd hFs hFu hT hS σ hε₀⟩
  rw [NegGradientBoxChart.addL_eq_iff]
  simp [hF, NegGradientBoxChart.read_def, NegGradientBoxChart.addL_apply, add_comm, hflow]


namespace NegGradientBoxChart

variable {g} {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {c : M} (B : NegGradientBoxChart g hf c)

/-- **Along a passage through a box chart, the stable coordinate shrinks at every unit step.** Let
`F` agree on the closed box of radius `δ` with the time-one map `q ∘ φ 1 ∘ q.symm` read through
`B.addL`, and satisfy the box estimates with constant `k` in the stable coordinate. If the orbit
`φ u x`, `u ∈ [s, s + n]`, stays in the source of `q = B.q` with readings in that closed box, then
the stable coordinate of the reading at the time `s + n` has norm at most `k ^ n` times that at the
time `s`. -/
theorem norm_fst_addLEquiv_symm_q_negGradientFlow_add_le
    {F : B.stable × B.unstable → B.stable × B.unstable} {δ : ℝ} {k ε : ℝ≥0}
    {T : B.unstable ≃L[ℝ] B.unstable} {x : M} {s : ℝ} :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    (∀ y ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ,
        B.addL (F y) = B.q (negGradientFlow g hf 1 (B.read y))) →
    BoxEstimates F δ k ε T → ∀ n : ℕ,
    (∀ u ∈ Icc s (s + n), negGradientFlow g hf u x ∈ B.q.source ∧
      B.addLEquiv.symm (B.q (negGradientFlow g hf u x)) ∈
        closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ) →
    ‖(B.addLEquiv.symm (B.q (negGradientFlow g hf (s + n) x))).1‖ ≤
      k ^ n * ‖(B.addLEquiv.symm (B.q (negGradientFlow g hf s x))).1‖ := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  intro hF hbox n hx
  simpa using le_geom
    (u := fun j : ℕ ↦ ‖(B.addLEquiv.symm (B.q (negGradientFlow g hf (s + j) x))).1‖)
    k.coe_nonneg n fun j hj ↦ by
      have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
      obtain ⟨hsrc, hy⟩ := hx (s + j) ⟨by simp, by linarith⟩
      -- The reading at the time `s + (j + 1)` is `F` of that at the time `s + j`.
      have hFy : B.addLEquiv.symm (B.q (negGradientFlow g hf (s + (j + 1 : ℕ)) x)) =
          F (B.addLEquiv.symm (B.q (negGradientFlow g hf (s + j) x))) := by
        rw [← B.addLEquiv_symm_addL (F _), hF _ hy, B.read_addLEquiv_symm_q hsrc, ← Flow.map_add]
        push_cast
        ring_nf
      simpa only [hFy] using norm_fst_apply_le_mul_norm_fst hbox.fst_apply_zero_left
        hbox.norm_fst_sub_le hy

/-- Along a passage through a box chart in the closed box of radius `δ`, after `n` unit steps the
stable coordinate of the reading has norm at most `k ^ n * δ`, where `k` is the constant of the
box estimates of the time-one map in the stable coordinate. -/
theorem norm_fst_addLEquiv_symm_q_negGradientFlow_add_le_pow_mul
    {F : B.stable × B.unstable → B.stable × B.unstable} {δ : ℝ} {k ε : ℝ≥0}
    {T : B.unstable ≃L[ℝ] B.unstable} {x : M} {s : ℝ} :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    (∀ y ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ,
        B.addL (F y) = B.q (negGradientFlow g hf 1 (B.read y))) →
    BoxEstimates F δ k ε T → ∀ n : ℕ,
    (∀ u ∈ Icc s (s + n), negGradientFlow g hf u x ∈ B.q.source ∧
      B.addLEquiv.symm (B.q (negGradientFlow g hf u x)) ∈
        closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ) →
    ‖(B.addLEquiv.symm (B.q (negGradientFlow g hf (s + n) x))).1‖ ≤ k ^ n * δ := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  intro hF hbox n hx
  have hs := (hx s ⟨le_rfl, le_add_of_nonneg_right n.cast_nonneg⟩).2.1
  exact (B.norm_fst_addLEquiv_symm_q_negGradientFlow_add_le hF hbox n hx).trans
    (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hs) (by positivity))

end NegGradientBoxChart

end SymplecticGeometry

end
