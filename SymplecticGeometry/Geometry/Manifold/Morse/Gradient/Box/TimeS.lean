/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.TimeMap
public import SymplecticGeometry.Dynamics.LambdaLemma.Flow
public import TauCeti.Geometry.Manifold.Morse.Index
import SymplecticGeometry.Dynamics.LambdaLemma.Box
import SymplecticGeometry.Dynamics.LambdaLemma.Splitting
import SymplecticGeometry.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import SymplecticGeometry.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
import SymplecticGeometry.Analysis.Normed.Operator.NormedSpace
import SymplecticGeometry.Geometry.Manifold.IsManifold.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.Linearization

/-!
# The box estimates of the time-`s` maps of the negative gradient flow

Let `c` be a nondegenerate critical point of a `C²` function `f` on a compact manifold with a
Riemannian metric `g`, `A` the chart derivative of `-∇f` at `c`, `P` a projection commuting with
`A` that gives an exponential dichotomy of `A`, and `q` a chart of the maximal `C²` atlas at `c`
with `q c = 0` whose derivative at `c` is the identity, such as the box chart of
`SymplecticGeometry.exists_mem_maximalAtlas_negGradientFlow_mem_iff`. Let
`ι = (tangentSpaceCastModel 𝓘(ℝ, E) c).symm` read a vector of `E` in the tangent space at `c`,
which has the norm of the metric at `c`, and let `Eₛ` and `Eᵤ` be the images under `ι` of the
range and the kernel of `P`. The time-`t` maps `q ∘ φ t ∘ q.symm` of the flow `φ` and the
operators `exp (t • A)` are read in the tangent space at `c` through `ι`.

This file shows that the time-`s` maps of the negative gradient flow, read on `Eₛ × Eᵤ` as by
`SymplecticGeometry.exists_semiflow_prod_comp_negGradientFlow_comp_symm`, satisfy on every small
box the conditions `SymplecticGeometry.FlowBoxEstimates` on the time-`s` maps, `0 < s ≤ 1`,
that the continuous-time λ-lemmas `SymplecticGeometry.exists_forall_flow_lipschitzOnWith` and
`SymplecticGeometry.exists_forall_flow_neg_lipschitzOnWith` take, the latter for the reversed
flow in swapped form.

The derivative of the time-`t` map is within `η * |t|` of `exp (t • A)` near `0`, uniformly in
`|t| ≤ 1` (`SymplecticGeometry.exists_norm_fderiv_comp_negGradientFlow_comp_symm_sub_exp_smul_le`).
Read on `Eₛ × Eᵤ`, this makes the time-`t` map approximate the product of the restrictions of
`ι ∘ exp (t • A) ∘ ι⁻¹` to `Eₛ` and `Eᵤ` on every small box, with error a fixed multiple of
`η * |t|` (`Convex.approximatesLinearOn_prodMap_of_nnnorm_fderiv_sub_le`). The restrictions are
those of Tau Ceti's `ContinuousLinearMap.expEquiv`
(`ContinuousLinearMap.exists_continuousLinearEquiv_coe_apply_eq_exp_smul`). For
`t = s > 0`, `exp (s • A)` contracts `Eₛ` and `exp (-(s • A))` contracts `Eᵤ` by
`Real.exp (-(α * s))` for the metric at `c`
(`TauCeti.IsManifoldNondegenerateCriticalPoint.norm_le_of_coe_apply_eq_exp_smul_neg_mgradient`
and its unstable counterpart), and
`SymplecticGeometry.exists_boxEstimates_of_approximatesLinearOn_prodMap`, whose threshold on `η`
does not depend on `s`, gives the box estimates. For the reversed flow, the same holds with
`t = -s` and the two factors exchanged.

The forward estimates need `Eᵤ ≠ 0`, that is, a positive Morse index, and the reversed ones
`Eₛ ≠ 0`, that is, a Morse index less than the dimension: on the zero space `‖B⁻¹‖₊⁻¹ = 0`, and
the condition `1 < m' ≤ ‖B⁻¹‖₊⁻¹` cannot hold.

## Main results

* `SymplecticGeometry.exists_approximatesLinearOn_prodMap_comp_negGradientFlow_comp_symm`: on
  every small box, the time-`t` map, `|t| ≤ 1`, read on `Eₛ × Eᵤ`, approximates the product of the
  restrictions of `ι ∘ exp (t • A) ∘ ι⁻¹` with error `η * |t|`.
* `SymplecticGeometry.exists_boxEstimates_comp_negGradientFlow_comp_symm`: the time-`s` maps,
  `0 < s ≤ 1`, satisfy `FlowBoxEstimates` on every small box.
* `SymplecticGeometry.exists_boxEstimates_comp_negGradientFlow_neg_comp_symm`: the time-`(-s)`
  maps, conjugated by `Prod.swap`, satisfy `FlowBoxEstimates` on every small box.

## References

* [J. Palis and W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7 (the λ-lemma).
-/

public section

open Bundle Filter Function Metric NormedSpace Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff Manifold NNReal

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ}

/- The lemmas on the stable and unstable subspaces that the proofs below use, from
`SymplecticGeometry.Dynamics.LambdaLemma.Splitting` and
`SymplecticGeometry.Geometry.Manifold.Morse.Linearization`, take subspaces of the tangent space
whose underlying sets are the range and the zeros of `P`. These two steps give those hypotheses
from the images under `(tangentSpaceCastModel 𝓘(ℝ, E) c).symm` that the statements below take. -/

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
private theorem coe_eq_range_of_eq_map {c : M} {P : E →L[ℝ] E}
    {Eₛ : Submodule ℝ (TangentSpace 𝓘(ℝ, E) c)}
    (h : Eₛ = P.range.map ((tangentSpaceCastModel 𝓘(ℝ, E) c).symm : E →ₗ[ℝ] _)) :
    (Eₛ : Set (TangentSpace 𝓘(ℝ, E) c)) = range P := by
  subst h; ext v
  rw [SetLike.mem_coe, Submodule.mem_map_equiv, ContinuousLinearEquiv.toLinearEquiv_symm,
    LinearEquiv.symm_symm, ContinuousLinearEquiv.coe_toLinearEquiv, LinearMap.mem_range]
  -- The two sides differ by `tangentSpaceCastModel`, which sends each vector to itself.
  rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
private theorem coe_eq_setOf_eq_zero_of_eq_map {c : M} {P : E →L[ℝ] E}
    {Eᵤ : Submodule ℝ (TangentSpace 𝓘(ℝ, E) c)}
    (h : Eᵤ = P.ker.map ((tangentSpaceCastModel 𝓘(ℝ, E) c).symm : E →ₗ[ℝ] _)) :
    (Eᵤ : Set (TangentSpace 𝓘(ℝ, E) c)) = {v | P v = 0} := by
  subst h; ext v
  rw [SetLike.mem_coe, Submodule.mem_map_equiv, ContinuousLinearEquiv.toLinearEquiv_symm,
    LinearEquiv.symm_symm, ContinuousLinearEquiv.coe_toLinearEquiv, LinearMap.mem_ker]
  -- The two sides differ by `tangentSpaceCastModel`, which sends each vector to itself.
  rfl

/-- **The time maps of the negative gradient flow approximate their linear part on small boxes.**
Let `c` be a critical point of a `C²` function `f`, `A` the chart derivative of `-∇f` at `c` for
the metric `g`, `P` an idempotent commuting with `A`, and `q` a chart of the maximal `C²` atlas
with `c` in its source, `q c = 0`, and derivative at `c`, read in the extended chart at `c`, the
identity. Let `ι = (tangentSpaceCastModel 𝓘(ℝ, E) c).symm` read a vector of `E` in the tangent
space at `c`, which has the norm of the metric at `c`, and let `Eₛ` and `Eᵤ` be the images under
`ι` of the range and the kernel of `P`.

Then for every `η > 0` there is `r₁ > 0` such that for every `t ∈ [-1, 1]`, with `Sₜ` and `Tₜ`
the restrictions of `ι ∘ exp (t • A) ∘ ι⁻¹` to `Eₛ` and `Eᵤ` (with inverses the restrictions of
`ι ∘ exp (-(t • A)) ∘ ι⁻¹`), every map `F` of `Eₛ × Eᵤ` that agrees on the box of radius
`r ≤ r₁` with the time-`t` map `ι ∘ q ∘ φ t ∘ q.symm ∘ ι⁻¹` read through `(x, y) ↦ x + y`
approximates `Sₜ × Tₜ` there with constant `η * |t|`. -/
theorem exists_approximatesLinearOn_prodMap_comp_negGradientFlow_comp_symm
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c : M} (hc : c ∈ criticalPoints 𝓘(ℝ, E) f)
    {A P : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) c)
    (hP : IsIdempotentElem P) (hAP : Commute A P)
    {q : OpenPartialHomeomorph M E} (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M)
    (hcq : c ∈ q.source) (hqc : q c = 0)
    (hqd : HasFDerivAt (q ∘ (extChartAt 𝓘(ℝ, E) c).symm) (ContinuousLinearMap.id ℝ E)
      (extChartAt 𝓘(ℝ, E) c c)) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ (Eₛ Eᵤ : Submodule ℝ (TangentSpace 𝓘(ℝ, E) c)),
      Eₛ = P.range.map ((tangentSpaceCastModel 𝓘(ℝ, E) c).symm : E →ₗ[ℝ] _) →
      Eᵤ = P.ker.map ((tangentSpaceCastModel 𝓘(ℝ, E) c).symm : E →ₗ[ℝ] _) →
      ∀ η : ℝ≥0, 0 < η → ∃ r₁ > 0, ∀ t ∈ Icc (-1 : ℝ) 1,
        ∃ (Sₜ : Eₛ ≃L[ℝ] Eₛ) (Tₜ : Eᵤ ≃L[ℝ] Eᵤ),
          (∀ x : Eₛ, (Sₜ x : TangentSpace 𝓘(ℝ, E) c) = (tangentSpaceCastModel 𝓘(ℝ, E) c).symm
            (exp (t • A) (tangentSpaceCastModel 𝓘(ℝ, E) c x))) ∧
          (∀ x : Eₛ, (Sₜ.symm x : TangentSpace 𝓘(ℝ, E) c) = (tangentSpaceCastModel 𝓘(ℝ, E) c).symm
            (exp (-(t • A)) (tangentSpaceCastModel 𝓘(ℝ, E) c x))) ∧
          (∀ y : Eᵤ, (Tₜ y : TangentSpace 𝓘(ℝ, E) c) = (tangentSpaceCastModel 𝓘(ℝ, E) c).symm
            (exp (t • A) (tangentSpaceCastModel 𝓘(ℝ, E) c y))) ∧
          (∀ y : Eᵤ, (Tₜ.symm y : TangentSpace 𝓘(ℝ, E) c) = (tangentSpaceCastModel 𝓘(ℝ, E) c).symm
            (exp (-(t • A)) (tangentSpaceCastModel 𝓘(ℝ, E) c y))) ∧
          ∀ r ≤ r₁, ∀ F : Eₛ × Eᵤ → Eₛ × Eᵤ,
            (∀ p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
              ((F p).1 : TangentSpace 𝓘(ℝ, E) c) + (F p).2 =
                (tangentSpaceCastModel 𝓘(ℝ, E) c).symm ((q ∘ negGradientFlow g hf t ∘ q.symm)
                  (tangentSpaceCastModel 𝓘(ℝ, E) c ((p.1 : TangentSpace 𝓘(ℝ, E) c) + p.2)))) →
            ApproximatesLinearOn F
              ((Sₜ : Eₛ →L[ℝ] Eₛ).prodMap (Tₜ : Eᵤ →L[ℝ] Eᵤ))
              (closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) (η * Real.toNNReal |t|) := by
  intro Eₛ Eᵤ hEₛ hEᵤ η hη
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  -- The tangent space `V` at `c` is `E` with the norm of `g` at `c`.
  let V := TangentSpace 𝓘(ℝ, E) c
  let κ : V ≃L[ℝ] E := tangentSpaceCastModel 𝓘(ℝ, E) c
  replace hEₛ := coe_eq_range_of_eq_map hEₛ
  replace hEᵤ := coe_eq_setOf_eq_zero_of_eq_map hEᵤ
  -- The splitting of `V` into `Eₛ` and `Eᵤ`, read in `E`.
  have hE : IsCompl Eₛ Eᵤ := ContinuousLinearMap.IsIdempotentElem.isCompl_of_coe_eq hP hEₛ hEᵤ
  set j : (Eₛ × Eᵤ) ≃L[ℝ] E :=
    (Submodule.prodEquivOfIsCompl Eₛ Eᵤ hE).toContinuousLinearEquiv.trans κ
  have hj (p : Eₛ × Eᵤ) : j p = κ ((p.1 : V) + (p.2 : V)) := by
    rw [ContinuousLinearEquiv.trans_apply, LinearEquiv.coe_toContinuousLinearEquiv',
      Submodule.coe_prodEquivOfIsCompl']
  -- The radius: the derivative bound of the time maps, with the constants of `j`.
  set C : ℝ≥0 := ‖(j.symm : E →L[ℝ] Eₛ × Eᵤ)‖₊ * ‖(j : Eₛ × Eᵤ →L[ℝ] E)‖₊ + 1
  have hC0 : 0 < C := by positivity
  obtain ⟨rd, hrd, hd⟩ := exists_norm_fderiv_comp_negGradientFlow_comp_symm_sub_exp_smul_le g hf
    hc hA hq hcq hqd (η := η / C) (NNReal.coe_pos.2 (div_pos hη hC0))
  set a := ‖(j : Eₛ × Eᵤ →L[ℝ] E)‖
  have ha0 : 0 ≤ a := by positivity
  refine ⟨rd / (a + 1), by positivity, fun t ht ↦ ?_⟩
  -- The restrictions of `exp (t • A)`, read on the subspaces `Eₛ` and `Eᵤ` of `V`, which is `E`.
  obtain ⟨Sₜ, Tₜ, hS, hSs, hT, hTs⟩ : ∃ (Sₜ : Eₛ ≃L[ℝ] Eₛ) (Tₜ : Eᵤ ≃L[ℝ] Eᵤ),
      (∀ x : Eₛ, (Sₜ x : V) = exp (t • A) (x : V)) ∧
      (∀ x : Eₛ, (Sₜ.symm x : V) = exp (-(t • A)) (x : V)) ∧
      (∀ y : Eᵤ, (Tₜ y : V) = exp (t • A) (y : V)) ∧
      (∀ y : Eᵤ, (Tₜ.symm y : V) = exp (-(t • A)) (y : V)) :=
    ContinuousLinearMap.exists_continuousLinearEquiv_coe_apply_eq_exp_smul hP hAP hEₛ hEᵤ t
  -- Read through `κ`, which sends each vector to itself.
  have hκ (B : E →L[ℝ] E) (v : V) : B v = κ.symm (B (κ v)) := by
    rw [tangentSpaceCastModel_symm_apply, tangentSpaceCastModel_apply]
  replace hS (x : Eₛ) : (Sₜ x : V) = κ.symm (exp (t • A) (κ x)) := (hS x).trans (hκ _ _)
  replace hT (y : Eᵤ) : (Tₜ y : V) = κ.symm (exp (t • A) (κ y)) := (hT y).trans (hκ _ _)
  refine ⟨Sₜ, Tₜ, hS, fun x ↦ (hSs x).trans (hκ _ _), hT, fun y ↦ (hTs y).trans (hκ _ _),
    fun r hr F hF ↦ ?_⟩
  have hball : ∀ p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      j p ∈ closedBall (q c) rd := fun p hp ↦ by
    have hp' : ‖p‖ ≤ r :=
      norm_prod_le_iff.2 ⟨mem_closedBall_zero_iff.1 hp.1, mem_closedBall_zero_iff.1 hp.2⟩
    rw [hqc, mem_closedBall_zero_iff]
    calc ‖j p‖ ≤ a * ‖p‖ := (j : Eₛ × Eᵤ →L[ℝ] E).le_opNorm p
      _ ≤ (a + 1) * r := by nlinarith [norm_nonneg p]
      _ ≤ (a + 1) * (rd / (a + 1)) := mul_le_mul_of_nonneg_left hr (by positivity)
      _ = rd := mul_div_cancel₀ _ (by positivity)
  -- Read through `j`, the time-`t` map approximates the restrictions of `exp (t • A)`.
  refine ApproximatesLinearOn.mono_num ?_ (((convex_closedBall (0 : Eₛ) r).prod
    (convex_closedBall (0 : Eᵤ) r)).approximatesLinearOn_prodMap_of_nnnorm_fderiv_sub_le j
      (L := exp (t • A)) (G := q ∘ negGradientFlow g hf t ∘ q.symm)
      (δ := η / C * Real.toNNReal |t|)
      (fun x ↦ by
        simp only [hj, ContinuousLinearEquiv.coe_coe, ZeroMemClass.coe_zero, add_zero, hS,
          ContinuousLinearEquiv.apply_symm_apply])
      (fun y ↦ by
        simp only [hj, ContinuousLinearEquiv.coe_coe, ZeroMemClass.coe_zero, zero_add, hT,
          ContinuousLinearEquiv.apply_symm_apply])
      (fun p hp ↦ by
        refine ⟨(hd t ht _ (hball p hp)).1, ?_⟩
        rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_mul, Real.coe_toNNReal _ (abs_nonneg t)]
        exact (hd t ht _ (hball p hp)).2)
      (fun p hp ↦ by rw [hj, hF p hp, ContinuousLinearEquiv.apply_symm_apply, hj]))
  calc _ = ‖(j.symm : E →L[ℝ] Eₛ × Eᵤ)‖₊ * ‖(j : Eₛ × Eᵤ →L[ℝ] E)‖₊ * (η / C) *
        Real.toNNReal |t| := by
        ring
    _ ≤ C * (η / C) * Real.toNNReal |t| := by
        gcongr
        exact le_self_add
    _ = η * Real.toNNReal |t| := by rw [mul_div_cancel₀ _ hC0.ne']

/-- **The time-`s` maps of the negative gradient flow satisfy the box estimates of the
continuous-time λ-lemma.** Let `c` be a nondegenerate critical point of positive Morse index of
a `C²` function `f`, `A` the chart derivative of `-∇f` at `c` for the metric `g`, `P` a
projection commuting with `A` that gives an exponential dichotomy of `A` with rate `α > 0`, and
`q` a chart of the maximal `C²` atlas with `c` in its source, `q c = 0`, and derivative at `c`,
read in the extended chart at `c`, the identity. Let `ι = (tangentSpaceCastModel 𝓘(ℝ, E) c).symm`
read a vector of `E` in the tangent space at `c`, which has the norm of the metric at `c`, and
let `Eₛ` and `Eᵤ` be the images under `ι` of the range and the kernel of `P`.

Then for every slope bound `S > 0` there is `r₁ > 0` such that for every `r ≤ r₁` and every
`Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ` whose time-`s` maps, `0 < s ≤ 1`, agree on the box of radius `r` with
the time-`s` map `ι ∘ q ∘ φ s ∘ q.symm ∘ ι⁻¹` read through `(x, y) ↦ x + y` and keep both axes
of the box, `Φ` satisfies `SymplecticGeometry.FlowBoxEstimates` on the box of radius `r` with slope
bound `S`, the condition on the time-`s` maps of
`SymplecticGeometry.exists_forall_flow_lipschitzOnWith`. The map `Φ` of
`SymplecticGeometry.exists_semiflow_prod_comp_negGradientFlow_comp_symm` satisfies these
hypotheses on every small enough box. -/
theorem exists_boxEstimates_comp_negGradientFlow_comp_symm
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c : M}
    (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c) {A P : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) c)
    (hP : IsIdempotentElem P) (hAP : Commute A P) {K α : ℝ} (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    {q : OpenPartialHomeomorph M E} (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M)
    (hcq : c ∈ q.source) (hqc : q c = 0)
    (hqd : HasFDerivAt (q ∘ (extChartAt 𝓘(ℝ, E) c).symm) (ContinuousLinearMap.id ℝ E)
      (extChartAt 𝓘(ℝ, E) c c))
    (hind : 0 < manifoldMorseIndex 𝓘(ℝ, E) f c) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ (Eₛ Eᵤ : Submodule ℝ (TangentSpace 𝓘(ℝ, E) c)),
      Eₛ = P.range.map ((tangentSpaceCastModel 𝓘(ℝ, E) c).symm : E →ₗ[ℝ] _) →
      Eᵤ = P.ker.map ((tangentSpaceCastModel 𝓘(ℝ, E) c).symm : E →ₗ[ℝ] _) →
      ∀ S : ℝ≥0, 0 < S → ∃ r₁ > 0, ∀ r ≤ r₁, ∀ Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ,
        (∀ s ∈ Ioc (0 : ℝ) 1, ∀ p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
          ((Φ s p).1 : TangentSpace 𝓘(ℝ, E) c) + (Φ s p).2 =
            (tangentSpaceCastModel 𝓘(ℝ, E) c).symm ((q ∘ negGradientFlow g hf s ∘ q.symm)
              (tangentSpaceCastModel 𝓘(ℝ, E) c ((p.1 : TangentSpace 𝓘(ℝ, E) c) + p.2)))) →
        (∀ s ∈ Ioc (0 : ℝ) 1, ∀ y ∈ closedBall (0 : Eᵤ) r, (Φ s (0, y)).1 = 0) →
        (∀ s ∈ Ioc (0 : ℝ) 1, ∀ x ∈ closedBall (0 : Eₛ) r, (Φ s (x, 0)).2 = 0) →
        FlowBoxEstimates Φ r S := by
  intro Eₛ Eᵤ hEₛ hEᵤ S hS
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨η₀, hη₀, hbox⟩ := exists_boxEstimates_of_approximatesLinearOn_prodMap
    (Eₛ := Eₛ) (Eᵤ := Eᵤ) hα hS
  obtain ⟨r₁, hr₁, happ⟩ := exists_approximatesLinearOn_prodMap_comp_negGradientFlow_comp_symm g
    hf hc.mem_criticalPoints hA hP hAP hq hcq hqc hqd Eₛ Eᵤ hEₛ hEᵤ η₀ hη₀
  replace hEₛ := coe_eq_range_of_eq_map hEₛ
  replace hEᵤ := coe_eq_setOf_eq_zero_of_eq_map hEᵤ
  have : Nontrivial Eᵤ := Submodule.nontrivial_iff_ne_bot.2
    (hc.ne_bot_of_coe_eq_ker_of_neg_mgradient g hA hP hAP hα hs hu hind hEᵤ)
  refine ⟨r₁, hr₁, fun r hr Φ hΦ hΦs hΦu ↦ ⟨fun s hs₁ ↦ ?_⟩⟩
  obtain ⟨Sₜ, Tₜ, hSₜ, -, -, hTₜ, happ'⟩ := happ s ⟨by linarith [hs₁.1], hs₁.2⟩
  -- `exp (s • A)` contracts `Eₛ`, and `exp (-(s • A))` contracts `Eᵤ`.
  have hL := hc.norm_le_of_coe_apply_eq_exp_smul_neg_mgradient g hA hP hs hs₁.1.le hEₛ
    (L := (Sₜ : Eₛ →L[ℝ] Eₛ)) fun x ↦ by
      rw [ContinuousLinearEquiv.coe_coe, hSₜ, tangentSpaceCastModel_symm_apply,
        tangentSpaceCastModel_apply]
  have hB := Tₜ.inv_le_nnNorm_symm_inv
    (hc.norm_le_of_coe_apply_eq_exp_neg_smul_neg_mgradient g hA hP hu hs₁.1.le hEᵤ
      (L := (Tₜ.symm : Eᵤ →L[ℝ] Eᵤ)) fun y ↦ by
        rw [ContinuousLinearEquiv.coe_coe, hTₜ, tangentSpaceCastModel_symm_apply,
          tangentSpaceCastModel_apply])
  rw [← Real.exp_neg, neg_neg] at hB
  have hF := happ' r hr (Φ s) (hΦ s hs₁)
  rw [abs_of_pos hs₁.1] at hF
  obtain ⟨k', m', ε', h₁, h₂, h₃, h₄, h₅⟩ :=
    hbox η₀ le_rfl s hs₁ r (Φ s) Sₜ Tₜ hL hB hF (hΦs s hs₁) (hΦu s hs₁)
  exact ⟨k', m', ε', Tₜ, h₁, h₂, h₃, h₄, h₅⟩

/-- **The time-`(-s)` maps of the negative gradient flow satisfy the box estimates of the
reversed continuous-time λ-lemma.** Let `c` be a nondegenerate critical point of `f` whose Morse
index is less than the dimension, and `A`, `P`, `α`, `q`, `ι`, `Eₛ` and `Eᵤ` as in
`SymplecticGeometry.exists_boxEstimates_comp_negGradientFlow_comp_symm`.

Then for every slope bound `S > 0` there is `r₁ > 0` such that for every `r ≤ r₁` and every
`Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ` whose time-`(-s)` maps, `0 < s ≤ 1`, agree on the box of radius `r`
with the time-`(-s)` map `ι ∘ q ∘ φ (-s) ∘ q.symm ∘ ι⁻¹` read through `(x, y) ↦ x + y` and keep
both axes of the box, the reversed and swapped maps `t ↦ Prod.swap ∘ Φ (-t) ∘ Prod.swap` of
`Eᵤ × Eₛ` satisfy `SymplecticGeometry.FlowBoxEstimates` on the box of radius `r` with slope
bound `S`, the condition on the time-`s` maps of
`SymplecticGeometry.exists_forall_flow_neg_lipschitzOnWith`. The roles of the factors are
exchanged: `Eₛ` is the expanded factor of the reversed flow. -/
theorem exists_boxEstimates_comp_negGradientFlow_neg_comp_symm
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c : M}
    (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c) {A P : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) c)
    (hP : IsIdempotentElem P) (hAP : Commute A P) {K α : ℝ} (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    {q : OpenPartialHomeomorph M E} (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M)
    (hcq : c ∈ q.source) (hqc : q c = 0)
    (hqd : HasFDerivAt (q ∘ (extChartAt 𝓘(ℝ, E) c).symm) (ContinuousLinearMap.id ℝ E)
      (extChartAt 𝓘(ℝ, E) c c))
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f c < Module.finrank ℝ E) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ (Eₛ Eᵤ : Submodule ℝ (TangentSpace 𝓘(ℝ, E) c)),
      Eₛ = P.range.map ((tangentSpaceCastModel 𝓘(ℝ, E) c).symm : E →ₗ[ℝ] _) →
      Eᵤ = P.ker.map ((tangentSpaceCastModel 𝓘(ℝ, E) c).symm : E →ₗ[ℝ] _) →
      ∀ S : ℝ≥0, 0 < S → ∃ r₁ > 0, ∀ r ≤ r₁, ∀ Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ,
        (∀ s ∈ Ioc (0 : ℝ) 1, ∀ p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
          ((Φ (-s) p).1 : TangentSpace 𝓘(ℝ, E) c) + (Φ (-s) p).2 =
            (tangentSpaceCastModel 𝓘(ℝ, E) c).symm ((q ∘ negGradientFlow g hf (-s) ∘ q.symm)
              (tangentSpaceCastModel 𝓘(ℝ, E) c ((p.1 : TangentSpace 𝓘(ℝ, E) c) + p.2)))) →
        (∀ s ∈ Ioc (0 : ℝ) 1, ∀ y ∈ closedBall (0 : Eᵤ) r, (Φ (-s) (0, y)).1 = 0) →
        (∀ s ∈ Ioc (0 : ℝ) 1, ∀ x ∈ closedBall (0 : Eₛ) r, (Φ (-s) (x, 0)).2 = 0) →
        FlowBoxEstimates (fun t (p : Eᵤ × Eₛ) ↦ (Φ (-t) p.swap).swap) r S := by
  intro Eₛ Eᵤ hEₛ hEᵤ S hS
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨η₀, hη₀, hbox⟩ := exists_boxEstimates_of_approximatesLinearOn_prodMap
    (Eₛ := Eᵤ) (Eᵤ := Eₛ) hα hS
  obtain ⟨r₁, hr₁, happ⟩ := exists_approximatesLinearOn_prodMap_comp_negGradientFlow_comp_symm g
    hf hc.mem_criticalPoints hA hP hAP hq hcq hqc hqd Eₛ Eᵤ hEₛ hEᵤ η₀ hη₀
  replace hEₛ := coe_eq_range_of_eq_map hEₛ
  replace hEᵤ := coe_eq_setOf_eq_zero_of_eq_map hEᵤ
  have : Nontrivial Eₛ := Submodule.nontrivial_iff_ne_bot.2
    (hc.ne_bot_of_coe_eq_range_of_neg_mgradient g hA hP hAP hα hs hu hind hEₛ)
  refine ⟨r₁, hr₁, fun r hr Φ hΦ hΦs hΦu ↦ ⟨fun s hs₁ ↦ ?_⟩⟩
  obtain ⟨Sₜ, Tₜ, -, hSₜ, hTₜ, -, happ'⟩ := happ (-s) ⟨by linarith [hs₁.2], by linarith [hs₁.1]⟩
  -- `exp (-(s • A))` contracts `Eᵤ`, and `exp (s • A)` contracts `Eₛ`.
  have hL := hc.norm_le_of_coe_apply_eq_exp_neg_smul_neg_mgradient g hA hP hu hs₁.1.le hEᵤ
    (L := (Tₜ : Eᵤ →L[ℝ] Eᵤ)) fun y ↦ by
      rw [ContinuousLinearEquiv.coe_coe, hTₜ, tangentSpaceCastModel_symm_apply,
        tangentSpaceCastModel_apply, neg_smul]
  have hB := Sₜ.inv_le_nnNorm_symm_inv
    (hc.norm_le_of_coe_apply_eq_exp_smul_neg_mgradient g hA hP hs hs₁.1.le hEₛ
      (L := (Sₜ.symm : Eₛ →L[ℝ] Eₛ)) fun x ↦ by
        rw [ContinuousLinearEquiv.coe_coe, hSₜ, tangentSpaceCastModel_symm_apply,
          tangentSpaceCastModel_apply, neg_smul, neg_neg])
  rw [← Real.exp_neg, neg_neg] at hB
  -- The conjugate by `Prod.swap` approximates `Tₜ × Sₜ`.
  have hF := happ' r hr (Φ (-s)) (hΦ s hs₁)
  rw [abs_neg, abs_of_pos hs₁.1] at hF
  have hsw (z : Eₛ × Eᵤ) : ‖z.swap‖ = ‖z‖ := by simp [Prod.norm_def, max_comm]
  have hF' : ApproximatesLinearOn (fun p : Eᵤ × Eₛ ↦ (Φ (-s) p.swap).swap)
      ((Tₜ : Eᵤ →L[ℝ] Eᵤ).prodMap (Sₜ : Eₛ →L[ℝ] Eₛ))
      (closedBall (0 : Eᵤ) r ×ˢ closedBall (0 : Eₛ) r) (η₀ * s.toNNReal) := fun x hx y hy ↦ by
    have := hF x.swap ⟨hx.2, hx.1⟩ y.swap ⟨hy.2, hy.1⟩
    rw [← hsw, ← hsw (x.swap - y.swap)] at this
    exact this
  obtain ⟨k', m', ε', h₁, h₂, h₃, h₄, h₅⟩ := hbox η₀ le_rfl s hs₁ r _ Tₜ Sₜ hL hB hF'
    (fun y hy ↦ hΦu s hs₁ y hy) (fun x hx ↦ hΦs s hs₁ x hx)
  exact ⟨k', m', ε', Sₜ, h₁, h₂, h₃, h₄, h₅⟩

end SymplecticGeometry

end
