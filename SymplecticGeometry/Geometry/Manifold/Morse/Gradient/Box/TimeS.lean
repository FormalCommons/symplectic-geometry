/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.TimeMap
public import SymplecticGeometry.Dynamics.LambdaLemma.GraphTransform
public import TauCeti.Geometry.Manifold.Morse.Index
import SymplecticGeometry.Dynamics.LambdaLemma.Box
import TauCeti.Analysis.Normed.Operator.Exponential
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
import Mathlib.Topology.Algebra.Module.Equiv.Submodule
import SymplecticGeometry.Dynamics.LambdaLemma.Splitting
import SymplecticGeometry.Analysis.Normed.Operator.NormedSpace
import SymplecticGeometry.Geometry.Manifold.IsManifold.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.Linearization

/-!
# The box estimates of the time-`s` maps of the negative gradient flow

Let `c` be a nondegenerate critical point of a `C²` function `f` on a compact manifold with a
Riemannian metric `g`, `A` the chart derivative of `-∇f` at `c`, `P` a projection commuting with
`A` that gives an exponential dichotomy of `A`, and `q` a chart of the maximal `C²` atlas at `c`
with `q c = 0` whose derivative at `c` is the identity, such as the box chart of
`SymplecticGeometry.exists_mem_maximalAtlas_negGradientFlow_mem_iff`. Let `Eₛ` and `Eᵤ` be the
range and the kernel of `P`, in the tangent space at `c` with the norm of the metric at `c`.

This file shows that the time-`s` maps of the negative gradient flow, read on `Eₛ × Eᵤ` as by
`SymplecticGeometry.exists_semiflow_prod_comp_negGradientFlow_comp_symm`, satisfy on every small
box the hypotheses `hΦs` on the time-`s` maps, `0 < s ≤ 1`, of the continuous-time λ-lemmas
`SymplecticGeometry.exists_forall_flow_lipschitzOnWith` and
`SymplecticGeometry.exists_forall_flow_neg_lipschitzOnWith`.

The derivative of the time-`t` map is within `η * |t|` of `exp (t • A)` near `0`, uniformly in
`|t| ≤ 1` (`SymplecticGeometry.exists_norm_fderiv_comp_negGradientFlow_comp_symm_sub_exp_smul_le`).
Read on `Eₛ × Eᵤ`, this makes the time-`t` map approximate the product of the restrictions of
`exp (t • A)` to `Eₛ` and `Eᵤ` on every small box, with error a fixed multiple of `η * |t|`
(`Convex.approximatesLinearOn_prodMap_of_nnnorm_fderiv_sub_le`). The restrictions are those of
Tau Ceti's `ContinuousLinearMap.expEquiv`, by `ContinuousLinearEquiv.ofSubmodules`. For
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

* `SymplecticGeometry.exists_continuousLinearEquiv_coe_apply_eq_exp_smul`: the restrictions of
  `exp (t • A)` to `Eₛ` and `Eᵤ`, as continuous linear automorphisms.
* `SymplecticGeometry.exists_approximatesLinearOn_prodMap_comp_negGradientFlow_comp_symm`: on
  every small box, the time-`t` map, `|t| ≤ 1`, read on `Eₛ × Eᵤ`, approximates the product of the
  restrictions of `exp (t • A)` with error `η * |t|`.
* `SymplecticGeometry.exists_boxEstimates_comp_negGradientFlow_comp_symm`: the time-`s` maps,
  `0 < s ≤ 1`, satisfy the hypothesis `hΦs` of `exists_forall_flow_lipschitzOnWith` on every
  small box.
* `SymplecticGeometry.exists_boxEstimates_comp_negGradientFlow_neg_comp_symm`: the time-`(-s)`
  maps satisfy the hypothesis `hΦs` of `exists_forall_flow_neg_lipschitzOnWith` on every small
  box.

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

/-- **The restrictions of `exp (t • A)` to the range and the kernel of a commuting idempotent.**
Let `A` and `P` be commuting operators of `E`, with `P` idempotent, and `Eₛ` and `Eᵤ` subspaces of
the tangent space at `c` whose underlying sets are the range and the zeros of `P`. Then for every
`t`, `exp (t • A)` restricts to continuous linear automorphisms `Sₜ` of `Eₛ` and `Tₜ` of `Eᵤ`,
whose inverses are the restrictions of `exp (-(t • A))`. -/
theorem exists_continuousLinearEquiv_coe_apply_eq_exp_smul (c : M) {A P : E →L[ℝ] E}
    (hP : IsIdempotentElem P) (hAP : Commute A P) :
    ∀ (Eₛ Eᵤ : Submodule ℝ (TangentSpace 𝓘(ℝ, E) c)),
      (Eₛ : Set (TangentSpace 𝓘(ℝ, E) c)) = range P →
      (Eᵤ : Set (TangentSpace 𝓘(ℝ, E) c)) = {v | P v = 0} → ∀ t : ℝ,
        ∃ (Sₜ : Eₛ ≃L[ℝ] Eₛ) (Tₜ : Eᵤ ≃L[ℝ] Eᵤ),
          (∀ x : Eₛ, (Sₜ x : TangentSpace 𝓘(ℝ, E) c) =
            exp (t • A) (x : TangentSpace 𝓘(ℝ, E) c)) ∧
          (∀ x : Eₛ, (Sₜ.symm x : TangentSpace 𝓘(ℝ, E) c) =
            exp (-(t • A)) (x : TangentSpace 𝓘(ℝ, E) c)) ∧
          (∀ y : Eᵤ, (Tₜ y : TangentSpace 𝓘(ℝ, E) c) =
            exp (t • A) (y : TangentSpace 𝓘(ℝ, E) c)) ∧
          (∀ y : Eᵤ, (Tₜ.symm y : TangentSpace 𝓘(ℝ, E) c) =
            exp (-(t • A)) (y : TangentSpace 𝓘(ℝ, E) c)) := by
  intro Eₛ Eᵤ hEₛ hEᵤ t
  -- The tangent space `V` at `c` is `E`.
  let V := TangentSpace 𝓘(ℝ, E) c
  let κ : V ≃L[ℝ] E := tangentSpaceCastModel 𝓘(ℝ, E) c
  have hκ (v : V) : κ v = v := tangentSpaceCastModel_apply c v
  have hκs (v : E) : κ.symm v = v := tangentSpaceCastModel_symm_apply c v
  -- `exp (t • A)` on `V`, from Tau Ceti's `expEquiv`.
  let e : V ≃L[ℝ] V := (κ.trans (t • A).expEquiv).trans κ.symm
  have he (v : V) : e v = exp (t • A) v := by
    rw [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearMap.expEquiv_apply, hκs, hκ]
  have hes (v : V) : e.symm v = exp (-(t • A)) v := by
    rw [ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.symm_trans_apply,
      ContinuousLinearEquiv.symm_symm, ContinuousLinearMap.expEquiv_symm_apply, hκs, hκ]
  -- It keeps `Eₛ` and `Eᵤ`, since `exp (t • A)` commutes with `P`.
  have hmap : Eₛ.map (e : V →ₗ[ℝ] V) = Eₛ ∧ Eᵤ.map (e : V →ₗ[ℝ] V) = Eᵤ := by
    have h₁ : Eₛ = (P : E →ₗ[ℝ] E).range :=
      SetLike.coe_injective (hEₛ.trans (LinearMap.coe_range _).symm)
    have h₂ : Eᵤ = (P : E →ₗ[ℝ] E).ker := SetLike.coe_injective hEᵤ
    have hel : (e : V →ₗ[ℝ] V) = ((exp (t • A) : E →L[ℝ] E) : E →ₗ[ℝ] E) := LinearMap.ext he
    rw [h₁, h₂, hel]
    let : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _
    exact (ContinuousLinearMap.IsIdempotentElem.commute_iff_of_isUnit
      (isUnit_exp (t • A)) hP).1 ((hAP.smul_left t).exp_left).symm
  refine ⟨e.ofSubmodules Eₛ Eₛ hmap.1, e.ofSubmodules Eᵤ Eᵤ hmap.2, fun x ↦ ?_, fun x ↦ ?_,
    fun y ↦ ?_, fun y ↦ ?_⟩
  · rw [ContinuousLinearEquiv.ofSubmodules_apply, he]
  · rw [ContinuousLinearEquiv.ofSubmodules_symm_apply, hes]
  · rw [ContinuousLinearEquiv.ofSubmodules_apply, he]
  · rw [ContinuousLinearEquiv.ofSubmodules_symm_apply, hes]

variable [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ}

/-- The derivative bound of
`SymplecticGeometry.exists_norm_fderiv_comp_negGradientFlow_comp_symm_sub_exp_smul_le`, read on
the tangent space at `c` with the norm of the metric at `c`: the time-`t` map, conjugated by the
identification `κ` of the tangent space with `E`, is differentiable at every `z` with `κ z` in a
small ball around `q c`, with derivative within `‖κ⁻¹‖₊ ‖κ‖₊ η |t|` of the conjugate of
`exp (t • A)`, for every `t ∈ [-1, 1]`. A step of the proof of
`exists_approximatesLinearOn_prodMap_comp_negGradientFlow_comp_symm`. -/
private theorem exists_nnnorm_fderiv_conj_negGradientFlow_sub_le
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c : M} (hc : c ∈ criticalPoints 𝓘(ℝ, E) f)
    {A : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) c)
    {q : OpenPartialHomeomorph M E} (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M)
    (hcq : c ∈ q.source)
    (hqd : HasFDerivAt (q ∘ (extChartAt 𝓘(ℝ, E) c).symm) (ContinuousLinearMap.id ℝ E)
      (extChartAt 𝓘(ℝ, E) c c))
    {η : ℝ≥0} (hη : 0 < η) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∃ rd > 0, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ z : TangentSpace 𝓘(ℝ, E) c,
      tangentSpaceCastModel 𝓘(ℝ, E) c z ∈ closedBall (q c) rd →
      DifferentiableAt ℝ (fun z ↦ (tangentSpaceCastModel 𝓘(ℝ, E) c).symm
        ((q ∘ negGradientFlow g hf t ∘ q.symm) (tangentSpaceCastModel 𝓘(ℝ, E) c z))) z ∧
      ‖fderiv ℝ (fun z ↦ (tangentSpaceCastModel 𝓘(ℝ, E) c).symm
          ((q ∘ negGradientFlow g hf t ∘ q.symm) (tangentSpaceCastModel 𝓘(ℝ, E) c z))) z -
        ((tangentSpaceCastModel 𝓘(ℝ, E) c).symm : E →L[ℝ] TangentSpace 𝓘(ℝ, E) c).comp
          ((exp (t • A)).comp
            (tangentSpaceCastModel 𝓘(ℝ, E) c : TangentSpace 𝓘(ℝ, E) c →L[ℝ] E))‖₊ ≤
        ‖((tangentSpaceCastModel 𝓘(ℝ, E) c).symm : E →L[ℝ] TangentSpace 𝓘(ℝ, E) c)‖₊ *
          ‖(tangentSpaceCastModel 𝓘(ℝ, E) c : TangentSpace 𝓘(ℝ, E) c →L[ℝ] E)‖₊ *
          (η * Real.toNNReal |t|) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  let V := TangentSpace 𝓘(ℝ, E) c
  let κ : V ≃L[ℝ] E := tangentSpaceCastModel 𝓘(ℝ, E) c
  obtain ⟨rd, hrd, hd⟩ := exists_norm_fderiv_comp_negGradientFlow_comp_symm_sub_exp_smul_le g hf
    hc hA hq hcq hqd (η := η) (NNReal.coe_pos.2 hη)
  refine ⟨rd, hrd, fun t ht z hz ↦ ?_⟩
  set G₀ := q ∘ negGradientFlow g hf t ∘ q.symm
  obtain ⟨hdiff, hnorm⟩ := hd t ht _ hz
  have hder : HasFDerivAt (fun z ↦ κ.symm (G₀ (κ z)))
      ((κ.symm : E →L[ℝ] V).comp ((fderiv ℝ G₀ (κ z)).comp (κ : V →L[ℝ] E))) z :=
    κ.symm.hasFDerivAt.comp z (hdiff.hasFDerivAt.comp z κ.hasFDerivAt)
  refine ⟨hder.differentiableAt, ?_⟩
  rw [hder.fderiv, ← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp]
  calc _ ≤ ‖(κ.symm : E →L[ℝ] V)‖₊ * (‖fderiv ℝ G₀ (κ z) - exp (t • A)‖₊ * ‖(κ : V →L[ℝ] E)‖₊) :=
        (ContinuousLinearMap.opNNNorm_comp_le _ _).trans
          (mul_le_mul_right (ContinuousLinearMap.opNNNorm_comp_le _ _) _)
    _ ≤ ‖(κ.symm : E →L[ℝ] V)‖₊ * (η * Real.toNNReal |t| * ‖(κ : V →L[ℝ] E)‖₊) := by
        gcongr
        rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_mul, Real.coe_toNNReal _ (abs_nonneg t)]
        exact hnorm
    _ = _ := by ring

/-- **The time maps of the negative gradient flow approximate their linear part on small boxes.**
Let `c` be a critical point of a `C²` function `f`, `A` the chart derivative of `-∇f` at `c` for
the metric `g`, `P` an idempotent commuting with `A`, and `q` a chart of the maximal `C²` atlas
with `c` in its source, `q c = 0`, and derivative at `c`, read in the extended chart at `c`, the
identity. Let `Eₛ` and `Eᵤ` be the range and the kernel of `P`, as subspaces of the tangent space
at `c` with the norm of the metric at `c`.

Then for every `η > 0` there is `r₁ > 0` such that for every `t ∈ [-1, 1]`, with `Sₜ` and `Tₜ`
the restrictions of `exp (t • A)` to `Eₛ` and `Eᵤ` (with inverses the restrictions of
`exp (-(t • A))`), every map `F` of `Eₛ × Eᵤ` that agrees on the box of radius `r ≤ r₁` with the
time-`t` map `q ∘ φ t ∘ q.symm` read through `(x, y) ↦ x + y` approximates `Sₜ × Tₜ` there with
constant `η * |t|`. -/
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
      (Eₛ : Set (TangentSpace 𝓘(ℝ, E) c)) = range P →
      (Eᵤ : Set (TangentSpace 𝓘(ℝ, E) c)) = {v | P v = 0} →
      ∀ η : ℝ≥0, 0 < η → ∃ r₁ > 0, ∀ t ∈ Icc (-1 : ℝ) 1,
        ∃ (Sₜ : Eₛ ≃L[ℝ] Eₛ) (Tₜ : Eᵤ ≃L[ℝ] Eᵤ),
          (∀ x : Eₛ, (Sₜ x : TangentSpace 𝓘(ℝ, E) c) =
            exp (t • A) (x : TangentSpace 𝓘(ℝ, E) c)) ∧
          (∀ x : Eₛ, (Sₜ.symm x : TangentSpace 𝓘(ℝ, E) c) =
            exp (-(t • A)) (x : TangentSpace 𝓘(ℝ, E) c)) ∧
          (∀ y : Eᵤ, (Tₜ y : TangentSpace 𝓘(ℝ, E) c) =
            exp (t • A) (y : TangentSpace 𝓘(ℝ, E) c)) ∧
          (∀ y : Eᵤ, (Tₜ.symm y : TangentSpace 𝓘(ℝ, E) c) =
            exp (-(t • A)) (y : TangentSpace 𝓘(ℝ, E) c)) ∧
          ∀ r ≤ r₁, ∀ F : Eₛ × Eᵤ → Eₛ × Eᵤ,
            (∀ p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
              ((F p).1 : TangentSpace 𝓘(ℝ, E) c) + (F p).2 =
                (q ∘ negGradientFlow g hf t ∘ q.symm)
                  ((p.1 : TangentSpace 𝓘(ℝ, E) c) + (p.2 : TangentSpace 𝓘(ℝ, E) c))) →
            ApproximatesLinearOn F
              ((Sₜ : Eₛ →L[ℝ] Eₛ).prodMap (Tₜ : Eᵤ →L[ℝ] Eᵤ))
              (closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) (η * Real.toNNReal |t|) := by
  intro Eₛ Eᵤ hEₛ hEᵤ η hη
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  -- The tangent space `V` at `c` is `E` with the norm of `g` at `c`.
  let V := TangentSpace 𝓘(ℝ, E) c
  let κ : V ≃L[ℝ] E := tangentSpaceCastModel 𝓘(ℝ, E) c
  have hκ (v : V) : κ v = v := tangentSpaceCastModel_apply c v
  have hκs (v : E) : κ.symm v = v := tangentSpaceCastModel_symm_apply c v
  -- The splitting of `V` into `Eₛ` and `Eᵤ`.
  have hE : IsCompl Eₛ Eᵤ := ContinuousLinearMap.IsIdempotentElem.isCompl_of_coe_eq hP hEₛ hEᵤ
  set j := (Submodule.prodEquivOfIsCompl Eₛ Eᵤ hE).toContinuousLinearEquiv
  have hj (p : Eₛ × Eᵤ) : j p = (p.1 : V) + p.2 := by
    rw [LinearEquiv.coe_toContinuousLinearEquiv', Submodule.coe_prodEquivOfIsCompl']
  -- The radius: the derivative bound of the time maps, with the constants of `κ` and `j`.
  set C : ℝ≥0 := ‖(j.symm : V →L[ℝ] Eₛ × Eᵤ)‖₊ * ‖(j : Eₛ × Eᵤ →L[ℝ] V)‖₊ *
    (‖(κ.symm : E →L[ℝ] V)‖₊ * ‖(κ : V →L[ℝ] E)‖₊) + 1
  have hC0 : 0 < C := by positivity
  obtain ⟨rd, hrd, hd⟩ := exists_nnnorm_fderiv_conj_negGradientFlow_sub_le g hf hc hA hq hcq hqd
    (div_pos hη hC0)
  set a := ‖(κ : V →L[ℝ] E)‖ * ‖(j : Eₛ × Eᵤ →L[ℝ] V)‖ with ha
  have ha0 : 0 ≤ a := by positivity
  refine ⟨rd / (a + 1), by positivity, fun t ht ↦ ?_⟩
  obtain ⟨Sₜ, Tₜ, hS, hSs, hT, hTs⟩ :=
    exists_continuousLinearEquiv_coe_apply_eq_exp_smul c hP hAP Eₛ Eᵤ hEₛ hEᵤ t
  refine ⟨Sₜ, Tₜ, hS, hSs, hT, hTs, fun r hr F hF ↦ ?_⟩
  set box := closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r
  have hball : ∀ p ∈ box, κ (j p) ∈ closedBall (q c) rd := fun p hp ↦ by
    have hp' : ‖p‖ ≤ r :=
      norm_prod_le_iff.2 ⟨mem_closedBall_zero_iff.1 hp.1, mem_closedBall_zero_iff.1 hp.2⟩
    have hr0 : 0 ≤ r := (norm_nonneg _).trans hp'
    rw [hqc, mem_closedBall_zero_iff]
    calc ‖κ (j p)‖ ≤ ‖(κ : V →L[ℝ] E)‖ * ‖j p‖ := (κ : V →L[ℝ] E).le_opNorm _
      _ ≤ ‖(κ : V →L[ℝ] E)‖ * (‖(j : Eₛ × Eᵤ →L[ℝ] V)‖ * ‖p‖) :=
          mul_le_mul_of_nonneg_left ((j : Eₛ × Eᵤ →L[ℝ] V).le_opNorm _)
            (norm_nonneg (κ : V →L[ℝ] E))
      _ ≤ (a + 1) * r := by rw [← mul_assoc, ← ha]; nlinarith
      _ ≤ (a + 1) * (rd / (a + 1)) := mul_le_mul_of_nonneg_left hr (by positivity)
      _ = rd := mul_div_cancel₀ _ (by positivity)
  -- Read on `Eₛ × Eᵤ`, the time-`t` map approximates the restrictions of `exp (t • A)`.
  have happ := ((convex_closedBall (0 : Eₛ) r).prod
    (convex_closedBall (0 : Eᵤ) r)).approximatesLinearOn_prodMap_of_nnnorm_fderiv_sub_le hE
      (L := (κ.symm : E →L[ℝ] V).comp ((exp (t • A)).comp (κ : V →L[ℝ] E)))
      (S := (Sₜ : Eₛ →L[ℝ] Eₛ)) (T := (Tₜ : Eᵤ →L[ℝ] Eᵤ))
      (G := fun z ↦ κ.symm ((q ∘ negGradientFlow g hf t ∘ q.symm) (κ z)))
      (fun x ↦ by
        rw [ContinuousLinearEquiv.coe_coe, hS, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.coe_coe, hκs, hκ])
      (fun y ↦ by
        rw [ContinuousLinearEquiv.coe_coe, hT, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.coe_coe, hκs, hκ])
      (fun p hp ↦ by rw [← hj]; exact hd t ht (j p) (hball p hp))
      (fun p hp ↦ by rw [hF p hp, hκs, hκ])
  refine happ.mono_num ?_
  calc _ = ‖(j.symm : V →L[ℝ] Eₛ × Eᵤ)‖₊ * ‖(j : Eₛ × Eᵤ →L[ℝ] V)‖₊ *
        (‖(κ.symm : E →L[ℝ] V)‖₊ * ‖(κ : V →L[ℝ] E)‖₊) * (η / C) * Real.toNNReal |t| := by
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
read in the extended chart at `c`, the identity. Let `Eₛ` and `Eᵤ` be the range and the kernel of
`P`, as subspaces of the tangent space at `c` with the norm of the metric at `c`.

Then for every slope bound `S > 0` there is `r₁ > 0` such that for every `r ≤ r₁` and every
`Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ` whose time-`s` maps, `0 < s ≤ 1`, agree on the box of radius `r` with
the time-`s` map `q ∘ φ s ∘ q.symm` read through `(x, y) ↦ x + y` and keep both axes of the
box, each such `Φ s` satisfies `SymplecticGeometry.BoxEstimates` with constants `k' ≤ 1 < m'`,
`ε'` and `B'` with `m' + ε' (1 + S) ≤ ‖B'⁻¹‖₊⁻¹` and `k' S + ε' ≤ m' S`: this is the hypothesis
`hΦs` of `SymplecticGeometry.exists_forall_flow_lipschitzOnWith`. The map `Φ` of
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
      (Eₛ : Set (TangentSpace 𝓘(ℝ, E) c)) = range P →
      (Eᵤ : Set (TangentSpace 𝓘(ℝ, E) c)) = {v | P v = 0} →
      ∀ S : ℝ≥0, 0 < S → ∃ r₁ > 0, ∀ r ≤ r₁, ∀ Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ,
        (∀ s ∈ Ioc (0 : ℝ) 1, ∀ p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
          ((Φ s p).1 : TangentSpace 𝓘(ℝ, E) c) + (Φ s p).2 =
            (q ∘ negGradientFlow g hf s ∘ q.symm)
              ((p.1 : TangentSpace 𝓘(ℝ, E) c) + (p.2 : TangentSpace 𝓘(ℝ, E) c))) →
        (∀ s ∈ Ioc (0 : ℝ) 1, ∀ y ∈ closedBall (0 : Eᵤ) r, (Φ s (0, y)).1 = 0) →
        (∀ s ∈ Ioc (0 : ℝ) 1, ∀ x ∈ closedBall (0 : Eₛ) r, (Φ s (x, 0)).2 = 0) →
        ∀ s ∈ Ioc (0 : ℝ) 1, ∃ (k' m' ε' : ℝ≥0) (B' : Eᵤ ≃L[ℝ] Eᵤ), k' ≤ 1 ∧ 1 < m' ∧
          m' + ε' * (1 + S) ≤ ‖(B'.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹ ∧ k' * S + ε' ≤ m' * S ∧
          BoxEstimates (Φ s) r k' ε' B' := by
  intro Eₛ Eᵤ hEₛ hEᵤ S hS
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨η₀, hη₀, hbox⟩ := exists_boxEstimates_of_approximatesLinearOn_prodMap
    (Eₛ := Eₛ) (Eᵤ := Eᵤ) hα hS
  obtain ⟨r₁, hr₁, happ⟩ := exists_approximatesLinearOn_prodMap_comp_negGradientFlow_comp_symm g
    hf hc.mem_criticalPoints hA hP hAP hq hcq hqc hqd Eₛ Eᵤ hEₛ hEᵤ η₀ hη₀
  have : Nontrivial Eᵤ := Submodule.nontrivial_iff_ne_bot.2
    (hc.ne_bot_of_coe_eq_ker_of_neg_mgradient g hA hP hAP hα hs hu hind hEᵤ)
  refine ⟨r₁, hr₁, fun r hr Φ hΦ hΦs hΦu s hs₁ ↦ ?_⟩
  obtain ⟨Sₜ, Tₜ, hSₜ, -, -, hTₜ, happ'⟩ := happ s ⟨by linarith [hs₁.1], hs₁.2⟩
  -- `exp (s • A)` contracts `Eₛ`, and `exp (-(s • A))` contracts `Eᵤ`.
  have hL := hc.norm_le_of_coe_apply_eq_exp_smul_neg_mgradient g hA hP hs hs₁.1.le hEₛ
    (L := (Sₜ : Eₛ →L[ℝ] Eₛ)) fun x ↦ by rw [ContinuousLinearEquiv.coe_coe, hSₜ]
  have hB := Tₜ.inv_le_nnNorm_symm_inv
    (hc.norm_le_of_coe_apply_eq_exp_neg_smul_neg_mgradient g hA hP hu hs₁.1.le hEᵤ
      (L := (Tₜ.symm : Eᵤ →L[ℝ] Eᵤ)) fun y ↦ by rw [ContinuousLinearEquiv.coe_coe, hTₜ])
  rw [← Real.exp_neg, neg_neg] at hB
  have hF := happ' r hr (Φ s) (hΦ s hs₁)
  rw [abs_of_pos hs₁.1] at hF
  obtain ⟨k', m', ε', h₁, h₂, h₃, h₄, h₅⟩ :=
    hbox η₀ le_rfl s hs₁ r (Φ s) Sₜ Tₜ hL hB hF (hΦs s hs₁) (hΦu s hs₁)
  exact ⟨k', m', ε', Tₜ, h₁, h₂, h₃, h₄, h₅⟩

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
      (Eₛ : Set (TangentSpace 𝓘(ℝ, E) c)) = range P →
      (Eᵤ : Set (TangentSpace 𝓘(ℝ, E) c)) = {v | P v = 0} →
      ∀ S : ℝ≥0, 0 < S → ∃ r₁ > 0, ∀ r ≤ r₁, ∀ Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ,
        (∀ s ∈ Ioc (0 : ℝ) 1, ∀ p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
          ((Φ (-s) p).1 : TangentSpace 𝓘(ℝ, E) c) + (Φ (-s) p).2 =
            (q ∘ negGradientFlow g hf (-s) ∘ q.symm)
              ((p.1 : TangentSpace 𝓘(ℝ, E) c) + (p.2 : TangentSpace 𝓘(ℝ, E) c))) →
        (∀ s ∈ Ioc (0 : ℝ) 1, ∀ y ∈ closedBall (0 : Eᵤ) r, (Φ (-s) (0, y)).1 = 0) →
        (∀ s ∈ Ioc (0 : ℝ) 1, ∀ x ∈ closedBall (0 : Eₛ) r, (Φ (-s) (x, 0)).2 = 0) →
        ∀ s ∈ Ioc (0 : ℝ) 1, ∃ (k' m' ε' : ℝ≥0) (B' : Eₛ ≃L[ℝ] Eₛ), k' ≤ 1 ∧ 1 < m' ∧
          m' + ε' * (1 + S) ≤ ‖(B'.symm : Eₛ →L[ℝ] Eₛ)‖₊⁻¹ ∧ k' * S + ε' ≤ m' * S ∧
          BoxEstimates (fun p : Eᵤ × Eₛ ↦ (Φ (-s) p.swap).swap) r k' ε' B' := by
  intro Eₛ Eᵤ hEₛ hEᵤ S hS
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨η₀, hη₀, hbox⟩ := exists_boxEstimates_of_approximatesLinearOn_prodMap
    (Eₛ := Eᵤ) (Eᵤ := Eₛ) hα hS
  obtain ⟨r₁, hr₁, happ⟩ := exists_approximatesLinearOn_prodMap_comp_negGradientFlow_comp_symm g
    hf hc.mem_criticalPoints hA hP hAP hq hcq hqc hqd Eₛ Eᵤ hEₛ hEᵤ η₀ hη₀
  have : Nontrivial Eₛ := Submodule.nontrivial_iff_ne_bot.2
    (hc.ne_bot_of_coe_eq_range_of_neg_mgradient g hA hP hAP hα hs hu hind hEₛ)
  refine ⟨r₁, hr₁, fun r hr Φ hΦ hΦs hΦu s hs₁ ↦ ?_⟩
  obtain ⟨Sₜ, Tₜ, -, hSₜ, hTₜ, -, happ'⟩ := happ (-s) ⟨by linarith [hs₁.2], by linarith [hs₁.1]⟩
  -- `exp (-(s • A))` contracts `Eᵤ`, and `exp (s • A)` contracts `Eₛ`.
  have hL := hc.norm_le_of_coe_apply_eq_exp_neg_smul_neg_mgradient g hA hP hu hs₁.1.le hEᵤ
    (L := (Tₜ : Eᵤ →L[ℝ] Eᵤ)) fun y ↦ by rw [ContinuousLinearEquiv.coe_coe, hTₜ, neg_smul]
  have hB := Sₜ.inv_le_nnNorm_symm_inv
    (hc.norm_le_of_coe_apply_eq_exp_smul_neg_mgradient g hA hP hs hs₁.1.le hEₛ
      (L := (Sₜ.symm : Eₛ →L[ℝ] Eₛ)) fun x ↦ by
        rw [ContinuousLinearEquiv.coe_coe, hSₜ, neg_smul, neg_neg])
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
