/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Basic
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.TimeMap
public import SymplecticGeometry.Dynamics.LambdaLemma.Flow
public import TauCeti.Geometry.Manifold.Morse.Index
import SymplecticGeometry.Dynamics.LambdaLemma.Box
import SymplecticGeometry.Dynamics.LambdaLemma.Splitting
import SymplecticGeometry.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import SymplecticGeometry.Analysis.Normed.Operator.NormedSpace
import SymplecticGeometry.Geometry.Manifold.IsManifold.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.Linearization
import SymplecticGeometry.Analysis.Normed.Operator.ExpConj
import TauCeti.Algebra.Module.Equiv.Basic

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
`SymplecticGeometry.NegGradientBoxChart.exists_isBoxRead`, satisfy on every small
box the conditions `SymplecticGeometry.FlowBoxEstimates` on the time-`s` maps, `0 < s ≤ 1`,
that the continuous-time λ-lemmas `SymplecticGeometry.exists_forall_flow_lipschitzOnWith` and
`SymplecticGeometry.exists_forall_flow_neg_lipschitzOnWith` take, the latter for the reversed
flow in swapped form.

The derivative of the time-`t` map is within `η * |t|` of `exp (t • A)` near `0`, uniformly in
`|t| ≤ 1` (`SymplecticGeometry.exists_norm_fderiv_comp_negGradientFlow_comp_symm_sub_exp_smul_le`).
Read on `Eₛ × Eᵤ`, this makes the time-`t` map approximate the product of the restrictions of
`ι ∘ exp (t • A) ∘ ι⁻¹` to `Eₛ` and `Eᵤ` on every small box, with error a fixed multiple of
`η * |t|` (`Convex.approximatesLinearOn_prodMap_of_nnnorm_fderiv_sub_le`). As for the
time-one map (`SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.TimeOne`), `P` and
`exp (t • A)` are carried to the tangent space by conjugation with `ι`
(`ContinuousLinearEquiv.conjContinuousAlgEquiv`,
`ContinuousLinearEquiv.exp_conjContinuousAlgEquiv_apply`): `Eₛ` and `Eᵤ` are the range and the
kernel of the conjugate of `P`, and the restrictions to them of the conjugate of `exp (t • A)`
are given by `ContinuousLinearMap.exists_continuousLinearEquiv_coe_apply_eq_exp_smul`. For
`t = s > 0`, `exp (s • A)` contracts `Eₛ` and `exp (-(s • A))` contracts `Eᵤ` by
`Real.exp (-(α * s))` for the metric at `c`
(`TauCeti.IsManifoldNondegenerateCriticalPoint.norm_le_of_coe_apply_eq_exp_smul_neg_mgradient`
and its unstable counterpart), and
`SymplecticGeometry.exists_boxEstimates_of_approximatesLinearOn_prodMap`, whose threshold on `η`
does not depend on `s`, gives the box estimates. For the reversed flow, the same holds with
`t = -s` and the two factors exchanged
(`SymplecticGeometry.exists_boxEstimates_swap_of_approximatesLinearOn_prodMap`).

The forward estimates need `Eᵤ ≠ 0`, that is, a positive Morse index, and the reversed ones
`Eₛ ≠ 0`, that is, a Morse index less than the dimension: on the zero space `‖B⁻¹‖₊⁻¹ = 0`, and
the condition `1 < m' ≤ ‖B⁻¹‖₊⁻¹` cannot hold.

## Main results

* `SymplecticGeometry.NegGradientBoxChart.nontrivial_unstable` and
  `SymplecticGeometry.NegGradientBoxChart.nontrivial_stable`: at a nondegenerate critical point,
  the unstable space of a box chart is nontrivial when the Morse index is positive, and the
  stable space when it is less than the dimension.

* `SymplecticGeometry.exists_approximatesLinearOn_prodMap_comp_negGradientFlow_comp_symm`: on
  every small box, the time-`t` map, `|t| ≤ 1`, read on `Eₛ × Eᵤ`, approximates the product of the
  restrictions of `ι ∘ exp (t • A) ∘ ι⁻¹` with error `η * |t|`; and
  `SymplecticGeometry.NegGradientBoxChart.exists_approximatesLinearOn_prodMap`, its case for a box
  chart.
* `SymplecticGeometry.exists_boxEstimates_comp_negGradientFlow_comp_symm`: for a box chart `B`
  (`SymplecticGeometry.NegGradientBoxChart`), with `Eₛ = B.stable` and `Eᵤ = B.unstable`, the
  time-`s` maps, `0 < s ≤ 1`, satisfy `FlowBoxEstimates` on every small box.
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
  -- `P` read in `V` through `κ.symm`; `A` and its exponentials are read the same way below.
  let Pᵥ : V →L[ℝ] V := κ.symm.conjContinuousAlgEquiv P
  -- `Eₛ` and `Eᵤ` are the range and the kernel of `Pᵥ`.
  obtain rfl : Eₛ = Pᵥ.range := hEₛ.trans (LinearEquiv.range_conj κ.symm.toLinearEquiv P).symm
  obtain rfl : Eᵤ = Pᵥ.ker := hEᵤ.trans (LinearEquiv.ker_conj κ.symm.toLinearEquiv P).symm
  have hPᵥi : IsIdempotentElem Pᵥ := hP.map κ.symm.conjContinuousAlgEquiv
  -- The splitting of `V` into the range and the kernel of `Pᵥ`, read in `E`.
  set j : (Pᵥ.range × Pᵥ.ker) ≃L[ℝ] E :=
    (Submodule.prodEquivOfIsTopCompl _ _
      (ContinuousLinearMap.IsIdempotentElem.isTopCompl hPᵥi)).trans κ
  have hj (p : Pᵥ.range × Pᵥ.ker) : j p = κ ((p.1 : V) + (p.2 : V)) := by
    rw [ContinuousLinearEquiv.trans_apply, Submodule.prodEquivOfIsTopCompl_apply]
  -- The radius: the derivative bound of the time maps, with the constants of `j`.
  set C : ℝ≥0 :=
    ‖(j.symm : E →L[ℝ] Pᵥ.range × Pᵥ.ker)‖₊ * ‖(j : Pᵥ.range × Pᵥ.ker →L[ℝ] E)‖₊ + 1
  have hC0 : 0 < C := by positivity
  obtain ⟨rd, hrd, hd⟩ := exists_norm_fderiv_comp_negGradientFlow_comp_symm_sub_exp_smul_le g hf
    hc hA hq hcq hqd (η := η / C) (NNReal.coe_pos.2 (div_pos hη hC0))
  set a := ‖(j : Pᵥ.range × Pᵥ.ker →L[ℝ] E)‖
  have ha0 : 0 ≤ a := by positivity
  refine ⟨rd / (a + 1), by positivity, fun t ht ↦ ?_⟩
  -- The restrictions to the range and the kernel of `Pᵥ` of `exp (t • A)` read in `V`.
  obtain ⟨Sₜ, Tₜ, hS₀, hS₀s, hT₀, hT₀s⟩ :=
    ContinuousLinearMap.exists_continuousLinearEquiv_coe_apply_eq_exp_smul hPᵥi
      (hAP.map κ.symm.conjContinuousAlgEquiv) t
  have hS (x : Pᵥ.range) : (Sₜ x : V) = κ.symm (exp (t • A) (κ x)) := by
    rw [hS₀, ← map_smul κ.symm.conjContinuousAlgEquiv, κ.symm.exp_conjContinuousAlgEquiv_apply,
      ContinuousLinearEquiv.symm_symm]
  have hT (y : Pᵥ.ker) : (Tₜ y : V) = κ.symm (exp (t • A) (κ y)) := by
    rw [hT₀, ← map_smul κ.symm.conjContinuousAlgEquiv, κ.symm.exp_conjContinuousAlgEquiv_apply,
      ContinuousLinearEquiv.symm_symm]
  refine ⟨Sₜ, Tₜ, hS, fun x ↦ ?_, hT, fun y ↦ ?_, fun r hr F hF ↦ ?_⟩
  · rw [hS₀s, ← map_smul κ.symm.conjContinuousAlgEquiv, ← map_neg κ.symm.conjContinuousAlgEquiv,
      κ.symm.exp_conjContinuousAlgEquiv_apply, ContinuousLinearEquiv.symm_symm]
  · rw [hT₀s, ← map_smul κ.symm.conjContinuousAlgEquiv, ← map_neg κ.symm.conjContinuousAlgEquiv,
      κ.symm.exp_conjContinuousAlgEquiv_apply, ContinuousLinearEquiv.symm_symm]
  have hball : ∀ p ∈ closedBall (0 : Pᵥ.range) r ×ˢ closedBall (0 : Pᵥ.ker) r,
      j p ∈ closedBall (q c) rd := fun p hp ↦ by
    have hp' : ‖p‖ ≤ r :=
      norm_prod_le_iff.2 ⟨mem_closedBall_zero_iff.1 hp.1, mem_closedBall_zero_iff.1 hp.2⟩
    rw [hqc, mem_closedBall_zero_iff]
    calc ‖j p‖ ≤ a * ‖p‖ := (j : Pᵥ.range × Pᵥ.ker →L[ℝ] E).le_opNorm p
      _ ≤ (a + 1) * r := by nlinarith [norm_nonneg p]
      _ ≤ (a + 1) * (rd / (a + 1)) := mul_le_mul_of_nonneg_left hr (by positivity)
      _ = rd := mul_div_cancel₀ _ (by positivity)
  -- Read through `j`, the time-`t` map approximates the restrictions of `exp (t • A)`.
  refine ApproximatesLinearOn.mono_num ?_ (((convex_closedBall (0 : Pᵥ.range) r).prod
    (convex_closedBall (0 : Pᵥ.ker) r)).approximatesLinearOn_prodMap_of_nnnorm_fderiv_sub_le j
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
  calc _ = ‖(j.symm : E →L[ℝ] Pᵥ.range × Pᵥ.ker)‖₊ * ‖(j : Pᵥ.range × Pᵥ.ker →L[ℝ] E)‖₊ * (η / C) *
        Real.toNNReal |t| := by
        ring
    _ ≤ C * (η / C) * Real.toNNReal |t| := by
        gcongr
        exact le_self_add
    _ = η * Real.toNNReal |t| := by rw [mul_div_cancel₀ _ hC0.ne']

variable {g} in
/-- **The time maps in a box chart approximate their linear part on small boxes.** The case of
`SymplecticGeometry.exists_approximatesLinearOn_prodMap_comp_negGradientFlow_comp_symm` for a box
chart `B` at a critical point `c` (`SymplecticGeometry.NegGradientBoxChart`), with `A = B.A`,
`q = B.q`, `Eₛ = B.stable` and `Eᵤ = B.unstable`. Let `ι = (tangentSpaceCastModel 𝓘(ℝ, E) c).symm`.
For every `η > 0` there is `r₁ > 0` such that for every `t ∈ [-1, 1]`, with `Sₜ` and `Tₜ` the
restrictions of `ι ∘ exp (t • A) ∘ ι⁻¹` to `Eₛ` and `Eᵤ` (with inverses the restrictions of
`ι ∘ exp (-(t • A)) ∘ ι⁻¹`), every map `F` of `Eₛ × Eᵤ` that agrees on the box of radius
`r ≤ r₁` with the time-`t` map `q ∘ φ t ∘ q.symm` read through `B.addL`,
`B.addL (F p) = q (φ t (B.read p))`, approximates `Sₜ × Tₜ` there with constant `η * |t|`. -/
theorem NegGradientBoxChart.exists_approximatesLinearOn_prodMap
    {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {c : M} (B : NegGradientBoxChart g hf c)
    (hc : c ∈ criticalPoints 𝓘(ℝ, E) f) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ η : ℝ≥0, 0 < η → ∃ r₁ > 0, ∀ t ∈ Icc (-1 : ℝ) 1,
      ∃ (Sₜ : B.stable ≃L[ℝ] B.stable) (Tₜ : B.unstable ≃L[ℝ] B.unstable),
        (∀ x : B.stable, (Sₜ x : TangentSpace 𝓘(ℝ, E) c) = (tangentSpaceCastModel 𝓘(ℝ, E) c).symm
          (exp (t • B.A) (tangentSpaceCastModel 𝓘(ℝ, E) c x))) ∧
        (∀ x : B.stable, (Sₜ.symm x : TangentSpace 𝓘(ℝ, E) c) =
          (tangentSpaceCastModel 𝓘(ℝ, E) c).symm
            (exp (-(t • B.A)) (tangentSpaceCastModel 𝓘(ℝ, E) c x))) ∧
        (∀ y : B.unstable, (Tₜ y : TangentSpace 𝓘(ℝ, E) c) =
          (tangentSpaceCastModel 𝓘(ℝ, E) c).symm
            (exp (t • B.A) (tangentSpaceCastModel 𝓘(ℝ, E) c y))) ∧
        (∀ y : B.unstable, (Tₜ.symm y : TangentSpace 𝓘(ℝ, E) c) =
          (tangentSpaceCastModel 𝓘(ℝ, E) c).symm
            (exp (-(t • B.A)) (tangentSpaceCastModel 𝓘(ℝ, E) c y))) ∧
        ∀ r ≤ r₁, ∀ F : B.stable × B.unstable → B.stable × B.unstable,
          (∀ p ∈ closedBall (0 : B.stable) r ×ˢ closedBall (0 : B.unstable) r,
            B.addL (F p) = B.q (negGradientFlow g hf t (B.read p))) →
          ApproximatesLinearOn F
            ((Sₜ : B.stable →L[ℝ] B.stable).prodMap (Tₜ : B.unstable →L[ℝ] B.unstable))
            (closedBall (0 : B.stable) r ×ˢ closedBall (0 : B.unstable) r)
            (η * Real.toNNReal |t|) := fun η hη ↦
  (exists_approximatesLinearOn_prodMap_comp_negGradientFlow_comp_symm g hf hc B.coe_A
    B.isIdempotentElem_P B.commute_A_P B.mem_maximalAtlas B.mem_source B.apply_self B.hasFDerivAt
    _ _ B.stable_def B.unstable_def η hη).imp fun _ ⟨hr₁, h⟩ ↦ ⟨hr₁, fun t ht ↦
      (h t ht).imp fun _ ⟨Tₜ, hS, hS', hT, hT', happ⟩ ↦ ⟨Tₜ, hS, hS', hT, hT',
        fun r hr F hF ↦ happ r hr F fun p hp ↦ by
          let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
          rw [← addL_eq_iff, hF p hp, read_def, addL_apply, comp_apply, comp_apply]⟩⟩

variable {g} in
/-- **The unstable space of a box chart is nontrivial at a critical point of positive index.** If
`c` is a nondegenerate critical point of `f` with positive Morse index, the unstable subspace
`B.unstable` of a box chart `B` at `c` has a nonzero vector. -/
theorem NegGradientBoxChart.nontrivial_unstable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {c : M}
    (B : NegGradientBoxChart g hf c) (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c)
    (hind : 0 < manifoldMorseIndex 𝓘(ℝ, E) f c) : Nontrivial B.unstable := by
  obtain ⟨K, α, hα, hs, hu⟩ := B.exists_dichotomy
  exact Submodule.nontrivial_iff_ne_bot.2
    (hc.ne_bot_of_eq_map_ker_of_neg_mgradient g B.coe_A B.isIdempotentElem_P B.commute_A_P hα hs
      hu hind B.unstable_def)

variable {g} in
/-- **The stable space of a box chart is nontrivial at a critical point of index less than the
dimension.** If `c` is a nondegenerate critical point of `f` whose Morse index is less than
`finrank ℝ E`, the stable subspace `B.stable` of a box chart `B` at `c` has a nonzero vector. -/
theorem NegGradientBoxChart.nontrivial_stable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {c : M}
    (B : NegGradientBoxChart g hf c) (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f c < Module.finrank ℝ E) : Nontrivial B.stable := by
  obtain ⟨K, α, hα, hs, hu⟩ := B.exists_dichotomy
  exact Submodule.nontrivial_iff_ne_bot.2
    (hc.ne_bot_of_eq_map_range_of_neg_mgradient g B.coe_A B.isIdempotentElem_P B.commute_A_P hα
      hs hu hind B.stable_def)

/-- **The time-`s` maps of the negative gradient flow satisfy the box estimates of the
continuous-time λ-lemma.** Let `c` be a nondegenerate critical point of positive Morse index of
a `C²` function `f`, and `B` a box chart at `c` (`SymplecticGeometry.NegGradientBoxChart`), with
chart `q = B.q`, the chart derivative `A = B.A` of `-∇f` at `c` for the metric `g`, and its
exponential dichotomy `B.P`. Let `ι = (tangentSpaceCastModel 𝓘(ℝ, E) c).symm` read a vector of
`E` in the tangent space at `c`, which has the norm of the metric at `c`, and let `Eₛ = B.stable`
and `Eᵤ = B.unstable` be the images under `ι` of the range and the kernel of `B.P`.

Then for every slope bound `S > 0` there is `r₁ > 0` such that for every `r ≤ r₁` and every
`Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ` whose time-`s` maps, `0 < s ≤ 1`, agree on the box of radius `r` with
the time-`s` map `q ∘ φ s ∘ q.symm` read through `B.addL`, `B.addL (Φ s p) = q (φ s (B.read p))`,
and keep both axes of the box, `Φ` satisfies `SymplecticGeometry.FlowBoxEstimates` on the box
of radius `r` with slope bound `S`, the condition on the time-`s` maps of
`SymplecticGeometry.exists_forall_flow_lipschitzOnWith`. The map `Φ` of
`SymplecticGeometry.NegGradientBoxChart.exists_isBoxRead` satisfies these
hypotheses on every small enough box. -/
theorem exists_boxEstimates_comp_negGradientFlow_comp_symm
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c : M}
    (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c)
    (hind : 0 < manifoldMorseIndex 𝓘(ℝ, E) f c) (B : NegGradientBoxChart g hf c) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ S : ℝ≥0, 0 < S → ∃ r₁ > 0, ∀ r ≤ r₁, ∀ Φ : ℝ → B.stable × B.unstable → B.stable × B.unstable,
      (∀ s ∈ Ioc (0 : ℝ) 1, ∀ p ∈ closedBall (0 : B.stable) r ×ˢ closedBall (0 : B.unstable) r,
        B.addL (Φ s p) = B.q (negGradientFlow g hf s (B.read p))) →
      (∀ s ∈ Ioc (0 : ℝ) 1, ∀ y ∈ closedBall (0 : B.unstable) r, (Φ s (0, y)).1 = 0) →
      (∀ s ∈ Ioc (0 : ℝ) 1, ∀ x ∈ closedBall (0 : B.stable) r, (Φ s (x, 0)).2 = 0) →
      FlowBoxEstimates Φ r S := by
  intro S hS
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨K, α, hα, hs, hu⟩ := B.exists_dichotomy
  obtain ⟨η₀, hη₀, hbox⟩ := exists_boxEstimates_of_approximatesLinearOn_prodMap
    (Eₛ := B.stable) (Eᵤ := B.unstable) hα hS
  obtain ⟨r₁, hr₁, happ⟩ := B.exists_approximatesLinearOn_prodMap hc.mem_criticalPoints η₀ hη₀
  have := B.nontrivial_unstable hc hind
  refine ⟨r₁, hr₁, fun r hr Φ hΦ hΦs hΦu ↦ ⟨fun s hs₁ ↦ ?_⟩⟩
  obtain ⟨Sₜ, Tₜ, hSₜ, -, -, hTₜ, happ'⟩ := happ s ⟨by linarith [hs₁.1], hs₁.2⟩
  -- `exp (s • A)` contracts `B.stable`, and `exp (-(s • A))` contracts `B.unstable`.
  have hL := hc.norm_le_of_coe_apply_eq_exp_smul_neg_mgradient g B.coe_A B.isIdempotentElem_P hs
    hs₁.1.le B.stable_def (L := (Sₜ : B.stable →L[ℝ] B.stable)) fun x ↦ by
      rw [ContinuousLinearEquiv.coe_coe, hSₜ]
  have hB := Tₜ.inv_le_nnNorm_symm_inv
    (hc.norm_le_of_coe_apply_eq_exp_neg_smul_neg_mgradient g B.coe_A B.isIdempotentElem_P hu
      hs₁.1.le B.unstable_def (L := (Tₜ.symm : B.unstable →L[ℝ] B.unstable)) fun y ↦ by
        rw [ContinuousLinearEquiv.coe_coe, hTₜ])
  rw [← Real.exp_neg, neg_neg] at hB
  have hF := happ' r hr (Φ s) (hΦ s hs₁)
  rw [abs_of_pos hs₁.1] at hF
  obtain ⟨k', m', ε', h₁, h₂, h₃, h₄, h₅⟩ :=
    hbox η₀ le_rfl s hs₁ r (Φ s) Sₜ Tₜ hL hB hF (hΦs s hs₁) (hΦu s hs₁)
  exact ⟨k', m', ε', Tₜ, h₁, h₂, h₃, h₄, h₅⟩

/-- **The time-`(-s)` maps of the negative gradient flow satisfy the box estimates of the
reversed continuous-time λ-lemma.** Let `c` be a nondegenerate critical point of `f` whose Morse
index is less than the dimension, and `B`, `q`, `A`, `ι`, `Eₛ` and `Eᵤ` as in
`SymplecticGeometry.exists_boxEstimates_comp_negGradientFlow_comp_symm`.

Then for every slope bound `S > 0` there is `r₁ > 0` such that for every `r ≤ r₁` and every
`Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ` whose time-`(-s)` maps, `0 < s ≤ 1`, agree on the box of radius `r`
with the time-`(-s)` map `q ∘ φ (-s) ∘ q.symm` read through `B.addL`,
`B.addL (Φ (-s) p) = q (φ (-s) (B.read p))`, and keep both axes of the box, the reversed and
swapped maps `t ↦ Prod.swap ∘ Φ (-t) ∘ Prod.swap` of `Eᵤ × Eₛ` satisfy
`SymplecticGeometry.FlowBoxEstimates` on the box of radius `r` with slope bound `S`, the
condition on the time-`s` maps of `SymplecticGeometry.exists_forall_flow_neg_lipschitzOnWith`.
The roles of the factors are exchanged: `Eₛ` is the expanded factor of the reversed flow. -/
theorem exists_boxEstimates_comp_negGradientFlow_neg_comp_symm
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c : M}
    (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f c < Module.finrank ℝ E)
    (B : NegGradientBoxChart g hf c) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ S : ℝ≥0, 0 < S → ∃ r₁ > 0, ∀ r ≤ r₁, ∀ Φ : ℝ → B.stable × B.unstable → B.stable × B.unstable,
      (∀ s ∈ Ioc (0 : ℝ) 1, ∀ p ∈ closedBall (0 : B.stable) r ×ˢ closedBall (0 : B.unstable) r,
        B.addL (Φ (-s) p) = B.q (negGradientFlow g hf (-s) (B.read p))) →
      (∀ s ∈ Ioc (0 : ℝ) 1, ∀ y ∈ closedBall (0 : B.unstable) r, (Φ (-s) (0, y)).1 = 0) →
      (∀ s ∈ Ioc (0 : ℝ) 1, ∀ x ∈ closedBall (0 : B.stable) r, (Φ (-s) (x, 0)).2 = 0) →
      FlowBoxEstimates (fun t (p : B.unstable × B.stable) ↦ (Φ (-t) p.swap).swap) r S := by
  intro S hS
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨K, α, hα, hs, hu⟩ := B.exists_dichotomy
  obtain ⟨η₀, hη₀, hbox⟩ := exists_boxEstimates_swap_of_approximatesLinearOn_prodMap
    (Eₛ := B.stable) (Eᵤ := B.unstable) hα hS
  obtain ⟨r₁, hr₁, happ⟩ := B.exists_approximatesLinearOn_prodMap hc.mem_criticalPoints η₀ hη₀
  have := B.nontrivial_stable hc hind
  refine ⟨r₁, hr₁, fun r hr Φ hΦ hΦs hΦu ↦ ⟨fun s hs₁ ↦ ?_⟩⟩
  obtain ⟨Sₜ, Tₜ, -, hSₜ, hTₜ, -, happ'⟩ := happ (-s) ⟨by linarith [hs₁.2], by linarith [hs₁.1]⟩
  -- `exp (-(s • A))` contracts `B.unstable`, and `exp (s • A)` contracts `B.stable`.
  have hL := hc.norm_le_of_coe_apply_eq_exp_neg_smul_neg_mgradient g B.coe_A B.isIdempotentElem_P
    hu hs₁.1.le B.unstable_def (L := (Tₜ : B.unstable →L[ℝ] B.unstable)) fun y ↦ by
      rw [ContinuousLinearEquiv.coe_coe, hTₜ, neg_smul]
  have hB := Sₜ.inv_le_nnNorm_symm_inv
    (hc.norm_le_of_coe_apply_eq_exp_smul_neg_mgradient g B.coe_A B.isIdempotentElem_P hs
      hs₁.1.le B.stable_def (L := (Sₜ.symm : B.stable →L[ℝ] B.stable)) fun x ↦ by
        rw [ContinuousLinearEquiv.coe_coe, hSₜ, neg_smul, neg_neg])
  rw [← Real.exp_neg, neg_neg] at hB
  have hF := happ' r hr (Φ (-s)) (hΦ s hs₁)
  rw [abs_neg, abs_of_pos hs₁.1] at hF
  obtain ⟨k', m', ε', h₁, h₂, h₃, h₄, h₅⟩ := hbox η₀ le_rfl s hs₁ r _ Sₜ Tₜ hL hB hF
    (hΦu s hs₁) (hΦs s hs₁)
  exact ⟨k', m', ε', Sₜ, h₁, h₂, h₃, h₄, h₅⟩

end SymplecticGeometry

end
