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
import TauCeti.Analysis.Calculus.ApproximatesLinearOn.Basic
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
(`Convex.approximatesLinearOn_of_nnnorm_fderiv_sub_le`). For `t = s > 0`, `exp (s • A)` contracts
`Eₛ` and `exp (-(s • A))` contracts `Eᵤ` by `Real.exp (-(α * s))` for the metric at `c`, and
`SymplecticGeometry.exists_boxEstimates_of_approximatesLinearOn_prodMap`, whose threshold on `η`
does not depend on `s`, gives the box estimates. For the reversed flow, the same holds with
`t = -s` and the two factors exchanged.

The forward estimates need `Eᵤ ≠ 0`, that is, a positive Morse index, and the reversed ones
`Eₛ ≠ 0`, that is, a Morse index less than the dimension: on the zero space `‖B⁻¹‖₊⁻¹ = 0`, and
the condition `1 < m' ≤ ‖B⁻¹‖₊⁻¹` cannot hold.

## Main results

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
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ}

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
  -- The tangent space at `c` is `E` with the norm of `g` at `c`.
  let V := TangentSpace 𝓘(ℝ, E) c
  let ι : E ≃L[ℝ] V := (tangentSpaceCastModel 𝓘(ℝ, E) c).symm
  have hι (v : E) : ι v = v := tangentSpaceCastModel_symm_apply c v
  have hιs (v : V) : ι.symm v = v := by
    rw [ContinuousLinearEquiv.symm_symm]; exact tangentSpaceCastModel_apply c v
  -- The splitting of the tangent space into `Eₛ` and `Eᵤ`.
  have hmemₛ (v : V) : v ∈ Eₛ ↔ ∃ w, P w = v := by rw [← SetLike.mem_coe, hEₛ]; rfl
  have hmemᵤ (v : V) : v ∈ Eᵤ ↔ P v = 0 := by rw [← SetLike.mem_coe, hEᵤ]; rfl
  have hE : IsCompl Eₛ Eᵤ := by
    have h₁ : Eₛ = (P : E →ₗ[ℝ] E).range :=
      SetLike.coe_injective (hEₛ.trans (LinearMap.coe_range _).symm)
    have h₂ : Eᵤ = (P : E →ₗ[ℝ] E).ker := SetLike.coe_injective hEᵤ
    rw [h₁, h₂]
    exact LinearMap.IsIdempotentElem.isCompl
      (ContinuousLinearMap.isIdempotentElem_toLinearMap_iff.2 hP)
  let j := (Submodule.prodEquivOfIsCompl Eₛ Eᵤ hE).toContinuousLinearEquiv
  have hj (p : Eₛ × Eᵤ) : j p = (p.1 : V) + p.2 := rfl
  -- The restrictions of `exp (t • A)` to `Eₛ` and `Eᵤ`.
  let X (t : ℝ) : V →L[ℝ] V :=
    (ι : E →L[ℝ] V).comp ((exp (t • A)).comp (ι.symm : V →L[ℝ] E))
  have hX (t : ℝ) (v : V) : X t v = exp (t • A) v := by
    simp only [X, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hι, hιs]
    -- The two sides differ only in reading `v` in `E` or in the tangent space at `c`.
    rfl
  have hXP (t : ℝ) (v : E) : exp (t • A) (P v) = P (exp (t • A) v) :=
    congr($(((hAP.smul_left t).exp_left).eq) v)
  have hXₛ (t : ℝ) : ∀ v ∈ Eₛ, X t v ∈ Eₛ := fun v hv ↦ by
    obtain ⟨w, rfl⟩ := (hmemₛ v).1 hv
    exact (hmemₛ _).2 ⟨exp (t • A) w, (hXP t w).symm⟩
  have hXᵤ (t : ℝ) : ∀ v ∈ Eᵤ, X t v ∈ Eᵤ := fun v hv ↦ by
    rw [hmemᵤ] at hv ⊢
    exact (hXP t v).symm.trans (by rw [hv]; exact map_zero _)
  let : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hEE (t : ℝ) : exp ((-t) • A) * exp (t • A) = 1 := by
    rw [← exp_add_of_commute (((Commute.refl A).smul_left (-t)).smul_right t), ← add_smul,
      neg_add_cancel, zero_smul, exp_zero]
  have hXX (t : ℝ) (v : V) : X (-t) (X t v) = v := congr($(hEE t) v)
  -- The restriction of `exp (t • A)` to an invariant subspace, with inverse `exp (-(t • A))`.
  let R (W : Submodule ℝ V) (hW : ∀ t, ∀ v ∈ W, X t v ∈ W) (t : ℝ) : W ≃L[ℝ] W :=
    .ofContinuousLinearMap ((X t).restrict (hW t)) ((X (-t)).restrict (hW (-t)))
      (ContinuousLinearMap.ext fun v ↦ Subtype.ext (by
        have := hXX (-t) v
        rwa [neg_neg] at this))
      (ContinuousLinearMap.ext fun v ↦ Subtype.ext (hXX t v))
  have hR (W : Submodule ℝ V) (hW : ∀ t, ∀ v ∈ W, X t v ∈ W) (t : ℝ) (v : W) :
      (R W hW t v : V) = exp (t • A) (v : V) := by
    rw [ContinuousLinearEquiv.coe_ofContinuousLinearMap, ContinuousLinearMap.coe_restrict_apply,
      hX]
  have hRs (W : Submodule ℝ V) (hW : ∀ t, ∀ v ∈ W, X t v ∈ W) (t : ℝ) (v : W) :
      ((R W hW t).symm v : V) = exp (-(t • A)) (v : V) := by
    rw [ContinuousLinearEquiv.symm_ofContinuousLinearMap,
      ContinuousLinearEquiv.coe_ofContinuousLinearMap, ContinuousLinearMap.coe_restrict_apply, hX,
      neg_smul]
  -- The radius: the derivative bound of the time maps, with the constants of `ι` and `j`.
  set Cj := ‖(j.symm : V →L[ℝ] Eₛ × Eᵤ)‖ * ‖(ι : E →L[ℝ] V)‖ * ‖(ι.symm : V →L[ℝ] E)‖ *
    ‖(j : Eₛ × Eᵤ →L[ℝ] V)‖ + 1 with hCj
  have hCj0 : 0 < Cj := by positivity
  obtain ⟨rd, hrd, hd⟩ := exists_norm_fderiv_comp_negGradientFlow_comp_symm_sub_exp_smul_le g hf
    hc hA hq hcq hqd (η := η / Cj) (by positivity)
  set a := ‖(ι.symm : V →L[ℝ] E)‖ * ‖(j : Eₛ × Eᵤ →L[ℝ] V)‖ with ha
  have ha0 : 0 ≤ a := by positivity
  refine ⟨rd / (a + 1), by positivity, fun t ht ↦ ⟨R Eₛ hXₛ t, R Eᵤ hXᵤ t, hR Eₛ hXₛ t,
    hRs Eₛ hXₛ t, hR Eᵤ hXᵤ t, hRs Eᵤ hXᵤ t, fun r hr F hF ↦ ?_⟩⟩
  set G := q ∘ negGradientFlow g hf t ∘ q.symm
  set F' : Eₛ × Eᵤ → Eₛ × Eᵤ := fun p ↦ j.symm (ι (G (ι.symm (j p))))
  set box := closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r
  have hFF : ∀ p ∈ box, F p = F' p := fun p hp ↦ by
    simp only [F']
    rw [j.eq_symm_apply, hj, hF p hp, hι, hj, hιs]
  have hball : ∀ p ∈ box, ι.symm (j p) ∈ closedBall (q c) rd := fun p hp ↦ by
    have hp' : ‖p‖ ≤ r :=
      norm_prod_le_iff.2 ⟨mem_closedBall_zero_iff.1 hp.1, mem_closedBall_zero_iff.1 hp.2⟩
    have hr0 : 0 ≤ r := (norm_nonneg _).trans hp'
    rw [hqc, mem_closedBall_zero_iff]
    calc ‖ι.symm (j p)‖ ≤ ‖(ι.symm : V →L[ℝ] E)‖ * ‖j p‖ :=
          (ι.symm : V →L[ℝ] E).le_opNorm _
      _ ≤ ‖(ι.symm : V →L[ℝ] E)‖ * (‖(j : Eₛ × Eᵤ →L[ℝ] V)‖ * ‖p‖) :=
          mul_le_mul_of_nonneg_left ((j : Eₛ × Eᵤ →L[ℝ] V).le_opNorm _)
            (norm_nonneg (ι.symm : V →L[ℝ] E))
      _ ≤ (a + 1) * r := by rw [← mul_assoc, ← ha]; nlinarith
      _ ≤ (a + 1) * (rd / (a + 1)) := mul_le_mul_of_nonneg_left hr (by positivity)
      _ = rd := mul_div_cancel₀ _ (by positivity)
  -- The derivative of `F'`, and its distance to the restrictions of `exp (t • A)`.
  have hFd : ∀ p ∈ box, HasFDerivAt F' ((j.symm : V →L[ℝ] Eₛ × Eᵤ).comp ((ι : E →L[ℝ] V).comp
      ((fderiv ℝ G (ι.symm (j p))).comp ((ι.symm : V →L[ℝ] E).comp
        (j : Eₛ × Eᵤ →L[ℝ] V))))) p := fun p hp ↦
    j.symm.hasFDerivAt.comp p (ι.hasFDerivAt.comp p
      ((hd t ht _ (hball p hp)).1.hasFDerivAt.comp p (ι.symm.hasFDerivAt.comp p j.hasFDerivAt)))
  set Lt : Eₛ × Eᵤ →L[ℝ] Eₛ × Eᵤ := (j.symm : V →L[ℝ] Eₛ × Eᵤ).comp ((ι : E →L[ℝ] V).comp
    ((exp (t • A)).comp ((ι.symm : V →L[ℝ] E).comp (j : Eₛ × Eᵤ →L[ℝ] V))))
  have hLt : ((R Eₛ hXₛ t : Eₛ →L[ℝ] Eₛ).prodMap (R Eᵤ hXᵤ t : Eᵤ →L[ℝ] Eᵤ)) = Lt :=
    ContinuousLinearMap.ext fun p ↦ by
      simp only [Lt, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearMap.coe_prodMap']
      rw [j.eq_symm_apply, hj, hj, hι, hιs, Prod.map_fst, Prod.map_snd, hR, hR, ← hX, ← hX, ← hX,
        map_add]
  have hb : ∀ p ∈ box, ‖fderiv ℝ F' p - Lt‖₊ ≤ η * Real.toNNReal |t| := fun p hp ↦ by
    rw [(hFd p hp).fderiv, ← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.comp_sub,
      ← ContinuousLinearMap.sub_comp, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_mul,
      Real.coe_toNNReal _ (abs_nonneg t)]
    have hD := (hd t ht _ (hball p hp)).2
    set D := fderiv ℝ G (ι.symm (j p)) - exp (t • A)
    calc _ ≤ ‖(j.symm : V →L[ℝ] Eₛ × Eᵤ)‖ * (‖(ι : E →L[ℝ] V)‖ * (‖D‖ *
          (‖(ι.symm : V →L[ℝ] E)‖ * ‖(j : Eₛ × Eᵤ →L[ℝ] V)‖))) := by
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          gcongr
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          gcongr
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          gcongr
          exact ContinuousLinearMap.opNorm_comp_le _ _
      _ = (Cj - 1) * ‖D‖ := by rw [hCj]; ring
      _ ≤ Cj * (η / Cj * |t|) := mul_le_mul (by linarith) hD (norm_nonneg D) hCj0.le
      _ = η * |t| := by field_simp
  have hbox : Convex ℝ box := (convex_closedBall (0 : Eₛ) r).prod (convex_closedBall (0 : Eᵤ) r)
  have hdiff : ∀ p ∈ box, DifferentiableAt ℝ F' p := fun p hp ↦ (hFd p hp).differentiableAt
  have hAL : ApproximatesLinearOn F' Lt box (η * Real.toNNReal |t|) :=
    Convex.approximatesLinearOn_of_nnnorm_fderiv_sub_le hbox hdiff hb
  have key : ApproximatesLinearOn F Lt box (η * Real.toNNReal |t|) := fun x hx y hy ↦ by
    rw [hFF x hx, hFF y hy]
    exact hAL x hx y hy
  rwa [hLt]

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
  -- `Eᵤ` is nonzero, since its dimension is the Morse index.
  have : Nontrivial Eᵤ := by
    obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.1
      ((IsManifoldNondegenerateCriticalPoint.finrank_ker_eq_manifoldMorseIndex_of_neg_mgradient
        g hc hA hP hAP hα hs hu).symm ▸ hind)
    let ι : E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) c := (tangentSpaceCastModel 𝓘(ℝ, E) c).symm
    refine Submodule.nontrivial_iff_ne_bot.2 ((Submodule.ne_bot_iff _).2 ⟨ι v, ?_,
      fun h ↦ hv (Subtype.ext (ι.injective (h.trans (map_zero ι).symm) : (v : E) = 0))⟩)
    rw [← SetLike.mem_coe, hEᵤ]
    exact v.property
  refine ⟨r₁, hr₁, fun r hr Φ hΦ hΦs hΦu s hs₁ ↦ ?_⟩
  obtain ⟨Sₜ, Tₜ, hSₜ, -, -, hTₜ, happ'⟩ := happ s ⟨by linarith [hs₁.1], hs₁.2⟩
  -- `exp (s • A)` contracts `Eₛ`, and `exp (-(s • A))` contracts `Eᵤ`.
  have hL : ‖(Sₜ : Eₛ →L[ℝ] Eₛ)‖ ≤ Real.exp (-(α * s)) :=
    ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun x ↦ by
      obtain ⟨v, hv⟩ : (x : TangentSpace 𝓘(ℝ, E) c) ∈ range P := by
        rw [← hEₛ]; exact x.property
      rw [← Submodule.norm_coe, ← Submodule.norm_coe, ContinuousLinearEquiv.coe_coe, hSₜ, ← hv]
      exact hc.norm_exp_smul_apply_projection_le_neg_mgradient g hA hP hs hs₁.1.le v
  have hT : ‖(Tₜ.symm : Eᵤ →L[ℝ] Eᵤ)‖ ≤ Real.exp (-(α * s)) :=
    ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun y ↦ by
      have hy : P (y : TangentSpace 𝓘(ℝ, E) c) = 0 := by
        have := y.property
        rwa [← SetLike.mem_coe, hEᵤ] at this
      rw [← Submodule.norm_coe, ← Submodule.norm_coe, ContinuousLinearEquiv.coe_coe, hTₜ]
      obtain ⟨w, hw⟩ : ∃ w : E, w = y.val := ⟨_, rfl⟩
      have hw0 : P w = 0 := by rw [hw]; exact hy
      have := hc.norm_exp_neg_smul_apply_sub_projection_le_neg_mgradient g hA hP hu hs₁.1.le w
      dsimp only at this
      rwa [hw0, sub_zero, hw] at this
  have hB : Real.exp (α * s) ≤ ‖(Tₜ.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹ := by
    rw [NNReal.coe_inv, coe_nnNorm, le_inv_comm₀ (Real.exp_pos _)
      (by rw [← coe_nnNorm]; exact_mod_cast Tₜ.nnNorm_symm_pos), ← Real.exp_neg]
    exact hT
  have hF := happ' r hr (Φ s) (hΦ s hs₁)
  rw [abs_of_pos hs₁.1] at hF
  obtain ⟨k', m', ε', h₁, h₂, h₃, h₄, h₅⟩ :=
    hbox η₀ le_rfl s hs₁ r (Φ s) Sₜ Tₜ hL hB hF (hΦs s hs₁) (hΦu s hs₁)
  exact ⟨k', m', ε', Tₜ, h₁, h₂, h₃, h₄, h₅⟩

/-- **The time-`(-s)` maps of the negative gradient flow satisfy the box estimates of the
continuous-time λ-lemma for the reversed flow.** This is
`SymplecticGeometry.exists_boxEstimates_comp_negGradientFlow_comp_symm` for the reversed flow,
with the roles of `Eₛ` and `Eᵤ` exchanged; it needs `Eₛ` to be nonzero, that is, the Morse index
of `c` to be less than the dimension. For every slope bound `S > 0` there is `r₁ > 0` such that
for every `r ≤ r₁` and every `Φ` whose time-`(-s)` maps, `0 < s ≤ 1`, agree on the box of radius
`r` with the time-`(-s)` map read through `(x, y) ↦ x + y` and keep both axes of the box, the
conjugate `p ↦ (Φ (-s) p.swap).swap` of each `Φ (-s)` by `Prod.swap` satisfies
`SymplecticGeometry.BoxEstimates` with constants `k' ≤ 1 < m'`, `ε'` and `B'` with
`m' + ε' (1 + S) ≤ ‖B'⁻¹‖₊⁻¹` and `k' S + ε' ≤ m' S`: this is the hypothesis `hΦs` of
`SymplecticGeometry.exists_forall_flow_neg_lipschitzOnWith`. -/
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
  -- `Eₛ` is nonzero, since its dimension is that of `E` minus the Morse index.
  have : Nontrivial Eₛ := by
    obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.1
      ((hc.finrank_range_eq_finrank_sub_manifoldMorseIndex_of_neg_mgradient g hA hP hAP hα hs
        hu).symm ▸ Nat.sub_pos_of_lt hind)
    let ι : E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) c := (tangentSpaceCastModel 𝓘(ℝ, E) c).symm
    refine Submodule.nontrivial_iff_ne_bot.2 ((Submodule.ne_bot_iff _).2 ⟨ι v, ?_,
      fun h ↦ hv (Subtype.ext (ι.injective (h.trans (map_zero ι).symm) : (v : E) = 0))⟩)
    rw [← SetLike.mem_coe, hEₛ]
    exact v.property
  refine ⟨r₁, hr₁, fun r hr Φ hΦ hΦs hΦu s hs₁ ↦ ?_⟩
  obtain ⟨Sₜ, Tₜ, -, hSₜ, hTₜ, -, happ'⟩ := happ (-s) ⟨by linarith [hs₁.2], by linarith [hs₁.1]⟩
  -- `exp (-(s • A))` contracts `Eᵤ`, and `exp (s • A)` contracts `Eₛ`.
  have hL : ‖(Tₜ : Eᵤ →L[ℝ] Eᵤ)‖ ≤ Real.exp (-(α * s)) :=
    ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun y ↦ by
      have hy : P (y : TangentSpace 𝓘(ℝ, E) c) = 0 := by
        have := y.property
        rwa [← SetLike.mem_coe, hEᵤ] at this
      rw [← Submodule.norm_coe, ← Submodule.norm_coe, ContinuousLinearEquiv.coe_coe, hTₜ,
        neg_smul]
      obtain ⟨w, hw⟩ : ∃ w : E, w = y.val := ⟨_, rfl⟩
      have hw0 : P w = 0 := by rw [hw]; exact hy
      have := hc.norm_exp_neg_smul_apply_sub_projection_le_neg_mgradient g hA hP hu hs₁.1.le w
      dsimp only at this
      rwa [hw0, sub_zero, hw] at this
  have hT : ‖(Sₜ.symm : Eₛ →L[ℝ] Eₛ)‖ ≤ Real.exp (-(α * s)) :=
    ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun x ↦ by
      obtain ⟨v, hv⟩ : (x : TangentSpace 𝓘(ℝ, E) c) ∈ range P := by
        rw [← hEₛ]; exact x.property
      rw [← Submodule.norm_coe, ← Submodule.norm_coe, ContinuousLinearEquiv.coe_coe, hSₜ,
        neg_smul, neg_neg, ← hv]
      exact hc.norm_exp_smul_apply_projection_le_neg_mgradient g hA hP hs hs₁.1.le v
  have hB : Real.exp (α * s) ≤ ‖(Sₜ.symm : Eₛ →L[ℝ] Eₛ)‖₊⁻¹ := by
    rw [NNReal.coe_inv, coe_nnNorm, le_inv_comm₀ (Real.exp_pos _)
      (by rw [← coe_nnNorm]; exact_mod_cast Sₜ.nnNorm_symm_pos), ← Real.exp_neg]
    exact hT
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
