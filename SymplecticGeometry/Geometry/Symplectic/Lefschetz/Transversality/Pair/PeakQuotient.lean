/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Transversality.Pair.Basic
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.FlatDbar
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import SymplecticGeometry.Analysis.InnerProductSpace.RightInverse
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.PeakQuotient

/-!
# The transversality quantity of a pair from its quotient by the Gaussian

Let the readings of the two components of a pair `s` of sections of `PowerBundle P k`, in the
rescaled chart centred at `x`, agree near a point `z` of the closed unit ball with `qᵢ * G`, for
`q : StdSpace ι → ℂ²` and the Gaussian `G = exp (-‖·‖ ^ 2 / 4)`. If `q z` is not small, or the
covectors `Σ_i conj (y_i) ∂qᵢ(z)` are bounded below by `ε ‖y‖` (the form in which
`SymplecticGeometry.exists_norm_le_forall_le_norm_or_le_norm_sum_smul_flatDel_of_flatDbar_le`
gives its conclusion), then the transversality quantity of the pair at the image of `z` is at
least `ε / 8` for `k` large, uniformly in the centre, the pair, `q` and `z`.

## Main results

* `SymplecticGeometry.exists_comp_prod_flatDel_eq_id_and_norm_le`: if
  `ε ‖y‖ ≤ ‖Σ_i conj (y_i) ∂qᵢ(z)‖` for every `y`, the real-linear map
  `v ↦ (∂q₀(z) v, ∂q₁(z) v)` to `ℂ × ℂ` has a right inverse of norm at most `2 / ε`. The adjoint
  of the Wirtinger derivative of `q ∘ e`, for `e = complexToRealEuclideanIsometry ι`, has the
  norm of that covector
  (`SymplecticGeometry.norm_adjoint_wirtingerDeriv_comp_complexToRealEuclideanIsometry_apply`), so
  `ContinuousLinearMap.exists_comp_eq_id_and_norm_le_of_forall_mul_norm_le_norm_adjoint` gives a
  complex right inverse of norm at most `1 / ε`; the factor `2` bounds the passage from the
  maximum norm of `ℂ × ℂ` to the `L²` norm of `ℂ²`.
* `RescaledUnitaryCharts.eventually_div_eight_le_pairTransversalityQuantity_of_mul_gaussian`:
  the lower bound. It is the rank-two form of
  `RescaledUnitaryCharts.eventually_div_four_le_transversalityQuantity_of_mul_gaussian`
  and follows its proof. If `‖q z‖ ≥ ε / 2` the pair is large. Otherwise the model `∂` of each
  reading is `G z • (∂qᵢ(z) + qᵢ(z) • μ z)` (`SymplecticGeometry.modelDel_mul_gaussian`); the
  terms `qᵢ(z) • μ z` have norm at most `‖q z‖ / 2`, so
  `ContinuousLinearMap.inv_rightInverseNorm_sub_norm_le` keeps the reciprocal of the least norm
  of a right inverse of the pair of model `∂`s at least `3 ε / 16`, and
  `SymplecticGeometry.RescaledUnitaryCharts.inv_rightInverseNorm_prod_modelDel_sub_le` carries it
  to `SymplecticGeometry.pairOneZeroPart`, with errors of order `k ^ (-1 / 2)`.

## References

* [D. Auroux, *Asymptotically holomorphic families of symplectic submanifolds*][Auroux1997]
* [D. Auroux, *Symplectic 4-manifolds as branched coverings of ℂℙ²*][Auroux2000]
* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
-/

public section

open Metric TauCeti Bundle
open scoped Topology Manifold ContDiff

namespace SymplecticGeometry

variable {ι : Type*} [Fintype ι]

/-- If the covectors `Σ_i conj (y_i) ∂qᵢ(z)`, for the flat `∂` of the components of
`q : StdSpace ι → ℂ²` at a point `z` where `q` is differentiable, are bounded below by `ε ‖y‖`
with `ε > 0`, then the real-linear map `v ↦ (∂q₀(z) v, ∂q₁(z) v)` to `ℂ × ℂ` has a right inverse
of norm at most `2 / ε`. -/
theorem exists_comp_prod_flatDel_eq_id_and_norm_le {q : StdSpace ι → EuclideanSpace ℂ (Fin 2)}
    {z : StdSpace ι} (hq : DifferentiableAt ℝ q z) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ y : EuclideanSpace ℂ (Fin 2),
      ε * ‖y‖ ≤ ‖∑ i, starRingEnd ℂ (y i) • flatDel (fun u ↦ q u i) z‖) :
    ∃ g : ℂ × ℂ →L[ℝ] StdSpace ι,
      ((flatDel (fun u ↦ q u 0) z).prod (flatDel (fun u ↦ q u 1) z)) ∘L g =
        ContinuousLinearMap.id ℝ (ℂ × ℂ) ∧ ‖g‖ ≤ 2 * ε⁻¹ := by
  set e := complexToRealEuclideanIsometry ι
  set u := e.symm z
  have heu : e u = z := e.apply_symm_apply z
  have hqu : DifferentiableAt ℝ q (e u) := heu ▸ hq
  set A := wirtingerDeriv (q ∘ e) u
  obtain ⟨g₀, hg₀, hg₀ε⟩ :=
    ContinuousLinearMap.exists_comp_eq_id_and_norm_le_of_forall_mul_norm_le_norm_adjoint A hε
      fun y ↦ by
        rw [norm_adjoint_wirtingerDeriv_comp_complexToRealEuclideanIsometry_apply hqu, heu]
        exact h y
  -- The map `ℂ × ℂ → ℂ²`, of norm at most `2` from the maximum norm to the `L²` norm.
  set P : ℂ × ℂ →L[ℝ] EuclideanSpace ℂ (Fin 2) :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).smulRight (EuclideanSpace.single 0 (1 : ℂ)) +
      (ContinuousLinearMap.snd ℝ ℂ ℂ).smulRight (EuclideanSpace.single 1 (1 : ℂ))
  have hP (w : ℂ × ℂ) : P w = w.1 • EuclideanSpace.single 0 (1 : ℂ) +
      w.2 • EuclideanSpace.single 1 (1 : ℂ) := rfl
  have hPn : ‖P‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun w ↦ ?_
    rw [hP]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, PiLp.norm_single, PiLp.norm_single, norm_one,
      mul_one, mul_one, two_mul]
    exact add_le_add (norm_fst_le w) (norm_snd_le w)
  refine ⟨(e.toContinuousLinearEquiv : EuclideanSpace ℂ ι →L[ℝ] StdSpace ι) ∘L
    g₀.restrictScalars ℝ ∘L P, ?_, ?_⟩
  · refine ContinuousLinearMap.ext fun w ↦ ?_
    have hA (i : Fin 2) := wirtingerDeriv_comp_complexToRealEuclideanIsometry_euclidean_apply hqu
      (g₀ (P w)) i
    have hAg : A (g₀ (P w)) = P w := by
      rw [← ContinuousLinearMap.comp_apply, hg₀, ContinuousLinearMap.id_apply]
    rw [hAg, heu] at hA
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearMap.id_apply]
    rw [← hA 0, ← hA 1, hP]
    simp
  · calc _ ≤ ‖(e.toContinuousLinearEquiv : EuclideanSpace ℂ ι →L[ℝ] StdSpace ι)‖ *
          (‖g₀.restrictScalars ℝ‖ * ‖P‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 1 * (ε⁻¹ * 2) := by
          gcongr
          · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
          · rwa [ContinuousLinearMap.norm_restrictScalars]
      _ = 2 * ε⁻¹ := by ring

namespace RescaledUnitaryCharts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {P : M → Type*} [TopologicalSpace (Bundle.TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)] [∀ y, Nonempty (P y)]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}
  (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀)

/-- **A lower bound on the quotient of a pair by the Gaussian gives its transversality
quantity.** Let the metric of `M` be `g(u, w) = σ(u, J w)`, and `ρ₀ > 0`. For every `ε` and `B`,
for all large `k`, every centre `x`, every pair `s` of sections of `PowerBundle P k`, every
`q : StdSpace ι → ℂ²` and every `z` with `‖z‖ ≤ 1`: suppose that the reading of each component
`sᵢ` agrees near `z` with `qᵢ * exp (-‖·‖ ^ 2 / 4)`, that `q` is differentiable at `z`, that the
connection readings of both components have operator norm at most `B` at `z`, and that either
`ε ≤ ‖q z‖` or `ε ‖y‖ ≤ ‖Σ_i conj (y_i) ∂qᵢ(z)‖` for every `y ∈ ℂ²`, for `∂qᵢ(z) = flatDel qᵢ z`
the flat `∂` of the components. Then the transversality quantity of the pair
`SymplecticGeometry.pairTransversalityQuantity J α k s` at `(D.chart k x).symm z` is at least
`ε / 8`. -/
theorem eventually_div_eight_le_pairTransversalityQuantity_of_mul_gaussian
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) (ε B : ℝ) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ (x : M) (s : Π y, PowerBundle P k y × PowerBundle P k y)
      (q : StdSpace ι → EuclideanSpace ℂ (Fin 2)) (z : StdSpace ι), ‖z‖ ≤ 1 →
      D.reading k x (fun y ↦ (s y).1) =ᶠ[𝓝 z] (fun y ↦ q y 0 * Real.exp (-‖y‖ ^ 2 / 4)) →
      D.reading k x (fun y ↦ (s y).2) =ᶠ[𝓝 z] (fun y ↦ q y 1 * Real.exp (-‖y‖ ^ 2 / 4)) →
      DifferentiableAt ℝ q z →
      ‖D.connectionReading k x (fun y ↦ (s y).1) z‖ ≤ B →
      ‖D.connectionReading k x (fun y ↦ (s y).2) z‖ ≤ B →
      (ε ≤ ‖q z‖ ∨ ∀ y : EuclideanSpace ℂ (Fin 2),
        ε * ‖y‖ ≤ ‖∑ i, starRingEnd ℂ (y i) • flatDel (fun u ↦ q u i) z‖) →
      ε / 8 ≤ pairTransversalityQuantity J α k s ((D.chart k x).symm z) := by
  rcases le_or_gt ε 0 with hε | hε
  · exact Filter.Eventually.of_forall fun k x s _ _ _ _ _ _ _ _ _ ↦
      (by linarith : ε / 8 ≤ 0).trans (pairTransversalityQuantity_nonneg _ _ _)
  set C := max (D.bound 1) 0
  set B' := max B 0
  have hC : 0 ≤ C := le_max_right _ _
  have hB' : 0 ≤ B' := le_max_right _ _
  have hsqrt := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [Filter.eventually_ge_atTop k₀,
    (hsqrt.const_mul_atTop hρ₀).eventually_gt_atTop 1, hsqrt.eventually_gt_atTop (4 * C),
    hsqrt.eventually_gt_atTop (16 * C * B' / ε)] with
    k hk hkρ hk4 hk16 x s q z hz hf₁ hf₂ hq hB₁ hB₂ hor
  simp only [Function.comp_apply] at hkρ hk4 hk16
  have hk0 : 0 < √(k : ℝ) := hC.trans_lt (by linarith)
  have hzb : z ∈ ball (0 : StdSpace ι) (ρ₀ * √k) := mem_ball_zero_iff.2 (hz.trans_lt hkρ)
  have hGd : DifferentiableAt ℝ (fun y : StdSpace ι ↦ (Real.exp (-‖y‖ ^ 2 / 4) : ℂ)) z :=
    (contDiff_ofReal_gaussian (n := 1)).differentiable one_ne_zero z
  have hqi (i : Fin 2) : DifferentiableAt ℝ (fun u ↦ q u i) z := (differentiableAt_piLp 2).1 hq i
  have hs₁ : DifferentiableAt ℝ (D.reading k x fun y ↦ (s y).1) z :=
    ((hqi 0).mul hGd).congr_of_eventuallyEq hf₁
  have hs₂ : DifferentiableAt ℝ (D.reading k x fun y ↦ (s y).2) z :=
    ((hqi 1).mul hGd).congr_of_eventuallyEq hf₂
  set G := Real.exp (-‖z‖ ^ 2 / 4)
  have hG0 : 0 < G := Real.exp_pos _
  set a := ‖q z‖
  have ha : 0 ≤ a := norm_nonneg _
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg _
  have hqa (i : Fin 2) : ‖q z i‖ ≤ a := PiLp.norm_apply_le (q z) i
  -- On the closed unit ball the Gaussian is at least `3 / 4`.
  have hG : 3 / 4 ≤ G := by
    have := Real.add_one_le_exp (-‖z‖ ^ 2 / 4)
    nlinarith
  rcases le_or_gt (ε / 2) a with hqz | hqz
  · -- The pair itself is large: its norm is at least `G ‖q z‖ / 2`.
    refine le_trans ?_ (norm_le_pairTransversalityQuantity _ _ _)
    have hn (i : Fin 2) (r : Π y, PowerBundle P k y)
        (hr : D.reading k x r =ᶠ[𝓝 z] fun y ↦ q y i * Real.exp (-‖y‖ ^ 2 / 4)) :
        ‖r ((D.chart k x).symm z)‖ = G * ‖q z i‖ := by
      rw [← norm_reading, hr.eq_of_nhds, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hG0.le, mul_comm]
    have hsum : a ≤ ‖q z 0‖ + ‖q z 1‖ := by
      have hsq : a ^ 2 = ‖q z 0‖ ^ 2 + ‖q z 1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      refine (pow_le_pow_iff_left₀ ha (by positivity) two_ne_zero).1 ?_
      rw [hsq]
      nlinarith [norm_nonneg (q z 0), norm_nonneg (q z 1)]
    rw [Prod.norm_def, hn 0 _ hf₁, hn 1 _ hf₂]
    have h0 := le_max_left (G * ‖q z 0‖) (G * ‖q z 1‖)
    have h1 := le_max_right (G * ‖q z 0‖) (G * ‖q z 1‖)
    nlinarith
  · -- The `(1,0)`-part is quantitatively onto.
    have hadj : ∀ y : EuclideanSpace ℂ (Fin 2),
        ε * ‖y‖ ≤ ‖∑ i, starRingEnd ℂ (y i) • flatDel (fun u ↦ q u i) z‖ :=
      hor.resolve_left (by linarith)
    obtain ⟨g, hgF, hgn⟩ := exists_comp_prod_flatDel_eq_id_and_norm_le hq hε hadj
    set F := (flatDel (fun u ↦ q u 0) z).prod (flatDel (fun u ↦ q u 1) z)
    set Δ := (q z 0 • gaussianConnectionForm z).prod (q z 1 • gaussianConnectionForm z)
    set T := (modelDel (D.reading k x fun y ↦ (s y).1) z).prod
      (modelDel (D.reading k x fun y ↦ (s y).2) z)
    have hT : T = G • F + G • Δ := by
      ext1 v
      simp only [T, F, Δ, modelDel_congr_of_eventuallyEq hf₁, modelDel_congr_of_eventuallyEq hf₂,
        modelDel_mul_gaussian (hqi 0), modelDel_mul_gaussian (hqi 1)]
      simp [G, smul_add]
    have hΔ : ‖Δ‖ ≤ a / 2 := by
      have hi (i : Fin 2) : ‖q z i • gaussianConnectionForm z‖ ≤ a / 2 := by
        rw [norm_smul]
        calc ‖q z i‖ * ‖gaussianConnectionForm z‖ ≤ a * (1 / 2) := by
              gcongr
              · exact hqa i
              · exact (norm_gaussianConnectionForm_le z).trans (by linarith)
          _ = a / 2 := by ring
      rw [ContinuousLinearMap.opNorm_prod, Prod.norm_mk]
      exact max_le (hi 0) (hi 1)
    have hGF : G * ε / 2 ≤ (ContinuousLinearMap.rightInverseNorm (G • F))⁻¹ := by
      refine ContinuousLinearMap.le_inv_rightInverseNorm_of_norm_le (g := G⁻¹ • g) ?_ ?_
      · rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, hgF, smul_smul,
          mul_inv_cancel₀ hG0.ne', one_smul]
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hG0.le)]
        calc G⁻¹ * ‖g‖ ≤ G⁻¹ * (2 * ε⁻¹) := by gcongr
          _ = (G * ε / 2)⁻¹ := by field_simp
    have hTlow : G * ε / 2 - G * (a / 2) ≤ (ContinuousLinearMap.rightInverseNorm T)⁻¹ := by
      have h := ContinuousLinearMap.inv_rightInverseNorm_sub_norm_le (G • F) (G • Δ)
      rw [← hT, norm_smul, Real.norm_of_nonneg hG0.le] at h
      nlinarith
    have hup := D.inv_rightInverseNorm_prod_modelDel_sub_le hg hα hk hzb hs₁ hs₂
    rw [pairTransversalityQuantity_def]
    refine le_trans ?_ (le_max_right _ _)
    set t := C * ‖z‖ / √k
    set X := (2 * Real.pi * k) ^ (-1 / 2 : ℝ) *
      (ContinuousLinearMap.rightInverseNorm (pairOneZeroPart J α k s ((D.chart k x).symm z)))⁻¹
    set N := max ‖D.connectionReading k x (fun y ↦ (s y).1) z‖
      ‖D.connectionReading k x (fun y ↦ (s y).2) z‖
    have hX : 0 ≤ X := mul_nonneg (by positivity)
      (inv_nonneg.2 (ContinuousLinearMap.rightInverseNorm_nonneg _))
    have hN : N ≤ B' := max_le (hB₁.trans (le_max_left _ _)) (hB₂.trans (le_max_left _ _))
    have hN0 : 0 ≤ N := (norm_nonneg _).trans (le_max_left _ _)
    have htk : t * √k = C * ‖z‖ := div_mul_cancel₀ _ hk0.ne'
    have ht0 : 0 ≤ t := by positivity
    have ht1 : 4 * t ≤ 1 := by
      refine le_of_mul_le_mul_right ?_ hk0
      nlinarith
    have ht2 : 16 * (t * N) ≤ ε := by
      rw [div_lt_iff₀ hε] at hk16
      refine le_of_mul_le_mul_right ?_ hk0
      have : C * ‖z‖ * N ≤ C * B' := by
        calc C * ‖z‖ * N ≤ C * 1 * B' := by gcongr
          _ = C * B' := by ring
      nlinarith
    have hlow : 3 / 16 * ε ≤ G * ε / 2 - G * (a / 2) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right ht1 hX]

end RescaledUnitaryCharts

end SymplecticGeometry

end
