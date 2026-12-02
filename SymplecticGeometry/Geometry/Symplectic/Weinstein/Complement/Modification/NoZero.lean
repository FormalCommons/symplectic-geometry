/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Modification.Local
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Basic
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Connectivity
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.CriticalPoint.Uniform
import SymplecticGeometry.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The change of a section near a zero of `∇′s` has no zero on its closed chart ball

Let `s₁` be an asymptotically holomorphic sequence of sections, uniformly transverse with
constant `η > 0`, and `a` a point where the `(1,0)`-part of `D_k s₁ k` vanishes. This file shows
that the change `s = s₁ k - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c (s₁ k))`
of `Complement/Modification/Local.lean` does not vanish on the image under `(D.chart k a).symm`
of the closed ball of radius `r`, for `r` small and then `k` large, uniformly in `a`. In
particular it does not vanish at `a`.

On that image, `η / 2 ≤ ‖s₁ k y‖`
(`IsUniformlyTransverse.exists_eventually_half_le_norm_chart_symm_of_oneZeroPart_eq_zero`), while
the correction is bounded by its `2`-jet norm (`RescaledUnitaryCharts.norm_le_jetNorm`), which is
`O(r + k ^ (-1/2) / r)` uniformly in the centre
(`RescaledUnitaryCharts.exists_jetNorm_criticalPointCorrection_le_uniform` with the shift `0`).
Taking `r` small and then `k` large makes `‖c⁻¹ • corr y‖ < η / 2`.

## Main results

* `IsUniformlyTransverse.exists_eventually_sub_smul_criticalPointCorrection_peakPair_ne_zero`:
  the change has no zero on the image of the closed chart ball of radius `r`.
* `IsUniformlyTransverse.exists_eventually_sub_smul_criticalPointCorrection_peakPair_self_ne_zero`:
  the change does not vanish at the centre.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section B
* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
-/

public section

open Bundle TauCeti Metric
open scoped Manifold ContDiff

namespace SymplecticGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}

variable [T2Space M] [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- **The change near a zero of `∇′s₁` has no zero on its closed chart ball.** Let `M` be a
Hausdorff boundaryless manifold with the metric `g(u, w) = σ(u, J w)` of a compatible pair, `α` a
connection form and `D` rescaled unitary charts of radius `ρ₀ > 0`. Let `s₁` be asymptotically
holomorphic and uniformly transverse with constant `η > 0`, and `c` with `‖c • s₁ k y‖ ≤ 2`
everywhere for `k` large. There is `r₀ > 0` such that, for every `0 < r ≤ r₀`, for `k` large, at
every centre `a` where the `(1,0)`-part of `D_k s₁ k` vanishes, the changed section
`s₁ k - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c (s₁ k))` vanishes nowhere on
`(D.chart k a).symm '' closedBall 0 r`. -/
theorem IsUniformlyTransverse.exists_eventually_sub_smul_criticalPointCorrection_peakPair_ne_zero
    (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀)
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {s₁ : ∀ k : ℕ, Π y, PowerBundle P k y} (hs : D.IsAsymptoticallyHolomorphic s₁)
    (ht : IsUniformlyTransverse J α η s₁) {c : ℂ}
    (hcs : ∀ᶠ k in Filter.atTop, ∀ y, ‖c • s₁ k y‖ ≤ 2) :
    ∃ r₀ > 0, ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ᶠ k : ℕ in Filter.atTop, ∀ a : M,
      J.oneZeroPart (powerConnection α k (s₁ k) a) = 0 →
      ∀ y ∈ (D.chart k a).symm '' closedBall 0 r,
        (s₁ k - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c (s₁ k))) y ≠ 0 := by
  obtain ⟨r₁, hr₁, hlow⟩ :=
    ht.exists_eventually_half_le_norm_chart_symm_of_oneZeroPart_eq_zero D hg hJ hα hρ₀ hη hs
  obtain ⟨R, hR, C, hC⟩ :=
    D.exists_jetNorm_criticalPointCorrection_le_uniform hg hJ hα hρ₀ one_pos
      (t := fun k a ↦ D.peakPair k a c (s₁ k))
      (D.isAsymptoticallyHolomorphic_peakPair_fst hg hJ hα hρ₀ c s₁) (hs.peakPair_snd D c)
  set A := ‖c⁻¹‖ * |C|
  have hA : 0 ≤ A := by positivity
  refine ⟨min (min r₁ R) (η / (8 * (A + 1))), lt_min (lt_min hr₁ hR) (by positivity),
    fun r hr hrr₀ ↦ ?_⟩
  simp only [le_min_iff] at hrr₀
  obtain ⟨⟨hrr₁, hrR⟩, hrη⟩ := hrr₀
  filter_upwards [hlow, hC, ((D.isAsymptoticallyHolomorphic_def s₁).1 hs).1,
    D.eventually_half_le_norm_peakPair_self hρ₀ c hcs, Filter.eventually_ge_atTop k₀,
    Filter.eventually_ne_atTop 0, Real.eventually_mul_rpow_neg_half_lt (A / r)
      (by positivity : 0 < η / 8)]
    with k hlowk hCk hsk hnk hk hk0 hAk a ha
  rintro _ ⟨z, hz, rfl⟩ h0
  set y := (D.chart k a).symm z
  set κk := (k : ℝ) ^ (-1 / 2 : ℝ)
  have hκk : 0 ≤ κk := Real.rpow_nonneg (Nat.cast_nonneg k) _
  -- The size of the correction at `y`.
  have hdel := D.delFunction_pencilQuotient_peakPair_eq_zero hg hα hρ₀ hk hk0 a c
    ((hsk a).1.differentiableAt (by simp)) ha
  have hcorr := (D.norm_le_jetNorm hk 2 _ y).trans
    (hCk a (hnk a).1 (hnk a).2 hdel r 0 hr hrR y)
  rw [norm_zero, zero_div, add_zero] at hcorr
  have hsmall : ‖c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c (s₁ k)) y‖ <
      η / 2 := by
    rw [norm_smul]
    have hb : C * (r + κk / r) ≤ |C| * (r + κk / r) :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    have h1 : A * r ≤ η / 8 := by
      calc A * r ≤ A * (η / (8 * (A + 1))) := mul_le_mul_of_nonneg_left hrη hA
        _ ≤ η / 8 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
    have h2 : A * (κk / r) < η / 8 := by
      calc A * (κk / r) = A / r * κk := by ring
        _ < η / 8 := hAk
    calc ‖c⁻¹‖ * ‖D.criticalPointCorrection k a r 0 (D.peakPair k a c (s₁ k)) y‖
        ≤ ‖c⁻¹‖ * (|C| * (r + κk / r)) :=
          mul_le_mul_of_nonneg_left (hcorr.trans hb) (norm_nonneg _)
      _ = A * r + A * (κk / r) := by ring
      _ < η / 2 := by linarith
  -- So the change cannot vanish where `η / 2 ≤ ‖s₁ k y‖`.
  have hy := hlowk a ha z (closedBall_subset_closedBall hrr₁ hz)
  rw [Pi.sub_apply, sub_eq_zero] at h0
  rw [h0] at hy
  exact (hy.trans_lt hsmall).false

/-- **The change near a zero of `∇′s₁` does not vanish at its centre.** Under the hypotheses of
`IsUniformlyTransverse.exists_eventually_sub_smul_criticalPointCorrection_peakPair_ne_zero`, there
is `r₀ > 0` such that, for every `0 < r ≤ r₀`, for `k` large, at every centre `a` where the
`(1,0)`-part of `D_k s₁ k` vanishes, the changed section
`s₁ k - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c (s₁ k))` does not vanish at
`a`. -/
theorem
    IsUniformlyTransverse.exists_eventually_sub_smul_criticalPointCorrection_peakPair_self_ne_zero
    (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀)
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {s₁ : ∀ k : ℕ, Π y, PowerBundle P k y} (hs : D.IsAsymptoticallyHolomorphic s₁)
    (ht : IsUniformlyTransverse J α η s₁) {c : ℂ}
    (hcs : ∀ᶠ k in Filter.atTop, ∀ y, ‖c • s₁ k y‖ ≤ 2) :
    ∃ r₀ > 0, ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ᶠ k : ℕ in Filter.atTop, ∀ a : M,
      J.oneZeroPart (powerConnection α k (s₁ k) a) = 0 →
        (s₁ k - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c (s₁ k))) a ≠ 0 := by
  obtain ⟨r₀, hr₀, h⟩ :=
    ht.exists_eventually_sub_smul_criticalPointCorrection_peakPair_ne_zero D hg hJ hα hρ₀ hη hs
      hcs
  refine ⟨r₀, hr₀, fun r hr hrr₀ ↦ ?_⟩
  filter_upwards [h r hr hrr₀, Filter.eventually_ge_atTop k₀] with k hk hk₀ a ha
  exact hk a ha a ⟨0, mem_closedBall_self hr.le, D.chart_symm_zero hk₀ a⟩

end SymplecticGeometry

end
