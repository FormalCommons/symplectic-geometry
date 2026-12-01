/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Modification.Local
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Transversality.Basic
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Modification.Dbar
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Transversality.ChartChange
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.CriticalPoint.Uniform
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.PeakFunction
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.PeakQuotient
import SymplecticGeometry.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# `∂` of the change near a zero of `∇′s`, at and near the centre

Let `s₁` be an asymptotically holomorphic sequence of sections that is uniformly transverse to
`∂` with constant `η > 0`, and let `a` be a point where the `(1,0)`-part of `D_k s₁ k` vanishes.
The change of `s₁ k` near `a` set up in `Complement/Modification/Local.lean` is
`s = s₁ k - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c (s₁ k))`. This file shows
that the change keeps the derivative at the centre of the reading of `∂` bounded below by
`η - C k^(-1/2)`, with `C` independent of `k`, of `a` and of the radius `0 < r ≤ r₀`.

Write the readings of `s` and of `s₁ k` near the centre as `q * G` and `q₁ * G`, for the Gaussian
`G = exp (-‖·‖ ^ 2 / 4)`. Then `q` is `c⁻¹` times the quadratic model of the pencil quotient
(`reading_sub_smul_criticalPointCorrection_peakPair_eventuallyEq`) and `q₁` is `c⁻¹` times the
pencil quotient itself (`reading_mul_exp_eventuallyEq_quotientReading_peakPair`). Their
difference vanishes at the centre, and its derivatives of order one and two there are
`O(k^(-1/2))` (`exists_norm_quotientReading_sub_quotientModel_le_uniform` at `z = 0`). The
`2`-jet of `q₁` at the centre is bounded by asymptotic holomorphy, so
`exists_norm_fderiv_delReading_sub_fderiv_delReading_zero_le` puts the derivatives at the centre
of the readings of `∂ s` and `∂ s₁` within `O(k^(-1/2))` of each other. For `s₁`, the reading of
`∂` vanishes at the centre (`norm_delReading_zero`), so uniform transversality bounds its
derivative there below by `η`
(`mul_norm_le_norm_fderiv_delReading_of_le_delTransversalityQuantity`).

The same lower bound then holds, with `η / 4` in place of `η`, for the reading of `∂ s` itself
on the closed ball of radius `r / 2`, for `r₀` small. The reading of `∂ s` vanishes at the centre,
since there it is `∂` of `c⁻¹ f₀ G` for the quadratic model `f₀`, whose derivative vanishes at
`0`. On the open ball `delReading_mul_gaussian` splits it as `Φ + E`, with
`Φ w = G w • gaussianDel (1 / 2) (q ∘ e) (e.symm w)` and the `1`-jet of `E` of order `k^(-1/2)`;
the `2`-jet of `Φ` is bounded uniformly, by `exists_jetNormAt_gaussianDel_le` and the bound
`exists_jetNormAt_quotientModel_peakPair_le_uniform` on the jets of `f₀`. The mean value
inequality for `fderiv ℝ Φ`, then for the reading of `∂ s`
(`Convex.norm_image_sub_le_of_norm_fderiv_le'`), compares the reading with its derivative at the
centre, and the bound on the sphere of radius `r / 2` follows by continuity.

## Main results

* `SymplecticGeometry.RescaledUnitaryCharts.exists_sub_mul_norm_le_norm_fderiv_delReading_change`:
  the lower bound `(η - C k^(-1/2)) ‖v‖ ≤ ‖D(∂ s)(0) v‖` for the changed section.
* `SymplecticGeometry.RescaledUnitaryCharts.exists_sub_mul_norm_le_norm_delReading_change`:
  the lower bound `(η / 4 - C k^(-1/2)) ‖z‖ ≤ ‖∂ s (z)‖` for `‖z‖ ≤ r / 2`.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section B
* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
-/

public section

open Bundle TauCeti Metric
open scoped Manifold ContDiff Topology

namespace SymplecticGeometry

namespace RescaledUnitaryCharts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}
  (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀)

variable [T2Space M] [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- **The derivative of `∂` at the centre of the change.** Let the metric of `M` be
`g(u, w) = σ(u, J w)` for a compatible `J`, let `ρ₀ > 0` and `η > 0`, and let `s₁` be an
asymptotically holomorphic sequence of sections, uniformly transverse to `∂` with constant `η`.
Let `c ≠ 0` with `‖c • s₁ k y‖ ≤ 2` everywhere for `k` large. There are `C` and `r₀ > 0` such
that, for `k` large, at every centre `a` where the `(1,0)`-part of `D_k s₁ k` vanishes, for every
`0 < r ≤ r₀` and every `v`, the changed section
`s = s₁ k - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c (s₁ k))` satisfies
`(η - C * k ^ (-1/2)) * ‖v‖ ≤ ‖D(∂ s)(0) v‖`, for `∂ s` read in the chart centred at `a`
(`SymplecticGeometry.RescaledUnitaryCharts.delReading`). The factor in front of `η` is `1`. -/
theorem exists_sub_mul_norm_le_norm_fderiv_delReading_change
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {s₁ : ∀ k : ℕ, Π y, PowerBundle P k y} (hs : D.IsAsymptoticallyHolomorphic s₁)
    (htd : D.IsUniformlyTransverseDel η s₁) {c : ℂ} (hc : c ≠ 0)
    (hcs : ∀ᶠ k in Filter.atTop, ∀ y, ‖c • s₁ k y‖ ≤ 2) :
    ∃ C : ℝ, ∃ r₀ > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ a : M,
      J.oneZeroPart (powerConnection α k (s₁ k) a) = 0 → ∀ r : ℝ, 0 < r → r ≤ r₀ →
        ∀ v : StdSpace ι, (η - C * (k : ℝ) ^ (-1 / 2 : ℝ)) * ‖v‖ ≤
          ‖fderiv ℝ (D.delReading k a
            (s₁ k - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c (s₁ k)))) 0 v‖ := by
  obtain ⟨Cg, hCg0, hCg⟩ := D.exists_norm_fderiv_delReading_sub_fderiv_delReading_zero_le hρ₀
  obtain ⟨R, hR, CE, hE⟩ := D.exists_norm_quotientReading_sub_quotientModel_le_uniform hg hJ hα
    hρ₀ one_pos (t := fun k a ↦ D.peakPair k a c (s₁ k))
    (fun x ↦ D.isAsymptoticallyHolomorphic_peakPair_fst hg hJ hα hρ₀ c s₁ x)
    (fun x ↦ IsAsymptoticallyHolomorphic.peakPair_snd D hs c x)
  have hs' := (D.isAsymptoticallyHolomorphic_def s₁).1 hs
  obtain ⟨B, hB⟩ := hs'.2 2
  set K := jetNormAt ℝ 2 (fun y : StdSpace ι ↦ (Real.exp (‖y‖ ^ 2 / 4) : ℂ)) 0
  set n := (Fintype.card ι : ℝ)
  set C' := ‖c⁻¹‖ * (2 * |CE|)
  refine ⟨Cg * (2 * (4 * B * K) + C') + 3 / 2 * n * C', 2, two_pos, ?_⟩
  filter_upwards [hCg, hE, hB, hs'.1, D.eventually_half_le_norm_peakPair_self hρ₀ c hcs,
    D.isUniformlyTransverseDel_def.1 htd,
    Filter.eventually_ge_atTop k₀, Filter.eventually_ne_atTop 0,
    Real.eventually_lt_mul_sqrt 1 hρ₀]
    with k hCgk hEk hBk hsk hnk htdk hk hk0 hkρ a ha r hr hr2 v
  have hk1 : (k : ℝ) ^ (-1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk0) (by norm_num)
  set t := D.peakPair k a c (s₁ k)
  set s := s₁ k - c⁻¹ • D.criticalPointCorrection k a r 0 t
  have hsd : DifferentiableAt ℝ (D.reading k a (s₁ k)) 0 :=
    (hsk a).1.differentiableAt (by simp)
  -- The error of the quadratic model and its first two derivatives at the centre.
  obtain ⟨e0, e1, e2⟩ := hEk a (hnk a).1 (hnk a).2
    (D.delFunction_pencilQuotient_peakPair_eq_zero hg hα hρ₀ hk hk0 a c hsd ha) 0
    (mem_ball_self hR)
  set Er := D.quotientReading k a t - D.quotientModel k a t 0
  have hJE : jetNormAt ℝ 2 Er 0 ≤ 2 * (CE * (k : ℝ) ^ (-1 / 2 : ℝ)) := by
    have h : jetNormAt ℝ 2 Er 0 = ‖Er 0‖ + ‖fderiv ℝ Er 0‖ + ‖iteratedFDeriv ℝ 2 Er 0‖ := by
      simp [jetNormAt_def, Finset.sum_range_succ, norm_iteratedFDeriv_one]
    rw [norm_zero] at e0 e1 e2
    have h0 : CE * ((k : ℝ) ^ (-1 / 2 : ℝ) * 0 + 0 ^ 3) = 0 := by ring
    have h1 : CE * ((k : ℝ) ^ (-1 / 2 : ℝ) + 0 ^ 2) = CE * (k : ℝ) ^ (-1 / 2 : ℝ) := by ring
    have h2 : CE * ((k : ℝ) ^ (-1 / 2 : ℝ) + 0) = CE * (k : ℝ) ^ (-1 / 2 : ℝ) := by ring
    rw [h0] at e0
    rw [h1] at e1
    rw [h2] at e2
    linarith
  -- The readings divided by the Gaussian, and their germs at the centre.
  set q₁ : StdSpace ι → ℂ := fun y ↦ D.reading k a (s₁ k) y * Real.exp (‖y‖ ^ 2 / 4)
  set q : StdSpace ι → ℂ := fun y ↦ D.reading k a s y * Real.exp (‖y‖ ^ 2 / 4)
  have hr1 : r / 2 < ρ₀ * √k := by linarith
  have hq₁e : q₁ =ᶠ[𝓝 0] _ :=
    D.reading_mul_exp_eventuallyEq_quotientReading_peakPair hρ₀ hk hk0 a hc (s₁ k)
  have hqe : q =ᶠ[𝓝 0] fun y ↦ c⁻¹ * D.quotientModel k a t 0 y := by
    filter_upwards [D.reading_sub_smul_criticalPointCorrection_peakPair_eventuallyEq hk hk0 a hr2
      hr1 hc (s₁ k) (z := 0) (by simpa using half_pos hr)] with y h
    simp only [q, s, t, h, Pi.smul_apply, smul_eq_mul]
    rw [mul_assoc, mul_assoc, mul_comm (Real.exp (-‖y‖ ^ 2 / 4) : ℂ),
      ofReal_exp_norm_sq_div_four_mul_ofReal_exp_neg_norm_sq_div_four, mul_one]
  have hq₁c : ContDiffAt ℝ 2 q₁ 0 :=
    ((hsk a).1.of_le (by simp)).mul
      contDiff_ofReal_exp_norm_sq_div_four.contDiffAt
  have hqc : ContDiffAt ℝ 2 q 0 :=
    (contDiffAt_const.mul (D.contDiff_quotientModel k a t 0).contDiffAt).congr_of_eventuallyEq
      hqe
  have hdq : q - q₁ =ᶠ[𝓝 0] (-c⁻¹) • Er := by
    filter_upwards [hqe, hq₁e] with y h h'
    simp only [Pi.sub_apply, Pi.smul_apply, h, h', Er, smul_eq_mul]
    ring
  -- Bounds on the `2`-jets at the centre.
  have hJd : jetNormAt ℝ 2 (q - q₁) 0 ≤ C' * (k : ℝ) ^ (-1 / 2 : ℝ) := by
    rw [jetNormAt_congr_of_eventuallyEq 2 hdq, jetNormAt_smul, norm_neg]
    calc ‖c⁻¹‖ * jetNormAt ℝ 2 Er 0 ≤ ‖c⁻¹‖ * (2 * (|CE| * (k : ℝ) ^ (-1 / 2 : ℝ))) := by
          gcongr
          exact hJE.trans (by gcongr; exact le_abs_self CE)
      _ = C' * (k : ℝ) ^ (-1 / 2 : ℝ) := by simp only [C']; ring
  have hK : 0 ≤ K := jetNormAt_nonneg _ _ _
  have hb : jetNormAt ℝ 2 (D.reading k a (s₁ k)) 0 ≤ B := by
    have h := (hBk a).1
    rwa [jetNorm_def] at h
  have hJ₁ : jetNormAt ℝ 2 q₁ 0 ≤ 4 * B * K := by
    have h : jetNormAt ℝ 2 q₁ 0 ≤ 2 ^ 2 * jetNormAt ℝ 2 (D.reading k a (s₁ k)) 0 * K :=
      jetNormAt_fun_mul_le ((hsk a).1.of_le (by simp))
        (contDiff_ofReal_exp_norm_sq_div_four (E := StdSpace ι) (n := 2)).contDiffAt
    calc jetNormAt ℝ 2 q₁ 0 ≤ 2 ^ 2 * jetNormAt ℝ 2 (D.reading k a (s₁ k)) 0 * K := h
      _ ≤ 2 ^ 2 * B * K := by gcongr
      _ = 4 * B * K := by norm_num
  have hJq : jetNormAt ℝ 2 q 0 ≤ 4 * B * K + C' := by
    have h := jetNormAt_add_le (f := q₁) (g := q - q₁) hq₁c (hqc.sub hq₁c)
    rw [add_sub_cancel] at h
    have : C' * (k : ℝ) ^ (-1 / 2 : ℝ) ≤ C' := mul_le_of_le_one_right (by positivity) hk1
    linarith
  -- The comparison of `∂ s` and `∂ s₁` at the centre.
  have hG (w : ℂ) (y : StdSpace ι) :
      w = w * Real.exp (‖y‖ ^ 2 / 4) * Real.exp (-‖y‖ ^ 2 / 4) := by
    rw [mul_assoc, ofReal_exp_norm_sq_div_four_mul_ofReal_exp_neg_norm_sq_div_four, mul_one]
  have hΔ := hCgk a s (s₁ k) q q₁ (fun y _ ↦ hG _ y) (fun y _ ↦ hG _ y) hqc hq₁c
  set L := fderiv ℝ (D.delReading k a s) 0
  set L₁ := fderiv ℝ (D.delReading k a (s₁ k)) 0
  have hlow (u : StdSpace ι) : η * ‖u‖ ≤ ‖L₁ u‖ := by
    refine D.mul_norm_le_norm_fderiv_delReading_of_le_delTransversalityQuantity (htdk a) ?_ u
    rw [D.norm_delReading_zero hg hα hρ₀ hk hk0 hsd, ha]
    exact lt_of_eq_of_lt (by simp) hη
  have hCk : 0 ≤ Cg * (k : ℝ) ^ (-1 / 2 : ℝ) := by positivity
  have hn : (0 : ℝ) ≤ 3 / 2 * n := by positivity
  have hΔ' : ‖L - L₁‖ ≤
      (Cg * (2 * (4 * B * K) + C') + 3 / 2 * n * C') * (k : ℝ) ^ (-1 / 2 : ℝ) := by
    have h₁ := mul_le_mul_of_nonneg_left (add_le_add hJq hJ₁) hCk
    have h₂ := mul_le_mul_of_nonneg_left hJd hn
    have : (Cg * (2 * (4 * B * K) + C') + 3 / 2 * n * C') * (k : ℝ) ^ (-1 / 2 : ℝ) =
        Cg * (k : ℝ) ^ (-1 / 2 : ℝ) * (4 * B * K + C' + 4 * B * K) +
          3 / 2 * n * (C' * (k : ℝ) ^ (-1 / 2 : ℝ)) := by ring
    rw [this]
    exact hΔ.trans (add_le_add h₁ h₂)
  have h := ContinuousLinearMap.sub_mul_norm_le_norm_add_apply hlow hΔ' v
  rwa [add_sub_cancel] at h
/-- **`∂` of the changed section on the inner ball.** In the setting of
`exists_sub_mul_norm_le_norm_fderiv_delReading_change`, there are `C` and `r₀ > 0` such that, for
`k` large, at every centre `a` where the `(1,0)`-part of `D_k s₁ k` vanishes, for every
`0 < r ≤ r₀` and every `z` with `‖z‖ ≤ r / 2`, the reading at `a` of `∂` of the changed section
`s = s₁ k - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c (s₁ k))` satisfies
`(η / 4 - C * k ^ (-1/2)) * ‖z‖ ≤ ‖∂ s (z)‖`.

The reading of `∂ s` vanishes at `0`, and by Taylor's formula it is its derivative at `0` up to
an error of order `‖z‖ ^ 2 + k ^ (-1/2) ‖z‖`; for `r₀` small, the first term is at most
`3 η / 4` times `‖z‖`. -/
theorem exists_sub_mul_norm_le_norm_delReading_change
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {s₁ : ∀ k : ℕ, Π y, PowerBundle P k y} (hs : D.IsAsymptoticallyHolomorphic s₁)
    (htd : D.IsUniformlyTransverseDel η s₁) {c : ℂ} (hc : c ≠ 0)
    (hcs : ∀ᶠ k in Filter.atTop, ∀ y, ‖c • s₁ k y‖ ≤ 2) :
    ∃ C : ℝ, ∃ r₀ > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ a : M,
      J.oneZeroPart (powerConnection α k (s₁ k) a) = 0 → ∀ r : ℝ, 0 < r → r ≤ r₀ →
        ∀ z : StdSpace ι, ‖z‖ ≤ r / 2 → (η / 4 - C * (k : ℝ) ^ (-1 / 2 : ℝ)) * ‖z‖ ≤
          ‖D.delReading k a
            (s₁ k - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c (s₁ k))) z‖ := by
  obtain ⟨C₀, r₁, hr₁, hC₀⟩ :=
    D.exists_sub_mul_norm_le_norm_fderiv_delReading_change hg hJ hα hρ₀ hη hs htd hc hcs
  obtain ⟨C₁, hC₁0, hC₁⟩ := D.delReading_mul_gaussian hρ₀
  obtain ⟨B, hB⟩ := D.exists_jetNormAt_quotientModel_peakPair_le_uniform hg hJ hα hρ₀ hs hcs
  obtain ⟨Kg, hKg⟩ := exists_jetNormAt_gaussianDel_le (σ := ι) (1 / 2 : ℝ) 1 2
  obtain ⟨BG, hBG0, hBG⟩ := exists_jetNormAt_le_of_isCompact (𝕜 := ℝ)
    (contDiff_ofReal_gaussian (E := StdSpace ι) (n := 2)) (isCompact_closedBall 0 1)
  set e := complexToRealEuclideanIsometry ι
  set Bq := ‖c⁻¹‖ * max B 0
  set K := 4 * BG * (max Kg 0 * Bq)
  have hK : 0 ≤ K := by positivity
  set C := C₀ + 2 * (C₁ * Bq)
  refine ⟨C, min r₁ (min 1 (3 * η / (2 * (K + 1)))), lt_min hr₁ (lt_min one_pos (by positivity)),
    ?_⟩
  filter_upwards [hC₀, hC₁, hB, ((D.isAsymptoticallyHolomorphic_def s₁).1 hs).1,
    Filter.eventually_ge_atTop k₀, Filter.eventually_ne_atTop 0,
    Real.eventually_lt_mul_sqrt 1 hρ₀]
    with k hC₀k hC₁k hBk hsk hk hk0 hkρ a ha r hr hrr₀ z hz
  have hrr₁ : r ≤ r₁ := hrr₀.trans (min_le_left _ _)
  have hr1 : r ≤ 1 := hrr₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrη : r ≤ 3 * η / (2 * (K + 1)) := hrr₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  set κ := (k : ℝ) ^ (-1 / 2 : ℝ)
  set t := D.peakPair k a c (s₁ k)
  set s := s₁ k - c⁻¹ • D.criticalPointCorrection k a r 0 t
  set f₀ := D.quotientModel k a t 0
  set F := D.delReading k a s
  set U := ball (0 : StdSpace ι) (r / 2)
  -- The reading of `s` near each point of `U`, and the reading divided by the Gaussian.
  have hre : ∀ w ∈ U, D.reading k a s =ᶠ[𝓝 w]
      c⁻¹ • fun y ↦ f₀ y * (Real.exp (-‖y‖ ^ 2 / 4) : ℂ) := fun w hw ↦
    D.reading_sub_smul_criticalPointCorrection_peakPair_eventuallyEq hk hk0 a (by linarith)
      (by linarith) hc (s₁ k) (mem_ball_zero_iff.1 hw)
  set q : StdSpace ι → ℂ := fun y ↦ D.reading k a s y * Real.exp (‖y‖ ^ 2 / 4)
  have hqG : ∀ y, D.reading k a s y = q y * Real.exp (-‖y‖ ^ 2 / 4) := fun y ↦ by
    simp only [q]
    rw [mul_assoc, ofReal_exp_norm_sq_div_four_mul_ofReal_exp_neg_norm_sq_div_four, mul_one]
  have hqe : ∀ w ∈ U, q =ᶠ[𝓝 w] c⁻¹ • f₀ := fun w hw ↦ by
    filter_upwards [hre w hw] with y h
    simp only [q, h, Pi.smul_apply, smul_eq_mul]
    rw [mul_assoc, mul_assoc, mul_comm (Real.exp (-‖y‖ ^ 2 / 4) : ℂ),
      ofReal_exp_norm_sq_div_four_mul_ofReal_exp_neg_norm_sq_div_four, mul_one]
  have hU1 : ∀ w ∈ U, ‖w‖ ≤ 1 := fun w hw ↦ by
    have := mem_ball_zero_iff.1 hw
    linarith
  have hUρ : ∀ w ∈ U, w ∈ (D.chart k a).target := fun w hw ↦
    D.ball_subset_target hk a (mem_ball_zero_iff.2 (by linarith [hU1 w hw]))
  have hqc : ∀ w ∈ U, ∀ n : ℕ, ContDiffAt ℝ n q w := fun w hw n ↦
    ((D.contDiff_quotientModel k a t 0).contDiffAt.const_smul c⁻¹).congr_of_eventuallyEq
      (hqe w hw)
  have hJq : ∀ w ∈ U, ∀ n : ℕ, jetNormAt ℝ n q w ≤ Bq := fun w hw n ↦ by
    rw [jetNormAt_congr_of_eventuallyEq n (hqe w hw), jetNormAt_smul]
    exact mul_le_mul_of_nonneg_left ((hBk a ha w (hU1 w hw) n).trans (le_max_left _ _))
      (norm_nonneg _)
  -- The Gaussian `∂` of `q`, and the error `E = F - Φ`.
  set g := gaussianDel (1 / 2) (q ∘ e)
  set Φ : StdSpace ι → EuclideanSpace ℂ ι := fun w ↦ (Real.exp (-‖w‖ ^ 2 / 4) : ℂ) • g (e.symm w)
  have hqec : ∀ w ∈ U, ∀ n : ℕ, ContDiffAt ℝ n (q ∘ e) (e.symm w) := fun w hw n ↦ by
    refine ContDiffAt.comp _ ?_ e.toContinuousLinearEquiv.contDiff.contDiffAt
    simpa using hqc w hw n
  have hgc : ∀ w ∈ U, ContDiffAt ℝ 2 (g ∘ e.symm) w := fun w hw ↦
    (contDiffAt_gaussianDel (1 / 2) (by exact_mod_cast hqec w hw 3)).comp w
      e.symm.toContinuousLinearEquiv.contDiff.contDiffAt
  have hΦc : ∀ w ∈ U, ContDiffAt ℝ 2 Φ w := fun w hw ↦
    contDiff_ofReal_gaussian.contDiffAt.smul (hgc w hw)
  have hΦJ : ∀ w ∈ U, jetNormAt ℝ 2 Φ w ≤ K := fun w hw ↦ by
    have h₁ := jetNormAt_fun_smul_le (contDiff_ofReal_gaussian (n := 2)).contDiffAt (hgc w hw)
    have h₂ : jetNormAt ℝ 2 (g ∘ e.symm) w ≤ max Kg 0 * Bq := by
      rw [jetNormAt_comp_linearIsometryEquiv]
      refine (hKg (by simpa using hU1 w hw) (by exact_mod_cast hqec w hw 3)).trans ?_
      rw [show 2 + 1 = 3 from rfl, ← jetNormAt_comp_linearIsometryEquiv,
        show (q ∘ e) ∘ e.symm = q by ext; simp]
      exact mul_le_mul (le_max_left _ _) (hJq w hw 3) (jetNormAt_nonneg _ _ _) (le_max_right _ _)
    have h₃ := hBG w (mem_closedBall_zero_iff.2 (hU1 w hw))
    calc _ ≤ 2 ^ 2 * jetNormAt ℝ 2 (fun y : StdSpace ι ↦ (Real.exp (-‖y‖ ^ 2 / 4) : ℂ)) w *
          jetNormAt ℝ 2 (g ∘ e.symm) w := h₁
      _ ≤ 2 ^ 2 * BG * (max Kg 0 * Bq) := by
          gcongr
          · exact jetNormAt_nonneg _ _ _
      _ = K := by simp only [K]; norm_num
  -- The reading of `∂ s` is differentiable on `U`, and the error has a small derivative there.
  have hFd : ∀ w ∈ U, DifferentiableAt ℝ F w := fun w hw ↦ by
    have hr2 : ContDiffAt ℝ (1 + 1) (D.reading k a s) w := by
      refine ContDiffAt.congr_of_eventuallyEq ?_ (hre w hw)
      exact ((D.contDiff_quotientModel k a t 0).contDiffAt.mul
        contDiff_ofReal_gaussian.contDiffAt).const_smul c⁻¹
    exact (D.contDiffAt_delReading (hUρ w hw) hr2).differentiableAt one_ne_zero
  have hΦd : ∀ w ∈ U, DifferentiableAt ℝ Φ w := fun w hw ↦
    (hΦc w hw).differentiableAt (by norm_num)
  have hE : ∀ w ∈ U, ‖fderiv ℝ F w - fderiv ℝ Φ w‖ ≤ C₁ * Bq * κ := fun w hw ↦ by
    have h : jetNormAt ℝ 1 (F - Φ) w ≤ C₁ * κ * jetNormAt ℝ 2 q w :=
      hC₁k a s q (fun y _ ↦ hqG y) w (mem_ball_zero_iff.2 (by linarith [hU1 w hw]))
      (by exact_mod_cast hqc w hw 2)
    have h' := (norm_fderiv_le_jetNormAt le_rfl _ w).trans h
    rw [fderiv_sub (hFd w hw) (hΦd w hw)] at h'
    refine h'.trans ?_
    calc C₁ * κ * jetNormAt ℝ 2 q w ≤ C₁ * κ * Bq := by gcongr; exact hJq w hw 2
      _ = C₁ * Bq * κ := by ring
  -- The derivative of `Φ` moves by at most `K ‖w‖` on `U`.
  have h0U : (0 : StdSpace ι) ∈ U := mem_ball_self (by positivity)
  have hΦ' : ∀ w ∈ U, ‖fderiv ℝ Φ w - fderiv ℝ Φ 0‖ ≤ K * ‖w‖ := fun w hw ↦ by
    have h := (convex_ball (0 : StdSpace ι) (r / 2)).norm_image_sub_le_of_norm_fderiv_le
      (f := fderiv ℝ Φ) (C := K)
      (fun u hu ↦ ((hΦc u hu).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
      (fun u hu ↦ (norm_fderiv_fderiv_le_jetNormAt le_rfl Φ u).trans (hΦJ u hu)) h0U hw
    simpa using h
  -- Taylor's formula at the centre.
  set L := fderiv ℝ F 0
  have hL : ∀ w ∈ U, ‖fderiv ℝ F w - L‖ ≤ 3 * η / 4 + 2 * (C₁ * Bq) * κ := fun w hw ↦ by
    have hw : ‖w‖ ≤ r / 2 := (mem_ball_zero_iff.1 hw).le
    have hKw : K * ‖w‖ ≤ 3 * η / 4 := by
      have h1 : K * ‖w‖ ≤ K * (3 * η / (4 * (K + 1))) := by
        gcongr
        calc ‖w‖ ≤ r / 2 := hw
          _ ≤ 3 * η / (2 * (K + 1)) / 2 := by gcongr
          _ = 3 * η / (4 * (K + 1)) := by field_simp; ring
      have h2 : K * (3 * η / (4 * (K + 1))) ≤ 3 * η / 4 := by
        have h3 : 3 * η / 4 - K * (3 * η / (4 * (K + 1))) = 3 * η / (4 * (K + 1)) := by
          field_simp
          ring
        have h4 : 0 ≤ 3 * η / (4 * (K + 1)) := by positivity
        linarith
      linarith
    have h : fderiv ℝ F w - L = (fderiv ℝ Φ w - fderiv ℝ Φ 0) +
        ((fderiv ℝ F w - fderiv ℝ Φ w) - (fderiv ℝ F 0 - fderiv ℝ Φ 0)) := by
      simp only [L]
      abel
    rw [h]
    refine (norm_add_le _ _).trans ?_
    have h₁ := hΦ' w (mem_ball_zero_iff.2 (by linarith [mem_ball_zero_iff.1 ‹w ∈ U›]))
    have h₂ := (norm_sub_le _ _).trans (add_le_add (hE w ‹w ∈ U›) (hE 0 h0U))
    linarith
  have hF0 : F 0 = 0 := by
    rw [← norm_eq_zero, D.norm_delReading_zero_eq_norm_modelDel hk,
      modelDel_congr_of_eventuallyEq (hre 0 h0U), modelDel_smul,
      modelDel_mul_gaussian ((D.contDiff_quotientModel (n := 1) k a t 0).differentiable
        one_ne_zero 0)]
    have hd : flatDel f₀ 0 = 0 := by
      ext v
      simp [f₀]
    have hG : gaussianConnectionForm (0 : StdSpace ι) = 0 := by
      ext v
      simp [gaussianConnectionForm_apply]
    rw [hd, hG, norm_eq_zero]
    ext v
    simp
  -- The bound on the open ball.
  have hopen : ∀ w ∈ U, (η / 4 - C * κ) * ‖w‖ ≤ ‖F w‖ := fun w hw ↦ by
    have h := (convex_ball (0 : StdSpace ι) (r / 2)).norm_image_sub_le_of_norm_fderiv_le'
      hFd hL h0U hw
    simp only [hF0, sub_zero] at h
    have h₀ := hC₀k a ha r hr hrr₁ w
    have h₁ := norm_sub_norm_le (L w) (F w)
    rw [norm_sub_rev] at h₁
    have : (η / 4 - C * κ) * ‖w‖ =
        (η - C₀ * κ) * ‖w‖ - (3 * η / 4 + 2 * (C₁ * Bq) * κ) * ‖w‖ := by
      simp only [C]
      ring
    linarith
  -- On the sphere of radius `r / 2`, by continuity.
  rcases hz.lt_or_eq with hz' | -
  · exact hopen z (mem_ball_zero_iff.2 hz')
  have hzρ : ‖z‖ < ρ₀ * √k := by linarith
  have hcont : ContinuousAt F z :=
    (D.contDiffAt_delReading (n := 0) (D.ball_subset_target hk a (mem_ball_zero_iff.2 hzρ))
      (D.contDiffAt_reading_sub_smul_criticalPointCorrection_peakPair (m := 1) hk hk0 a hr hr1
        (by linarith) c (fun y ↦ (hsk y).1.of_le (by simp)) hzρ)).continuousAt
  have hmem : z ∈ closure U := by
    rw [closure_ball 0 (by positivity : r / 2 ≠ 0)]
    exact mem_closedBall_zero_iff.2 hz
  exact ContinuousWithinAt.closure_le hmem
    (continuous_const.mul continuous_norm).continuousWithinAt hcont.norm.continuousWithinAt hopen

end RescaledUnitaryCharts

end SymplecticGeometry

end
