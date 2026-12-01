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
import SymplecticGeometry.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The derivative of `∂` at the centre of the change near a zero of `∇′s`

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

## Main results

* `SymplecticGeometry.RescaledUnitaryCharts.exists_sub_mul_norm_le_norm_fderiv_delReading_change`:
  the lower bound `(η - C k^(-1/2)) ‖v‖ ≤ ‖D(∂ s)(0) v‖` for the changed section.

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

omit [DecidableEq ι] in
/-- A complex number is its product with `exp (‖y‖ ^ 2 / 4)` and with `exp (-‖y‖ ^ 2 / 4)`. -/
private theorem eq_mul_exp_mul_exp_neg (w : ℂ) (y : StdSpace ι) :
    w = w * Real.exp (‖y‖ ^ 2 / 4) * Real.exp (-‖y‖ ^ 2 / 4) := by
  rw [mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, show ‖y‖ ^ 2 / 4 + -‖y‖ ^ 2 / 4 = 0 by ring,
    Real.exp_zero, Complex.ofReal_one, mul_one]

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
    rw [mul_assoc, mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
      show -‖y‖ ^ 2 / 4 + ‖y‖ ^ 2 / 4 = 0 by ring, Real.exp_zero, Complex.ofReal_one, mul_one]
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
  have hΔ := hCgk a s (s₁ k) q q₁ (fun y _ ↦ eq_mul_exp_mul_exp_neg _ y)
    (fun y _ ↦ eq_mul_exp_mul_exp_neg _ y) hqc hq₁c
  set L := fderiv ℝ (D.delReading k a s) 0
  set L₁ := fderiv ℝ (D.delReading k a (s₁ k)) 0
  have hlow : η * ‖v‖ ≤ ‖L₁ v‖ := by
    refine D.mul_norm_le_norm_fderiv_delReading_of_le_delTransversalityQuantity (htdk a) ?_ v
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
  have htri : ‖L₁ v‖ ≤ ‖L v‖ + ‖(L - L₁) v‖ := by
    rw [sub_apply]
    exact norm_le_norm_add_norm_sub _ _
  have hfin := mul_le_mul_of_nonneg_right hΔ' (norm_nonneg v)
  have hop := (L - L₁).le_opNorm v
  rw [sub_mul]
  linarith

end RescaledUnitaryCharts

end SymplecticGeometry

end
