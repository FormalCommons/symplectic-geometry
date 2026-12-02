/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Modification.Annulus
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Modification.Dbar
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Modification.CentreDel
import SymplecticGeometry.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The change of a section near a zero of `∇′s` is quasiholomorphic on its chart ball

Let `s₁` be an asymptotically holomorphic sequence of sections, uniformly transverse to `∂` with
constant `η > 0`, and `a` a point where the `(1,0)`-part of `D_k s₁ k` vanishes. This file shows
that the change `s = s₁ k - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c (s₁ k))`
of `Complement/Modification/Local.lean` is quasiholomorphic on the image in `M` of the closed
ball of radius `r` of the chart at `a`, and that its `(1,0)`-part still vanishes at `a`: for every
`κ > 0` there is `r₀ > 0` such that, for `0 < r ≤ r₀` and `k` large, uniformly in `a`,
`‖(D_k s)^{0,1}‖ ≤ κ ‖(D_k s)^{1,0}‖` at every `(D.chart k a).symm z` with `‖z‖ ≤ r`, and
`(D_k s)^{1,0} ≠ 0` there when `0 < ‖z‖`. At the centre both parts vanish.

On the chart readings, the inner ball `‖z‖ ≤ r / 2` is covered by
`exists_norm_dbarReading_sub_smul_criticalPointCorrection_peakPair_le` and
`exists_sub_mul_norm_le_norm_delReading_change`: there `‖∂̄ s (z)‖ = O(k^(-1/2) ‖z‖)` while
`‖∂ s (z)‖ ≥ η ‖z‖ / 8`, so the ratio tends to `0` uniformly; at `z = 0` the first bound says
that `∂̄ s` vanishes. The closed annulus `r / 2 ≤ ‖z‖ ≤ r` is
`exists_norm_dbarReading_le_mul_norm_delReading_change`. The passage from the readings to `M` is
`norm_zeroOnePart_powerConnection_chart_symm_le_of_delReading`, which costs a factor
`√(card ι) √((1 + t) / (1 - t))` with `t = O(k^(-1/2))`, absorbed by applying the chart estimate
with a smaller constant, and `delReading_eq_zero_iff`. The vanishing of `(D_k s)^{1,0}` at the
centre is
`delReading_sub_smul_criticalPointCorrection_peakPair_zero` with `norm_delReading_zero`. The
argument follows that of `norm_dbarFunction_lt_norm_delFunction_of_mem_criticalBall` for the
pencil quotient.

## Main results

* `RescaledUnitaryCharts.exists_norm_dbarReading_le_mul_norm_delReading_change_of_le`: on the
  closed ball `‖z‖ ≤ r`, the readings satisfy `‖∂̄ s (z)‖ ≤ κ ‖∂ s (z)‖`, and `∂ s (z) ≠ 0`
  for `0 < ‖z‖`.
* `RescaledUnitaryCharts.exists_norm_zeroOnePart_le_mul_norm_oneZeroPart_change`: the same on
  `M`, for the `(0,1)`- and `(1,0)`-parts of `D_k s`, together with the vanishing of the
  `(1,0)`-part at the centre.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section B
* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
-/

public section

open Bundle TauCeti Metric
open scoped Manifold ContDiff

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

/-- **The changed section on the closed chart ball, read in the chart.** In the setting of
`exists_norm_dbarReading_le_mul_norm_delReading_change`, for every `κ > 0` there is `r₀ > 0`
such that, for every `0 < r ≤ r₀`, for `k` large, at every centre `a` where the `(1,0)`-part of
`D_k s₁ k` vanishes and every `z` with `‖z‖ ≤ r`, the changed section
`s = s₁ k - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c (s₁ k))` satisfies
`‖∂̄ s (z)‖ ≤ κ * ‖∂ s (z)‖`, and `∂ s (z) ≠ 0` if moreover `0 < ‖z‖`, read in the chart at
`a`. -/
theorem exists_norm_dbarReading_le_mul_norm_delReading_change_of_le
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {s₁ : ∀ k : ℕ, Π y, PowerBundle P k y} (hs : D.IsAsymptoticallyHolomorphic s₁)
    (htd : D.IsUniformlyTransverseDel η s₁) {c : ℂ} (hc : c ≠ 0)
    (hcs : ∀ᶠ k in Filter.atTop, ∀ y, ‖c • s₁ k y‖ ≤ 2) {κ : ℝ} (hκ : 0 < κ) :
    ∃ r₀ > 0, ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ᶠ k : ℕ in Filter.atTop, ∀ a : M,
      J.oneZeroPart (powerConnection α k (s₁ k) a) = 0 →
      ∀ z : StdSpace ι, ‖z‖ ≤ r →
        ‖D.dbarReading k a
            (s₁ k - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c (s₁ k))) z‖ ≤
          κ * ‖D.delReading k a
            (s₁ k - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c (s₁ k))) z‖ ∧
        (0 < ‖z‖ → D.delReading k a
          (s₁ k - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c (s₁ k))) z ≠ 0) := by
  obtain ⟨C₁, r₁, hr₁, hC₁⟩ :=
    D.exists_norm_dbarReading_sub_smul_criticalPointCorrection_peakPair_le hg hJ hα hρ₀ hs hc hcs
  obtain ⟨C₂, r₂, hr₂, hC₂⟩ :=
    D.exists_sub_mul_norm_le_norm_delReading_change hg hJ hα hρ₀ hη hs htd hc hcs
  obtain ⟨r₃, hr₃, hA⟩ :=
    D.exists_norm_dbarReading_le_mul_norm_delReading_change hg hJ hα hρ₀ hη hs htd hc hcs hκ
  refine ⟨min (min r₁ r₂) r₃, lt_min (lt_min hr₁ hr₂) hr₃, fun r hr hrr₀ ↦ ?_⟩
  simp only [le_min_iff] at hrr₀
  obtain ⟨⟨hrr₁, hrr₂⟩, hrr₃⟩ := hrr₀
  filter_upwards [hC₁, hC₂, hA r hr hrr₃,
    Real.eventually_mul_rpow_neg_half_lt C₂ (by positivity : 0 < η / 8),
    Real.eventually_mul_rpow_neg_half_lt |C₁| (by positivity : 0 < κ * (η / 8))]
    with k hC₁k hC₂k hAk hk₂ hk₁ a ha z hzr
  rcases lt_or_ge ‖z‖ (r / 2) with hz2 | hz2
  · -- The inner ball: `∂̄ s` is small against `∂ s`, which grows linearly; at the centre both
    -- vanish.
    set κk := (k : ℝ) ^ (-1 / 2 : ℝ)
    have hκk : 0 ≤ κk := Real.rpow_nonneg (Nat.cast_nonneg k) _
    have hb := hC₁k a ha r hr hrr₁ z hz2.le
    have hd := hC₂k a ha r hr hrr₂ z hz2.le
    have hdel : η / 8 * ‖z‖ ≤ ‖D.delReading k a
        (s₁ k - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c (s₁ k))) z‖ :=
      le_trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z)) hd
    have hbar : C₁ * κk * ‖z‖ ≤ κ * (η / 8) * ‖z‖ := by
      have : C₁ * κk ≤ |C₁| * κk := mul_le_mul_of_nonneg_right (le_abs_self _) hκk
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z)
    refine ⟨hb.trans (hbar.trans ?_), fun hz0 h0 ↦ ?_⟩
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hdel hκ.le
    · rw [h0, norm_zero] at hdel
      have : 0 < η / 8 * ‖z‖ := by positivity
      linarith
  · -- The closed annulus.
    exact (hAk a ha z hz2 hzr).imp_right fun h _ ↦ h

/-- **The changed section is quasiholomorphic on its chart ball.** Let `M` be a Hausdorff
boundaryless manifold with the metric `g(u, w) = σ(u, J w)` of a compatible pair, `α` a
connection form and `ρ₀ > 0`. Let `s₁` be asymptotically holomorphic and uniformly transverse to
`∂` with constant `η > 0`, and `c ≠ 0` with `‖c • s₁ k y‖ ≤ 2` everywhere for `k` large. For
every `κ > 0` there is `r₀ > 0` such that, for every `0 < r ≤ r₀`, for `k` large, at every
centre `a` where the `(1,0)`-part of `D_k s₁ k` vanishes, the changed section
`s = s₁ k - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c (s₁ k))` has
`J.oneZeroPart (powerConnection α k s a) = 0`, and at every `y = (D.chart k a).symm z` with
`‖z‖ ≤ r` it satisfies `‖J.zeroOnePart (powerConnection α k s y)‖ ≤
κ * ‖J.oneZeroPart (powerConnection α k s y)‖`, and `J.oneZeroPart (powerConnection α k s y) ≠ 0`
if moreover `0 < ‖z‖`. -/
theorem exists_norm_zeroOnePart_le_mul_norm_oneZeroPart_change
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {s₁ : ∀ k : ℕ, Π y, PowerBundle P k y} (hs : D.IsAsymptoticallyHolomorphic s₁)
    (htd : D.IsUniformlyTransverseDel η s₁) {c : ℂ} (hc : c ≠ 0)
    (hcs : ∀ᶠ k in Filter.atTop, ∀ y, ‖c • s₁ k y‖ ≤ 2) {κ : ℝ} (hκ : 0 < κ) :
    ∃ r₀ > 0, ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ᶠ k : ℕ in Filter.atTop, ∀ a : M,
      J.oneZeroPart (powerConnection α k (s₁ k) a) = 0 →
      J.oneZeroPart (powerConnection α k
          (s₁ k - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c (s₁ k))) a) = 0 ∧
      ∀ z : StdSpace ι, ‖z‖ ≤ r →
        ‖J.zeroOnePart (powerConnection α k
            (s₁ k - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c (s₁ k)))
            ((D.chart k a).symm z))‖ ≤
          κ * ‖J.oneZeroPart (powerConnection α k
            (s₁ k - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c (s₁ k)))
            ((D.chart k a).symm z))‖ ∧
        (0 < ‖z‖ → J.oneZeroPart (powerConnection α k
          (s₁ k - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c (s₁ k)))
          ((D.chart k a).symm z)) ≠ 0) := by
  set n := √(Fintype.card ι)
  have hn : 0 ≤ n := Real.sqrt_nonneg _
  set κ' := κ / (2 * (n + 1))
  have hκ' : 0 < κ' := by positivity
  obtain ⟨r₁, hr₁, hread⟩ :=
    D.exists_norm_dbarReading_le_mul_norm_delReading_change_of_le hg hJ hα hρ₀ hη hs htd hc hcs
      hκ'
  refine ⟨min r₁ 1, lt_min hr₁ one_pos, fun r hr hrr₀ ↦ ?_⟩
  obtain ⟨hrr₁, hr1⟩ := le_min_iff.1 hrr₀
  set Bm := max (D.bound 1) 0
  filter_upwards [hread r hr hrr₁, ((D.isAsymptoticallyHolomorphic_def s₁).1 hs).1,
    Filter.eventually_ge_atTop k₀, Filter.eventually_ne_atTop 0,
    Real.eventually_lt_mul_sqrt 1 hρ₀,
    Real.eventually_mul_rpow_neg_half_lt Bm (by norm_num : (0 : ℝ) < 1 / 2)]
    with k hreadk hsk hk hk0 hkρ hBk a ha
  set κk := (k : ℝ) ^ (-1 / 2 : ℝ)
  have hκk : 0 ≤ κk := Real.rpow_nonneg (Nat.cast_nonneg k) _
  set s := s₁ k - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c (s₁ k))
  have hs1 : ∀ y, ContDiffAt ℝ 1 (D.reading k y (s₁ k)) 0 := fun y ↦ (hsk y).1.of_le (by simp)
  have hsd : ∀ z : StdSpace ι, ‖z‖ < ρ₀ * √k → DifferentiableAt ℝ (D.reading k a s) z :=
    fun z hz ↦ (D.contDiffAt_reading_sub_smul_criticalPointCorrection_peakPair hk hk0 a hr hr1
      (by linarith) c hs1 hz).differentiableAt one_ne_zero
  refine ⟨?_, fun z hzr ↦ ?_⟩
  · -- The centre: the reading of `∂ s` vanishes at `0`.
    have h0 := D.delReading_sub_smul_criticalPointCorrection_peakPair_zero hk hk0 a hr
      (by linarith) (by linarith) hc (s₁ k)
    have hnorm := D.norm_delReading_zero hg hα hρ₀ hk hk0 (hsd 0 (by rw [norm_zero]; linarith))
    rw [h0, norm_zero, eq_comm, mul_eq_zero] at hnorm
    rcases hnorm with h | h
    · exact absurd h (Real.rpow_pos_of_pos (by positivity) _).ne'
    · exact (ContinuousLinearMap.opNorm_zero_iff _).1 h
  -- A point of the closed ball.
  have hz1 : ‖z‖ ≤ 1 := by linarith
  have hzk : z ∈ ball (0 : StdSpace ι) (ρ₀ * √k) := mem_ball_zero_iff.2 (by linarith)
  have hszd := hsd z (mem_ball_zero_iff.1 hzk)
  obtain ⟨hb, hne⟩ := hreadk a ha z hzr
  set t := Bm * ‖z‖ / √k
  have htκ : t ≤ Bm * κk := by
    have hBm : 0 ≤ Bm := le_max_right _ _
    calc t = Bm * ‖z‖ * κk := by simp only [t, κk, div_eq_mul_inv, Real.inv_sqrt_eq_rpow]
      _ ≤ Bm * 1 * κk := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz1 hBm) hκk
      _ = Bm * κk := by ring
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 / 2 := htκ.trans_lt hBk
  have hsq : √((1 + t) / (1 - t)) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ (by linarith [ht1])]
    linarith [ht0, ht1]
  refine ⟨?_, fun hz0 h0 ↦ hne hz0 ?_⟩
  · -- The bound, carried to `M`.
    have hM := D.norm_zeroOnePart_powerConnection_chart_symm_le_of_delReading hg hα hk hzk hszd
      (by linarith [ht1]) (κ := 2 * κ') (by positivity) (by
        calc √((1 + t) / (1 - t)) * ‖D.dbarReading k a s z‖
            ≤ 2 * (κ' * ‖D.delReading k a s z‖) :=
              mul_le_mul hsq hb (norm_nonneg _) (by norm_num)
          _ = 2 * κ' * ‖D.delReading k a s z‖ := by ring)
    refine hM.trans (mul_le_mul_of_nonneg_right ?_ (ContinuousLinearMap.opNorm_nonneg _))
    calc n * (2 * κ') = κ * (n / (n + 1)) := by
          simp only [κ']
          field_simp
      _ ≤ κ := mul_le_of_le_one_right hκ.le ((div_le_one (by positivity)).2 (by linarith))
  · -- The `(1,0)`-part vanishes at `y` only where the reading of `∂ s` does.
    have hJz : ‖J.chartPushforward (D.chart k a).toOpenPartialHomeomorph z -
        stdComplexStructureCLM ι‖ < 1 :=
      (D.norm_chartPushforward_sub_le_of_norm_le_one hk a hzk hz1).trans_lt
        (hBk.trans (by norm_num))
    exact (D.delReading_eq_zero_iff hα hk hzk hszd hJz).2 h0

end RescaledUnitaryCharts

end SymplecticGeometry

end
