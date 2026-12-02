/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Modification.Local
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Transversality.Basic
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Modification.Dbar
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Modification.CentreDel
import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.CriticalPoint.Uniform
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.PeakFunction
import SymplecticGeometry.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The change of a section near a zero of `∇′s`: the annulus

Let `s₁` be an asymptotically holomorphic sequence of sections, uniformly transverse to `∂` with
constant `η > 0`, and `a` a point where the `(1,0)`-part of `D_k s₁ k` vanishes. The change of
`s₁ k` near `a` of `Complement/Modification/Local.lean` is
`s = s₁ k - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c (s₁ k))`. This file shows
that on the closed annulus `r / 2 ≤ ‖z‖ ≤ r` of the chart at `a`, where the cut-off of the
correction varies, `s` is still quasiholomorphic: for every `κ > 0` there is `r₀ > 0` such that, for
`0 < r ≤ r₀` and `k` large, `‖∂̄ s (z)‖ ≤ κ ‖∂ s (z)‖` and `∂ s (z) ≠ 0` there, uniformly in `a`.

The argument compares `s` with the change `s'` of radius `2 r`, whose reading on the ball of
radius `r` is that of the quadratic model, so that the inner-ball estimates of
`Complement/Modification/Dbar.lean` and `Complement/Modification/CentreDel.lean` hold for `s'`
on the whole annulus: `‖∂̄ s' (z)‖ ≤ C k^(-1/2) ‖z‖` and
`(η / 4 - C k^(-1/2)) ‖z‖ ≤ ‖∂ s' (z)‖`. On the ball of radius `r`, the reading of `s - s'` is
`c⁻¹` times the Gaussian `peakFunction k` times `h = q - f₀`, for `q` the pencil quotient of the
pair for `s` and `f₀` the quadratic model. The derivative of `h` is `O(k^(-1/2) + r ^ 2)` there
(`exists_norm_fderiv_quotientReading_sub_criticalPointCorrection_sub_quotientModel_le_uniform`
with `c = 0`), and `h` vanishes at the centre, so `h` itself is `O(k^(-1/2) + r ^ 2)`. The
`1`-jet of the reading of `s - s'` on the annulus is then `O(k^(-1/2) + r ^ 2)`, and so are its
`∂` and `∂̄` (`exists_jetNormAt_delReading_le`, `exists_jetNormAt_dbarReading_le_jetNormAt`).
Since `‖∂ s'‖ ≥ η r / 16` on the annulus, `r` small and then `k` large give the estimate on the
open annulus `r / 2 ≤ ‖z‖ < r`, by bounds on `‖∂̄ s‖` and `‖∂ s‖` that do not depend on `z`. These
bounds pass to the sphere `‖z‖ = r` by continuity of the readings (`contDiffAt_dbarReading`,
`contDiffAt_delReading`), along the segment from `z / 2` to `z`.

## Main results

* `RescaledUnitaryCharts.exists_norm_dbarReading_le_mul_norm_delReading_change`: on the closed
  annulus `r / 2 ≤ ‖z‖ ≤ r`, `‖∂̄ s (z)‖ ≤ κ ‖∂ s (z)‖` and `∂ s (z) ≠ 0`.
* `RescaledUnitaryCharts.exists_jetNormAt_reading_sub_change_two_mul_le`: on the ball of radius
  `r`, the reading of the difference of the changes of radius `r` and `2 r` is `C¹`, with
  `1`-jet `O(k^(-1/2) + r ^ 2)`.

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

/-- **The `1`-jet of the difference of two changes on the annulus.** In the setting of
`exists_norm_dbarReading_le_mul_norm_delReading_change`, there are `A` and `R > 0` such that, for
`k` large, at every centre `a` where the `(1,0)`-part of `D_k s₁ k` vanishes, for every
`0 < r ≤ R` and every `z` with `‖z‖ < r`, the reading at `a` of the difference of the changes of
radius `r` and `2 r` is `C¹` at `z`, with `1`-jet norm at most `A * (k ^ (-1/2) + r ^ 2)`. -/
theorem exists_jetNormAt_reading_sub_change_two_mul_le
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀)
    {s₁ : ∀ k : ℕ, Π y, PowerBundle P k y} (hs : D.IsAsymptoticallyHolomorphic s₁) {c : ℂ}
    (hc : c ≠ 0) (hcs : ∀ᶠ k in Filter.atTop, ∀ y, ‖c • s₁ k y‖ ≤ 2) :
    ∃ A, ∃ R > 0, ∀ᶠ k : ℕ in Filter.atTop, ∀ a : M,
      J.oneZeroPart (powerConnection α k (s₁ k) a) = 0 → ∀ r : ℝ, 0 < r → r ≤ R →
      ∀ z : StdSpace ι, ‖z‖ < r →
        ContDiffAt ℝ 1 (D.reading k a
          ((s₁ k - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c (s₁ k))) -
            (s₁ k - c⁻¹ • D.criticalPointCorrection k a (2 * r) 0 (D.peakPair k a c (s₁ k)))))
          z ∧
        jetNormAt ℝ 1 (D.reading k a
          ((s₁ k - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c (s₁ k))) -
            (s₁ k - c⁻¹ • D.criticalPointCorrection k a (2 * r) 0 (D.peakPair k a c (s₁ k)))))
          z ≤ A * ((k : ℝ) ^ (-1 / 2 : ℝ) + r ^ 2) := by
  obtain ⟨R₃, hR₃, C₃, hC₃⟩ :=
    D.exists_norm_fderiv_quotientReading_sub_criticalPointCorrection_sub_quotientModel_le_uniform
      hg hJ hα hρ₀ one_pos (t := fun k a ↦ D.peakPair k a c (s₁ k))
      (D.isAsymptoticallyHolomorphic_peakPair_fst hg hJ hα hρ₀ c s₁) (hs.peakPair_snd D c)
  obtain ⟨BP, hBP0, hBP⟩ := exists_jetNormAt_peakFunction_le_const (E := StdSpace ι) 1
  set C₃' := max C₃ 0
  refine ⟨2 * ‖c⁻¹‖ * BP * C₃', min R₃ (1 / 2), lt_min hR₃ (by norm_num), ?_⟩
  filter_upwards [hC₃, ((D.isAsymptoticallyHolomorphic_def s₁).1 hs).1,
    D.eventually_half_le_norm_peakPair_self hρ₀ c hcs, Filter.eventually_ge_atTop k₀,
    Filter.eventually_ne_atTop 0, Real.eventually_lt_mul_sqrt 1 hρ₀]
    with k hC₃k hsk hnk hk hk0 hkρ a ha r hr hrR z hz
  rw [le_min_iff] at hrR
  set κk := (k : ℝ) ^ (-1 / 2 : ℝ)
  set t := D.peakPair k a c (s₁ k)
  set f₀ := D.quotientModel k a t 0
  set s := s₁ k - c⁻¹ • D.criticalPointCorrection k a r 0 t
  set s' := s₁ k - c⁻¹ • D.criticalPointCorrection k a (2 * r) 0 t
  set q := D.quotientReading k a (D.peakPair k a c s)
  set h : StdSpace ι → ℂ := q - f₀
  have hdel := D.delFunction_pencilQuotient_peakPair_eq_zero hg hα hρ₀ hk hk0 a c
    ((hsk a).1.differentiableAt (by simp)) ha
  -- The derivative of `h` on the ball of radius `r`.
  have hq : q = D.quotientReading k a fun y ↦
      ((t y).1, (t y).2 - D.criticalPointCorrection k a r 0 t y) := by
    simp only [q, s, t, D.peakPair_sub_inv_smul k a hc]
  have hhd : ∀ w ∈ ball (0 : StdSpace ι) r,
      DifferentiableAt ℝ h w ∧ ‖fderiv ℝ h w‖ ≤ C₃' * (κk + r ^ 2) := by
    intro w hw
    obtain ⟨hd, hb⟩ := hC₃k a (hnk a).1 (hnk a).2 hdel r 0 hr hrR.1 w (mem_ball_zero_iff.1 hw)
    rw [norm_zero, zero_div, add_zero] at hb
    rw [← hq] at hd hb
    refine ⟨hd.sub ((D.contDiff_quotientModel (n := 1) k a t 0).differentiable one_ne_zero w),
      hb.trans ?_⟩
    gcongr
    exact le_max_left _ _
  -- `h` vanishes at the centre, so it is small on the ball.
  have hh0 : h 0 = 0 := by
    have := D.quotientReading_peakPair_sub_smul_eqOn hk hk0 a (by linarith) (by linarith) hc 0
      (s₁ k) (mem_closedBall_self (by linarith : (0 : ℝ) ≤ r / 2))
    simp only [h, Pi.sub_apply, q, s, t, f₀]
    rw [this, sub_self]
  have hzr : z ∈ ball (0 : StdSpace ι) r := mem_ball_zero_iff.2 hz
  have hhz : ‖h z‖ ≤ C₃' * (κk + r ^ 2) * ‖z‖ := by
    have := (convex_ball (0 : StdSpace ι) r).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw ↦ (hhd w hw).1) (fun w hw ↦ (hhd w hw).2) (mem_ball_self hr) hzr
    rwa [hh0, sub_zero, sub_zero] at this
  -- Near `z`, the reading of `s - s'` is `c⁻¹` times `h` times the Gaussian.
  have hkρ' : 2 * r < ρ₀ * √k := by linarith
  set g : StdSpace ι → ℂ := fun y ↦ c⁻¹ * (h y * peakFunction k y)
  have hg' : D.reading k a (s - s') =ᶠ[𝓝 z] g := by
    filter_upwards [isOpen_ball.mem_nhds hzr] with y hy
    have hy' := mem_ball_zero_iff.1 hy
    have hyρ : y ∈ ball (0 : StdSpace ι) (ρ₀ * √k) := mem_ball_zero_iff.2 (by linarith)
    have hy1 : ‖y‖ ≤ 1 := by linarith
    have hq' := D.quotientReading_peakPair_sub_smul_eqOn hk hk0 a (by linarith) (by linarith) hc
      0 (s₁ k) (mem_closedBall_zero_iff.2 (by linarith : ‖y‖ ≤ 2 * r / 2))
    rw [reading_sub, Pi.sub_apply, D.reading_eq_inv_mul_quotientReading_peakPair_mul hk hk0 a hc s
      hyρ hy1, D.reading_eq_inv_mul_quotientReading_peakPair_mul hk hk0 a hc s' hyρ hy1]
    simp only [s', t] at hq' ⊢
    rw [hq']
    simp only [g, h, Pi.sub_apply, q, s, t, f₀]
    ring
  -- The reading of `s - s'` is `C¹` at `z`.
  have hs1 : ∀ y, ContDiffAt ℝ 1 (D.reading k y (s₁ k)) 0 := fun y ↦ (hsk y).1.of_le (by simp)
  have hzρ : ‖z‖ < ρ₀ * √k := by linarith
  refine ⟨?_, ?_⟩
  · rw [reading_sub]
    exact (D.contDiffAt_reading_sub_smul_criticalPointCorrection_peakPair hk hk0 a hr
      (by linarith) (by linarith) c hs1 hzρ).sub
      (D.contDiffAt_reading_sub_smul_criticalPointCorrection_peakPair hk hk0 a (by linarith)
        (by linarith) hkρ' c hs1 hzρ)
  -- The `1`-jet of `g` at `z`.
  rw [jetNormAt_congr_of_eventuallyEq 1 hg']
  have hPd : DifferentiableAt ℝ (peakFunction (E := StdSpace ι) k) z :=
    (contDiff_peakFunction (n := 1) k).differentiable one_ne_zero z
  have hPz : ‖peakFunction k z‖ ≤ BP := (norm_le_jetNormAt 1 _ z).trans (hBP k z)
  have hP'z : ‖fderiv ℝ (peakFunction k) z‖ ≤ BP :=
    (norm_fderiv_le_jetNormAt le_rfl _ z).trans (hBP k z)
  have hgd : HasFDerivAt g (c⁻¹ • (h z • fderiv ℝ (peakFunction k) z +
      peakFunction k z • fderiv ℝ h z)) z :=
    (((hhd z hzr).1.hasFDerivAt.mul hPd.hasFDerivAt).const_mul c⁻¹)
  have hval : ‖g z‖ ≤ ‖c⁻¹‖ * (‖h z‖ * BP) := by
    simp only [g, norm_mul]
    gcongr
  have hder : ‖fderiv ℝ g z‖ ≤ ‖c⁻¹‖ * (‖h z‖ * BP + BP * ‖fderiv ℝ h z‖) := by
    rw [hgd.fderiv, norm_smul]
    gcongr
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul]
    · gcongr
    · gcongr
  rw [jetNormAt_succ, jetNormAt_zero]
  have hfz := (hhd z hzr).2
  have hE : 0 ≤ C₃' * (κk + r ^ 2) := by positivity
  have hhz' : ‖h z‖ ≤ C₃' * (κk + r ^ 2) / 2 := by
    have : C₃' * (κk + r ^ 2) * ‖z‖ ≤ C₃' * (κk + r ^ 2) * (1 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hE
    linarith
  calc ‖g z‖ + ‖fderiv ℝ g z‖
      ≤ ‖c⁻¹‖ * (‖h z‖ * BP) + ‖c⁻¹‖ * (‖h z‖ * BP + BP * ‖fderiv ℝ h z‖) :=
        add_le_add hval hder
    _ = ‖c⁻¹‖ * BP * (2 * ‖h z‖ + ‖fderiv ℝ h z‖) := by ring
    _ ≤ ‖c⁻¹‖ * BP * (2 * (C₃' * (κk + r ^ 2) / 2) + C₃' * (κk + r ^ 2)) :=
        mul_le_mul_of_nonneg_left (by gcongr) (mul_nonneg (norm_nonneg _) hBP0)
    _ = 2 * ‖c⁻¹‖ * BP * C₃' * (κk + r ^ 2) := by ring

/-- **The changed section on the annulus.** Let `M` be a Hausdorff boundaryless manifold with the
metric `g(u, w) = σ(u, J w)` of a compatible pair, `α` a connection form and `ρ₀ > 0`. Let `s₁` be
asymptotically holomorphic and uniformly transverse to `∂` with constant `η > 0`, and `c ≠ 0`
with `‖c • s₁ k y‖ ≤ 2` everywhere for `k` large. For every `κ > 0` there is `r₀ > 0` such that,
for every `0 < r ≤ r₀`, for `k` large, at every centre `a` where the `(1,0)`-part of `D_k s₁ k`
vanishes and every `z` with `r / 2 ≤ ‖z‖ ≤ r`, the changed section
`s = s₁ k - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c (s₁ k))` satisfies
`‖∂̄ s (z)‖ ≤ κ * ‖∂ s (z)‖` and `∂ s (z) ≠ 0`, read in the chart at `a`. -/
theorem exists_norm_dbarReading_le_mul_norm_delReading_change
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {s₁ : ∀ k : ℕ, Π y, PowerBundle P k y} (hs : D.IsAsymptoticallyHolomorphic s₁)
    (htd : D.IsUniformlyTransverseDel η s₁) {c : ℂ} (hc : c ≠ 0)
    (hcs : ∀ᶠ k in Filter.atTop, ∀ y, ‖c • s₁ k y‖ ≤ 2) {κ : ℝ} (hκ : 0 < κ) :
    ∃ r₀ > 0, ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ᶠ k : ℕ in Filter.atTop, ∀ a : M,
      J.oneZeroPart (powerConnection α k (s₁ k) a) = 0 →
      ∀ z : StdSpace ι, r / 2 ≤ ‖z‖ → ‖z‖ ≤ r →
        ‖D.dbarReading k a
            (s₁ k - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c (s₁ k))) z‖ ≤
          κ * ‖D.delReading k a
            (s₁ k - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c (s₁ k))) z‖ ∧
        D.delReading k a
          (s₁ k - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c (s₁ k))) z ≠ 0 := by
  obtain ⟨C₁, r₁, hr₁, hC₁⟩ :=
    D.exists_norm_dbarReading_sub_smul_criticalPointCorrection_peakPair_le hg hJ hα hρ₀ hs hc hcs
  obtain ⟨C₂, r₂, hr₂, hC₂⟩ :=
    D.exists_sub_mul_norm_le_norm_delReading_change hg hJ hα hρ₀ hη hs htd hc hcs
  obtain ⟨A, R, hR, hA⟩ := D.exists_jetNormAt_reading_sub_change_two_mul_le hg hJ hα hρ₀ hs hc hcs
  obtain ⟨Cb, hCb0, hCb⟩ := D.exists_jetNormAt_dbarReading_le_jetNormAt 0
  obtain ⟨Cd, hCd0, hCd⟩ := D.exists_jetNormAt_delReading_le 0
  set L := 2 * (Cb + Cd) * max A 0
  set r₀ := min (min (r₁ / 2) (r₂ / 2)) (min R (min (1 / 2) (κ * η / (64 * (κ + 1) * (L + 1)))))
  have hr₀ : 0 < r₀ := by positivity
  refine ⟨r₀, hr₀, fun r hr hrr₀ ↦ ?_⟩
  simp only [r₀, le_min_iff] at hrr₀
  obtain ⟨⟨hrr₁, hrr₂⟩, hrR, hr1, hrκ⟩ := hrr₀
  filter_upwards [hC₁, hC₂, hA, ((D.isAsymptoticallyHolomorphic_def s₁).1 hs).1,
    Filter.eventually_ge_atTop k₀, Filter.eventually_ne_atTop 0, Real.eventually_lt_mul_sqrt 1 hρ₀,
    Real.eventually_mul_rpow_neg_half_lt C₂ (by positivity : 0 < η / 8),
    Real.eventually_mul_rpow_neg_half_lt ((κ + 1) * L + |C₁|)
      (by positivity : 0 < κ * η * r / 32)]
    with k hC₁k hC₂k hAk hsk hk hk0 hkρ hk₂ hk₁ a ha z hz₁ hz₂
  set κk := (k : ℝ) ^ (-1 / 2 : ℝ)
  set t := D.peakPair k a c (s₁ k)
  set s := s₁ k - c⁻¹ • D.criticalPointCorrection k a r 0 t
  set s' := s₁ k - c⁻¹ • D.criticalPointCorrection k a (2 * r) 0 t
  have hs1 : ∀ y, ContDiffAt ℝ 1 (D.reading k y (s₁ k)) 0 := fun y ↦ (hsk y).1.of_le (by simp)
  -- On the open annulus, bounds on `∂̄ s` and `∂ s` that do not depend on the point.
  have hopen : ∀ w : StdSpace ι, r / 2 ≤ ‖w‖ → ‖w‖ < r →
      ‖D.dbarReading k a s w‖ ≤ |C₁| * κk + L * (κk + r ^ 2) ∧
        η * r / 16 - L * (κk + r ^ 2) ≤ ‖D.delReading k a s w‖ := by
    intro w hw₁ hw₂
    have hwρ : w ∈ ball (0 : StdSpace ι) (ρ₀ * √k) := mem_ball_zero_iff.2 (by linarith)
    have hw2 : ‖w‖ ≤ 2 * r / 2 := by linarith
    -- The estimates of the inner ball, for the change of radius `2 r`.
    have hb' := hC₁k a ha (2 * r) (by linarith) (by linarith) w hw2
    have hd' := hC₂k a ha (2 * r) (by linarith) (by linarith) w hw2
    -- The difference `s - s'` is small to first order.
    obtain ⟨hdc, hdj⟩ := hAk a ha r hr hrR w hw₂
    have hs'c : ContDiffAt ℝ 1 (D.reading k a s') w :=
      D.contDiffAt_reading_sub_smul_criticalPointCorrection_peakPair hk
        hk0 a (by linarith) (by linarith) (by linarith) c hs1 (mem_ball_zero_iff.1 hwρ)
    have hjd : jetNormAt ℝ 1 (D.reading k a (s - s')) w ≤ max A 0 * (κk + r ^ 2) :=
      hdj.trans (by gcongr; exact le_max_left _ _)
    have hL : ∀ C, C ≤ Cb + Cd →
        C * (1 + ‖w‖) * jetNormAt ℝ (0 + 1) (D.reading k a (s - s')) w ≤ L * (κk + r ^ 2) := by
      intro C hC
      have : C * (1 + ‖w‖) ≤ 2 * (Cb + Cd) := by nlinarith
      calc C * (1 + ‖w‖) * jetNormAt ℝ (0 + 1) (D.reading k a (s - s')) w
          ≤ 2 * (Cb + Cd) * (max A 0 * (κk + r ^ 2)) :=
            mul_le_mul this hjd (jetNormAt_nonneg _ _ _) (by positivity)
        _ = L * (κk + r ^ 2) := by ring
    have hbd : ‖D.dbarReading k a (s - s') w‖ ≤ L * (κk + r ^ 2) := by
      have h := hCb hk a (s - s') hwρ (by exact_mod_cast hdc)
      rw [jetNormAt_zero] at h
      exact h.trans (hL Cb (by linarith))
    have hdd : ‖D.delReading k a (s - s') w‖ ≤ L * (κk + r ^ 2) := by
      have h := hCd hk a (s - s') hwρ (by exact_mod_cast hdc)
      rw [jetNormAt_zero] at h
      exact h.trans (hL Cd (by linarith))
    -- Split `s = s' + (s - s')`.
    have hsplit : s = s' + (s - s') := (add_sub_cancel s' s).symm
    have hs'd := hs'c.differentiableAt one_ne_zero
    have hdd' := hdc.differentiableAt one_ne_zero
    have hbs : D.dbarReading k a s w = D.dbarReading k a s' w + D.dbarReading k a (s - s') w := by
      conv_lhs => rw [hsplit]
      exact D.dbarReading_add hs'd hdd'
    have hds : D.delReading k a s w = D.delReading k a s' w + D.delReading k a (s - s') w := by
      conv_lhs => rw [hsplit]
      exact D.delReading_add hs'd hdd'
    refine ⟨?_, ?_⟩
    · rw [hbs]
      refine (norm_add_le _ _).trans (add_le_add (hb'.trans ?_) hbd)
      calc C₁ * κk * ‖w‖ ≤ |C₁| * κk * ‖w‖ := by gcongr; exact le_abs_self _
        _ ≤ |C₁| * κk * 1 := by gcongr; linarith
        _ = |C₁| * κk := mul_one _
    · rw [hds]
      have h1 : η / 8 ≤ η / 4 - C₂ * κk := by linarith
      have h2 : η / 8 * (r / 2) ≤ (η / 4 - C₂ * κk) * ‖w‖ :=
        mul_le_mul h1 hw₁ (by positivity) (by linarith)
      have h3 := norm_sub_le (D.delReading k a s' w + D.delReading k a (s - s') w)
        (D.delReading k a (s - s') w)
      rw [add_sub_cancel_right] at h3
      linarith
  -- The same bounds at `z`, by continuity where `z` lies on the sphere of radius `r`.
  have hbounds : ‖D.dbarReading k a s z‖ ≤ |C₁| * κk + L * (κk + r ^ 2) ∧
      η * r / 16 - L * (κk + r ^ 2) ≤ ‖D.delReading k a s z‖ := by
    rcases hz₂.lt_or_eq with hz₂ | hz₂
    · exact hopen z hz₁ hz₂
    have hzt : z ∈ (D.chart k a).target :=
      D.ball_subset_target hk a (mem_ball_zero_iff.2 (by linarith))
    have hsc : ContDiffAt ℝ (0 + 1) (D.reading k a s) z := by
      rw [zero_add]
      exact D.contDiffAt_reading_sub_smul_criticalPointCorrection_peakPair hk hk0 a hr
        (by linarith) (by linarith) c hs1 (by linarith)
    -- The points `u • z` with `1 / 2 < u < 1` lie on the open annulus and tend to `z`.
    have hlim : Filter.Tendsto (fun u : ℝ ↦ u • z) (𝓝[<] 1) (𝓝 z) := by
      have : Filter.Tendsto (fun u : ℝ ↦ u • z) (𝓝 1) (𝓝 ((1 : ℝ) • z)) :=
        (continuous_id.smul continuous_const).tendsto 1
      rw [one_smul] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ u : ℝ in 𝓝[<] 1, r / 2 ≤ ‖u • z‖ ∧ ‖u • z‖ < r := by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with u hu
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hu.1]), hz₂]
      exact ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
    refine ⟨le_of_tendsto
      (((D.contDiffAt_dbarReading hzt hsc).continuousAt.norm).tendsto.comp hlim) ?_,
      ge_of_tendsto
      (((D.contDiffAt_delReading hzt hsc).continuousAt.norm).tendsto.comp hlim) ?_⟩
    · filter_upwards [hev] with u hu using (hopen _ hu.1 hu.2).1
    · filter_upwards [hev] with u hu using (hopen _ hu.1 hu.2).2
  -- The numerical estimate.
  obtain ⟨hub, hlb⟩ := hbounds
  have hrL : (κ + 1) * L * r ^ 2 ≤ κ * η * r / 64 := by
    have hpos : 0 < 64 * (κ + 1) * (L + 1) := by positivity
    have h1 : r * (64 * (κ + 1) * (L + 1)) ≤ κ * η := (le_div_iff₀ hpos).1 hrκ
    nlinarith
  have hmain : ‖D.dbarReading k a s z‖ < κ * ‖D.delReading k a s z‖ := by
    have := mul_le_mul_of_nonneg_left hlb hκ.le
    have hpos : 0 < κ * η * r := by positivity
    linarith
  exact ⟨hmain.le, fun h0 ↦ by
    rw [h0, norm_zero, mul_zero] at hmain
    exact absurd hmain (not_lt.2 (norm_nonneg _))⟩

end RescaledUnitaryCharts

end SymplecticGeometry

end
