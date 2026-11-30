/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ChartSection
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.PeakFunction
import SymplecticGeometry.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Calculus.IteratedFDeriv.Bilinear
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.RescaledChart.Distance

/-!
# Cut-offs of radius `r` in a rescaled chart and the sections they cut off

To change a sequence of sections near finitely many points, Donaldson's construction of
Lefschetz pencils replaces, in the rescaled chart at each point, the reading of the section by a
model on a small ball of a fixed radius `r`, and glues the two with a cut-off. This file gives
the cut-off and the bound on the sections it produces.

For `r > 0`, `SymplecticGeometry.chartCutoff r` is the function `z ↦ χ (2 * ‖z‖ / r)`, for
`χ = SymplecticGeometry.peakCutoff`: it is smooth, takes values in `[0, 1]`, is `1` on the closed
ball of radius `r / 2` and vanishes off the open ball of radius `r`. Its `j`-th derivative is at
most `C / r ^ j`, by scaling.

Let `g` be `C^n` near the closed ball of radius `r ≤ 1`, with `j`-th derivative at most
`A * r ^ (n - j)` there for `j ≤ n`. By the Leibniz rule, each term of the `j`-th derivative of
`chartCutoff r • g` is at most a constant times `r ^ (-i) * A * r ^ (n - j + i) ≤ A`, so its
`n`-jet norm is at most `C * A`, with `C` independent of `r` and `g`. For complex `g`, extended
by zero from the rescaled chart at any point `x`, it gives for large `k` a section of
`PowerBundle P k` whose `n`-jet norm is at most `C * A` everywhere: at the points of the image of
the ball, the change of chart costs a factor `(1 + d) ^ (2 * n)` for the rescaled distance
`d ≤ √(3 / 2)` from `x`
(`SymplecticGeometry.RescaledUnitaryCharts.exists_jetNorm_sectionOfReading_chart_symm_le`), and
elsewhere the jets vanish.

## Main definitions

* `SymplecticGeometry.chartCutoff`: the cut-off of radius `r`.

## Main results

* `SymplecticGeometry.chartCutoff_eqOn_closedBall` and
  `SymplecticGeometry.support_chartCutoff`: it is `1` on the closed ball of radius `r / 2`, and
  its support is the open ball of radius `r`.
* `SymplecticGeometry.exists_norm_iteratedFDeriv_chartCutoff_le` and
  `SymplecticGeometry.exists_jetNormAt_chartCutoff_le`: its derivatives scale like powers of
  `r⁻¹`.
* `SymplecticGeometry.exists_jetNormAt_chartCutoff_smul_le`: the pointwise bound `C * A` on the
  `n`-jet norm of `chartCutoff r • g`.
* `SymplecticGeometry.norm_iteratedFDeriv_mul_le_of_le_mul_pow`: the bounds `A * r ^ (n - j)`
  on the derivatives of `g` pass, up to a constant, to `g * f` for `f` with bounded derivatives.
* `SymplecticGeometry.RescaledUnitaryCharts.exists_jetNorm_sectionOfReading_chartCutoff_mul_le`:
  the uniform bound `C * A` on the `n`-jet norms of the section extended by zero.
* `SymplecticGeometry.RescaledUnitaryCharts.contDiffAt_reading_sectionOfReading_chartCutoff_mul`:
  its readings are `C^m` at every centre when `g` is `C^m` near the closed ball.

## References

* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999].
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §7.4.
-/

public section

open Metric TauCeti Bundle
open scoped Manifold ContDiff Topology

namespace SymplecticGeometry

section Cutoff

variable {V : Type*} [NormedAddCommGroup V]

/-- The **cut-off of radius `r`**, `z ↦ χ (2 * ‖z‖ / r)` for the fixed cut-off
`χ = peakCutoff`: for `r > 0` it is `1` on the closed ball of radius `r / 2` and vanishes off the
open ball of radius `r`. -/
noncomputable def chartCutoff (r : ℝ) (z : V) : ℝ :=
  peakCutoff (2 * ‖z‖ / r)

theorem chartCutoff_def (r : ℝ) (z : V) : chartCutoff r z = peakCutoff (2 * ‖z‖ / r) :=
  (rfl)

/-- The cut-off of radius `r` is the scaled cut-off `z ↦ χ (‖z‖ / (r / 2))`. -/
theorem chartCutoff_eq_peakCutoff_norm_div (r : ℝ) (z : V) :
    chartCutoff r z = peakCutoff (‖z‖ / (r / 2)) := by
  rw [chartCutoff_def, div_div_eq_mul_div, mul_comm]

theorem chartCutoff_nonneg (r : ℝ) (z : V) : 0 ≤ chartCutoff r z :=
  peakCutoff_nonneg _

theorem chartCutoff_le_one (r : ℝ) (z : V) : chartCutoff r z ≤ 1 :=
  peakCutoff_le_one _

/-- The cut-off of radius `r` is `1` at the points of norm at most `r / 2`. -/
theorem chartCutoff_of_norm_le {r : ℝ} {z : V} (hz : ‖z‖ ≤ r / 2) : chartCutoff r z = 1 := by
  rw [chartCutoff_def]
  refine peakCutoff_of_le_one ?_
  rcases ((norm_nonneg z).trans hz).eq_or_lt with h | h
  · rw [show r = 0 by linarith, div_zero]
    exact zero_le_one
  · rw [div_le_one (by linarith)]
    linarith

/-- The cut-off of radius `r` is `1` on the closed ball of radius `r / 2`. -/
theorem chartCutoff_eqOn_closedBall (r : ℝ) :
    Set.EqOn (chartCutoff r) 1 (closedBall (0 : V) (r / 2)) :=
  fun _ hz ↦ chartCutoff_of_norm_le (mem_closedBall_zero_iff.1 hz)

theorem chartCutoff_ne_zero_iff {r : ℝ} (hr : 0 < r) {z : V} :
    chartCutoff r z ≠ 0 ↔ ‖z‖ < r := by
  rw [chartCutoff_def, peakCutoff_ne_zero_iff, div_lt_iff₀ hr]
  constructor <;> intro h <;> linarith

/-- The cut-off of radius `r > 0` vanishes at the points of norm at least `r`. -/
theorem chartCutoff_of_le_norm {r : ℝ} (hr : 0 < r) {z : V} (hz : r ≤ ‖z‖) :
    chartCutoff r z = 0 :=
  not_not.1 fun h ↦ not_lt.2 hz ((chartCutoff_ne_zero_iff hr).1 h)

/-- The support of the cut-off of radius `r > 0` is the open ball of radius `r`. -/
theorem support_chartCutoff {r : ℝ} (hr : 0 < r) :
    Function.support (chartCutoff r : V → ℝ) = ball 0 r := by
  ext z
  rw [Function.mem_support, chartCutoff_ne_zero_iff hr, mem_ball_zero_iff]

theorem tsupport_chartCutoff_subset {r : ℝ} (hr : 0 < r) :
    tsupport (chartCutoff r : V → ℝ) ⊆ closedBall 0 r := by
  rw [tsupport, support_chartCutoff hr]
  exact closure_ball_subset_closedBall

/-- **A product at scale `r`.** Let `0 ≤ r ≤ 1` and `0 ≤ A`, and let `g` and `f` be `C^n` at `z`,
with `i`-th derivative at `z` of norm at most `A * r ^ (n - i)` for `g` and at most `B` for `f`,
for every `i ≤ n`. Then for `j ≤ n` the `j`-th derivative of `g * f` at `z` has norm at most
`(n + 1) * 2 ^ n * A * B * r ^ (n - j)`. -/
theorem norm_iteratedFDeriv_mul_le_of_le_mul_pow {𝕜 𝔸 : Type*} [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 V] [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸] {n j : ℕ} (hj : j ≤ n)
    {r A B : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (hA : 0 ≤ A) {g f : V → 𝔸} {z : V}
    (hg : ContDiffAt 𝕜 n g z) (hf : ContDiffAt 𝕜 n f z)
    (hgA : ∀ i ≤ n, ‖iteratedFDeriv 𝕜 i g z‖ ≤ A * r ^ (n - i))
    (hfB : ∀ i ≤ n, ‖iteratedFDeriv 𝕜 i f z‖ ≤ B) :
    ‖iteratedFDeriv 𝕜 j (fun w ↦ g w * f w) z‖ ≤ (n + 1) * 2 ^ n * A * B * r ^ (n - j) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hfB 0 (Nat.zero_le n))
  have h := ContinuousLinearMap.norm_iteratedFDeriv_le_of_bilinear_of_contDiffAt
    (ContinuousLinearMap.mul 𝕜 𝔸) hg hf (by exact_mod_cast hj)
  simp only [ContinuousLinearMap.mul_apply'] at h
  refine h.trans ((mul_le_of_le_one_left (Finset.sum_nonneg fun i _ ↦ by positivity)
    (ContinuousLinearMap.opNorm_mul_le _ _)).trans ?_)
  calc ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDeriv 𝕜 i g z‖ *
        ‖iteratedFDeriv 𝕜 (j - i) f z‖
      ≤ ∑ _i ∈ Finset.range (j + 1), 2 ^ n * (A * r ^ (n - j)) * B := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hij := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have hc : (j.choose i : ℝ) ≤ 2 ^ n := by
          exact_mod_cast (Nat.choose_le_two_pow j i).trans (Nat.pow_le_pow_right two_pos hj)
        have hri : r ^ (n - i) ≤ r ^ (n - j) := pow_le_pow_of_le_one hr hr1 (by omega)
        gcongr
        exacts [(hgA i (hij.trans hj)).trans (by gcongr), hfB (j - i) (by omega)]
    _ = (j + 1) * 2 ^ n * A * B * r ^ (n - j) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ (n + 1) * 2 ^ n * A * B * r ^ (n - j) := by
        gcongr

variable [InnerProductSpace ℝ V]

/-- The cut-off of radius `r` is smooth; for `r ≤ 0` it is the constant `1`. -/
theorem contDiff_chartCutoff {n : ℕ∞} (r : ℝ) : ContDiff ℝ n (chartCutoff r : V → ℝ) := by
  rcases le_or_gt 0 r with hr | hr
  · rw [funext (chartCutoff_eq_peakCutoff_norm_div r)]
    exact contDiff_peakCutoff_norm_div (by linarith)
  · have h : (chartCutoff r : V → ℝ) = fun _ ↦ 1 := funext fun z ↦ by
      rw [chartCutoff_def]
      exact peakCutoff_of_le_one ((div_nonpos_of_nonneg_of_nonpos (by positivity) hr.le).trans
        zero_le_one)
    rw [h]
    exact contDiff_const

variable [FiniteDimensional ℝ V]

/-- The derivatives of the cut-offs of radius `r` scale like powers of `r⁻¹`: for an order `n`
there is `C ≥ 0` such that for `j ≤ n`, `r > 0` and every `z`, the `j`-th derivative of
`chartCutoff r` at `z` has norm at most `C / r ^ j`. -/
theorem exists_norm_iteratedFDeriv_chartCutoff_le (n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ j ≤ n, ∀ r : ℝ, 0 < r → ∀ z : V,
      ‖iteratedFDeriv ℝ j (chartCutoff r) z‖ ≤ C / r ^ j := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_iteratedFDeriv_peakCutoff_norm_div_le (E := V) n
  refine ⟨2 ^ n * C, by positivity, fun j hj r hr z ↦ ?_⟩
  rw [funext (chartCutoff_eq_peakCutoff_norm_div r)]
  refine (hC j hj (r / 2) (by positivity) z).trans ?_
  rw [div_pow, div_div_eq_mul_div, mul_comm C]
  gcongr
  norm_num

/-- **Jet norms of the cut-offs of radius `r`.** For an order `n` there is `C ≥ 0` such that for
`0 < r ≤ 1` and every `z`, the `n`-jet norm of `chartCutoff r` at `z` is at most `C / r ^ n`. -/
theorem exists_jetNormAt_chartCutoff_le (n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ z : V,
      jetNormAt ℝ n (chartCutoff r) z ≤ C / r ^ n := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_iteratedFDeriv_chartCutoff_le (V := V) n
  refine ⟨(n + 1) * C, by positivity, fun r hr hr1 z ↦ ?_⟩
  rw [jetNormAt_def]
  calc ∑ j ∈ Finset.range (n + 1), ‖iteratedFDeriv ℝ j (chartCutoff r) z‖
      ≤ ∑ _j ∈ Finset.range (n + 1), C / r ^ n := Finset.sum_le_sum fun j hj ↦ by
        have hjn := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        exact (hC j hjn r hr z).trans (div_le_div_of_nonneg_left hC0 (pow_pos hr n)
          (pow_le_pow_of_le_one hr.le hr1 hjn))
    _ = (n + 1) * C / r ^ n := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **A function cut off at radius `r`.** For an order `n` there is `C ≥ 0` with the following
property. Let `0 < r ≤ 1`, and let `g` be `C^n` at `z` with `j`-th derivative at `z` of norm at
most `A * r ^ (n - j)` for every `j ≤ n`. Then the `n`-jet norm of `chartCutoff r • g` at `z` is
at most `C * A`. -/
theorem exists_jetNormAt_chartCutoff_smul_le (n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ {r A : ℝ} {g : V → F} {z : V}, 0 < r → r ≤ 1 → ContDiffAt ℝ n g z →
      (∀ j ≤ n, ‖iteratedFDeriv ℝ j g z‖ ≤ A * r ^ (n - j)) →
        jetNormAt ℝ n (fun y ↦ chartCutoff r y • g y) z ≤ C * A := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_iteratedFDeriv_chartCutoff_le (V := V) n
  refine ⟨(n + 1) ^ 2 * 2 ^ n * C, by positivity, fun {r A g z} hr hr1 hg hgA ↦ ?_⟩
  have hA : 0 ≤ A :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hgA 0 (Nat.zero_le n))) (pow_pos hr _)
  have hχ : ContDiffAt ℝ n (chartCutoff r : V → ℝ) z := (contDiff_chartCutoff r).contDiffAt
  -- Each term of the Leibniz rule is at most `2 ^ n * (C * A)`.
  have hterm : ∀ j ≤ n, ∀ i ≤ j, (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (chartCutoff r) z‖ *
      ‖iteratedFDeriv ℝ (j - i) g z‖ ≤ 2 ^ n * (C * A) := by
    intro j hj i hi
    have hc : (j.choose i : ℝ) ≤ 2 ^ n := by
      exact_mod_cast (Nat.choose_le_two_pow j i).trans (Nat.pow_le_pow_right two_pos hj)
    have hri : r ^ (n - (j - i)) ≤ r ^ i := pow_le_pow_of_le_one hr.le hr1 (by omega)
    calc (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (chartCutoff r) z‖ *
          ‖iteratedFDeriv ℝ (j - i) g z‖
        ≤ 2 ^ n * (C / r ^ i) * (A * r ^ (n - (j - i))) := by
          gcongr
          exacts [hC i (hi.trans hj) r hr z, hgA (j - i) (by omega)]
      _ ≤ 2 ^ n * (C / r ^ i) * (A * r ^ i) := by gcongr
      _ = 2 ^ n * (C * A) := by field_simp
  rw [jetNormAt_def]
  calc ∑ j ∈ Finset.range (n + 1), ‖iteratedFDeriv ℝ j (fun y ↦ chartCutoff r y • g y) z‖
      ≤ ∑ j ∈ Finset.range (n + 1), ∑ _i ∈ Finset.range (j + 1), 2 ^ n * (C * A) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjn := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        have h := ContinuousLinearMap.norm_iteratedFDeriv_le_of_bilinear_of_contDiffAt
          (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) hχ hg (by exact_mod_cast hjn)
        simp only [ContinuousLinearMap.lsmul_apply] at h
        refine h.trans ((mul_le_of_le_one_left (Finset.sum_nonneg fun i _ ↦ by positivity)
          ContinuousLinearMap.opNorm_lsmul_le).trans ?_)
        exact Finset.sum_le_sum fun i hi ↦
          hterm j hjn i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
    _ ≤ ∑ _j ∈ Finset.range (n + 1), ∑ _i ∈ Finset.range (n + 1), 2 ^ n * (C * A) :=
        Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.2 (by simpa using hj)) fun _ _ _ ↦ by positivity
    _ = (n + 1) ^ 2 * 2 ^ n * C * A := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

end Cutoff

namespace RescaledUnitaryCharts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ι : Type*} [Fintype ι]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}
  (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀)

/-- For `k ≥ k₀` and `0 < r < ρ₀ * √k`, let `g` be `C^m` at every point of the closed ball of
radius `r`. Then the readings at every point `y` of the section extended by zero from
`fun z ↦ (chartCutoff r z : ℂ) * g z` in the chart at `x` are `C^m` at the centre. -/
theorem contDiffAt_reading_sectionOfReading_chartCutoff_mul [T2Space M] {m : ℕ∞} {k : ℕ}
    (hk : k₀ ≤ k) (x : M) {r : ℝ} (hr : 0 < r) (hrk : r < ρ₀ * √k) {g : StdSpace ι → ℂ}
    (hg : ∀ z ∈ closedBall (0 : StdSpace ι) r, ContDiffAt ℝ m g z) (y : M) :
    ContDiffAt ℝ m
      (D.reading k y (D.sectionOfReading k x fun z ↦ (chartCutoff r z : ℂ) * g z)) 0 := by
  simp_rw [← Complex.real_smul]
  refine D.contDiffAt_reading_sectionOfReading hk x ((tsupport_smul_subset_left _ _).trans
    ((tsupport_chartCutoff_subset hr).trans (closedBall_subset_ball hrk))) (fun z _ ↦ ?_) y
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hz : z ∈ closedBall (0 : StdSpace ι) r
  · exact (contDiff_chartCutoff r).contDiffAt.smul (hg z hz)
  · -- Off the closed ball, the function vanishes near `z`.
    refine contDiffAt_const (c := (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with w hw
    rw [Set.mem_compl_iff, mem_closedBall_zero_iff, not_le] at hw
    rw [chartCutoff_of_le_norm hr hw.le, zero_smul]

/-- **Sections cut off at radius `r` in a rescaled chart.** Let `M` be a Hausdorff boundaryless
manifold, let `σ` be compatible with `J`, let `M` carry a Riemannian metric whose inner product
is `⟪u, w⟫ = σ(u, J w)`, and let `α` be a connection form and `ρ₀ > 0`. For an order `n` there
is `C ≥ 0` such that for large `k` the following holds for every point `x`, every `0 < r ≤ 1`
and every function `g` on `StdSpace ι` that is `C^n` at every point of the closed ball of radius
`r`, with `j`-th derivative of norm at most `A * r ^ (n - j)` there for every `j ≤ n`: the
section extended by zero from `fun z ↦ (chartCutoff r z : ℂ) * g z` in the chart at `x` has
`n`-jet norm at most `C * A` at every point. -/
theorem exists_jetNorm_sectionOfReading_chartCutoff_mul_le [T2Space M] [I.Boundaryless]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (x : M) (u w : TangentSpace I x), inner ℝ u w = σ.eval₂ x u (J x w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in Filter.atTop, ∀ (x : M) {r A : ℝ} {g : StdSpace ι → ℂ},
      0 < r → r ≤ 1 → (∀ z ∈ closedBall (0 : StdSpace ι) r, ContDiffAt ℝ n g z) →
      (∀ z ∈ closedBall (0 : StdSpace ι) r, ∀ j ≤ n,
        ‖iteratedFDeriv ℝ j g z‖ ≤ A * r ^ (n - j)) →
      ∀ y : M, D.jetNorm k n (D.sectionOfReading k x fun z ↦ (chartCutoff r z : ℂ) * g z) y ≤
        C * A := by
  obtain ⟨ρ, hρ, hρρ₀, hchg⟩ := D.exists_jetNorm_sectionOfReading_chart_symm_le hg hJ hα hρ₀
  obtain ⟨C₁, hC₁0, hC₁⟩ := hchg n
  obtain ⟨ρ₁, hρ₁, hρ₁ρ₀, hcmp⟩ := D.exists_forall_isComparisonRadius hρ₀
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_jetNormAt_chartCutoff_smul_le (V := StdSpace ι) (F := ℂ) n
  refine ⟨C₁ * (1 + √(3 / 2)) ^ (2 * n) * C₂, by positivity, ?_⟩
  filter_upwards [Real.eventually_lt_mul_sqrt 1 (lt_min hρ hρ₁), Filter.eventually_ge_atTop k₀]
    with k hkρ hk
  intro x r A g hr hr1 hgs hgA y
  simp_rw [← Complex.real_smul]
  have hA : 0 ≤ A := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans
    (hgA 0 (mem_closedBall_self hr.le) 0 (Nat.zero_le n))) (pow_pos hr _)
  have hsub {ρ' : ℝ} (h : min ρ ρ₁ ≤ ρ') :
      ball (0 : StdSpace ι) (min ρ ρ₁ * √k) ⊆ ball 0 (ρ' * √k) :=
    ball_subset_ball (by gcongr)
  have hball : closedBall (0 : StdSpace ι) r ⊆ ball 0 (min ρ ρ₁ * √k) :=
    closedBall_subset_ball (hr1.trans_lt hkρ)
  have hfs : tsupport (fun z ↦ chartCutoff r z • g z) ⊆ closedBall 0 r :=
    (tsupport_smul_subset_left _ _).trans (tsupport_chartCutoff_subset hr)
  have hfb₀ : tsupport (fun z ↦ chartCutoff r z • g z) ⊆ ball 0 (ρ₀ * √k) :=
    hfs.trans (hball.trans (hsub ((min_le_left _ _).trans hρρ₀)))
  by_cases hy : y ∈ (D.chart k x).symm '' tsupport fun z ↦ chartCutoff r z • g z
  · obtain ⟨z, hz, rfl⟩ := hy
    have hzr := hfs hz
    have hzB := hball hzr
    -- The point lies at rescaled distance at most `√(3 / 2)` from `x`.
    have hd : rescaledDist I k x ((D.chart k x).symm z) ≤ √(3 / 2) :=
      (D.rescaledDist_symm_le hg hρ₁ρ₀ hk x (hcmp hk x) (hsub (min_le_right _ _) hzB)).trans
        (mul_le_of_le_one_right (Real.sqrt_nonneg _)
          ((mem_closedBall_zero_iff.1 hzr).trans hr1))
    have hd0 := rescaledDist_nonneg I k x ((D.chart k x).symm z)
    calc D.jetNorm k n (D.sectionOfReading k x fun z ↦ chartCutoff r z • g z)
          ((D.chart k x).symm z)
        ≤ C₁ * (1 + rescaledDist I k x ((D.chart k x).symm z)) ^ (2 * n) *
            jetNormAt ℝ n (fun z ↦ chartCutoff r z • g z) z :=
          hC₁ hk x _ z (hsub (min_le_left _ _) hzB)
            ((contDiff_chartCutoff r).contDiffAt.smul (hgs z hzr))
      _ ≤ C₁ * (1 + √(3 / 2)) ^ (2 * n) * (C₂ * A) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
            (by linarith) _) hC₁0) (hC₂ hr hr1 (hgs z hzr) (hgA z hzr))
            (jetNormAt_nonneg _ _ _) (by positivity)
      _ = C₁ * (1 + √(3 / 2)) ^ (2 * n) * C₂ * A := by ring
  · rw [D.jetNorm_sectionOfReading_eq_zero hk n hfb₀ hy]
    positivity

end RescaledUnitaryCharts

end SymplecticGeometry

end
