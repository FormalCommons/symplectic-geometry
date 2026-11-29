/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Reading
public import SymplecticGeometry.Analysis.Complex.Euclidean.Space
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Basic
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ChartSection
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.FlatDbar
import SymplecticGeometry.LinearAlgebra.Symplectic.Standard.ComplexBasis
import SymplecticGeometry.Topology.Algebra.Module.ComplexSmulI

/-!
# The `∂` of a section read in rescaled unitary charts

Let `D` be rescaled unitary charts (`SymplecticGeometry.RescaledUnitaryCharts`) for a principal
`Circle`-bundle `P` over an almost complex manifold `(M, J)`. For a power `k`, a centre `x` and a
section `s` of `PowerBundle P k`, the connection `powerConnection α k s` is read in the chart and
the frame centred at `x` as `D.connectionReading k x s z : StdSpace ι →L[ℝ] ℂ`. Its
complex-linear part `ℓ_z`, for the structure `J_z = J.chartPushforward (D.chart k x) z` pushed
forward by the chart and multiplication by `i` on `ℂ`, is the `(1,0)`-part `∂ s` read in the chart
(`SymplecticGeometry.RescaledUnitaryCharts.oneZeroPart_powerConnection_chart_symm_apply`).

`D.delReading k x s : StdSpace ι → EuclideanSpace ℂ ι` records `ℓ_z` by its values on the
vectors `e_i = TauCeti.complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)`, which form a
complex basis for the standard structure `J₀` and, for `k` large near the centre, for `J_z`. It
is the map whose transversality to zero Giroux's Lemmas 14 and 15 study.

## Main results

* `SymplecticGeometry.RescaledUnitaryCharts.delReading_apply`: the `i`-th coordinate of
  `D.delReading k x s z` is `ℓ_z e_i`, for `ℓ_z` Tau Ceti's `TauCeti.complexLinearPart` of the
  connection reading, the operator of `oneZeroPart_powerConnection_chart_symm_apply`.
* `SymplecticGeometry.RescaledUnitaryCharts.delReading_apply_eq_sub`: that coordinate is the
  connection reading minus the `∂̄` reading, evaluated on `e_i`.
* `delReading_add` (for readings differentiable at `z`), `delReading_smul`, `delReading_neg`,
  `delReading_sub`, `delReading_zero`: the reading is complex linear in the section.
* `SymplecticGeometry.RescaledUnitaryCharts.contDiffAt_delReading`: it is `C^n` where the reading
  of the section is `C^(n + 1)`.
* `SymplecticGeometry.RescaledUnitaryCharts.exists_jetNormAt_delReading_le`: there is a constant
  `C`, independent of `k ≥ k₀`, of the centre and of the section, such that on the ball of radius
  `ρ₀ * √k` the `r`-jet norm of `D.delReading k x s` at `z` is at most `C * (1 + ‖z‖) ^ 2` times
  the `(r + 1)`-jet norm of the reading of `s` at `z`. The proof writes the reading as the
  connection reading minus the `∂̄` reading, and bounds the two terms by
  `SymplecticGeometry.exists_jetNormAt_modelConnection_le` and
  `SymplecticGeometry.RescaledUnitaryCharts.exists_jetNormAt_dbarReading_le`.
* `SymplecticGeometry.RescaledUnitaryCharts.delReading_eq_zero_iff`: where `J_z` is within
  distance `1` of `J₀`, the reading of `∂ s` vanishes at `z` exactly when the `(1,0)`-part of
  `D_k s` vanishes at `(D.chart k x).symm z`; the vectors `e_i` span for `J_z` there
  (`SymplecticGeometry.eq_zero_of_forall_apply_complexToRealEuclideanIsometry_single_eq_zero`).
  Once `k` is large, this holds at every `z` with `‖z‖ ≤ 2`
  (`RescaledUnitaryCharts.eventually_mem_ball_and_norm_chartPushforward_sub_lt_one`).
* `SymplecticGeometry.RescaledUnitaryCharts.norm_delReading_zero`: for the metric of `(σ, J)`,
  the norm of the reading of `∂ s` at the centre is `(2π k)^(-1/2)` times the norm of the
  `(1,0)`-part of `D_k s` at `x`, from
  `SymplecticGeometry.RescaledUnitaryCharts.rpow_mul_norm_oneZeroPart_powerConnection_eq`, since
  `J_0 = J₀` and the norm of a functional complex linear for `J₀` is that of its values on the
  `e_i` (`SymplecticGeometry.norm_eq_norm_toLp_apply_complexToRealEuclideanIsometry_single`).

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section B
* [S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*][Donaldson1996]
-/

public section

open scoped Manifold ContDiff
open TauCeti Bundle Metric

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

/-- The **reading of `∂ s`** in the chart and the frame centred at `x`: at `z`, the vector of
`EuclideanSpace ℂ ι` whose `i`-th coordinate is `ℓ_z e_i`, for
`e_i = complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)` and `ℓ_z` the complex-linear
part (`TauCeti.complexLinearPartContinuousLinearMap`, the continuous form of Tau Ceti's
`TauCeti.complexLinearPart`) of the connection read in the chart, `D.connectionReading k x s z`,
for the structure `J` pushed forward by the chart at `z` and multiplication by `i` on `ℂ`. -/
noncomputable def delReading (k : ℕ) (x : M) (s : Π y, PowerBundle P k y) :
    StdSpace ι → EuclideanSpace ℂ ι :=
  fun z ↦ WithLp.toLp 2 fun i ↦ complexLinearPartContinuousLinearMap
    (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph z)
    (Complex.smulIEquiv ℂ : ℂ →L[ℝ] ℂ) (D.connectionReading k x s z)
    (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1))

theorem delReading_def (k : ℕ) (x : M) (s : Π y, PowerBundle P k y) (z : StdSpace ι) :
    D.delReading k x s z = WithLp.toLp 2 fun i ↦ complexLinearPartContinuousLinearMap
      (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph z)
      (Complex.smulIEquiv ℂ : ℂ →L[ℝ] ℂ) (D.connectionReading k x s z)
      (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)) :=
  (rfl)

/-- The `i`-th coordinate of the reading of `∂ s` at `z` is the value at
`e_i = complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)` of Tau Ceti's complex-linear
part `TauCeti.complexLinearPart`, for `J_z` and multiplication by `i`, of the connection read in
the chart at `z`, where `J_z` is the structure `J` pushed forward by the chart at `z`: the
operator of `SymplecticGeometry.RescaledUnitaryCharts.oneZeroPart_powerConnection_chart_symm_apply`
evaluated on `e_i`. -/
theorem delReading_apply (k : ℕ) (x : M) (s : Π y, PowerBundle P k y) (z : StdSpace ι) (i : ι) :
    D.delReading k x s z i =
      complexLinearPart
        (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph z :
          StdSpace ι →ₗ[ℝ] StdSpace ι)
        (AlmostComplexStructure.ofComplexModule ℂ).toLinearMap
        (D.connectionReading k x s z : StdSpace ι →ₗ[ℝ] ℂ)
        (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)) := by
  rw [delReading_def, PiLp.toLp_apply, complexLinearPartContinuousLinearMap_apply_apply,
    Complex.toLinearMap_smulIEquiv_eq_ofComplexModule]

/-- The `i`-th coordinate of the reading of `∂ s` at `z`, written out: `½ (∇e_i - i ∇(J_z e_i))`,
for `∇` the connection read in the chart at `z` and `J_z` the structure `J` pushed forward by the
chart at `z`. -/
theorem delReading_apply_eq_smul_sub (k : ℕ) (x : M) (s : Π y, PowerBundle P k y)
    (z : StdSpace ι) (i : ι) :
    D.delReading k x s z i = (2⁻¹ : ℝ) •
      (D.connectionReading k x s z (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)) -
        Complex.I * D.connectionReading k x s z
          (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph z
            (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)))) := by
  rw [delReading_apply, complexLinearPart_apply]
  simp

/-- **`∂ = ∇ - ∂̄` in the chart.** The `i`-th coordinate of the reading of `∂ s` at `z` is the
connection read in the chart minus the `∂̄` reading, both evaluated on
`e_i = complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)`. -/
theorem delReading_apply_eq_sub (k : ℕ) (x : M) (s : Π y, PowerBundle P k y) (z : StdSpace ι)
    (i : ι) :
    D.delReading k x s z i =
      D.connectionReading k x s z (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)) -
        D.dbarReading k x s z (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)) := by
  rw [delReading_def, PiLp.toLp_apply, eq_sub_iff_add_eq, dbarReading_def, modelDbarWith_def,
    ← connectionReading_def, ← add_apply,
    complexLinearPartContinuousLinearMap_add_complexAntilinearPartContinuousLinearMap_apply]

/-- The reading of `∂ s` is additive on sections whose readings are differentiable at `z`. -/
theorem delReading_add {k : ℕ} {x : M} {s t : Π y, PowerBundle P k y} {z : StdSpace ι}
    (hs : DifferentiableAt ℝ (D.reading k x s) z) (ht : DifferentiableAt ℝ (D.reading k x t) z) :
    D.delReading k x (s + t) z = D.delReading k x s z + D.delReading k x t z := by
  ext i
  simp only [delReading_def, D.connectionReading_add hs ht, map_add, add_apply,
    PiLp.toLp_apply, PiLp.add_apply]

@[simp]
theorem delReading_smul (k : ℕ) (x : M) (c : ℂ) (s : Π y, PowerBundle P k y) (z : StdSpace ι) :
    D.delReading k x (c • s) z = c • D.delReading k x s z := by
  ext i
  simp only [delReading_apply_eq_smul_sub, connectionReading_smul, smul_apply,
    smul_eq_mul, PiLp.smul_apply, Complex.real_smul]
  ring

@[simp]
theorem delReading_neg (k : ℕ) (x : M) (s : Π y, PowerBundle P k y) (z : StdSpace ι) :
    D.delReading k x (-s) z = -D.delReading k x s z := by
  simpa using D.delReading_smul k x (-1) s z

@[simp]
theorem delReading_zero (k : ℕ) (x : M) (z : StdSpace ι) :
    D.delReading k x (0 : Π y, PowerBundle P k y) z = 0 := by
  simpa using D.delReading_smul k x 0 0 z

/-- The reading of `∂ s` is additive on differences of sections whose readings are
differentiable at `z`. -/
theorem delReading_sub {k : ℕ} {x : M} {s t : Π y, PowerBundle P k y} {z : StdSpace ι}
    (hs : DifferentiableAt ℝ (D.reading k x s) z) (ht : DifferentiableAt ℝ (D.reading k x t) z) :
    D.delReading k x (s - t) z = D.delReading k x s z - D.delReading k x t z := by
  have ht' : DifferentiableAt ℝ (D.reading k x (-t)) z := by
    rw [reading_neg]
    exact ht.neg
  rw [sub_eq_add_neg, D.delReading_add hs ht', delReading_neg, ← sub_eq_add_neg]

/-- On a boundaryless manifold, the reading of `∂ s` is `C^n` at a point `z` of the target of the
chart where the reading of the section is `C^(n + 1)`. -/
theorem contDiffAt_delReading [I.Boundaryless] {n : ℕ∞} {k : ℕ} {x : M}
    {s : Π y, PowerBundle P k y} {z : StdSpace ι} (hz : z ∈ (D.chart k x).target)
    (hs : ContDiffAt ℝ (n + 1) (D.reading k x s) z) :
    ContDiffAt ℝ n (D.delReading k x s) z := by
  refine contDiffAt_piLp' 2 fun i ↦ ?_
  have h := ((D.contDiffAt_connectionReading hs).sub (D.contDiffAt_dbarReading hz hs)).clm_apply
    (contDiffAt_const (c := complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)))
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
  simp only [D.delReading_apply_eq_sub, sub_apply]

/-- **Jets of the reading of `∂ s`.** On a boundaryless manifold, for every order `r` there is a
constant `C ≥ 0`, independent of `k ≥ k₀`, of the centre `x` and of the section `s`, such that at
every point `z` of the ball of radius `ρ₀ * √k` where the reading of `s` is `C^(r + 1)`, the
`r`-jet norm at `z` of the reading of `∂ s` is at most `C * (1 + ‖z‖) ^ 2` times the
`(r + 1)`-jet norm at `z` of the reading of `s`. -/
theorem exists_jetNormAt_delReading_le [I.Boundaryless] (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {k : ℕ}, k₀ ≤ k → ∀ (x : M) (s : Π y, PowerBundle P k y)
      {z : StdSpace ι}, z ∈ ball 0 (ρ₀ * √k) → ContDiffAt ℝ (r + 1 : ℕ) (D.reading k x s) z →
      jetNormAt ℝ r (D.delReading k x s) z ≤
        C * (1 + ‖z‖) ^ 2 * jetNormAt ℝ (r + 1) (D.reading k x s) z := by
  obtain ⟨A, hA0, hA⟩ := exists_jetNormAt_modelConnection_le (ι := ι) r
  obtain ⟨B, hB0, hB⟩ := D.exists_jetNormAt_dbarReading_le r
  set K' := complexAntilinearPartContinuousLinearMap
    (LinearMap.toContinuousLinearMap (stdComplexStructure ι).toLinearMap)
    (Complex.smulIEquiv ℂ : ℂ →L[ℝ] ℂ)
  -- The coordinates on the vectors `e_i`, as a continuous linear map.
  set T : (StdSpace ι →L[ℝ] ℂ) →L[ℝ] EuclideanSpace ℂ ι :=
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ ℂ).symm : (ι → ℂ) →L[ℝ] EuclideanSpace ℂ ι).comp
      (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.apply ℝ ℂ
        (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)))
  refine ⟨‖T‖ * (A + ‖K'‖ * A + B), by positivity, fun {k} hk x s z hz hs ↦ ?_⟩
  set f := D.reading k x s
  set J1 := jetNormAt ℝ (r + 1) f z
  have hJ1 : 0 ≤ J1 := jetNormAt_nonneg _ _ _
  have hs' : ContDiffAt ℝ ((r : ℕ∞) + 1) f z := by exact_mod_cast hs
  have heq : D.delReading k x s = T ∘ (D.connectionReading k x s - D.dbarReading k x s) := by
    funext w
    ext i
    simp [T, D.delReading_apply_eq_sub]
  have hc : ContDiffAt ℝ r (D.connectionReading k x s) z := D.contDiffAt_connectionReading hs'
  have hd : ContDiffAt ℝ r (D.dbarReading k x s) z :=
    D.contDiffAt_dbarReading (D.ball_subset_target hk x hz) hs'
  -- The model `∂̄` of `f` is the antilinear part, for `J₀`, of its model connection.
  have hjM : jetNormAt ℝ r (modelDbar f) z ≤ ‖K'‖ * (A * (1 + ‖z‖) * J1) := by
    have hM : modelDbar f = K' ∘ modelConnection f :=
      funext fun w ↦ by rw [Function.comp_apply, modelDbar_def, modelDbarWith_def]
    rw [hM]
    exact (jetNormAt_comp_left_le K' (contDiffAt_modelConnection hs')).trans
      (by gcongr; exact hA f hs)
  -- On the ball, `k ≥ 1`, so `(√k)⁻¹ ≤ 1`.
  have hk1 : (√k)⁻¹ ≤ 1 := by
    have hk0 : k ≠ 0 := by
      rintro rfl
      simp at hz
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk0
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hk1)
  have h1 : 1 + ‖z‖ ≤ (1 + ‖z‖) ^ 2 := by nlinarith [norm_nonneg z]
  have : 0 ≤ ‖T‖ := norm_nonneg T
  have : 0 ≤ ‖K'‖ := norm_nonneg K'
  have hjcd : jetNormAt ℝ r (D.connectionReading k x s - D.dbarReading k x s) z ≤
      A * (1 + ‖z‖) * J1 + (‖K'‖ * (A * (1 + ‖z‖) * J1) + B * 1 * (1 + ‖z‖) ^ 2 * J1) := by
    rw [sub_eq_add_neg]
    refine (jetNormAt_add_le hc hd.neg).trans ?_
    rw [← Pi.neg_def, jetNormAt_neg]
    have hcR : D.connectionReading k x s = modelConnection f :=
      funext (D.connectionReading_def k x s)
    refine add_le_add (hcR ▸ hA f hs) ((hB hk x s hz hs).trans ?_)
    gcongr
  rw [heq]
  calc jetNormAt ℝ r (T ∘ (D.connectionReading k x s - D.dbarReading k x s)) z
      ≤ ‖T‖ * (A * (1 + ‖z‖) * J1 +
          (‖K'‖ * (A * (1 + ‖z‖) * J1) + B * 1 * (1 + ‖z‖) ^ 2 * J1)) :=
        (jetNormAt_comp_left_le T (hc.sub hd)).trans
          (mul_le_mul_of_nonneg_left hjcd (norm_nonneg T))
    _ ≤ ‖T‖ * ((A + ‖K'‖ * A + B) * (1 + ‖z‖) ^ 2 * J1) := by
        gcongr
        nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (A + ‖K'‖ * A) * J1)]
    _ = ‖T‖ * (A + ‖K'‖ * A + B) * (1 + ‖z‖) ^ 2 * J1 := by ring

/-! ### Zeros and the value at the centre -/

/-- **The reading of `∂ s` vanishes exactly where `∂ s` does.** For `k₀ ≤ k`, at a point `z` of
the ball of radius `ρ₀ * √k` where the reading of `s` is differentiable and the structure `J_z`
pushed forward by the chart is within distance `1` of `J₀` in operator norm, the reading of `∂ s`
at `z` is zero if and only if the `(1,0)`-part `J.oneZeroPart` of `D_k s` vanishes at
`(D.chart k x).symm z`. The vectors `e_i` then form a complex basis for `J_z`. -/
theorem delReading_eq_zero_iff [∀ y, Nonempty (P y)] (hα : IsCircleConnectionForm α) {k : ℕ}
    (hk : k₀ ≤ k) {x : M} {s : Π y, PowerBundle P k y} {z : StdSpace ι}
    (hz : z ∈ ball 0 (ρ₀ * √k)) (hs : DifferentiableAt ℝ (D.reading k x s) z)
    (hJ : ‖J.chartPushforward (D.chart k x).toOpenPartialHomeomorph z -
        LinearMap.toContinuousLinearMap (stdComplexStructure ι).toLinearMap‖ < 1) :
    D.delReading k x s z = 0 ↔
      J.oneZeroPart (powerConnection α k s ((D.chart k x).symm z)) = 0 := by
  set Jz := J.chartPushforward (D.chart k x).toOpenPartialHomeomorph z
  set ℓ := complexLinearPartContinuousLinearMap Jz (Complex.smulIEquiv ℂ : ℂ →L[ℝ] ℂ)
    (D.connectionReading k x s z)
  have hzt : z ∈ (D.chart k x).target := D.ball_subset_target hk x hz
  have hy : (D.chart k x).symm z ∈ (D.chart k x).source := (D.chart k x).map_target hzt
  -- `J_z` squares to `-1`, so the complex-linear part `ℓ` is complex linear for `J_z`.
  have hJJ (v : StdSpace ι) : Jz (Jz v) = -v := by
    have hψ : MDifferentiableAt I 𝓘(ℝ, StdSpace ι) (D.chart k x) ((D.chart k x).symm z) :=
      (D.chart k x).mdifferentiableAt (by simp) hy
    have hψs : MDifferentiableAt 𝓘(ℝ, StdSpace ι) I (D.chart k x).symm z :=
      (D.chart k x).symm.mdifferentiableAt (by simp) (by simpa using hzt)
    have h := (J.toContMDiff ⊤).chartPushforward_apply_chartPushforward_apply
      (D.chart k x).toOpenPartialHomeomorph hzt hψ hψs v
    rwa [SmoothAlmostComplexStructure.toContMDiff_chartPushforward] at h
  have hℓ (v : StdSpace ι) : ℓ v = (2⁻¹ : ℝ) • (D.connectionReading k x s z v -
      Complex.I * D.connectionReading k x s z (Jz v)) := by
    rw [complexLinearPartContinuousLinearMap_apply_apply, complexLinearPart_apply]
    simp
  have hℓJ (v : StdSpace ι) : ℓ (Jz v) = Complex.I • ℓ v := by
    rw [hℓ, hℓ, hJJ, map_neg, smul_eq_mul]
    simp only [Complex.real_smul]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hdi (i : ι) : D.delReading k x s z i =
      ℓ (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)) := by
    rw [delReading_def, PiLp.toLp_apply]
  have hdel : D.delReading k x s z = 0 ↔ ℓ = 0 := by
    refine ⟨fun h0 ↦ eq_zero_of_forall_apply_complexToRealEuclideanIsometry_single_eq_zero hJ hℓJ
      fun i ↦ ?_, fun h0 ↦ ?_⟩
    · rw [← hdi, h0, PiLp.zero_apply]
    · ext i
      rw [hdi, h0, zero_apply, PiLp.zero_apply]
  -- `ℓ` is `∂ s` read through the derivative of the inverse chart and the frame.
  have hpart (v : StdSpace ι) :
      J.oneZeroPart (powerConnection α k s ((D.chart k x).symm z))
          (mfderiv 𝓘(ℝ, StdSpace ι) I (D.chart k x).symm z v) =
        AssociatedBundle.mk Circle (D.frame k x ((D.chart k x).symm z))
          (PowerModel.toComplex.symm (ℓ v)) := by
    rw [D.oneZeroPart_powerConnection_chart_symm_apply hα hk hz hs v,
      complexLinearPartContinuousLinearMap_apply_apply,
      Complex.toLinearMap_smulIEquiv_eq_ofComplexModule]
  rw [hdel]
  constructor
  · intro h0
    ext u
    -- The derivative of the inverse chart at `z` is onto.
    have hleft : ∀ q, (D.chart k x) ((D.chart k x).symm z) = q →
        mfderiv 𝓘(ℝ, StdSpace ι) I (D.chart k x).symm q
          (mfderiv I 𝓘(ℝ, StdSpace ι) (D.chart k x) ((D.chart k x).symm z) u) = u := by
      rintro q rfl
      exact (D.chart k x).mfderiv_symm_apply_mfderiv_apply (by simp) hy u
    rw [← hleft z ((D.chart k x).right_inv hzt)]
    have hmk (w : StdSpace ι) : AssociatedBundle.mk Circle (D.frame k x ((D.chart k x).symm z))
        ((PowerModel.toComplex (k := k)).symm (ℓ w)) = 0 := by
      rw [h0, zero_apply, map_zero, ← AssociatedBundle.mkLinearIsometryEquiv_apply (𝕜 := ℂ),
        map_zero]
    exact (hpart _).trans ((hmk _).trans (zero_apply _).symm)
  · intro h0
    ext v
    have hv := hpart v
    rw [h0, zero_apply, eq_comm, ← AssociatedBundle.mkLinearIsometryEquiv_apply (𝕜 := ℂ),
      LinearIsometryEquiv.map_eq_zero_iff, LinearIsometryEquiv.map_eq_zero_iff] at hv
    rw [hv, zero_apply]

omit [DecidableEq ι] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P] in
/-- For `ρ₀ > 0` and all `k` large enough, `k₀ ≤ k`, and every point `z` with `‖z‖ ≤ 2` lies in
the ball of radius `ρ₀ * √k`, where the structure pushed forward by the chart centred at any `x`
is within distance `1` of `J₀` in operator norm: the hypotheses of
`SymplecticGeometry.RescaledUnitaryCharts.delReading_eq_zero_iff`. -/
theorem eventually_mem_ball_and_norm_chartPushforward_sub_lt_one (hρ₀ : 0 < ρ₀) :
    ∀ᶠ k : ℕ in Filter.atTop, k₀ ≤ k ∧ ∀ (x : M) {z : StdSpace ι}, ‖z‖ ≤ 2 →
      z ∈ ball 0 (ρ₀ * √k) ∧ ‖J.chartPushforward (D.chart k x).toOpenPartialHomeomorph z -
        LinearMap.toContinuousLinearMap (stdComplexStructure ι).toLinearMap‖ < 1 := by
  set C := max (D.bound 1) 0
  have hC : 0 ≤ C := le_max_right _ _
  have hsqrt : Filter.Tendsto (fun k : ℕ ↦ √(k : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop k₀,
    hsqrt.eventually_gt_atTop (max (2 / ρ₀) (2 * C))] with k hk hk'
  refine ⟨hk, fun x z hz ↦ ?_⟩
  have h1 : 2 < √(k : ℝ) * ρ₀ := (div_lt_iff₀ hρ₀).1 ((le_max_left _ _).trans_lt hk')
  have h2 : 2 * C < √(k : ℝ) := (le_max_right _ _).trans_lt hk'
  have hzb : z ∈ ball 0 (ρ₀ * √k) := by
    rw [mem_ball_zero_iff]
    linarith
  refine ⟨hzb, (D.norm_chartPushforward_sub_le hk x hzb).trans_lt ?_⟩
  rw [div_lt_one (by linarith)]
  nlinarith [norm_nonneg z]

/-- **The reading of `∂ s` at the centre.** Let the metric of `M` be `g(u, w) = σ(u, J w)`,
`k₀ ≤ k` with `k ≠ 0` and `ρ₀ > 0`. If the reading of `s` in the chart centred at `x` is
differentiable at `0`, the norm of the reading of `∂ s` at `0` is `(2π k)^(-1/2)` times the
operator norm of the `(1,0)`-part `J.oneZeroPart` of `D_k s` at `x`. -/
theorem norm_delReading_zero [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [∀ y, Nonempty (P y)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {k : ℕ} (hk : k₀ ≤ k) (hk0 : k ≠ 0) {x : M}
    {s : Π y, PowerBundle P k y} (hs : DifferentiableAt ℝ (D.reading k x s) 0) :
    ‖D.delReading k x s 0‖ =
      (2 * Real.pi * k) ^ (-1 / 2 : ℝ) * ‖J.oneZeroPart (powerConnection α k s x)‖ := by
  have hJ : J.chartPushforward (D.chart k x).toOpenPartialHomeomorph 0 =
      LinearMap.toContinuousLinearMap (stdComplexStructure ι).toLinearMap :=
    ContinuousLinearMap.ext (D.chartPushforward_zero hk x)
  have hdel : D.delReading k x s 0 = WithLp.toLp 2 fun i ↦ modelDel (D.reading k x s) 0
      (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)) := by
    ext i
    rw [delReading_apply, hJ, LinearMap.coe_toContinuousLinearMap, PiLp.toLp_apply,
      modelDel_apply_eq_complexLinearPart, connectionReading_def]
  -- The model `∂` is complex linear for `J₀`.
  have hJ₀ (v : StdSpace ι) : modelDel (D.reading k x s) 0 (stdComplexStructure ι v) =
      Complex.I * modelDel (D.reading k x s) 0 v := by
    rw [modelDel_apply, modelDel_apply, AlmostComplexStructure.apply_apply, map_neg]
    simp only [Complex.real_smul]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [D.rpow_mul_norm_oneZeroPart_powerConnection_eq hg hα hρ₀ hk hk0 hs,
    norm_eq_norm_toLp_apply_complexToRealEuclideanIsometry_single hJ₀, hdel]

end RescaledUnitaryCharts

end SymplecticGeometry

end
