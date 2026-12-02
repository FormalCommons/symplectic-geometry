/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Reading
public import SymplecticGeometry.Analysis.Complex.Euclidean.Space
public import SymplecticGeometry.Analysis.Calculus.FDeriv.RealTransverse
public import SymplecticGeometry.Analysis.Normed.Operator.RightInverse
import SymplecticGeometry.Analysis.SpecialFunctions.Pow.Asymptotics
import SymplecticGeometry.Analysis.SpecialFunctions.Sqrt
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Basic
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ChartSection
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.FlatDbar
public import SymplecticGeometry.LinearAlgebra.Symplectic.Standard.ComplexBasis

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
  `ρ₀ * √k` the `r`-jet norm of `D.delReading k x s` at `z` is at most `C * (1 + ‖z‖)` times
  the `(r + 1)`-jet norm of the reading of `s` at `z`. The proof writes the reading as the
  connection reading minus the `∂̄` reading, and bounds the two terms by
  `SymplecticGeometry.exists_jetNormAt_modelConnection_le` and
  `SymplecticGeometry.RescaledUnitaryCharts.exists_jetNormAt_dbarReading_le_jetNormAt`.
* `SymplecticGeometry.RescaledUnitaryCharts.delReading_eq_zero_iff`: where `J_z` is within
  distance `1` of `J₀`, the reading of `∂ s` vanishes at `z` exactly when the `(1,0)`-part of
  `D_k s` vanishes at `(D.chart k x).symm z`; the vectors `e_i` span for `J_z` there, by
  `stdFrameCoords_complexLinearPartContinuousLinearMap_eq_zero_iff`.
  Once `k` is large, this holds at every `z` with `‖z‖ ≤ 2`
  (`RescaledUnitaryCharts.eventually_mem_ball_and_norm_chartPushforward_sub_lt_one`, in
  `AsymptoticallyHolomorphic/RescaledChart/Unitary.lean`).
* `SymplecticGeometry.RescaledUnitaryCharts.norm_delReading_zero`: for the metric of `(σ, J)`,
  the norm of the reading of `∂ s` at the centre is `(2π k)^(-1/2)` times the norm of the
  `(1,0)`-part of `D_k s` at `x`, from
  `SymplecticGeometry.RescaledUnitaryCharts.rpow_mul_norm_oneZeroPart_powerConnection_eq`, since
  `J_0 = J₀` and the norm of a functional complex linear for `J₀` is that of its values on the
  `e_i` (`SymplecticGeometry.norm_stdFrameCoords_of_isComplexLinear`).
* `RescaledUnitaryCharts.norm_zeroOnePart_powerConnection_chart_symm_le_of_delReading` (in the
  namespace `SymplecticGeometry`): for the metric of `(σ, J)`, at `y = (D.chart k x).symm z`
  with `t = max (D.bound 1) 0 * ‖z‖ / √k < 1`, a bound `√((1 + t) / (1 - t)) ‖∂̄‖ ≤ κ ‖∂‖` on the
  `∂̄` reading and the reading of `∂ s` at `z` gives `‖∂̄ s(y)‖ ≤ √(card ι) κ ‖∂ s(y)‖` on `M`,
  since the norm of the vector of values on the `e_i` is at most `√(card ι)` times the operator norm
  (`SymplecticGeometry.norm_stdFrameCoords_apply_le`).
* `SymplecticGeometry.RescaledUnitaryCharts.exists_norm_fderiv_modelDelWith_zero_apply_le`: at
  the centre, the derivative in a direction `b` of the model `∂` of the reading of `s`, for the
  pushed-forward structure, is bounded by a constant independent of `k`, `x` and `s` times the
  norm of the derivative of the reading of `∂ s` in the direction `b` plus `‖b‖` times the norm
  of its value. Differentiating the complex linearity of the model `∂` at `0`, where the
  structure is `J₀`, bounds its failure to be complex linear for `J₀`
  (`SymplecticGeometry.mul_norm_le_norm_stdFrameCoords_add`).
* `SymplecticGeometry.RescaledUnitaryCharts.delTransversalityQuantity`: for
  `u = D.delReading k x s`, the larger of `‖u 0‖` and the reciprocal of the least norm of a right
  inverse of `fderiv ℝ u 0` (`ContinuousLinearMap.maxNormInvRightInverseNorm`), and
  `SymplecticGeometry.RescaledUnitaryCharts.IsUniformlyTransverseDel η s`: for `k` large, `η` is at
  most this quantity at every point.
* `SymplecticGeometry.RescaledUnitaryCharts.le_delTransversalityQuantity_iff`: for `ι` nonempty,
  `η` is at most the quantity exactly when `‖u 0‖ < η` forces
  `η * ‖v‖ ≤ ‖fderiv ℝ u 0 v‖` for every `v`, since source and target have the same real
  dimension (`ContinuousLinearMap.le_maxNormInvRightInverseNorm_iff`). So real
  transversality of `u` at `0` (`SymplecticGeometry.IsRealTransverseOn`) bounds the quantity
  below:
  `SymplecticGeometry.RescaledUnitaryCharts.le_delTransversalityQuantity_of_isRealTransverseOn`.
  In dimension zero the quantity is `0`
  (`SymplecticGeometry.RescaledUnitaryCharts.delTransversalityQuantity_of_isEmpty`). The forward
  direction holds in every dimension:
  `RescaledUnitaryCharts.mul_norm_le_norm_fderiv_delReading_of_le_delTransversalityQuantity`.
* `SymplecticGeometry.RescaledUnitaryCharts.IsUniformlyTransverseDel.of_isRealTransverseOn`: for
  `ι` nonempty, if for `k` large the reading of `∂ (s k)` is real transverse to `0` with constant
  `η` at the centre of every chart, then `s` is uniformly transverse in the sense of `∂`.
* `RescaledUnitaryCharts.exists_abs_delTransversalityQuantity_add_sub_le_jetNorm`:
  adding `t` to `s` changes the quantity at `x` by at most `C * D.jetNorm k 2 t x`, for a
  constant `C` independent of `k`, `x` and the sections. The value and the derivative at `0` of
  the reading of `∂ t` are bounded by its `1`-jet norm there, hence by the `2`-jet norm of the
  reading of `t` (`exists_jetNormAt_delReading_le`), and the quantity moves by at most the larger
  of the changes of the value and the map
  (`ContinuousLinearMap.abs_maxNormInvRightInverseNorm_add_sub_le`). The proof follows
  `SymplecticGeometry.RescaledUnitaryCharts.abs_transversalityQuantity_add_sub_le_jetNorm`.
  So the predicate survives perturbations small in `C²`:
  `SymplecticGeometry.RescaledUnitaryCharts.exists_isUniformlyTransverseDel_add_of_jetNorm_le`.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section B
* [S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*][Donaldson1996]
-/

public section

open scoped Manifold ContDiff Topology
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
`e_i = complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)` and `ℓ_z` the model `∂`
`SymplecticGeometry.modelDelWith` of the reading of `s` at `z`, for the structure `J` pushed
forward by the chart: the complex-linear part of the connection read in the chart,
`D.connectionReading k x s z`, for that structure at `z` and multiplication by `i` on `ℂ`. -/
noncomputable def delReading (k : ℕ) (x : M) (s : Π y, PowerBundle P k y) :
    StdSpace ι → EuclideanSpace ℂ ι :=
  stdFrameCoords ι ℂ ∘
    modelDelWith (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph) (D.reading k x s)

/-- The reading of `∂ s` is the model `∂` `SymplecticGeometry.modelDelWith` of the reading of `s`,
for the structure `J` pushed forward by the chart, followed by the coordinates
`SymplecticGeometry.stdFrameCoords` on the vectors `e_i`. -/
theorem delReading_def (k : ℕ) (x : M) (s : Π y, PowerBundle P k y) :
    D.delReading k x s = stdFrameCoords ι ℂ ∘
      modelDelWith (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph) (D.reading k x s) :=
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
  rw [delReading_def, Function.comp_apply, stdFrameCoords_apply_apply,
    modelDelWith_apply_eq_complexLinearPart, ← connectionReading_def]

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
  rw [delReading_def, Function.comp_apply, stdFrameCoords_apply_apply, modelDelWith_apply,
    connectionReading_def]

/-- **`∂ = ∇ - ∂̄` in the chart.** The `i`-th coordinate of the reading of `∂ s` at `z` is the
connection read in the chart minus the `∂̄` reading, both evaluated on
`e_i = complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)`. -/
theorem delReading_apply_eq_sub (k : ℕ) (x : M) (s : Π y, PowerBundle P k y) (z : StdSpace ι)
    (i : ι) :
    D.delReading k x s z i =
      D.connectionReading k x s z (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)) -
        D.dbarReading k x s z (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)) := by
  rw [delReading_def, Function.comp_apply, stdFrameCoords_apply_apply, eq_sub_iff_add_eq,
    dbarReading_def, ← add_apply, modelDelWith_add_modelDbarWith, connectionReading_def]

/-- The reading of `∂ s` is additive on sections whose readings are differentiable at `z`. -/
theorem delReading_add {k : ℕ} {x : M} {s t : Π y, PowerBundle P k y} {z : StdSpace ι}
    (hs : DifferentiableAt ℝ (D.reading k x s) z) (ht : DifferentiableAt ℝ (D.reading k x t) z) :
    D.delReading k x (s + t) z = D.delReading k x s z + D.delReading k x t z := by
  ext i
  simp only [delReading_def, Function.comp_apply, stdFrameCoords_apply_apply, reading_add,
    modelDelWith_add hs ht, add_apply, PiLp.add_apply]

@[simp]
theorem delReading_smul (k : ℕ) (x : M) (c : ℂ) (s : Π y, PowerBundle P k y) (z : StdSpace ι) :
    D.delReading k x (c • s) z = c • D.delReading k x s z := by
  ext i
  simp only [delReading_def, Function.comp_apply, stdFrameCoords_apply_apply, reading_smul,
    modelDelWith_smul, smul_apply, PiLp.smul_apply]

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
  have hJ : ContDiffAt ℝ n (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph) z :=
    (J.contDiffAt_chartPushforward (D.chart k x) hz).of_le (by exact_mod_cast le_top)
  rw [delReading_def]
  exact (stdFrameCoords ι ℂ).contDiff.contDiffAt.comp z (contDiffAt_modelDelWith hJ hs)

/-- **Jets of the reading of `∂ s`.** On a boundaryless manifold, for every order `r` there is a
constant `C ≥ 0`, independent of `k ≥ k₀`, of the centre `x` and of the section `s`, such that at
every point `z` of the ball of radius `ρ₀ * √k` where the reading of `s` is `C^(r + 1)`, the
`r`-jet norm at `z` of the reading of `∂ s` is at most `C * (1 + ‖z‖)` times the
`(r + 1)`-jet norm at `z` of the reading of `s`. -/
theorem exists_jetNormAt_delReading_le [I.Boundaryless] (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {k : ℕ}, k₀ ≤ k → ∀ (x : M) (s : Π y, PowerBundle P k y)
      {z : StdSpace ι}, z ∈ ball 0 (ρ₀ * √k) → ContDiffAt ℝ (r + 1 : ℕ) (D.reading k x s) z →
      jetNormAt ℝ r (D.delReading k x s) z ≤
        C * (1 + ‖z‖) * jetNormAt ℝ (r + 1) (D.reading k x s) z := by
  obtain ⟨A, hA0, hA⟩ := exists_jetNormAt_modelConnection_le (ι := ι) r
  obtain ⟨B, hB0, hB⟩ := D.exists_jetNormAt_dbarReading_le_jetNormAt r
  set T := stdFrameCoords ι ℂ
  refine ⟨‖T‖ * (A + B), by positivity, fun {k} hk x s z hz hs ↦ ?_⟩
  set f := D.reading k x s
  set J1 := jetNormAt ℝ (r + 1) f z
  have hs' : ContDiffAt ℝ ((r : ℕ∞) + 1) f z := by exact_mod_cast hs
  have heq : D.delReading k x s = T ∘ (D.connectionReading k x s - D.dbarReading k x s) := by
    funext w
    ext i
    simp [T, D.delReading_apply_eq_sub]
  have hc : ContDiffAt ℝ r (D.connectionReading k x s) z := D.contDiffAt_connectionReading hs'
  have hd : ContDiffAt ℝ r (D.dbarReading k x s) z :=
    D.contDiffAt_dbarReading (D.ball_subset_target hk x hz) hs'
  have hjcd : jetNormAt ℝ r (D.connectionReading k x s - D.dbarReading k x s) z ≤
      A * (1 + ‖z‖) * J1 + B * (1 + ‖z‖) * J1 := by
    refine (jetNormAt_sub_le hc hd).trans ?_
    have hcR : D.connectionReading k x s = modelConnection f :=
      funext (D.connectionReading_def k x s)
    exact add_le_add (hcR ▸ hA f hs) (hB hk x s hz hs)
  rw [heq]
  calc jetNormAt ℝ r (T ∘ (D.connectionReading k x s - D.dbarReading k x s)) z
      ≤ ‖T‖ * ((A + B) * (1 + ‖z‖) * J1) :=
        (jetNormAt_comp_left_le T (hc.sub hd)).trans
          (mul_le_mul_of_nonneg_left (hjcd.trans_eq (by ring)) (norm_nonneg T))
    _ = ‖T‖ * (A + B) * (1 + ‖z‖) * J1 := by ring

/-! ### Zeros and the value at the centre -/

/-- **The reading of `∂ s` vanishes exactly where `∂ s` does.** For `k₀ ≤ k`, at a point `z` of
the ball of radius `ρ₀ * √k` where the reading of `s` is differentiable and the structure `J_z`
pushed forward by the chart is within distance `1` of `J₀` in operator norm, the reading of `∂ s`
at `z` is zero if and only if the `(1,0)`-part `J.oneZeroPart` of `D_k s` vanishes at
`(D.chart k x).symm z`. -/
theorem delReading_eq_zero_iff (hα : IsCircleConnectionForm α) {k : ℕ}
    (hk : k₀ ≤ k) {x : M} {s : Π y, PowerBundle P k y} {z : StdSpace ι}
    (hz : z ∈ ball 0 (ρ₀ * √k)) (hs : DifferentiableAt ℝ (D.reading k x s) z)
    (hJ : ‖J.chartPushforward (D.chart k x).toOpenPartialHomeomorph z -
        stdComplexStructureCLM ι‖ < 1) :
    D.delReading k x s z = 0 ↔
      J.oneZeroPart (powerConnection α k s ((D.chart k x).symm z)) = 0 := by
  have hzt : z ∈ (D.chart k x).target := D.ball_subset_target hk x hz
  -- The reading of `∂ s` vanishes exactly when the complex-linear part `ℓ` of the connection
  -- reading does, since `J_z` squares to `-1` and is close to `J₀`.
  rw [delReading_def, Function.comp_apply]
  simp only [modelDelWith_def, ← connectionReading_def]
  rw [stdFrameCoords_complexLinearPartContinuousLinearMap_eq_zero_iff
    (J.chartPushforward_mul_self _ hzt) hJ]
  set Jz := J.chartPushforward (D.chart k x).toOpenPartialHomeomorph z
  set ℓ := complexLinearPartContinuousLinearMap Jz (Complex.smulIEquiv ℂ : ℂ →L[ℝ] ℂ)
    (D.connectionReading k x s z)
  -- `ℓ` is `∂ s` read through the derivative of the inverse chart and the frame.
  have hpart (v : StdSpace ι) :
      J.oneZeroPart (powerConnection α k s ((D.chart k x).symm z))
          (mfderiv 𝓘(ℝ, StdSpace ι) I (D.chart k x).symm z v) =
        AssociatedBundle.mk Circle (D.frame k x ((D.chart k x).symm z))
          (PowerModel.toComplex.symm (ℓ v)) := by
    rw [D.oneZeroPart_powerConnection_chart_symm_apply hα hk hz hs v,
      complexLinearPartContinuousLinearMap_smulIEquiv_apply_apply]
  constructor
  · intro h0
    ext u
    rw [← (D.chart k x).mfderiv_symm_apply_mfderiv_apply_of_mem_target (by simp) hzt u]
    have hmk (w : StdSpace ι) : AssociatedBundle.mk Circle (D.frame k x ((D.chart k x).symm z))
        ((PowerModel.toComplex (k := k)).symm (ℓ w)) = 0 := by
      rw [h0, zero_apply, ← D.fibreEquiv_symm_apply, map_zero]
    exact (hpart _).trans ((hmk _).trans (zero_apply _).symm)
  · intro h0
    ext v
    have hv := hpart v
    rw [h0, zero_apply, eq_comm, ← D.fibreEquiv_symm_apply,
      LinearIsometryEquiv.map_eq_zero_iff] at hv
    rw [hv, zero_apply]

/-- **The reading of `∂ s` at the centre as an operator norm.** For `k₀ ≤ k`, the norm of the
reading of `∂ s` in the chart centred at `x`, at `0`, is the operator norm of the model `∂` for
`J₀` (`SymplecticGeometry.modelDel`) of the reading of `s` at `0`: at `0` the structure pushed
forward by the chart is `J₀`, for which the model `∂` is complex linear. -/
theorem norm_delReading_zero_eq_norm_modelDel {k : ℕ} (hk : k₀ ≤ k) (x : M)
    (s : Π y, PowerBundle P k y) :
    ‖D.delReading k x s 0‖ = ‖modelDel (D.reading k x s) 0‖ := by
  have hdel : D.delReading k x s 0 = stdFrameCoords ι ℂ (modelDel (D.reading k x s) 0) := by
    rw [delReading_def, Function.comp_apply, D.modelDelWith_chartPushforward_zero hk]
  rw [hdel, norm_stdFrameCoords_modelDel]

/-- **The derivative of the model `∂` at the centre.** On a boundaryless manifold with `ρ₀ > 0`
there is a constant `K ≥ 0`, independent of `k`, of the centre `x` and of the section `s`, with
the following property. For `k₀ ≤ k` with `k ≠ 0`, if the reading `f` of `s` in the chart centred
at `x` is `C²` at `0`, then for every direction `b` the derivative at `0` in the direction `b` of
the model `∂` of `f`, for the structure `J_x` pushed forward by the chart, has operator norm at
most `K` times `‖d(D.delReading k x s)_0 b‖ + ‖D.delReading k x s 0‖ * ‖b‖`.

The model `∂` is complex linear for `J_x` near `0`, and `J_x 0 = J₀`; differentiating this at `0`
shows that its derivative fails to be complex linear for `J₀` by at most a multiple of its value
at `0`, so its norm is controlled by its values on the vectors `e_i`
(`SymplecticGeometry.mul_norm_le_norm_stdFrameCoords_add`). -/
theorem exists_norm_fderiv_modelDelWith_zero_apply_le [I.Boundaryless] (hρ₀ : 0 < ρ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {k : ℕ}, k₀ ≤ k → k ≠ 0 → ∀ (x : M) (s : Π y, PowerBundle P k y),
      ContDiffAt ℝ 2 (D.reading k x s) 0 → ∀ b : StdSpace ι,
      ‖fderiv ℝ (modelDelWith (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph)
          (D.reading k x s)) 0 b‖ ≤
        K * (‖fderiv ℝ (D.delReading k x s) 0 b‖ + ‖D.delReading k x s 0‖ * ‖b‖) := by
  set c : ℝ := (1 + √(Fintype.card ι)) / 2
  set B : ℝ := |D.bound 1|
  refine ⟨1 + c * B, by positivity, fun {k} hk hk0 x s hs b ↦ ?_⟩
  set Jy := J.chartPushforward (D.chart k x).toOpenPartialHomeomorph
  set f := D.reading k x s
  set ℓ := modelDelWith Jy f
  set J₀ := stdComplexStructureCLM ι
  have h0t := D.zero_mem_chart_target hk x
  have hJc : ContDiffAt ℝ 1 Jy 0 :=
    (J.contDiffAt_chartPushforward (D.chart k x) h0t).of_le (by exact_mod_cast le_top)
  have hJd : DifferentiableAt ℝ Jy 0 := hJc.differentiableAt one_ne_zero
  have hℓd : DifferentiableAt ℝ ℓ 0 :=
    (contDiffAt_modelDelWith hJc (by exact_mod_cast hs)).differentiableAt one_ne_zero
  -- On the target of the chart, `ℓ p` is complex linear for `Jy p`, which squares to `-1`.
  have hlin : (fun p ↦ (ℓ p).comp (Jy p)) =ᶠ[𝓝 0] Complex.I • ℓ := by
    filter_upwards [(D.chart k x).open_target.mem_nhds h0t] with p hp
    rw [Pi.smul_apply]
    refine modelDelWith_comp_eq_I_smul ?_ f
    rw [← ContinuousLinearMap.mul_def]
    exact J.chartPushforward_mul_self (D.chart k x) hp
  set L := fderiv ℝ ℓ 0 b
  have hmain := mul_norm_le_norm_stdFrameCoords_add
    stdComplexStructureCLM_comp_self L
  rw [sub_self, norm_zero, sub_zero, one_mul] at hmain
  -- The vector `(L e_i)ᵢ` is the derivative of the reading of `∂ s` in the direction `b`.
  have hvec : stdFrameCoords ι ℂ L = fderiv ℝ (D.delReading k x s) 0 b := by
    rw [delReading_def, ((stdFrameCoords ι ℂ).hasFDerivAt.comp 0 hℓd.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply]
  have hJ' : ‖fderiv ℝ Jy 0‖ ≤ B := by
    refine (D.norm_fderiv_chartPushforward_zero_le hρ₀ hk hk0 x).trans ?_
    rw [← Real.inv_sqrt_eq_rpow]
    calc D.bound 1 * (√k)⁻¹ ≤ |D.bound 1| * (√k)⁻¹ := by gcongr; exact le_abs_self _
      _ ≤ |D.bound 1| * 1 := by gcongr; exact Real.inv_sqrt_natCast_le_one k
      _ = B := mul_one _
  have hℓ0 : ‖ℓ 0‖ = ‖D.delReading k x s 0‖ := by
    rw [D.norm_delReading_zero_eq_norm_modelDel hk, ← D.modelDelWith_chartPushforward_zero hk x]
  -- Differentiating at `0` in the direction `b`, where `Jy 0 = J₀`.
  have hcomp : ‖L ∘L J₀ - Complex.I • L‖ ≤ ‖D.delReading k x s 0‖ * (B * ‖b‖) := by
    have h := norm_fderiv_apply_comp_sub_I_smul_le hℓd hJd hlin b
    rw [show Jy 0 = J₀ from D.chartPushforward_zero_eq hk x, hℓ0, mul_assoc] at h
    exact h.trans (by gcongr)
  rw [hvec] at hmain
  have hc : 0 ≤ c := by positivity
  have hB : 0 ≤ B := abs_nonneg _
  have hV := norm_nonneg (fderiv ℝ (D.delReading k x s) 0 b)
  have hN := norm_nonneg (D.delReading k x s 0)
  have hb := norm_nonneg b
  calc ‖L‖ ≤ ‖fderiv ℝ (D.delReading k x s) 0 b‖ + c * (‖D.delReading k x s 0‖ * (B * ‖b‖)) :=
        hmain.trans (by gcongr)
    _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hc hB) hV]

/-- **The reading of `∂ s` at the centre.** Let the metric of `M` be `g(u, w) = σ(u, J w)`,
`k₀ ≤ k` with `k ≠ 0` and `ρ₀ > 0`. If the reading of `s` in the chart centred at `x` is
differentiable at `0`, the norm of the reading of `∂ s` at `0` is `(2π k)^(-1/2)` times the
operator norm of the `(1,0)`-part `J.oneZeroPart` of `D_k s` at `x`. -/
theorem norm_delReading_zero [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {k : ℕ} (hk : k₀ ≤ k) (hk0 : k ≠ 0) {x : M}
    {s : Π y, PowerBundle P k y} (hs : DifferentiableAt ℝ (D.reading k x s) 0) :
    ‖D.delReading k x s 0‖ =
      (2 * Real.pi * k) ^ (-1 / 2 : ℝ) * ‖J.oneZeroPart (powerConnection α k s x)‖ := by
  rw [D.rpow_mul_norm_oneZeroPart_powerConnection_eq hg hα hρ₀ hk hk0 hs,
    D.norm_delReading_zero_eq_norm_modelDel hk]

/-- **`∂̄ s ≤ κ ∂ s` at a point of a chart, from the reading of `∂ s`.** Let the metric of `M` be
`g(u, w) = σ(u, J w)`, `k₀ ≤ k`, `z` a point of the ball of radius `ρ₀ * √k` where the reading of
`s` is differentiable, `y = (D.chart k x).symm z`, `t = max (D.bound 1) 0 * ‖z‖ / √k < 1` and
`0 ≤ κ`. If `√((1 + t) / (1 - t)) * ‖D.dbarReading k x s z‖ ≤ κ * ‖D.delReading k x s z‖`, then
`‖J.zeroOnePart (powerConnection α k s y)‖ ≤
√(card ι) * κ * ‖J.oneZeroPart (powerConnection α k s y)‖`: the reading of `∂ s` is the vector
of values of the model `∂` on the `e_i`, whose norm is at most `√(card ι)` times the operator
norm of that model `∂` (`SymplecticGeometry.norm_stdFrameCoords_apply_le`). Where the reading of
`∂ s` vanishes, so does the `(1,0)`-part, by
`SymplecticGeometry.RescaledUnitaryCharts.delReading_eq_zero_iff`. -/
theorem norm_zeroOnePart_powerConnection_chart_symm_le_of_delReading
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hα : IsCircleConnectionForm α) {k : ℕ} (hk : k₀ ≤ k) {x : M} {s : Π y, PowerBundle P k y}
    {z : StdSpace ι} (hz : z ∈ ball 0 (ρ₀ * √k)) (hs : DifferentiableAt ℝ (D.reading k x s) z)
    (ht : max (D.bound 1) 0 * ‖z‖ / √k < 1) {κ : ℝ} (hκ : 0 ≤ κ)
    (h : √((1 + max (D.bound 1) 0 * ‖z‖ / √k) / (1 - max (D.bound 1) 0 * ‖z‖ / √k)) *
        ‖D.dbarReading k x s z‖ ≤ κ * ‖D.delReading k x s z‖) :
    ‖J.zeroOnePart (powerConnection α k s ((D.chart k x).symm z))‖ ≤
      √(Fintype.card ι) * κ * ‖J.oneZeroPart (powerConnection α k s ((D.chart k x).symm z))‖ := by
  refine D.norm_zeroOnePart_powerConnection_chart_symm_le_of_modelDelWith hg hα hk hz hs ht
    (by positivity) (h.trans ?_)
  rw [delReading_def, Function.comp_apply, mul_comm √_ κ, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_stdFrameCoords_apply_le _) hκ

/-! ### The transversality quantity of `∂ s` -/

/-- The **transversality quantity of `∂ s`** at `x`, read in the chart and the frame centred at
`x`: `max ‖u 0‖ (rightInverseNorm (fderiv ℝ u 0))⁻¹` for `u = D.delReading k x s`
(`ContinuousLinearMap.maxNormInvRightInverseNorm`), where
`ContinuousLinearMap.rightInverseNorm` is the least norm of a right inverse, and its reciprocal is
`0` when the derivative is not onto.

The reciprocal is also `0` when `ι` is empty, since then `0` is a right inverse of the zero map
between zero spaces: the quantity is then `0` (`delTransversalityQuantity_of_isEmpty`), and
`le_delTransversalityQuantity_iff` takes `[Nonempty ι]`. -/
noncomputable def delTransversalityQuantity (k : ℕ) (s : Π y, PowerBundle P k y) (x : M) : ℝ :=
  ContinuousLinearMap.maxNormInvRightInverseNorm (D.delReading k x s 0)
    (fderiv ℝ (D.delReading k x s) 0)

theorem delTransversalityQuantity_def (k : ℕ) (s : Π y, PowerBundle P k y) (x : M) :
    D.delTransversalityQuantity k s x =
      ContinuousLinearMap.maxNormInvRightInverseNorm (D.delReading k x s 0)
        (fderiv ℝ (D.delReading k x s) 0) :=
  (rfl)

/-- The norm of the reading of `∂ s` at the centre is at most the transversality quantity. -/
theorem norm_le_delTransversalityQuantity (k : ℕ) (s : Π y, PowerBundle P k y) (x : M) :
    ‖D.delReading k x s 0‖ ≤ D.delTransversalityQuantity k s x :=
  ContinuousLinearMap.norm_le_maxNormInvRightInverseNorm _ _

/-- The reciprocal of the least norm of a right inverse of the derivative at the centre of the
reading of `∂ s` is at most the transversality quantity. -/
theorem inv_rightInverseNorm_le_delTransversalityQuantity (k : ℕ) (s : Π y, PowerBundle P k y)
    (x : M) :
    (ContinuousLinearMap.rightInverseNorm (fderiv ℝ (D.delReading k x s) 0))⁻¹ ≤
      D.delTransversalityQuantity k s x :=
  ContinuousLinearMap.inv_rightInverseNorm_le_maxNormInvRightInverseNorm _ _

theorem delTransversalityQuantity_nonneg (k : ℕ) (s : Π y, PowerBundle P k y) (x : M) :
    0 ≤ D.delTransversalityQuantity k s x :=
  ContinuousLinearMap.maxNormInvRightInverseNorm_nonneg _ _

/-- In dimension zero the transversality quantity of `∂ s` is `0`. -/
theorem delTransversalityQuantity_of_isEmpty [IsEmpty ι] (k : ℕ) (s : Π y, PowerBundle P k y)
    (x : M) : D.delTransversalityQuantity k s x = 0 :=
  ContinuousLinearMap.maxNormInvRightInverseNorm_of_subsingleton _ _

/-- **The transversality quantity of `∂ s` and lower bounds.** For `ι` nonempty, `η` is at
most the transversality quantity of `∂ s` at `x` exactly when, if the reading
`u = D.delReading k x s` has `‖u 0‖ < η`, its derivative at `0` is bounded below by `η`:
`η * ‖v‖ ≤ ‖fderiv ℝ u 0 v‖` for every `v`. -/
theorem le_delTransversalityQuantity_iff [Nonempty ι] {η : ℝ} (k : ℕ)
    (s : Π y, PowerBundle P k y) (x : M) :
    η ≤ D.delTransversalityQuantity k s x ↔
      (‖D.delReading k x s 0‖ < η →
        ∀ v, η * ‖v‖ ≤ ‖fderiv ℝ (D.delReading k x s) 0 v‖) :=
  ContinuousLinearMap.le_maxNormInvRightInverseNorm_iff
    (finrank_euclideanSpace_sum_self_eq_finrank_euclideanSpace_complex ι)

/-- **A lower bound from the transversality quantity of `∂ s`.** If `η` is at most the
transversality quantity of `∂ s` at `x` and the reading `u = D.delReading k x s` has
`‖u 0‖ < η`, then `η * ‖v‖ ≤ ‖fderiv ℝ u 0 v‖` for every `v`. This holds in every dimension: in
dimension zero `v = 0`. -/
theorem mul_norm_le_norm_fderiv_delReading_of_le_delTransversalityQuantity {η : ℝ} {k : ℕ}
    {s : Π y, PowerBundle P k y} {x : M} (h : η ≤ D.delTransversalityQuantity k s x)
    (hu : ‖D.delReading k x s 0‖ < η) (v : StdSpace ι) :
    η * ‖v‖ ≤ ‖fderiv ℝ (D.delReading k x s) 0 v‖ :=
  ContinuousLinearMap.mul_norm_le_of_le_maxNormInvRightInverseNorm
    (finrank_euclideanSpace_sum_self_eq_finrank_euclideanSpace_complex ι) h hu v

/-- **Real transversality bounds the transversality quantity of `∂ s`.** For `ι` nonempty, if
the reading of `∂ s` in the chart centred at `x` is real transverse to `0` with
constant `η` at the centre, then `η` is at most the transversality quantity of `∂ s` at `x`. -/
theorem le_delTransversalityQuantity_of_isRealTransverseOn [Nonempty ι] {η : ℝ} {k : ℕ}
    {s : Π y, PowerBundle P k y} {x : M}
    (h : IsRealTransverseOn η (D.delReading k x s) {0}) :
    η ≤ D.delTransversalityQuantity k s x :=
  (D.le_delTransversalityQuantity_iff k s x).2 fun hu ↦
    isRealTransverseOn_singleton_iff.1 h hu.le

/-- A sequence `s` of sections, `s k` of `PowerBundle P k`, is **uniformly transverse in the
sense of `∂`** with constant `η` when, for `k` large, `η` is at most the transversality quantity
of `∂ (s k)` at every point. -/
def IsUniformlyTransverseDel (η : ℝ) (s : ∀ k : ℕ, Π y, PowerBundle P k y) : Prop :=
  ∀ᶠ k in Filter.atTop, ∀ x : M, η ≤ D.delTransversalityQuantity k (s k) x

theorem isUniformlyTransverseDel_def {η : ℝ} {s : ∀ k : ℕ, Π y, PowerBundle P k y} :
    D.IsUniformlyTransverseDel η s ↔
      ∀ᶠ k in Filter.atTop, ∀ x : M, η ≤ D.delTransversalityQuantity k (s k) x :=
  Iff.rfl

variable {D} in
/-- Uniform transversality in the sense of `∂` with a constant `η` gives it with every smaller
constant. -/
theorem IsUniformlyTransverseDel.mono {η η' : ℝ} {s : ∀ k : ℕ, Π y, PowerBundle P k y}
    (hs : D.IsUniformlyTransverseDel η s) (hη : η' ≤ η) : D.IsUniformlyTransverseDel η' s :=
  Filter.Eventually.mono hs fun _ hk x ↦ hη.trans (hk x)

variable {D} in
/-- Uniform transversality in the sense of `∂` depends only on the sections for `k` large. -/
theorem IsUniformlyTransverseDel.congr {η : ℝ} {s t : ∀ k : ℕ, Π y, PowerBundle P k y}
    (hs : D.IsUniformlyTransverseDel η s) (hst : ∀ᶠ k in Filter.atTop, s k = t k) :
    D.IsUniformlyTransverseDel η t :=
  Filter.Eventually.mono (hs.and hst) fun _ ⟨hk, he⟩ ↦ he ▸ hk

/-- **Real transversality gives uniform transversality in the sense of `∂`.** For `ι` nonempty,
if for `k` large the reading of `∂ (s k)` in the chart centred at every `x` is real transverse to
`0` with constant `η` at the centre, then `s` is uniformly transverse in the sense of `∂` with
constant `η`. -/
theorem IsUniformlyTransverseDel.of_isRealTransverseOn [Nonempty ι] {η : ℝ}
    {s : ∀ k : ℕ, Π y, PowerBundle P k y}
    (h : ∀ᶠ k in Filter.atTop, ∀ x : M, IsRealTransverseOn η (D.delReading k x (s k)) {0}) :
    D.IsUniformlyTransverseDel η s :=
  h.mono fun _ hk x ↦ D.le_delTransversalityQuantity_of_isRealTransverseOn (hk x)

/-- **Stability of the transversality quantity of `∂ s`.** On a boundaryless manifold with
`ρ₀ > 0`, there is a constant `C ≥ 0`, independent of `k ≥ k₀` with `k ≠ 0`, of the centre `x`
and of the sections, such that whenever the readings of `s` and `t` in the chart centred at `x`
are `C²` at `0`, adding `t` to `s` changes the transversality quantity of `∂ s` at `x` by at most
`C` times the `2`-jet norm `D.jetNorm k 2 t x`. -/
theorem exists_abs_delTransversalityQuantity_add_sub_le_jetNorm [I.Boundaryless]
    (hρ₀ : 0 < ρ₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {k : ℕ}, k₀ ≤ k → k ≠ 0 → ∀ {x : M} {s t : Π y, PowerBundle P k y},
      ContDiffAt ℝ 2 (D.reading k x s) 0 → ContDiffAt ℝ 2 (D.reading k x t) 0 →
      |D.delTransversalityQuantity k (s + t) x - D.delTransversalityQuantity k s x| ≤
        C * D.jetNorm k 2 t x := by
  obtain ⟨C, hC0, hC⟩ := D.exists_jetNormAt_delReading_le 1
  refine ⟨C, hC0, fun {k} hk hk0 x s t hs ht ↦ ?_⟩
  have hz : (0 : StdSpace ι) ∈ ball 0 (ρ₀ * √k) :=
    mem_ball_self (mul_pos hρ₀ (Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hk0)))
  have h0 : (0 : StdSpace ι) ∈ (D.chart k x).target := D.ball_subset_target hk x hz
  -- Near `0` both readings are differentiable, so the reading of `∂` is additive there.
  have hadd : D.delReading k x (s + t) =ᶠ[nhds 0] D.delReading k x s + D.delReading k x t := by
    filter_upwards [hs.eventually (by simp), ht.eventually (by simp)] with w hsw htw
    exact D.delReading_add (hsw.differentiableAt (by simp)) (htw.differentiableAt (by simp))
  have hus : DifferentiableAt ℝ (D.delReading k x s) 0 :=
    (D.contDiffAt_delReading (n := 1) h0 hs).differentiableAt one_ne_zero
  have hut : DifferentiableAt ℝ (D.delReading k x t) 0 :=
    (D.contDiffAt_delReading (n := 1) h0 ht).differentiableAt one_ne_zero
  have hJ : jetNormAt ℝ 1 (D.delReading k x t) 0 ≤ C * D.jetNorm k 2 t x := by
    have h := hC hk x t hz (by exact_mod_cast ht)
    rwa [norm_zero, add_zero, mul_one, ← jetNorm_def] at h
  rw [delTransversalityQuantity_def, delTransversalityQuantity_def, hadd.eq_of_nhds,
    hadd.fderiv_eq, Pi.add_apply, fderiv_add hus hut]
  exact (ContinuousLinearMap.abs_maxNormInvRightInverseNorm_add_sub_le _ _ _ _).trans
    (max_le ((norm_le_jetNormAt 1 _ _).trans hJ) ((norm_fderiv_le_jetNormAt le_rfl _ _).trans hJ))

/-- **Adding a section small in `C²` keeps uniform transversality in the sense of `∂`.** On a
boundaryless manifold with `ρ₀ > 0`, there is a constant `C ≥ 0` such that, whenever `s` is
uniformly transverse in the sense of `∂` with constant `η` and, for `k` large and every `x`, the
readings of `s k` and `t k` in the chart centred at `x` are `C²` at `0` and the `2`-jet norm
`D.jetNorm k 2 (t k) x` is at most `ε`, the sum `s + t` is uniformly transverse in the sense of
`∂` with constant `η - C * ε`. -/
theorem exists_isUniformlyTransverseDel_add_of_jetNorm_le [I.Boundaryless] (hρ₀ : 0 < ρ₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {η ε : ℝ} {s t : ∀ k : ℕ, Π y, PowerBundle P k y},
      D.IsUniformlyTransverseDel η s →
      (∀ᶠ k in Filter.atTop, ∀ x : M, ContDiffAt ℝ 2 (D.reading k x (s k)) 0) →
      (∀ᶠ k in Filter.atTop, ∀ x : M, ContDiffAt ℝ 2 (D.reading k x (t k)) 0) →
      (∀ᶠ k in Filter.atTop, ∀ x : M, D.jetNorm k 2 (t k) x ≤ ε) →
      D.IsUniformlyTransverseDel (η - C * ε) (s + t) := by
  obtain ⟨C, hC0, hC⟩ := D.exists_abs_delTransversalityQuantity_add_sub_le_jetNorm hρ₀
  refine ⟨C, hC0, fun {η ε s t} hs hsd htd hε ↦ ?_⟩
  filter_upwards [hs, hsd, htd, hε, Filter.eventually_ge_atTop k₀,
    Filter.eventually_ne_atTop 0] with k hk hsk htk hεk hk₀ hk0 x
  have h := hC hk₀ hk0 (hsk x) (htk x)
  rw [Pi.add_apply]
  nlinarith [(abs_le.1 h).1, hk x, hεk x, mul_le_mul_of_nonneg_left (hεk x) hC0]

end RescaledUnitaryCharts

end SymplecticGeometry

end
