/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Reading
public import SymplecticGeometry.Analysis.Complex.Euclidean.Space
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ChartTransition
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.FlatDbar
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
  the `(r + 1)`-jet norm of the reading of `s` at `z`. The proof writes `ℓ_z` as the model `∂`
  `SymplecticGeometry.modelDel` of the reading minus the change of the model `∂̄` from `J₀` to
  `J_z`, and bounds the two terms by `SymplecticGeometry.exists_jetNormAt_modelConnection_le`,
  `SymplecticGeometry.exists_jetNormAt_modelDbarWith_sub_le` and
  `SymplecticGeometry.RescaledUnitaryCharts.exists_jetNormAt_chartPushforward_sub_le`.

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
part (Tau Ceti's `TauCeti.complexLinearPartContinuousLinearMap`) of the connection read in the
chart, `D.connectionReading k x s z`, for the structure `J` pushed forward by the chart at `z` and
multiplication by `i` on `ℂ`. -/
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
  obtain ⟨B, hB0, hB⟩ := exists_jetNormAt_modelDbarWith_sub_le (ι := ι) r
  obtain ⟨Cj, hCj0, hCj⟩ := D.exists_jetNormAt_chartPushforward_sub_le r
  set J₀ : StdSpace ι →L[ℝ] StdSpace ι :=
    LinearMap.toContinuousLinearMap (stdComplexStructure ι).toLinearMap
  set K := complexLinearPartContinuousLinearMap J₀ (Complex.smulIEquiv ℂ : ℂ →L[ℝ] ℂ)
  -- The coordinates on the vectors `e_i`, as a continuous linear map.
  set T : (StdSpace ι →L[ℝ] ℂ) →L[ℝ] EuclideanSpace ℂ ι :=
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ ℂ).symm : (ι → ℂ) →L[ℝ] EuclideanSpace ℂ ι).comp
      (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.apply ℝ ℂ
        (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)))
  refine ⟨‖T‖ * (‖K‖ * A + B * Cj), by positivity, fun {k} hk x s z hz hs ↦ ?_⟩
  set f := D.reading k x s
  set Jc := J.chartPushforward (D.chart k x).toOpenPartialHomeomorph
  set J1 := jetNormAt ℝ (r + 1) f z
  have hJ1 : 0 ≤ J1 := jetNormAt_nonneg _ _ _
  have hs' : ContDiffAt ℝ ((r : ℕ∞) + 1) f z := by exact_mod_cast hs
  have hJc : ContDiffAt ℝ r Jc z :=
    (J.contDiffAt_chartPushforward (D.chart k x) (D.ball_subset_target hk x hz)).of_le
      (by exact_mod_cast le_top)
  -- `ℓ_z` is the model `∂` of `f` minus the change of the model `∂̄` from `J₀` to `Jc`.
  set a : StdSpace ι → StdSpace ι →L[ℝ] ℂ := fun w ↦ K (modelConnection f w)
  set b : StdSpace ι → StdSpace ι →L[ℝ] ℂ :=
    fun w ↦ modelDbarWith Jc f w - modelDbarWith (fun _ ↦ J₀) f w
  have heq : D.delReading k x s = T ∘ (a + -b) := by
    funext w
    ext i
    have h := modelDel_add_modelDbar f w
    rw [modelDel_def, modelDbar_def] at h
    rw [D.delReading_apply_eq_sub, connectionReading_def, dbarReading_def, ← h]
    simp [T, a, b, K, J₀, f, Jc]
    ring
  have ha : ContDiffAt ℝ r a z :=
    K.contDiff.contDiffAt.comp z (contDiffAt_modelConnection hs')
  have hb : ContDiffAt ℝ r b z :=
    (contDiffAt_modelDbarWith hJc hs').sub (contDiffAt_modelDbarWith contDiffAt_const hs')
  have hjT := jetNormAt_comp_left_le T (ha.add hb.neg)
  have hjab := jetNormAt_add_le ha hb.neg
  rw [← Pi.neg_def, jetNormAt_neg] at hjab
  have hja : jetNormAt ℝ r a z ≤ ‖K‖ * (A * (1 + ‖z‖) * J1) :=
    (jetNormAt_comp_left_le K (contDiffAt_modelConnection hs')).trans
      (by gcongr; exact hA f hs)
  -- On the ball, `k ≥ 1`, so `(√k)⁻¹ ≤ 1`.
  have hk1 : (√k)⁻¹ ≤ 1 := by
    have hk0 : k ≠ 0 := by
      rintro rfl
      simp at hz
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk0
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hk1)
  have hjJ : jetNormAt ℝ r (fun w ↦ Jc w - J₀) z ≤ Cj * (1 + ‖z‖) := by
    refine (hCj hk x hz).trans ?_
    have : 0 ≤ 1 + ‖z‖ := by positivity
    calc Cj * (√k)⁻¹ * (1 + ‖z‖) ≤ Cj * 1 * (1 + ‖z‖) := by gcongr
      _ = Cj * (1 + ‖z‖) := by ring
  have hjb : jetNormAt ℝ r b z ≤ B * (1 + ‖z‖) * (Cj * (1 + ‖z‖)) * J1 :=
    (hB Jc (fun _ ↦ J₀) f hs hJc contDiffAt_const).trans (by gcongr)
  rw [heq]
  have h1 : 1 + ‖z‖ ≤ (1 + ‖z‖) ^ 2 := by nlinarith [norm_nonneg z]
  have : 0 ≤ ‖T‖ := norm_nonneg T
  have : 0 ≤ ‖K‖ := norm_nonneg K
  calc jetNormAt ℝ r (T ∘ (a + -b)) z
      ≤ ‖T‖ * (‖K‖ * (A * (1 + ‖z‖) * J1) + B * (1 + ‖z‖) * (Cj * (1 + ‖z‖)) * J1) := by
        refine hjT.trans ?_
        gcongr
        exact hjab.trans (add_le_add hja hjb)
    _ ≤ ‖T‖ * ((‖K‖ * A + B * Cj) * (1 + ‖z‖) ^ 2 * J1) := by
        gcongr
        nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ‖K‖ * A * J1)]
    _ = ‖T‖ * (‖K‖ * A + B * Cj) * (1 + ‖z‖) ^ 2 * J1 := by ring

end RescaledUnitaryCharts

end SymplecticGeometry

end
