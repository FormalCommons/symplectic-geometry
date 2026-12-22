/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Annulus
public import TauCeti.Geometry.Symplectic.Floer.Compactness.Manifold
import TauCeti.MeasureTheory.Integral.EnergyConcentration
import TauCeti.Topology.MetricSpace.Annulus

/-!
# Steps of the neck estimates for Floer solutions in a chart

This file is a part of Tau Ceti's file
`TauCeti/Geometry/Symplectic/Floer/Compactness/Annulus/Chart.lean`, as of the commit
`9417c6f053b8` of Tau Ceti, from which it was copied. It contains six steps of the proofs of
Tau Ceti's collar control in a chart,
`IsNondegenerate.exists_pos_exists_pos_exists_forall_setIntegral_annulus_le_inChartAt` in the
namespace `TauCeti.SmoothTwoForm`, and of its small image of a neck in a chart,
`IsNondegenerate.exists_pos_forall_exists_pos_forall_norm_sub_lt_annulus_inChartAt` in the same
namespace, and not those theorems themselves, which the library takes from Tau Ceti:

* `TauCeti.SmoothTwoForm.mul_add_lt_of_lt_div` and `TauCeti.SmoothTwoForm.le_mul_add_add_of_le`:
  the arithmetic of the thresholds and of the final bound;
* `TauCeti.SmoothTwoForm.contDiffAt_and_fderiv_I_sub_eq_comp_extChartAt`: a Floer solution read
  in a chart and in linear coordinates solves the coordinate Floer equation;
* `TauCeti.SmoothTwoForm.sq_norm_le_and_le_sq_norm`: the pointwise comparison of the energy
  density with the coordinate density through a linear equivalence;
* `TauCeti.SmoothTwoForm.setIntegral_le_mul_add_setIntegral_annulus`: the comparison of the two
  energies over the parts of an annulus;
* `TauCeti.SmoothTwoForm.norm_sub_lt_of_norm_sub_lt`: distances read back through a linear
  equivalence.

They are stated under their Tau Ceti names and namespace, with Tau Ceti's statements, proofs and
docstrings. There are two changes. They are public, where Tau Ceti's are `private`, since
`SymplecticGeometry/Geometry/Symplectic/Floer/Compactness/Neck/Chart.lean` uses them for data
that depend on a parameter. And the point `α` of the chart, which Tau Ceti's file leaves to be
bound automatically in `contDiffAt_and_fderiv_I_sub_eq_comp_extChartAt`, is the variable
`{α : M}` here, since the library turns automatic binding off. Because of the first change, a
move of Tau Ceti past this commit keeps this file: it can be deleted only once Tau Ceti makes
these declarations public.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.7 (long cylinders of small energy in the proof
  that bubbles connect) and Section 8.1 (the inhomogeneous Cauchy–Riemann equation).
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Real Set Topology
open scoped Manifold RealInnerProductSpace

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {Ks Kt : ℝ × ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {α : M}

/-- The thresholds of the neck estimate: if the energy `x` of a collar and the square `y` of the
outer radius are below `δ' / (K (3π + 1) + 1)`, then `K (9π y / 4 + x) < δ'`. -/
theorem mul_add_lt_of_lt_div {K δ' x y : ℝ} (hK : 0 ≤ K) (hδ' : 0 < δ')
    (hx : x < δ' / (K * (3 * π + 1) + 1)) (hy : y < δ' / (K * (3 * π + 1) + 1)) (hy0 : 0 ≤ y) :
    K * (9 / 4 * π * y + x) < δ' := by
  have hκ : 0 < K * (3 * π + 1) + 1 := by positivity
  set q := δ' / (K * (3 * π + 1) + 1)
  have hq : (K * (3 * π + 1) + 1) * q = δ' := mul_div_cancel₀ δ' hκ.ne'
  have hq0 : 0 < q := by positivity
  have h1 : 9 / 4 * π * y + x ≤ (3 * π + 1) * q := by nlinarith [pi_pos]
  calc K * (9 / 4 * π * y + x) ≤ K * ((3 * π + 1) * q) := mul_le_mul_of_nonneg_left h1 hK
    _ < (K * (3 * π + 1) + 1) * q := by nlinarith [hq0]
    _ = δ' := hq

/-- The arithmetic closing the collar control: from the coordinate neck estimate
`E' ≤ C (E'_a + E'_b + b²)` and the comparisons `E ≤ K₂ (V + E')`, `E'_a ≤ K₁ (V_a + E_a)`,
`E'_b ≤ K₁ (V_b + E_b)` of the energies over parts of area at most `9π b² / 4`. -/
theorem le_mul_add_add_of_le {K₁ K₂ C VN EN EN' Va Ea Ea' Vb Eb Eb' b : ℝ} (hK₁ : 0 ≤ K₁)
    (hK₂ : 0 ≤ K₂) (hC : 0 ≤ C) (hEa : 0 ≤ Ea) (hEb : 0 ≤ Eb) (hVN : VN ≤ 9 / 4 * π * b ^ 2)
    (hVa : Va ≤ 9 / 4 * π * b ^ 2) (hVb : Vb ≤ 9 / 4 * π * b ^ 2) (hN : EN ≤ K₂ * (VN + EN'))
    (hneck : EN' ≤ C * (Ea' + Eb' + b ^ 2)) (ha : Ea' ≤ K₁ * (Va + Ea))
    (hb : Eb' ≤ K₁ * (Vb + Eb)) :
    EN ≤ K₂ * (C * (5 * π * K₁ + 1) + 3 * π) * (Ea + Eb + b ^ 2) := by
  have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
  calc EN ≤ K₂ * (VN + EN') := hN
    _ ≤ K₂ * (9 / 4 * π * b ^ 2 +
        C * (K₁ * (9 / 4 * π * b ^ 2 + Ea) + K₁ * (9 / 4 * π * b ^ 2 + Eb) + b ^ 2)) := by
      gcongr
      refine hneck.trans (mul_le_mul_of_nonneg_left (add_le_add_three ?_ ?_ le_rfl) hC)
      · exact ha.trans (mul_le_mul_of_nonneg_left (by linarith) hK₁)
      · exact hb.trans (mul_le_mul_of_nonneg_left (by linarith) hK₁)
    _ ≤ K₂ * ((C * (5 * π * K₁ + 1) + 3 * π) * (Ea + Eb + b ^ 2)) := by
      gcongr
      have h5 : 0 ≤ 5 * π - 1 := by linarith [two_le_pi]
      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hC hK₁) hEa) h5,
        mul_nonneg (mul_nonneg (mul_nonneg hC hK₁) hEb) h5,
        mul_nonneg (mul_nonneg (mul_nonneg hC hK₁) hb2) pi_pos.le, mul_nonneg hC hEa,
        mul_nonneg hC hEb, mul_nonneg pi_pos.le hEa, mul_nonneg pi_pos.le hEb,
        mul_nonneg pi_pos.le hb2]
    _ = K₂ * (C * (5 * π * K₁ + 1) + 3 * π) * (Ea + Eb + b ^ 2) := by ring

/-- **A Floer solution read in a chart and in linear coordinates.** Let `u` be `C³` and solve the
Floer equation for `J(z, u)` on an open set `U`, and let `w ∈ ℂ` have real coordinates
`z = equivRealProdCLM w` in `U`, with `u z` in the source of the chart `φ` at `α`. For linear
coordinates `T` of the chart, the coordinate expression `v = T ∘ φ ∘ u ∘ equivRealProdCLM` is `C³`
at `w`, its derivative in the direction `1` is `T ∂ₛ(φ ∘ u)(z)`, and it solves
`∂ₜv - X(w, v) i = J(w, v) (∂ₛv - X(w, v) 1)` at `w`, for the structure and the Hamiltonian
one-form read in the chart and written in the coordinates `T` and `w`. -/
theorem contDiffAt_and_fderiv_I_sub_eq_comp_extChartAt {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (T : E ≃L[ℝ] V) {u : ℝ × ℝ → M} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u U)
    (hfl : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedMFDeriv Ks Kt u z).toLinearMap) {w : ℂ} (hwU : equivRealProdCLM w ∈ U)
    (hws : u (equivRealProdCLM w) ∈ (extChartAt I α).source) :
    ContDiffAt ℝ 3 (fun w ↦ T (extChartAt I α (u (equivRealProdCLM w)))) w ∧
    fderiv ℝ (fun w ↦ T (extChartAt I α (u (equivRealProdCLM w)))) w 1 =
      T (fderiv ℝ (extChartAt I α ∘ u) (equivRealProdCLM w) stdComplexLineReal) ∧
    fderiv ℝ (fun w ↦ T (extChartAt I α (u (equivRealProdCLM w)))) w Complex.I -
        (((T : E →L[ℝ] V) ∘L ω.hamiltonianOneFormInChartAt α Ks Kt (equivRealProdCLM w,
          T.symm (T (extChartAt I α (u (equivRealProdCLM w)))))) ∘L
            (equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)) Complex.I =
      ((T : E →L[ℝ] V) ∘L Floer.almostComplexInChartAt I α J (equivRealProdCLM w,
          T.symm (T (extChartAt I α (u (equivRealProdCLM w))))) ∘L (T.symm : V →L[ℝ] E))
        (fderiv ℝ (fun w ↦ T (extChartAt I α (u (equivRealProdCLM w)))) w 1 -
          (((T : E →L[ℝ] V) ∘L ω.hamiltonianOneFormInChartAt α Ks Kt (equivRealProdCLM w,
            T.symm (T (extChartAt I α (u (equivRealProdCLM w)))))) ∘L
              (equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)) 1) := by
  set e := extChartAt I α
  set L' : ℂ ≃L[ℝ] ℝ × ℝ := equivRealProdCLM
  have hU' : IsOpen (U ∩ u ⁻¹' e.source) :=
    hu.continuousOn.isOpen_inter_preimage hU (isOpen_extChartAt_source α)
  obtain ⟨hcd, hcfl⟩ := ω.contDiffOn_extChartAt_comp_and_fderiv_stdComplexLineImag_sub hU'
    (hu.mono inter_subset_left) (by norm_num) (fun _ h ↦ h.2) fun z' h ↦ hfl z' h.1
  have hzU' : L' w ∈ U ∩ u ⁻¹' e.source := ⟨hwU, hws⟩
  have hvc : ContDiffAt ℝ 3 ((e ∘ u) ∘ L') w :=
    (hcd.contDiffAt (hU'.mem_nhds hzU')).comp w L'.contDiff.contDiffAt
  -- The coordinate expression is `(T ∘ (φ ∘ u)) ∘ L'`.
  have hv : (fun w ↦ T (e (u (L' w)))) = (T ∘ (e ∘ u)) ∘ L' := rfl
  refine ⟨T.contDiff.contDiffAt.comp w hvc, ?_, ?_⟩
  · rw [hv, fderiv_comp_equivRealProdCLM_one, T.comp_fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, L']
  · rw [hv]
    refine (Floer.fderiv_comp_equivRealProdCLM_I_sub_iff_fderiv_stdComplexLineImag_sub
      (J := fun p ↦ (T : E →L[ℝ] V) ∘L Floer.almostComplexInChartAt I α J (p.1, T.symm p.2) ∘L
        (T.symm : V →L[ℝ] E))
      (X := fun p ↦ (T : E →L[ℝ] V) ∘L ω.hamiltonianOneFormInChartAt α Ks Kt (p.1, T.symm p.2))
      (u := T ∘ (e ∘ u)) (y := w)).2 ?_
    rw [T.comp_fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Function.comp_apply,
      T.symm_apply_apply, ← map_sub]
    exact congrArg T (hcfl _ hzU')

omit [FiniteDimensional ℝ E] in
/-- The pointwise comparison of the energy density `ρ` of a solution and the coordinate density
`‖T g‖²`, from the comparison of `ρ` with `‖g‖²` and the norms of `T` and `T⁻¹`. -/
theorem sq_norm_le_and_le_sq_norm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : E ≃L[ℝ] V) {g : E} {ρ A B A' B' : ℝ} (hρ : 0 ≤ ρ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hA' : 0 ≤ A') (hB' : 0 ≤ B') (h₁ : ‖g‖ ^ 2 ≤ A * ρ + B) (h₂ : ρ ≤ A' * ‖g‖ ^ 2 + B') :
    ‖T g‖ ^ 2 ≤ ‖(T : E →L[ℝ] V)‖ ^ 2 * (A + B) * ρ + ‖(T : E →L[ℝ] V)‖ ^ 2 * (A + B) ∧
    ρ ≤ (A' * ‖(T.symm : V →L[ℝ] E)‖ ^ 2 + B') * ‖T g‖ ^ 2 +
      (A' * ‖(T.symm : V →L[ℝ] E)‖ ^ 2 + B') := by
  set nT := ‖(T : E →L[ℝ] V)‖
  set nS := ‖(T.symm : V →L[ℝ] E)‖
  have hgT : ‖T g‖ ^ 2 ≤ nT ^ 2 * ‖g‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((T : E →L[ℝ] V).le_opNorm g) 2
  have hgS : ‖g‖ ^ 2 ≤ nS ^ 2 * ‖T g‖ ^ 2 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    simpa using (T.symm : V →L[ℝ] E).le_opNorm (T g)
  constructor
  · calc ‖T g‖ ^ 2 ≤ nT ^ 2 * (A * ρ + B) := hgT.trans (by gcongr)
      _ ≤ nT ^ 2 * (A + B) * ρ + nT ^ 2 * (A + B) := by
        nlinarith [mul_nonneg (sq_nonneg nT) (mul_nonneg hB hρ), mul_nonneg (sq_nonneg nT) hA]
  · calc ρ ≤ A' * (nS ^ 2 * ‖T g‖ ^ 2) + B' := h₂.trans (by gcongr)
      _ ≤ (A' * nS ^ 2 + B') * ‖T g‖ ^ 2 + (A' * nS ^ 2 + B') := by
        nlinarith [mul_nonneg hB' (sq_nonneg ‖T g‖), mul_nonneg hA' (sq_nonneg nS)]

/-- **Energy comparison on the parts of an annulus.** Let `v` be `C³` on the annulus
`a / 2 ≤ |w - w₀| ≤ 3b / 2`, and let `ρ` be integrable and nonnegative there, with
`‖∂ₛv‖² ≤ A₁ ρ + A₁` and `ρ ≤ A₂ ‖∂ₛv‖² + A₂`. Then over every part `r₁ ≤ |w - w₀| ≤ r₂` of the
annulus the two energies are nonnegative and bound each other up to the area of the part. -/
theorem setIntegral_le_mul_add_setIntegral_annulus {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {v : ℂ → V} {ρ : ℂ → ℝ} {w₀ : ℂ} {a b A₁ A₂ : ℝ} (hA₁ : 0 ≤ A₁)
    (hA₂ : 0 ≤ A₂)
    (hv : ∀ w ∈ {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2}, ContDiffAt ℝ 3 v w)
    (hρ0 : ∀ w ∈ {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2}, 0 ≤ ρ w)
    (h₁ : ∀ w ∈ {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2},
      ‖fderiv ℝ v w 1‖ ^ 2 ≤ A₁ * ρ w + A₁)
    (h₂ : ∀ w ∈ {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2},
      ρ w ≤ A₂ * ‖fderiv ℝ v w 1‖ ^ 2 + A₂)
    (hint : IntegrableOn ρ {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2}) {r₁ r₂ : ℝ}
    (hsub : {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂} ⊆
      {w : ℂ | a / 2 ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ 3 * b / 2}) :
    0 ≤ ∫ w in {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂}, ρ w ∧
    0 ≤ ∫ w in {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂}, ‖fderiv ℝ v w 1‖ ^ 2 ∧
    ∫ w in {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂}, ‖fderiv ℝ v w 1‖ ^ 2 ≤
      (A₁ + A₁ + 1) * (volume.real {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂} +
        ∫ w in {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂}, ρ w) ∧
    ∫ w in {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂}, ρ w ≤
      (A₂ + A₂ + 1) * (volume.real {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂} +
        ∫ w in {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂}, ‖fderiv ℝ v w 1‖ ^ 2) := by
  have hK := isCompact_setOf_le_norm_sub_le w₀ r₁ r₂
  have hvint : IntegrableOn (fun w ↦ ‖fderiv ℝ v w 1‖ ^ 2)
      {w : ℂ | r₁ ≤ ‖w - w₀‖ ∧ ‖w - w₀‖ ≤ r₂} :=
    ContinuousOn.integrableOn_compact hK fun w hw ↦
      ((((hv w (hsub hw)).fderiv_right (m := 2) (by norm_num)).continuousAt.clm_apply
        continuousAt_const).norm.pow 2).continuousWithinAt
  have hρint := hint.mono_set hsub
  exact ⟨setIntegral_nonneg hK.isClosed.measurableSet fun w hw ↦ hρ0 w (hsub hw),
    setIntegral_nonneg hK.isClosed.measurableSet fun _ _ ↦ sq_nonneg _,
    setIntegral_le_mul_measureReal_add_setIntegral_of_le hK.isClosed.measurableSet
      hK.measure_lt_top.ne hA₁ hA₁ hvint hρint (fun w hw ↦ hρ0 w (hsub hw))
      fun w hw ↦ h₁ w (hsub hw),
    setIntegral_le_mul_measureReal_add_setIntegral_of_le hK.isClosed.measurableSet
      hK.measure_lt_top.ne hA₂ hA₂ hρint hvint (fun _ _ ↦ sq_nonneg _) fun w hw ↦ h₂ w (hsub hw)⟩

omit [FiniteDimensional ℝ E] in
/-- Points whose images under a linear equivalence `T` are within `ε / (‖T⁻¹‖ + 1)` of each other
are within `ε` of each other. -/
theorem norm_sub_lt_of_norm_sub_lt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : E ≃L[ℝ] V) {x y : E} {ε : ℝ} (hε : 0 < ε)
    (h : ‖T x - T y‖ < ε / (‖(T.symm : V →L[ℝ] E)‖ + 1)) : ‖x - y‖ < ε := by
  set nS := ‖(T.symm : V →L[ℝ] E)‖
  have hxy : ‖x - y‖ ≤ nS * ‖T x - T y‖ := by
    simpa using (T.symm : V →L[ℝ] E).le_opNorm (T x - T y)
  calc ‖x - y‖ ≤ nS * (ε / (nS + 1)) := hxy.trans (by gcongr)
    _ < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg (T.symm : V →L[ℝ] E)]

end TauCeti.SmoothTwoForm

end
