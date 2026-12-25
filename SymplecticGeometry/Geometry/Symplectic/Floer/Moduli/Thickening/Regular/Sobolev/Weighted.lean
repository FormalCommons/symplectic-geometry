/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Comparison
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Limit.Loop
import Mathlib.Data.Fintype.Order
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.FiniteTermDecay
import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax.SmoothedAbs
import SymplecticGeometry.Topology.Algebra.Module.ComplexSmulI
import TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator

/-!
# Admissible weights for the cylinders of a thickened Floer trajectory

The linearized operator of a thickened Floer trajectory `x` is made Fredholm on weighted Sobolev
spaces: on the cylinder `i`, read in a frame `Φ i : x.CylinderFrame i F`, a section `η` lies in
the weighted space when `e^{κ} η` lies in `W^{1,p}`, for a smooth weight `κ : ℝ → ℝ` whose
derivative is `-δ` near `-∞` and `δ` near `+∞`. Conjugating by `e^{κ}` shifts the limit loops of
the frame: near `-∞` the stationary operator becomes that of `Φ.limitLoopAtBot + δ i`, near `+∞`
that of `Φ.limitLoopAtTop - δ i`. This file fixes which rates `δ` are allowed.

## Main definitions

* `CylinderFrame.shiftedLimitLoopAtBot`, `CylinderFrame.shiftedLimitLoopAtTop`: the limit loops
  shifted by `δ' i` at `-∞` and by `-δ' i` at `+∞`, where `i` acts as the operator
  `Complex.I • ContinuousLinearMap.id ℝ F`.
* `ThickenedTrajectory.IsAdmissibleWeight w Φ κ δ`: `δ > 0`; `κ` is smooth with derivative `∓δ`
  outside a compact interval; for every `δ' ∈ [0, δ]` the shifted limit loops of every frame
  `Φ i` have return maps without eigenvalue one; and the term of finite rank of the cylinder
  linearization, read in the frames, decays at some rate above `δ`.

## Main results

* `CylinderFrame.coe_shiftedLimitLoopAtBot`, `CylinderFrame.coe_shiftedLimitLoopAtTop`: the
  shifted loops in the form of the hypotheses of `Sobolev/Decay.lean`.
* `CylinderFrame.im_inner_shiftedLimitLoopAtBot_add_eq_zero` and its version at `+∞`: the shifted
  loops stay infinitesimally symplectic, by
  `ContinuousLinearMap.im_inner_add_smul_I_smul_id_add_eq_zero`: adding a real multiple of
  `Complex.I • ContinuousLinearMap.id ℝ F` keeps a map infinitesimally symplectic.
* `ThickenedTrajectory.exists_isAdmissibleWeight`: every small enough `δ > 0` is the rate of an
  admissible weight. The return maps of the shifted loops depend continuously on the shift and are
  nondegenerate at shift `0` (Tau Ceti's
  `TauCeti.Floer.eventually_det_one_sub_dysonSeriesLeft_sub_smul_ne_zero`), there are finitely
  many cylinders, and the term of finite rank decays at every rate
  (`CylinderFrame.exists_norm_inverse_comp_cylinderFiniteTerm_le_exp`). The weight is
  `δ * smoothedAbs 1`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public noncomputable section

open Set Filter Topology TauCeti

/-- **Shifting by a real multiple of `i` keeps a map infinitesimally symplectic** for
`Im ⟪·, ·⟫`: multiplication by `i` is skew for the Hermitian product. -/
theorem ContinuousLinearMap.im_inner_add_smul_I_smul_id_add_eq_zero {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] {T : F →L[ℝ] F}
    (hT : ∀ v w, (inner ℂ (T v) w).im + (inner ℂ v (T w)).im = 0) (r : ℝ) (v w : F) :
    (inner ℂ ((T + r • Complex.I • ContinuousLinearMap.id ℝ F) v) w).im +
      (inner ℂ v ((T + r • Complex.I • ContinuousLinearMap.id ℝ F) w)).im = 0 := by
  have hI : (inner ℂ (r • Complex.I • v) w).im + (inner ℂ v (r • Complex.I • w)).im = 0 := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right]
    simp
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left, inner_add_right,
    Complex.add_im]
  linarith [hT v w]

namespace SymplecticGeometry

namespace Floer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}

namespace ThickenedTrajectory

variable {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  {x : ThickenedTrajectory σ p q β h 𝔰 A}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

namespace CylinderFrame

variable {i : Fin (x.domain.length + 1)} (Φ : x.CylinderFrame i F)

/-- **The shifted limit loop at `-∞`**: `Φ.limitLoopAtBot + δ' i`, where `i` acts on `F` as the
real-linear operator `Complex.I • ContinuousLinearMap.id ℝ F`. It is the loop of the stationary
operator at `-∞` after conjugation by a weight of slope `-δ'` there. -/
def shiftedLimitLoopAtBot (δ' : ℝ) : C(AddCircle (1 : ℝ), F →L[ℝ] F) :=
  Φ.limitLoopAtBot + ContinuousMap.const _ (δ' • Complex.I • ContinuousLinearMap.id ℝ F)

/-- **The shifted limit loop at `+∞`**: `Φ.limitLoopAtTop - δ' i`, where `i` acts on `F` as the
real-linear operator `Complex.I • ContinuousLinearMap.id ℝ F`. It is the loop of the stationary
operator at `+∞` after conjugation by a weight of slope `δ'` there. -/
def shiftedLimitLoopAtTop (δ' : ℝ) : C(AddCircle (1 : ℝ), F →L[ℝ] F) :=
  Φ.limitLoopAtTop - ContinuousMap.const _ (δ' • Complex.I • ContinuousLinearMap.id ℝ F)

theorem shiftedLimitLoopAtBot_apply (δ' : ℝ) (θ : AddCircle (1 : ℝ)) :
    Φ.shiftedLimitLoopAtBot δ' θ =
      Φ.limitLoopAtBot θ + δ' • Complex.I • ContinuousLinearMap.id ℝ F :=
  (rfl)

theorem shiftedLimitLoopAtTop_apply (δ' : ℝ) (θ : AddCircle (1 : ℝ)) :
    Φ.shiftedLimitLoopAtTop δ' θ =
      Φ.limitLoopAtTop θ - δ' • Complex.I • ContinuousLinearMap.id ℝ F :=
  (rfl)

/-- The shifted limit loop at `-∞`, read on `ℝ`, is the loop that the hypothesis `hdet` of
`CylinderFrame.exists_norm_le_mul_exp_atBot` shifts. -/
theorem coe_shiftedLimitLoopAtBot (δ' : ℝ) :
    (fun t : ℝ ↦ Φ.shiftedLimitLoopAtBot δ' t) =
      fun t : ℝ ↦ Φ.limitLoopAtBot t + δ' • Complex.I • ContinuousLinearMap.id ℝ F :=
  funext fun t ↦ Φ.shiftedLimitLoopAtBot_apply δ' t

/-- The shifted limit loop at `+∞`, read on `ℝ`, is the loop that the hypothesis `hdet` of
`CylinderFrame.exists_norm_le_mul_exp_atTop` shifts. -/
theorem coe_shiftedLimitLoopAtTop (δ' : ℝ) :
    (fun t : ℝ ↦ Φ.shiftedLimitLoopAtTop δ' t) =
      fun t : ℝ ↦ Φ.limitLoopAtTop t - δ' • Complex.I • ContinuousLinearMap.id ℝ F :=
  funext fun t ↦ Φ.shiftedLimitLoopAtTop_apply δ' t

@[simp]
theorem shiftedLimitLoopAtBot_zero : Φ.shiftedLimitLoopAtBot 0 = Φ.limitLoopAtBot := by
  ext θ v
  simp [shiftedLimitLoopAtBot_apply]

@[simp]
theorem shiftedLimitLoopAtTop_zero : Φ.shiftedLimitLoopAtTop 0 = Φ.limitLoopAtTop := by
  ext θ v
  simp [shiftedLimitLoopAtTop_apply]

/-- The shifted limit loop at `-∞` stays infinitesimally symplectic for `Im ⟪·, ·⟫`, since
multiplication by `i` is skew for the Hermitian product. -/
theorem im_inner_shiftedLimitLoopAtBot_add_eq_zero (δ' : ℝ) (θ : AddCircle (1 : ℝ)) (v w : F) :
    (inner ℂ (Φ.shiftedLimitLoopAtBot δ' θ v) w).im +
      (inner ℂ v (Φ.shiftedLimitLoopAtBot δ' θ w)).im = 0 := by
  rw [shiftedLimitLoopAtBot_apply]
  exact ContinuousLinearMap.im_inner_add_smul_I_smul_id_add_eq_zero
    (Φ.im_inner_limitLoopAtBot_add_eq_zero θ) δ' v w

/-- The shifted limit loop at `+∞` stays infinitesimally symplectic for `Im ⟪·, ·⟫`, since
multiplication by `i` is skew for the Hermitian product. -/
theorem im_inner_shiftedLimitLoopAtTop_add_eq_zero (δ' : ℝ) (θ : AddCircle (1 : ℝ)) (v w : F) :
    (inner ℂ (Φ.shiftedLimitLoopAtTop δ' θ v) w).im +
      (inner ℂ v (Φ.shiftedLimitLoopAtTop δ' θ w)).im = 0 := by
  rw [shiftedLimitLoopAtTop_apply, sub_eq_add_neg, ← neg_smul]
  exact ContinuousLinearMap.im_inner_add_smul_I_smul_id_add_eq_zero
    (Φ.im_inner_limitLoopAtTop_add_eq_zero θ) (-δ') v w

/-- For every shift `δ'` close enough to `0`, the shifted limit loop at `+∞` has a return map
without eigenvalue one, since the limit loop has one and the return map depends continuously on
the shift. -/
theorem eventually_det_one_sub_dysonSeriesLeft_shiftedLimitLoopAtTop_ne_zero :
    ∀ᶠ δ' in 𝓝 (0 : ℝ), LinearMap.det ((1 - dysonSeriesLeft
      (fun t : ℝ ↦ Φ.shiftedLimitLoopAtTop δ' t) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) ≠ 0 := by
  have := Φ.finiteDimensional
  have h := TauCeti.Floer.eventually_det_one_sub_dysonSeriesLeft_sub_smul_ne_zero
    Φ.contDiff_limitLoopAtTop.continuous
    (continuous_const (y := AlmostComplexStructure.ofComplexModule F))
    Φ.det_one_sub_dysonSeriesLeft_limitLoopAtTop_ne_zero
  simpa only [Complex.toContinuousLinearMap_ofComplexModule_eq_I_smul_id,
    ← coe_shiftedLimitLoopAtTop] using h

/-- For every shift `δ'` close enough to `0`, the shifted limit loop at `-∞` has a return map
without eigenvalue one, since the limit loop has one and the return map depends continuously on
the shift. -/
theorem eventually_det_one_sub_dysonSeriesLeft_shiftedLimitLoopAtBot_ne_zero :
    ∀ᶠ δ' in 𝓝 (0 : ℝ), LinearMap.det ((1 - dysonSeriesLeft
      (fun t : ℝ ↦ Φ.shiftedLimitLoopAtBot δ' t) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) ≠ 0 := by
  have := Φ.finiteDimensional
  have h := TauCeti.Floer.eventually_det_one_sub_dysonSeriesLeft_sub_smul_ne_zero
    Φ.contDiff_limitLoopAtBot.continuous
    (continuous_const (y := AlmostComplexStructure.ofComplexModule F))
    Φ.det_one_sub_dysonSeriesLeft_limitLoopAtBot_ne_zero
  have h' := (continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually h
  simpa only [Complex.toContinuousLinearMap_ofComplexModule_eq_I_smul_id, neg_smul, sub_neg_eq_add,
    ← coe_shiftedLimitLoopAtBot] using h'

end CylinderFrame

variable (w : ∀ α : A, α.val.2.chart.Unfolding (x.b α))

/-- **Admissible weights.** For frames `Φ i` along the cylinders of a thickened trajectory `x`, a
weight `κ : ℝ → ℝ` of rate `δ` is admissible when

* `0 < δ`;
* `κ` is smooth, with `deriv κ s = -δ` for `s ≤ -R` and `deriv κ s = δ` for `R ≤ s`, for some `R`;
* for every `δ' ∈ [0, δ]` and every cylinder `i`, the shifted limit loops
  `(Φ i).limitLoopAtBot + δ' i` and `(Φ i).limitLoopAtTop - δ' i` have return maps without
  eigenvalue one;
* the term of finite rank of the cylinder linearization, read in the frames, decays at some rate
  `ν > δ`: `‖(Φ i z).inverse ∘L x.cylinderFiniteTerm w i z‖ ≤ C * Real.exp (-ν * |z.1|)` for every
  cylinder `i` and every point `z`. -/
structure IsAdmissibleWeight (Φ : ∀ i, x.CylinderFrame i F) (κ : ℝ → ℝ) (δ : ℝ) : Prop where
  /-- The rate is positive. -/
  pos : 0 < δ
  /-- The weight is smooth. -/
  contDiff : ContDiff ℝ (⊤ : ℕ∞) κ
  /-- The weight has slope `-δ` near `-∞` and `δ` near `+∞`. -/
  exists_deriv_eq : ∃ R : ℝ, ∀ s : ℝ, (s ≤ -R → deriv κ s = -δ) ∧ (R ≤ s → deriv κ s = δ)
  /-- The shifted limit loops at `-∞` have return maps without eigenvalue one. -/
  det_shiftedLimitLoopAtBot_ne_zero : ∀ i, ∀ δ' ∈ Icc 0 δ, LinearMap.det ((1 - dysonSeriesLeft
    (fun t : ℝ ↦ (Φ i).shiftedLimitLoopAtBot δ' t) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) ≠ 0
  /-- The shifted limit loops at `+∞` have return maps without eigenvalue one. -/
  det_shiftedLimitLoopAtTop_ne_zero : ∀ i, ∀ δ' ∈ Icc 0 δ, LinearMap.det ((1 - dysonSeriesLeft
    (fun t : ℝ ↦ (Φ i).shiftedLimitLoopAtTop δ' t) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) ≠ 0
  /-- The term of finite rank, read in the frames, decays at a rate above `δ`. -/
  exists_norm_inverse_comp_cylinderFiniteTerm_le_exp : ∃ ν > δ, ∃ C : ℝ, ∀ i, ∀ z : ℝ × ℝ,
    ‖(Φ i z).inverse ∘L x.cylinderFiniteTerm w i z‖ ≤ C * Real.exp (-ν * |z.1|)

theorem isAdmissibleWeight_iff (Φ : ∀ i, x.CylinderFrame i F) (κ : ℝ → ℝ) (δ : ℝ) :
    IsAdmissibleWeight w Φ κ δ ↔ 0 < δ ∧ ContDiff ℝ (⊤ : ℕ∞) κ ∧
      (∃ R : ℝ, ∀ s : ℝ, (s ≤ -R → deriv κ s = -δ) ∧ (R ≤ s → deriv κ s = δ)) ∧
      (∀ i, ∀ δ' ∈ Icc 0 δ, LinearMap.det ((1 - dysonSeriesLeft
        (fun t : ℝ ↦ (Φ i).shiftedLimitLoopAtBot δ' t) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) ≠ 0) ∧
      (∀ i, ∀ δ' ∈ Icc 0 δ, LinearMap.det ((1 - dysonSeriesLeft
        (fun t : ℝ ↦ (Φ i).shiftedLimitLoopAtTop δ' t) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) ≠ 0) ∧
      ∃ ν > δ, ∃ C : ℝ, ∀ i, ∀ z : ℝ × ℝ,
        ‖(Φ i z).inverse ∘L x.cylinderFiniteTerm w i z‖ ≤ C * Real.exp (-ν * |z.1|) :=
  ⟨fun h ↦ ⟨h.pos, h.contDiff, h.exists_deriv_eq, h.det_shiftedLimitLoopAtBot_ne_zero,
    h.det_shiftedLimitLoopAtTop_ne_zero, h.exists_norm_inverse_comp_cylinderFiniteTerm_le_exp⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩⟩

/-- **The finite term decays in the frames at every rate**, uniformly over the finitely many
cylinders: the form of the last condition of `IsAdmissibleWeight`, for every rate `ν`. -/
theorem exists_norm_inverse_comp_cylinderFiniteTerm_le_exp (Φ : ∀ i, x.CylinderFrame i F)
    (ν : ℝ) : ∃ C : ℝ, ∀ i, ∀ z : ℝ × ℝ,
      ‖(Φ i z).inverse ∘L x.cylinderFiniteTerm w i z‖ ≤ C * Real.exp (-ν * |z.1|) := by
  choose C hC using fun i ↦ (Φ i).exists_norm_inverse_comp_cylinderFiniteTerm_le_exp w ν
  obtain ⟨C', hC'⟩ := Finite.exists_le C
  exact ⟨C', fun i z ↦ (hC i z).trans
    (mul_le_mul_of_nonneg_right (hC' i) (Real.exp_pos _).le)⟩

/-- **Small rates are admissible.** For frames `Φ i` along the cylinders, there is `δ₀ > 0` such
that every `δ ∈ (0, δ₀)` is the rate of an admissible weight `κ`. -/
theorem exists_isAdmissibleWeight (Φ : ∀ i, x.CylinderFrame i F) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∃ κ : ℝ → ℝ, IsAdmissibleWeight w Φ κ δ := by
  have hev : ∀ᶠ δ' in 𝓝 (0 : ℝ), ∀ i,
      LinearMap.det ((1 - dysonSeriesLeft
        (fun t : ℝ ↦ (Φ i).shiftedLimitLoopAtBot δ' t) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) ≠ 0 ∧
      LinearMap.det ((1 - dysonSeriesLeft
        (fun t : ℝ ↦ (Φ i).shiftedLimitLoopAtTop δ' t) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) ≠ 0 :=
    eventually_all.2 fun i ↦
      (Φ i).eventually_det_one_sub_dysonSeriesLeft_shiftedLimitLoopAtBot_ne_zero.and
        (Φ i).eventually_det_one_sub_dysonSeriesLeft_shiftedLimitLoopAtTop_ne_zero
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨δ₀, hδ₀, fun δ hδ ↦ ⟨fun s ↦ δ * smoothedAbs 1 s, ?_⟩⟩
  have hsmall : ∀ δ' ∈ Icc 0 δ, dist δ' 0 < δ₀ := fun δ' hδ' ↦ by
    rw [Real.dist_0_eq_abs, abs_of_nonneg hδ'.1]
    exact hδ'.2.trans_lt hδ.2
  have hderiv : ∀ s, deriv (fun s ↦ δ * smoothedAbs 1 s) s = δ * smoothedSign 1 s := fun s ↦
    ((hasDerivAt_smoothedAbs 1 s).const_mul δ).deriv
  obtain ⟨ν, hν⟩ := exists_gt δ
  refine ⟨hδ.1, contDiff_const.mul (contDiff_smoothedAbs (n := ⊤) 1), ⟨1, fun s ↦ ⟨fun hs ↦ ?_,
    fun hs ↦ ?_⟩⟩, fun i δ' hδ' ↦ (hball (hsmall δ' hδ') i).1,
    fun i δ' hδ' ↦ (hball (hsmall δ' hδ') i).2,
    ⟨ν, hν, exists_norm_inverse_comp_cylinderFiniteTerm_le_exp w Φ ν⟩⟩
  · rw [hderiv, smoothedSign_of_le_neg one_pos hs, mul_neg_one]
  · rw [hderiv, smoothedSign_of_le one_pos hs, mul_one]

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
