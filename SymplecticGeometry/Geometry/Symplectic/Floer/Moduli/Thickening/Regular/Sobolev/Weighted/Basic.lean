/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Limit.Loop
import SymplecticGeometry.Analysis.Calculus.ContDiff.BoundedDerivatives
import SymplecticGeometry.Analysis.Calculus.Deriv.MeanValue
import SymplecticGeometry.Analysis.InnerProductSpace.Basic
import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax.SmoothedAbs
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Analysis.Normed.Group.Bounded

/-!
# Admissible weights for a thickened Floer trajectory

The linearized operator of a thickened Floer trajectory `x` is made Fredholm on weighted Sobolev
spaces: on the cylinder `i`, read in a frame `Φ i : x.CylinderFrame i F`, a section `η` lies in
the weighted space when `e^{κ} η` lies in `W^{1,r}`, for a smooth weight `κ : ℝ → ℝ` whose
derivative is `-δ` near `-∞` and `δ` near `+∞`. Conjugating by `e^{κ}` shifts the limit loops of
the frame: near `-∞` the stationary operator becomes that of `Φ.limitLoopAtBot + δ i`, near `+∞`
that of `Φ.limitLoopAtTop - δ i`. This file fixes which rates `δ` are allowed. The weighted
realization itself is built in `Weighted/Cylinder.lean` and `Weighted/Realization.lean`.

## Main definitions

* `CylinderFrame.shiftedLimitLoopAtBot`, `CylinderFrame.shiftedLimitLoopAtTop`: the limit loops
  shifted by `δ' i` at `-∞` and by `-δ' i` at `+∞`, where `i` acts as the operator
  `Complex.I • ContinuousLinearMap.id ℝ F`.
* `ThickenedTrajectory.IsAdmissibleWeight Φ κ δ`: `δ > 0`; `κ` is smooth with derivative `∓δ`
  outside a compact interval; and for every `δ' ∈ [0, δ]` the shifted limit loops of every frame
  `Φ i` have return maps without eigenvalue one. No condition on the term of finite rank is
  needed: it vanishes for `|s|` large (`exists_cylinderFiniteTerm_eq_zero`).

## Main results

* `CylinderFrame.coe_shiftedLimitLoopAtBot`, `CylinderFrame.coe_shiftedLimitLoopAtTop`: the
  shifted loops in the form of the hypotheses of `Sobolev/Decay.lean`.
* `CylinderFrame.im_inner_shiftedLimitLoopAtBot_add_eq_zero` and its version at `+∞`: the shifted
  loops stay infinitesimally symplectic, by
  `ContinuousLinearMap.im_inner_add_smul_I_smul_id_add_eq_zero`: adding a real multiple of
  `Complex.I • ContinuousLinearMap.id ℝ F` keeps a map infinitesimally symplectic.
* `CylinderFrame.eventually_isNondegenerateDysonSeriesLeft_shiftedLimitLoopAtTop` and its
  version at `-∞`: the shifts whose loops have return maps without eigenvalue one form an open
  set, by `IsNondegenerateDysonSeriesLeft.eventually_sub_smul` applied to the loop already
  shifted. Over the finitely many cylinders at once:
  `ThickenedTrajectory.eventually_forall_isNondegenerateDysonSeriesLeft_shiftedLimitLoop`.
* `ThickenedTrajectory.exists_isAdmissibleWeight`: every small enough `δ > 0` is the rate of an
  admissible weight. The shifted loops are nondegenerate near shift `0`, by the openness above.
  The weight is `δ * smoothedAbs 1`.
* `IsAdmissibleWeight.exists_mem_Ioo_isNondegenerateDysonSeriesLeft_shiftedLimitLoop`:
  the nondegeneracy condition of an admissible weight of rate `δ` still holds for all shifts in
  `[0, μ]`, for some `μ` in any given interval `(δ, ν)`.
* `ThickenedTrajectory.IsAdmissibleWeight.exists_norm_deriv_le`: an admissible weight has
  bounded derivative, so that `CylinderFrame.memLp_weightedCoeff` applies to it: the weighted
  coefficient field is essentially bounded, and `weightedOperatorL` acts pointwise
  (`CylinderFrame.coeFn_weightedOperatorL`).
* `ThickenedTrajectory.IsAdmissibleWeight.deriv_mem_smoothBoundedDerivatives`: the derivative of
  an admissible weight has bounded derivatives of every order, since it is smooth and constant
  near each end (`TauCeti.mem_smoothBoundedDerivatives_of_eventually_eq`).
* `ThickenedTrajectory.IsAdmissibleWeight.bddBelow_range`: an admissible weight is bounded below.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public noncomputable section

open Set Filter Topology TauCeti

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

/-- Shifting the shifted limit loop at `+∞` once more by `-δ i` gives the shifted limit loop of
the sum of the shifts. -/
theorem shiftedLimitLoopAtTop_apply_sub_smul (δ₁ δ : ℝ) (θ : AddCircle (1 : ℝ)) :
    Φ.shiftedLimitLoopAtTop δ₁ θ - δ • Complex.I • ContinuousLinearMap.id ℝ F =
      Φ.shiftedLimitLoopAtTop (δ₁ + δ) θ := by
  rw [shiftedLimitLoopAtTop_apply, shiftedLimitLoopAtTop_apply, add_smul, sub_sub]

/-- Shifting the shifted limit loop at `-∞` once more by `-δ i` gives the shifted limit loop of
the difference of the shifts. -/
theorem shiftedLimitLoopAtBot_apply_sub_smul (δ₁ δ : ℝ) (θ : AddCircle (1 : ℝ)) :
    Φ.shiftedLimitLoopAtBot δ₁ θ - δ • Complex.I • ContinuousLinearMap.id ℝ F =
      Φ.shiftedLimitLoopAtBot (δ₁ - δ) θ := by
  rw [shiftedLimitLoopAtBot_apply, shiftedLimitLoopAtBot_apply, sub_smul, add_sub_assoc]

/-- **Nondegeneracy is open in the shift at `+∞`.** If the limit loop at `+∞` shifted by `δ₁`
has a return map without eigenvalue one, then so has the loop shifted by every `δ'` close enough
to `δ₁`, since the return map depends continuously on the shift. -/
theorem eventually_isNondegenerateDysonSeriesLeft_shiftedLimitLoopAtTop {δ₁ : ℝ}
    (h : IsNondegenerateDysonSeriesLeft (fun t : ℝ ↦ Φ.shiftedLimitLoopAtTop δ₁ t) 1) :
    ∀ᶠ δ' in 𝓝 δ₁, IsNondegenerateDysonSeriesLeft
      (fun t : ℝ ↦ Φ.shiftedLimitLoopAtTop δ' t) 1 := by
  have := Φ.finiteDimensional
  have := FiniteDimensional.completeSpace ℝ F
  have h₀ := h.eventually_sub_smul (S := fun t : ℝ ↦ Φ.shiftedLimitLoopAtTop δ₁ t)
    (A := fun _ ↦ Complex.I • ContinuousLinearMap.id ℝ F)
    ((Φ.shiftedLimitLoopAtTop δ₁).continuous.comp (AddCircle.continuous_mk' 1)) continuous_const
  have ht : Tendsto (fun δ' : ℝ ↦ δ' - δ₁) (𝓝 δ₁) (𝓝 0) := by
    simpa only [sub_self] using (continuous_sub_right δ₁).tendsto δ₁
  filter_upwards [ht.eventually h₀] with δ' hδ'
  simpa only [shiftedLimitLoopAtTop_apply_sub_smul, add_sub_cancel] using hδ'

/-- **Nondegeneracy is open in the shift at `-∞`.** If the limit loop at `-∞` shifted by `δ₁`
has a return map without eigenvalue one, then so has the loop shifted by every `δ'` close enough
to `δ₁`, since the return map depends continuously on the shift. -/
theorem eventually_isNondegenerateDysonSeriesLeft_shiftedLimitLoopAtBot {δ₁ : ℝ}
    (h : IsNondegenerateDysonSeriesLeft (fun t : ℝ ↦ Φ.shiftedLimitLoopAtBot δ₁ t) 1) :
    ∀ᶠ δ' in 𝓝 δ₁, IsNondegenerateDysonSeriesLeft
      (fun t : ℝ ↦ Φ.shiftedLimitLoopAtBot δ' t) 1 := by
  have := Φ.finiteDimensional
  have := FiniteDimensional.completeSpace ℝ F
  have h₀ := h.eventually_sub_smul (S := fun t : ℝ ↦ Φ.shiftedLimitLoopAtBot δ₁ t)
    (A := fun _ ↦ Complex.I • ContinuousLinearMap.id ℝ F)
    ((Φ.shiftedLimitLoopAtBot δ₁).continuous.comp (AddCircle.continuous_mk' 1)) continuous_const
  have ht : Tendsto (fun δ' : ℝ ↦ δ₁ - δ') (𝓝 δ₁) (𝓝 0) := by
    simpa only [sub_self] using (continuous_sub_left δ₁).tendsto δ₁
  filter_upwards [ht.eventually h₀] with δ' hδ'
  simpa only [shiftedLimitLoopAtBot_apply_sub_smul, sub_sub_cancel] using hδ'

end CylinderFrame

/-- **Nondegeneracy is open in the shift, on all cylinders at once.** If for every cylinder `i`
the limit loops of `Φ i` shifted by `δ₁` have return maps without eigenvalue one, at `-∞` and at
`+∞`, then so have the loops shifted by every `δ'` close enough to `δ₁`, there being finitely many
cylinders. -/
theorem eventually_forall_isNondegenerateDysonSeriesLeft_shiftedLimitLoop
    (Φ : ∀ i, x.CylinderFrame i F) {δ₁ : ℝ}
    (hbot : ∀ i, IsNondegenerateDysonSeriesLeft (fun t : ℝ ↦ (Φ i).shiftedLimitLoopAtBot δ₁ t) 1)
    (htop : ∀ i, IsNondegenerateDysonSeriesLeft (fun t : ℝ ↦ (Φ i).shiftedLimitLoopAtTop δ₁ t) 1) :
    ∀ᶠ δ' in 𝓝 δ₁, ∀ i,
      IsNondegenerateDysonSeriesLeft (fun t : ℝ ↦ (Φ i).shiftedLimitLoopAtBot δ' t) 1 ∧
      IsNondegenerateDysonSeriesLeft (fun t : ℝ ↦ (Φ i).shiftedLimitLoopAtTop δ' t) 1 :=
  eventually_all.2 fun i ↦
    ((Φ i).eventually_isNondegenerateDysonSeriesLeft_shiftedLimitLoopAtBot (hbot i)).and
      ((Φ i).eventually_isNondegenerateDysonSeriesLeft_shiftedLimitLoopAtTop (htop i))

/-- **Admissible weights.** For frames `Φ i` along the cylinders of a thickened trajectory `x`, a
weight `κ : ℝ → ℝ` of rate `δ` is admissible when

* `0 < δ`;
* `κ` is smooth, with `deriv κ s = -δ` for `s ≤ -R` and `deriv κ s = δ` for `R ≤ s`, for some `R`;
* for every `δ' ∈ [0, δ]` and every cylinder `i`, the shifted limit loops
  `(Φ i).limitLoopAtBot + δ' i` and `(Φ i).limitLoopAtTop - δ' i` have return maps without
  eigenvalue one. -/
structure IsAdmissibleWeight (Φ : ∀ i, x.CylinderFrame i F) (κ : ℝ → ℝ) (δ : ℝ) : Prop where
  /-- The rate is positive. -/
  pos : 0 < δ
  /-- The weight is smooth. -/
  contDiff : ContDiff ℝ (⊤ : ℕ∞) κ
  /-- The weight has slope `-δ` near `-∞` and `δ` near `+∞`. -/
  exists_deriv_eq : ∃ R : ℝ, ∀ s : ℝ, (s ≤ -R → deriv κ s = -δ) ∧ (R ≤ s → deriv κ s = δ)
  /-- The shifted limit loops at `-∞` have return maps without eigenvalue one. -/
  isNondegenerateDysonSeriesLeft_shiftedLimitLoopAtBot : ∀ i, ∀ δ' ∈ Icc 0 δ,
    IsNondegenerateDysonSeriesLeft (fun t : ℝ ↦ (Φ i).shiftedLimitLoopAtBot δ' t) 1
  /-- The shifted limit loops at `+∞` have return maps without eigenvalue one. -/
  isNondegenerateDysonSeriesLeft_shiftedLimitLoopAtTop : ∀ i, ∀ δ' ∈ Icc 0 δ,
    IsNondegenerateDysonSeriesLeft (fun t : ℝ ↦ (Φ i).shiftedLimitLoopAtTop δ' t) 1

theorem isAdmissibleWeight_iff (Φ : ∀ i, x.CylinderFrame i F) (κ : ℝ → ℝ) (δ : ℝ) :
    IsAdmissibleWeight Φ κ δ ↔ 0 < δ ∧ ContDiff ℝ (⊤ : ℕ∞) κ ∧
      (∃ R : ℝ, ∀ s : ℝ, (s ≤ -R → deriv κ s = -δ) ∧ (R ≤ s → deriv κ s = δ)) ∧
      (∀ i, ∀ δ' ∈ Icc 0 δ, IsNondegenerateDysonSeriesLeft
        (fun t : ℝ ↦ (Φ i).shiftedLimitLoopAtBot δ' t) 1) ∧
      (∀ i, ∀ δ' ∈ Icc 0 δ, IsNondegenerateDysonSeriesLeft
        (fun t : ℝ ↦ (Φ i).shiftedLimitLoopAtTop δ' t) 1) :=
  ⟨fun h ↦ ⟨h.pos, h.contDiff, h.exists_deriv_eq,
    h.isNondegenerateDysonSeriesLeft_shiftedLimitLoopAtBot,
    h.isNondegenerateDysonSeriesLeft_shiftedLimitLoopAtTop⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅⟩⟩

/-- **Small rates are admissible.** For frames `Φ i` along the cylinders, there is `δ₀ > 0` such
that every `δ ∈ (0, δ₀)` is the rate of an admissible weight `κ`. -/
theorem exists_isAdmissibleWeight (Φ : ∀ i, x.CylinderFrame i F) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∃ κ : ℝ → ℝ, IsAdmissibleWeight Φ κ δ := by
  have hev := eventually_forall_isNondegenerateDysonSeriesLeft_shiftedLimitLoop Φ (δ₁ := 0)
    (fun i ↦ by
      simpa only [CylinderFrame.shiftedLimitLoopAtBot_zero] using
        (Φ i).isNondegenerateDysonSeriesLeft_limitLoopAtBot)
    (fun i ↦ by
      simpa only [CylinderFrame.shiftedLimitLoopAtTop_zero] using
        (Φ i).isNondegenerateDysonSeriesLeft_limitLoopAtTop)
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨δ₀, hδ₀, fun δ hδ ↦ ⟨fun s ↦ δ * smoothedAbs 1 s, ?_⟩⟩
  have hsmall : ∀ δ' ∈ Icc 0 δ, dist δ' 0 < δ₀ := fun δ' hδ' ↦ by
    rw [Real.dist_0_eq_abs, abs_of_nonneg hδ'.1]
    exact hδ'.2.trans_lt hδ.2
  have hderiv : ∀ s, deriv (fun s ↦ δ * smoothedAbs 1 s) s = δ * smoothedSign 1 s := fun s ↦
    ((hasDerivAt_smoothedAbs 1 s).const_mul δ).deriv
  refine ⟨hδ.1, contDiff_const.mul (contDiff_smoothedAbs (n := ⊤) 1), ⟨1, fun s ↦ ⟨fun hs ↦ ?_,
    fun hs ↦ ?_⟩⟩, fun i δ' hδ' ↦ (hball (hsmall δ' hδ') i).1,
    fun i δ' hδ' ↦ (hball (hsmall δ' hδ') i).2⟩
  · rw [hderiv, smoothedSign_of_le_neg one_pos hs, mul_neg_one]
  · rw [hderiv, smoothedSign_of_le one_pos hs, mul_one]

/-- **Admissible weights leave a margin.** If `κ` is an admissible weight of rate `δ` and
`δ < ν`, then the shifted limit loops of every frame `Φ i` have return maps without eigenvalue one
for every shift `δ' ∈ [0, μ]`, for some `μ ∈ (δ, ν)`: nondegeneracy is open in the shift. -/
theorem IsAdmissibleWeight.exists_mem_Ioo_isNondegenerateDysonSeriesLeft_shiftedLimitLoop
    {Φ : ∀ i, x.CylinderFrame i F} {κ : ℝ → ℝ} {δ ν : ℝ} (h : IsAdmissibleWeight Φ κ δ)
    (hν : δ < ν) : ∃ μ ∈ Ioo δ ν,
      (∀ i, ∀ δ' ∈ Icc 0 μ, IsNondegenerateDysonSeriesLeft
        (fun t : ℝ ↦ (Φ i).shiftedLimitLoopAtBot δ' t) 1) ∧
      (∀ i, ∀ δ' ∈ Icc 0 μ, IsNondegenerateDysonSeriesLeft
        (fun t : ℝ ↦ (Φ i).shiftedLimitLoopAtTop δ' t) 1) := by
  have hδ : δ ∈ Icc 0 δ := ⟨h.pos.le, le_rfl⟩
  have hev := eventually_forall_isNondegenerateDysonSeriesLeft_shiftedLimitLoop Φ
    (fun i ↦ h.isNondegenerateDysonSeriesLeft_shiftedLimitLoopAtBot i δ hδ)
    (fun i ↦ h.isNondegenerateDysonSeriesLeft_shiftedLimitLoopAtTop i δ hδ)
  obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hev
  obtain ⟨μ, hδμ, hμ⟩ := exists_between (lt_min hu hν)
  have hgood : ∀ i, ∀ δ' ∈ Icc 0 μ,
      IsNondegenerateDysonSeriesLeft (fun t : ℝ ↦ (Φ i).shiftedLimitLoopAtBot δ' t) 1 ∧
      IsNondegenerateDysonSeriesLeft (fun t : ℝ ↦ (Φ i).shiftedLimitLoopAtTop δ' t) 1 := by
    intro i δ' hδ'
    rcases le_or_gt δ' δ with hle | hlt
    · exact ⟨h.isNondegenerateDysonSeriesLeft_shiftedLimitLoopAtBot i δ' ⟨hδ'.1, hle⟩,
        h.isNondegenerateDysonSeriesLeft_shiftedLimitLoopAtTop i δ' ⟨hδ'.1, hle⟩⟩
    · exact hsub ⟨hl.trans hlt, hδ'.2.trans_lt (hμ.trans_le (min_le_left _ _))⟩ i
  exact ⟨μ, ⟨hδμ, hμ.trans_le (min_le_right _ _)⟩, fun i δ' hδ' ↦ (hgood i δ' hδ').1,
    fun i δ' hδ' ↦ (hgood i δ' hδ').2⟩

/-- The derivative of an admissible weight of rate `δ` is `-δ` near `-∞`. -/
theorem IsAdmissibleWeight.eventually_deriv_eq_atBot {Φ : ∀ i, x.CylinderFrame i F}
    {κ : ℝ → ℝ} {δ : ℝ} (h : IsAdmissibleWeight Φ κ δ) : ∀ᶠ s in atBot, deriv κ s = -δ := by
  obtain ⟨R, hR⟩ := h.exists_deriv_eq
  exact eventually_atBot.2 ⟨-R, fun s hs ↦ (hR s).1 hs⟩

/-- The derivative of an admissible weight of rate `δ` is `δ` near `+∞`. -/
theorem IsAdmissibleWeight.eventually_deriv_eq_atTop {Φ : ∀ i, x.CylinderFrame i F}
    {κ : ℝ → ℝ} {δ : ℝ} (h : IsAdmissibleWeight Φ κ δ) : ∀ᶠ s in atTop, deriv κ s = δ := by
  obtain ⟨R, hR⟩ := h.exists_deriv_eq
  exact eventually_atTop.2 ⟨R, fun s hs ↦ (hR s).2 hs⟩

/-- **An admissible weight has bounded derivative**: `κ'` is continuous, and equal to `∓δ`
outside a compact interval. -/
theorem IsAdmissibleWeight.exists_norm_deriv_le {Φ : ∀ i, x.CylinderFrame i F} {κ : ℝ → ℝ}
    {δ : ℝ} (h : IsAdmissibleWeight Φ κ δ) : ∃ C, ∀ s, ‖deriv κ s‖ ≤ C :=
  (h.contDiff.continuous_deriv (by simp)).exists_forall_norm_le_of_eventually_eq
    h.eventually_deriv_eq_atBot h.eventually_deriv_eq_atTop

/-- **The derivative of an admissible weight has bounded derivatives of every order**: it is
smooth, and equal to `-δ` near `-∞` and to `δ` near `+∞`. -/
theorem IsAdmissibleWeight.deriv_mem_smoothBoundedDerivatives {Φ : ∀ i, x.CylinderFrame i F}
    {κ : ℝ → ℝ} {δ : ℝ} (h : IsAdmissibleWeight Φ κ δ) :
    deriv κ ∈ smoothBoundedDerivatives ℝ ℝ ℝ :=
  mem_smoothBoundedDerivatives_of_eventually_eq (contDiff_infty_iff_deriv.1 h.contDiff).2
    h.eventually_deriv_eq_atBot h.eventually_deriv_eq_atTop

/-- **An admissible weight is bounded below**: `-κ` has slope `-δ ≤ 0` near `+∞` and `δ ≥ 0` near
`-∞`, so `exists_le_mul_abs_add_of_deriv_le` bounds it above by a constant. -/
theorem IsAdmissibleWeight.bddBelow_range {Φ : ∀ i, x.CylinderFrame i F} {κ : ℝ → ℝ} {δ : ℝ}
    (h : IsAdmissibleWeight Φ κ δ) : BddBelow (range κ) := by
  obtain ⟨R, hR⟩ := h.exists_deriv_eq
  obtain ⟨c, hc⟩ := exists_le_mul_abs_add_of_deriv_le (R := R)
    (h.contDiff.differentiable (by simp)).neg le_rfl
    (fun s hs ↦ by simp [deriv.neg, (hR s).1 hs, h.pos.le])
    (fun s hs ↦ by simp [deriv.neg, (hR s).2 hs, h.pos.le])
  exact ⟨-c, forall_mem_range.2 fun s ↦ by linarith [hc s, zero_mul |s|, Pi.neg_apply κ s]⟩

/-- The derivative of an admissible weight of rate `δ` tends to `δ` at `+∞`. -/
theorem IsAdmissibleWeight.tendsto_deriv_atTop {Φ : ∀ i, x.CylinderFrame i F} {κ : ℝ → ℝ}
    {δ : ℝ} (h : IsAdmissibleWeight Φ κ δ) : Tendsto (deriv κ) atTop (𝓝 δ) :=
  tendsto_const_nhds.congr' (h.eventually_deriv_eq_atTop.mono fun _ hs ↦ hs.symm)

/-- The derivative of an admissible weight of rate `δ` tends to `-δ` at `-∞`. -/
theorem IsAdmissibleWeight.tendsto_deriv_atBot {Φ : ∀ i, x.CylinderFrame i F} {κ : ℝ → ℝ}
    {δ : ℝ} (h : IsAdmissibleWeight Φ κ δ) : Tendsto (deriv κ) atBot (𝓝 (-δ)) :=
  tendsto_const_nhds.congr' (h.eventually_deriv_eq_atBot.mono fun _ hs ↦ hs.symm)

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
