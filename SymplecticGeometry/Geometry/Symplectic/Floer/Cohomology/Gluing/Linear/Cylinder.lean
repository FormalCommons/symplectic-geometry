/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.ConleyZehnder.Propagator
public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.Linear.Exponent
public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.Linear.Frame
public import TauCeti.Topology.Instances.AddCircle.Coe
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Coeff.Continuous
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Limit.Basic
import SymplecticGeometry.Topology.Algebra.Module.ComplexSmulI
import SymplecticGeometry.Topology.Homotopy.AddCircle
import TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator.SpectralFlow
import TauCeti.Geometry.Symplectic.Floer.Sobolev.PathOfLoops

/-!
# The index of the weighted cylinder operator

Let `Φ i : x.CylinderFrame i F` be frames along the cylinders of a thickened Floer trajectory and
`κ` an admissible weight of rate `δ` (`ThickenedTrajectory.IsAdmissibleWeight`). This file
computes the index of the weighted operator `(Φ i).weightedOperatorL κ r` of the cylinder `i`,
the operator of the field `Φ.frameCoeff - κ' • fst`, on `W1p F r` for `2 ≤ r < ∞`: it is
`gr ā - gr b̄`, for `ā` a capped solution at the end `-∞` of the cylinder and `b̄` the one at
`+∞` whose capping is that of `ā` followed by the class of the cylinder.

## Main definitions

* `ThickenedTrajectory.CylinderFrame.weightedLoop`: the path of loops `S` for which the weighted
  field is the field `∂ₛ + i (∂ₜ - S(s, t))`.

## Main results

* `ThickenedTrajectory.CylinderFrame.weightedCoeff_apply_eq_weightedLoop`: the weighted field is
  the field of the path of loops `weightedLoop`.
* `ThickenedTrajectory.CylinderFrame.tendsto_weightedLoop_atBot` and `…_atTop`: for an admissible
  weight of rate `δ`, the path of loops tends to the shifted limit loops of shift `δ`.
* `ThickenedTrajectory.CylinderFrame.index_jetOperator_frameCoeff`: the index of the weighted
  operator on `W1p F r` is `gr ā - gr b̄`.

## Proof

The index does not depend on the exponent
(`ThickenedTrajectory.IsAdmissibleWeight.index_weightedOperatorL_eq`), so it is the index on
`H1 F`. There the weighted field is the field of a path of loops whose limits are the shifted
limit loops of shift `δ` (`weightedCoeff_apply_eq_weightedLoop`, `tendsto_weightedLoop_atBot`),
which are infinitesimally symplectic and nondegenerate, so Tau Ceti's
`TauCeti.Floer.index_jetOperator_comp_subtypeL_eq_conleyZehnderIndex_sub` gives the index as the
difference of the Conley–Zehnder indices of their propagators. Since the shifted limit loops are
nondegenerate for every shift in `[0, δ]`, these indices are those of the unshifted limit loops
(Tau Ceti's `TauCeti.Floer.conleyZehnderIndex_eq_conleyZehnderIndex_of_forall_isInvertible`), and
`ThickenedTrajectory.CylinderFrame.conleyZehnderIndex_limitLoop_sub` (`Frame.lean`) identifies
their difference with `gr ā - gr b̄`. This takes the weight off at the level of the asymptotic
loops, rather than by a homotopy of Fredholm operators.

## References

* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 2 (the index of the operator
  `∂ₛ + J ∂ₜ + S` on the cylinder as a difference of Conley–Zehnder indices)
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10.2 (the grading of capped orbits)
-/

public section

open TauCeti Filter Topology Set
open scoped ENNReal InnerProductSpace

namespace SymplecticGeometry

/-- The propagator of a loop of infinitesimally symplectic maps for `Im ⟪·, ·⟫` preserves it. -/
theorem imInnerSymplecticForm_dysonSeriesLeftPath {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [FiniteDimensional ℝ F]
    {T : C(AddCircle (1 : ℝ), F →L[ℝ] F)}
    (hT : ∀ θ v w, (⟪T θ v, w⟫_ℂ).im + (⟪v, T θ w⟫_ℂ).im = 0) (t : unitInterval) (u v : F) :
    imInnerSymplecticForm F (dysonSeriesLeftPath (AddCircle.continuous_comp_coe T) t u)
        (dysonSeriesLeftPath (AddCircle.continuous_comp_coe T) t v) = imInnerSymplecticForm F u v :=
  apply_dysonSeriesLeftPath_apply _ (fun r u w ↦ by
    simpa only [imInnerSymplecticForm_apply] using hT r u w) t u v

namespace Floer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M]

variable [FiniteDimensional ℝ E] {ω : SmoothTwoForm I M} {n : ℕ}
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

/-- The operator `a ↦ i W(z) (a, 0, 0)` for the weighted field `W = Φ.weightedCoeff κ`: the
weighted field is `(a, b, c) ↦ b + i (c - S a)` for this `S`. -/
noncomputable def weightedLoopCoeff (κ : ℝ → ℝ) (z : ℝ × ℝ) : F →L[ℝ] F :=
  (Complex.I • ContinuousLinearMap.id ℝ F) ∘L
    (Φ.weightedCoeff κ z ∘L ContinuousLinearMap.inl ℝ F (F × F))

/-- The value of `weightedLoopCoeff` on a vector. -/
theorem weightedLoopCoeff_apply (κ : ℝ → ℝ) (z : ℝ × ℝ) (a : F) :
    Φ.weightedLoopCoeff κ z a = Complex.I • Φ.weightedCoeff κ z (a, 0, 0) :=
  (rfl)

/-- `weightedLoopCoeff` has period one in `t`, as the weighted field has. -/
theorem weightedLoopCoeff_add_one (κ : ℝ → ℝ) (s t : ℝ) :
    Φ.weightedLoopCoeff κ (s, t + 1) = Φ.weightedLoopCoeff κ (s, t) := by
  ext a
  simp only [weightedLoopCoeff_apply, weightedCoeff_add_one]

/-- `weightedLoopCoeff` is continuous for a weight with continuous derivative. -/
theorem continuous_weightedLoopCoeff {κ : ℝ → ℝ} (hκ : Continuous (deriv κ)) :
    Continuous (Φ.weightedLoopCoeff κ) := by
  have := Φ.finiteDimensional
  refine continuous_clm_apply.2 fun a ↦ ?_
  simp only [weightedLoopCoeff_apply, weightedCoeff_apply_apply]
  exact ((continuous_clm_apply.1 Φ.continuous_frameCoeff (a, 0, 0)).sub
    ((hκ.comp continuous_fst).smul continuous_const)).const_smul _

/-- **The path of loops of the weighted field.** For a weight `κ` with continuous derivative,
the loop at `s` is `t ↦ (a ↦ i W(s, t) (a, 0, 0))`, `W = Φ.weightedCoeff κ`, so that `W` is the
field `∂ₛ + i (∂ₜ - S(s, t))` of the path of loops `S = Φ.weightedLoop hκ`
(`weightedCoeff_apply_eq_weightedLoop`). -/
noncomputable def weightedLoop {κ : ℝ → ℝ} (hκ : Continuous (deriv κ)) (s : ℝ) :
    C(AddCircle (1 : ℝ), F →L[ℝ] F) :=
  Function.Periodic.toAddCircle (p := 1) (γ := fun t ↦ Φ.weightedLoopCoeff κ (s, t))
    (fun t ↦ Φ.weightedLoopCoeff_add_one κ s t)
    ((Φ.continuous_weightedLoopCoeff hκ).comp (continuous_const.prodMk continuous_id))

/-- The loop `weightedLoop hκ s` at the class of `t` is `weightedLoopCoeff κ (s, t)`. -/
@[simp]
theorem weightedLoop_coe {κ : ℝ → ℝ} (hκ : Continuous (deriv κ)) (s t : ℝ) :
    Φ.weightedLoop hκ s t = Φ.weightedLoopCoeff κ (s, t) :=
  Function.Periodic.toAddCircle_coe _ _ t

/-- The path of loops of the weighted field is continuous, into the loops with the topology of
uniform convergence. -/
theorem continuous_weightedLoop {κ : ℝ → ℝ} (hκ : Continuous (deriv κ)) :
    Continuous (Φ.weightedLoop hκ) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  rw [← (IsOpenQuotientMap.id.prodMap (QuotientAddGroup.isOpenQuotientMap_mk
    (N := AddSubgroup.zmultiples (1 : ℝ)))).continuous_comp_iff]
  have hcomp :
      (Function.uncurry fun s θ ↦ Φ.weightedLoop hκ s θ) ∘ Prod.map id QuotientAddGroup.mk =
      Φ.weightedLoopCoeff κ := funext fun z ↦ Φ.weightedLoop_coe hκ z.1 z.2
  rw [hcomp]
  exact Φ.continuous_weightedLoopCoeff hκ

/-- **The weighted field is the field of a path of loops**: `W z (a, b, c) = b + i (c - S a)`
for `W = Φ.weightedCoeff κ` and the loop `S = Φ.weightedLoop hκ z.1` at time `z.2`. -/
theorem weightedCoeff_apply_eq_weightedLoop {κ : ℝ → ℝ} (hκ : Continuous (deriv κ)) (z : ℝ × ℝ)
    (v : F × F × F) :
    Φ.weightedCoeff κ z v =
      v.2.1 + Complex.I • (v.2.2 - Φ.weightedLoop hκ z.1 (z.2 : AddCircle (1 : ℝ)) v.1) := by
  have hv : v = (v.1, 0, 0) + (0, v.2.1, v.2.2) := by ext <;> simp
  rw [weightedLoop_coe, weightedLoopCoeff_apply, hv, map_add, weightedCoeff_apply_zero_fst,
    smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add]
  simp only [Prod.fst_add, Prod.snd_add, add_zero, zero_add]
  abel

/-- **The weighted loop operator near a shifted loop.** Let `D` be a field on jets with
`D (a, 0, 0) = -i T a`, and `κ'(z.1) = e`. Then the weighted loop operator at `z` minus
`T - e i` is `a ↦ i (Φ.frameCoeff z - D) (a, 0, 0)`, so its norm is at most that of
`Φ.frameCoeff z - D`. -/
theorem norm_weightedLoopCoeff_sub_le {κ : ℝ → ℝ} {z : ℝ × ℝ} {T : F →L[ℝ] F}
    {D : F × F × F →L[ℝ] F} {e : ℝ}
    (hD : ∀ a, D (a, 0, 0) = -(Complex.I • T a)) (he : deriv κ z.1 = e) :
    ‖Φ.weightedLoopCoeff κ z - (T - e • Complex.I • ContinuousLinearMap.id ℝ F)‖ ≤
      ‖Φ.frameCoeff z - D‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (Φ.frameCoeff z - D)) fun a ↦ ?_
  have hv : ‖((a, 0, 0) : F × F × F)‖ = ‖a‖ := by simp [Prod.norm_def]
  have hId : (Φ.weightedLoopCoeff κ z - (T - e • Complex.I • ContinuousLinearMap.id ℝ F)) a =
      Complex.I • ((Φ.frameCoeff z - D) (a, 0, 0)) := by
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, hD, weightedLoopCoeff_apply,
      weightedCoeff_apply_apply, he, smul_sub, smul_neg, smul_smul, Complex.I_mul_I,
      neg_one_smul, neg_neg]
    rw [smul_comm Complex.I e a]
    abel
  rw [hId, norm_smul, Complex.norm_I, one_mul, ← hv]
  exact (Φ.frameCoeff z - D).le_opNorm _

/-- **Convergence of the weighted path of loops.** If the weighted loop operators at `(s, t)`
tend to `T t` uniformly for `t ∈ [0, 1]`, then the weighted loops tend to `T` uniformly on the
circle, since they have period one in `t`. -/
theorem tendsto_weightedLoop_of_forall {κ : ℝ → ℝ} (hκ : Continuous (deriv κ))
    {l : Filter ℝ} {T : C(AddCircle (1 : ℝ), F →L[ℝ] F)}
    (h : ∀ ε > 0, ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1, ‖Φ.weightedLoopCoeff κ (s, t) - T t‖ < ε) :
    Tendsto (Φ.weightedLoop hκ) l (𝓝 T) := by
  rw [ContinuousMap.tendsto_iff_tendstoUniformly, Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [h ε hε] with s hs θ
  obtain ⟨t₀, rfl⟩ := QuotientAddGroup.mk_surjective θ
  have hθ : ((Int.fract t₀ : ℝ) : AddCircle (1 : ℝ)) = (t₀ : AddCircle (1 : ℝ)) := by
    rw [Int.fract, AddCircle.coe_sub]
    simp
  rw [← hθ, dist_comm, dist_eq_norm, weightedLoop_coe]
  exact hs _ ⟨Int.fract_nonneg t₀, (Int.fract_lt_one t₀).le⟩

/-- **The weighted path of loops at `+∞`**: for a weight with `κ' = δ` near `+∞`, the path of loops
of the weighted field tends to the limit loop at `+∞` shifted by `δ`. -/
theorem tendsto_weightedLoop_atTop [FiniteDimensional ℝ F] {κ : ℝ → ℝ} {δ : ℝ}
    (hκ : Continuous (deriv κ))
    (hR : ∀ᶠ s in atTop, deriv κ s = δ) :
    Tendsto (Φ.weightedLoop hκ) atTop (𝓝 (Φ.shiftedLimitLoopAtTop δ)) := by
  refine Φ.tendsto_weightedLoop_of_forall hκ fun ε hε ↦ ?_
  have hU := (Metric.tendstoUniformlyOn_iff (α := F × F × F →L[ℝ] F)).1
    Φ.tendstoUniformlyOn_frameCoeff_atTop
  filter_upwards [hU ε hε, hR]
    with s hs hsR t ht
  rw [shiftedLimitLoopAtTop_apply]
  refine (Φ.norm_weightedLoopCoeff_sub_le (z := (s, t)) (D := Floer.stationaryJetCoeff
    (fun _ ↦ AlmostComplexStructure.ofComplexModule F) (fun t ↦ Φ.limitLoopAtTop t) (0, t))
    (fun a ↦ ?_) hsR).trans_lt ?_
  · simp [Floer.stationaryJetCoeff_apply, AlmostComplexStructure.ofComplexModule_apply]
  · have hst := hs t ht
    rwa [dist_comm, dist_eq_norm (E := F × F × F →L[ℝ] F)] at hst

/-- **The weighted path of loops at `-∞`**: for a weight with `κ' = -δ` near `-∞`, the path of
loops of the weighted field tends to the limit loop at `-∞` shifted by `δ`. -/
theorem tendsto_weightedLoop_atBot [FiniteDimensional ℝ F] {κ : ℝ → ℝ} {δ : ℝ}
    (hκ : Continuous (deriv κ))
    (hR : ∀ᶠ s in atBot, deriv κ s = -δ) :
    Tendsto (Φ.weightedLoop hκ) atBot (𝓝 (Φ.shiftedLimitLoopAtBot δ)) := by
  refine Φ.tendsto_weightedLoop_of_forall hκ fun ε hε ↦ ?_
  have hU := (Metric.tendstoUniformlyOn_iff (α := F × F × F →L[ℝ] F)).1
    Φ.tendstoUniformlyOn_frameCoeff_atBot
  filter_upwards [hU ε hε, hR]
    with s hs hsR t ht
  rw [shiftedLimitLoopAtBot_apply, show Φ.limitLoopAtBot t + δ • Complex.I •
      ContinuousLinearMap.id ℝ F = Φ.limitLoopAtBot t - (-δ) • Complex.I •
      ContinuousLinearMap.id ℝ F by rw [neg_smul, sub_neg_eq_add]]
  refine (Φ.norm_weightedLoopCoeff_sub_le (z := (s, t)) (D := Floer.stationaryJetCoeff
    (fun _ ↦ AlmostComplexStructure.ofComplexModule F) (fun t ↦ Φ.limitLoopAtBot t) (0, t))
    (fun a ↦ ?_) hsR).trans_lt ?_
  · simp [Floer.stationaryJetCoeff_apply, AlmostComplexStructure.ofComplexModule_apply]
  · have hst := hs t ht
    rwa [dist_comm, dist_eq_norm (E := F × F × F →L[ℝ] F)] at hst

variable [FiniteDimensional ℝ F]

/-- At `+∞`, the propagators of the limit loop shifted by `δ` and of the limit loop itself have
the same Conley–Zehnder index when every shift in `[0, δ]` is nondegenerate. -/
private theorem conleyZehnderIndex_shiftedLimitLoopAtTop {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ δ' ∈ Icc 0 δ, IsNondegenerateDysonSeriesLeft
      (fun t : ℝ ↦ Φ.shiftedLimitLoopAtTop δ' t) 1) :
    (imInnerSymplecticForm F).conleyZehnderIndex
        (dysonSeriesLeftPath (AddCircle.continuous_comp_coe (Φ.shiftedLimitLoopAtTop δ)))
        (imInnerSymplecticForm_dysonSeriesLeftPath
          (Φ.im_inner_shiftedLimitLoopAtTop_add_eq_zero δ)) =
      (imInnerSymplecticForm F).conleyZehnderIndex
        (dysonSeriesLeftPath (AddCircle.continuous_comp_coe Φ.limitLoopAtTop))
        (imInnerSymplecticForm_dysonSeriesLeftPath Φ.im_inner_limitLoopAtTop_add_eq_zero) := by
  have := Φ.finiteDimensional_complex
  have hshift (c : ℝ) : (fun r : ℝ ↦ Φ.limitLoopAtTop r - c •
      LinearMap.toContinuousLinearMap (AlmostComplexStructure.ofComplexModule F).toLinearMap) =
      fun t : ℝ ↦ Φ.shiftedLimitLoopAtTop c t := by
    rw [coe_shiftedLimitLoopAtTop, Complex.toContinuousLinearMap_ofComplexModule_eq_I_smul_id F]
  refine Floer.conleyZehnderIndex_eq_conleyZehnderIndex_of_forall_isInvertible
    Φ.im_inner_limitLoopAtTop_add_eq_zero hδ (fun c hc ↦ ?_) _ _ _ _ (fun t ↦ ?_) (fun t ↦ ?_)
  · rw [Floer.isInvertible_I_smul_loopOperator_sub_smul_iff_det_ne_zero, hshift]
    exact isNondegenerateDysonSeriesLeft_iff_det_ne_zero.1 (h c hc)
  · rw [dysonSeriesLeftPath_apply, zero_smul]
    simp only [sub_zero]
  · rw [dysonSeriesLeftPath_apply, hshift]

/-- At `-∞`, the propagators of the limit loop shifted by `δ` and of the limit loop itself have
the same Conley–Zehnder index when every shift in `[0, δ]` is nondegenerate. -/
private theorem conleyZehnderIndex_shiftedLimitLoopAtBot {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ δ' ∈ Icc 0 δ, IsNondegenerateDysonSeriesLeft
      (fun t : ℝ ↦ Φ.shiftedLimitLoopAtBot δ' t) 1) :
    (imInnerSymplecticForm F).conleyZehnderIndex
        (dysonSeriesLeftPath (AddCircle.continuous_comp_coe (Φ.shiftedLimitLoopAtBot δ)))
        (imInnerSymplecticForm_dysonSeriesLeftPath
          (Φ.im_inner_shiftedLimitLoopAtBot_add_eq_zero δ)) =
      (imInnerSymplecticForm F).conleyZehnderIndex
        (dysonSeriesLeftPath (AddCircle.continuous_comp_coe Φ.limitLoopAtBot))
        (imInnerSymplecticForm_dysonSeriesLeftPath Φ.im_inner_limitLoopAtBot_add_eq_zero) := by
  have := Φ.finiteDimensional_complex
  have hshift (c : ℝ) : (fun r : ℝ ↦ Φ.limitLoopAtBot r - c •
      LinearMap.toContinuousLinearMap (AlmostComplexStructure.ofComplexModule F).toLinearMap) =
      fun t : ℝ ↦ Φ.shiftedLimitLoopAtBot (-c) t := by
    rw [coe_shiftedLimitLoopAtBot, Complex.toContinuousLinearMap_ofComplexModule_eq_I_smul_id F]
    simp only [neg_smul, sub_eq_add_neg]
  refine (Floer.conleyZehnderIndex_eq_conleyZehnderIndex_of_forall_isInvertible
    Φ.im_inner_limitLoopAtBot_add_eq_zero (neg_nonpos.2 hδ) (fun c hc ↦ ?_) _ _ _ _ (fun t ↦ ?_)
    (fun t ↦ ?_)).symm
  · rw [Floer.isInvertible_I_smul_loopOperator_sub_smul_iff_det_ne_zero, hshift]
    exact isNondegenerateDysonSeriesLeft_iff_det_ne_zero.1
      (h (-c) ⟨neg_nonneg.2 hc.2, neg_le.1 hc.1⟩)
  · rw [dysonSeriesLeftPath_apply, hshift, neg_neg]
  · rw [dysonSeriesLeftPath_apply, zero_smul]
    simp only [sub_zero]

/-- **The index of the weighted cylinder operator.** Let `Φ i` be frames along the cylinders of a
thickened Floer trajectory and `κ` an admissible weight. Let `ā` be a capped solution whose
solution, with its vertex, is the orbit `x.orbit i.castSucc` of the end `-∞` of the cylinder `i`,
and `b̄` one whose solution is the orbit `x.orbit i.succ` of the end `+∞` and whose capping is
that of `ā` followed by the class `x.cylinderClass i` of the cylinder. Then for `2 ≤ r < ∞` the
weighted operator of the cylinder `i` on `W1p F r`, the operator of the field
`(Φ i).frameCoeff - κ' • fst`, has index `gr ā - gr b̄`. -/
theorem index_jetOperator_frameCoeff {Φ : ∀ i, x.CylinderFrame i F} {κ : ℝ → ℝ} {δ : ℝ}
    (hκ : IsAdmissibleWeight Φ κ δ) (i : Fin (x.domain.length + 1)) {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hr : 2 ≤ r) (hrt : r ≠ ∞) {a b : Σ v : Fin (n + 1), LoopCappedOrbit R (σ.vertexH v) c}
    (ha : sigmaSolution σ a = x.orbit i.castSucc) (hb : sigmaSolution σ b = x.orbit i.succ)
    (hab : b.2.snd = a.2.snd.trans ((x.cylinderClass i).cast
      (x.loop_eq_periodicSolutionLoop ha) (x.loop_eq_periodicSolutionLoop hb))) :
    ((Φ i).weightedOperatorL κ r).index =
      LoopCappedOrbit.grading (σ.contMDiff_hamiltonianVectorField_neg_vertexH a.1) hω
          (σ.contMDiff_vertexH a.1) a.2 -
        LoopCappedOrbit.grading (σ.contMDiff_hamiltonianVectorField_neg_vertexH b.1) hω
          (σ.contMDiff_vertexH b.1) b.2 := by
  have := (Φ i).finiteDimensional_complex
  -- The index on `W1p F r` is the index on `H1 F`.
  have h2 : ((Φ i).weightedOperatorL κ r).index = ((Φ i).weightedOperatorL κ 2).index := by
    rcases hr.eq_or_lt with rfl | hr
    · rfl
    · exact hκ.index_weightedOperatorL_eq hr hrt
  rw [h2]
  have hδ : δ ∈ Icc 0 δ := ⟨hκ.pos.le, le_rfl⟩
  have hκc : Continuous (deriv κ) := hκ.contDiff.continuous_deriv (by simp)
  obtain ⟨R₀, hR₀⟩ := hκ.exists_deriv_eq
  -- On `H1 F`, the weighted field is that of a path of loops between the shifted limit loops.
  have hidx := Floer.index_jetOperator_comp_subtypeL_eq_conleyZehnderIndex_sub
    ((Φ i).continuous_weightedLoop hκc)
    ((Φ i).tendsto_weightedLoop_atBot hκc (eventually_atBot.2 ⟨-R₀, fun s hs ↦ (hR₀ s).1 hs⟩))
    ((Φ i).tendsto_weightedLoop_atTop hκc (eventually_atTop.2 ⟨R₀, fun s hs ↦ (hR₀ s).2 hs⟩))
    ((Φ i).im_inner_shiftedLimitLoopAtBot_add_eq_zero δ)
    ((Φ i).im_inner_shiftedLimitLoopAtTop_add_eq_zero δ)
    (Module.End.hasEigenvalue_iff.not.2 (not_not.2
      (hκ.isNondegenerateDysonSeriesLeft_shiftedLimitLoopAtBot i δ hδ).eigenspace_one_eq_bot))
    (Module.End.hasEigenvalue_iff.not.2 (not_not.2
      (hκ.isNondegenerateDysonSeriesLeft_shiftedLimitLoopAtTop i δ hδ).eigenspace_one_eq_bot))
    (M := (Φ i).weightedCoeff κ)
    (Eventually.of_forall fun z v ↦ (Φ i).weightedCoeff_apply_eq_weightedLoop hκc z v)
    (dysonSeriesLeftPath (AddCircle.continuous_comp_coe ((Φ i).shiftedLimitLoopAtBot δ)))
    (dysonSeriesLeftPath (AddCircle.continuous_comp_coe ((Φ i).shiftedLimitLoopAtTop δ)))
    (imInnerSymplecticForm_dysonSeriesLeftPath ((Φ i).im_inner_shiftedLimitLoopAtBot_add_eq_zero δ))
    (imInnerSymplecticForm_dysonSeriesLeftPath ((Φ i).im_inner_shiftedLimitLoopAtTop_add_eq_zero δ))
    (dysonSeriesLeftPath_apply _) (dysonSeriesLeftPath_apply _)
  -- The shifts can be taken off the limit loops, and `Frame.lean` gives the difference.
  rw [(Φ i).conleyZehnderIndex_shiftedLimitLoopAtBot hκ.pos.le
      (hκ.isNondegenerateDysonSeriesLeft_shiftedLimitLoopAtBot i),
    (Φ i).conleyZehnderIndex_shiftedLimitLoopAtTop hκ.pos.le
      (hκ.isNondegenerateDysonSeriesLeft_shiftedLimitLoopAtTop i),
    (Φ i).conleyZehnderIndex_limitLoop_sub _ _ (dysonSeriesLeftPath_apply _) _ _
      (dysonSeriesLeftPath_apply _) ha hb hab] at hidx
  rw [weightedOperatorL_def]
  exact_mod_cast hidx

end CylinderFrame

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
