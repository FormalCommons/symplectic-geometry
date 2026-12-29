/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.ConleyZehnder.Propagator
public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.Linear.Exponent
public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.Linear.Frame
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Stationary
public import TauCeti.Topology.Instances.AddCircle.Coe
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Coeff.Continuous
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.WeightedDecay
import SymplecticGeometry.Topology.Homotopy.AddCircle
import TauCeti.Geometry.Symplectic.Floer.Sobolev.PathOfLoops
import TauCeti.Topology.UniformSpace.UniformConvergence.Periodic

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
* `ThickenedTrajectory.CylinderFrame.tendsto_weightedLoop_atBot` and `…_atTop`: if `κ'` tends to
  `-δ` at `-∞`, resp. to `δ` at `+∞`, the path of loops tends to the shifted limit loop of shift
  `δ` there. Both come from `tendsto_weightedLoop_of_tendstoUniformlyOn` and the uniform limits of
  the weighted field, `CylinderFrame.tendstoUniformlyOn_weightedCoeff_atBot` and `…_atTop`
  (`Sobolev/WeightedDecay.lean`).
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
(`conleyZehnderIndex_dysonSeriesLeftPath_eq_of_sub_smul_I`, from Tau Ceti's
`TauCeti.Floer.conleyZehnderIndex_eq_conleyZehnderIndex_of_forall_isInvertible`), and
`ThickenedTrajectory.CylinderFrame.conleyZehnderIndex_limitLoop_sub` (`Frame.lean`) identifies
their difference with `gr ā - gr b̄`. This takes the weight off at the level of the asymptotic
loops, rather than by a homotopy of Fredholm operators.

## The model space

Unlike `Gluing/Linear/Grading.lean` and `Moduli/Thickening/Stratum.lean`, which allow any model
space `H`, this file takes `I : ModelWithCorners ℝ E E`: its statements are about the thickened
trajectories of `Moduli/Thickening/Basic.lean` (`ThickenedTrajectory`), which are defined only over
such a model. So they apply to what `Grading.lean` gives only when `H = E`.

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
  Function.Periodic.liftContinuousMap (p := (1 : ℝ)) (f := fun t ↦ Φ.weightedLoopCoeff κ (s, t))
    (fun t ↦ Φ.weightedLoopCoeff_add_one κ s t)
    ((Φ.continuous_weightedLoopCoeff hκ).comp (continuous_const.prodMk continuous_id))

/-- The loop `weightedLoop hκ s` at the class of `t` is `weightedLoopCoeff κ (s, t)`. -/
@[simp]
theorem weightedLoop_coe {κ : ℝ → ℝ} (hκ : Continuous (deriv κ)) (s t : ℝ) :
    Φ.weightedLoop hκ s t = Φ.weightedLoopCoeff κ (s, t) :=
  Function.Periodic.liftContinuousMap_apply _ _ t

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

variable [FiniteDimensional ℝ F]

/-- **Convergence of the weighted path of loops.** If, along a filter `l` in `s`, the weighted
field tends uniformly for `t ∈ [0, 1]` to the stationary field `∂ₛ + i (∂ₜ - T_t)` of a loop `T`,
then the path of loops of the weighted field tends to `T` along `l`. -/
theorem tendsto_weightedLoop_of_tendstoUniformlyOn {κ : ℝ → ℝ} (hκ : Continuous (deriv κ))
    {l : Filter ℝ} {T : C(AddCircle (1 : ℝ), F →L[ℝ] F)}
    (h : TendstoUniformlyOn (fun s t ↦ Φ.weightedCoeff κ (s, t))
      (fun t ↦ Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
        (fun t ↦ T t) (0, t)) l (Icc 0 1)) :
    Tendsto (Φ.weightedLoop hκ) l (𝓝 T) := by
  -- The continuous linear map `W ↦ (a ↦ i W (a, 0, 0))` takes the weighted field to
  -- `weightedLoopCoeff` and the stationary field of `T` to `T`.
  let L : (F × F × F →L[ℝ] F) →L[ℝ] F →L[ℝ] F :=
    (ContinuousLinearMap.compL ℝ F F F (Complex.I • ContinuousLinearMap.id ℝ F)).comp
      ((ContinuousLinearMap.compL ℝ F (F × F × F) F).flip (ContinuousLinearMap.inl ℝ F (F × F)))
  have hL (W : F × F × F →L[ℝ] F) (a : F) : L W a = Complex.I • W (a, 0, 0) := by
    simp [L, ← Prod.mk_zero_zero]
  have hI : TendstoUniformlyOn (fun s t ↦ Φ.weightedLoopCoeff κ (s, t)) (fun t ↦ T t) l
      (Icc 0 1) := by
    refine ((L.uniformContinuous.comp_tendstoUniformlyOn h).congr
      (.of_forall fun s t _ ↦ ?_)).congr_right fun t _ ↦ ?_
    · ext a
      simp only [Function.comp_apply, hL, weightedLoopCoeff_apply]
    · ext a
      simp [hL, Floer.stationaryJetCoeff_apply, AlmostComplexStructure.ofComplexModule_apply,
        smul_smul]
  -- By periodicity the convergence is uniform on `ℝ`, hence on the circle.
  have hR := Function.Periodic.tendstoUniformly_of_tendstoUniformlyOn_Icc
    (fun s t ↦ Φ.weightedLoopCoeff_add_one κ s t) (fun t ↦ by simp) one_pos hI
  rw [ContinuousMap.tendsto_iff_tendstoUniformly]
  refine fun U hU ↦ (hR U hU).mono fun s hs θ ↦ ?_
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  simpa only [weightedLoop_coe] using hs t

/-- **The weighted path of loops at `+∞`**: if `κ'` tends to `δ` at `+∞`, the path of loops of
the weighted field tends to the limit loop at `+∞` shifted by `δ`. -/
theorem tendsto_weightedLoop_atTop {κ : ℝ → ℝ} {δ : ℝ}
    (hκ : Continuous (deriv κ)) (hδ : Tendsto (deriv κ) atTop (𝓝 δ)) :
    Tendsto (Φ.weightedLoop hκ) atTop (𝓝 (Φ.shiftedLimitLoopAtTop δ)) :=
  Φ.tendsto_weightedLoop_of_tendstoUniformlyOn hκ (Φ.tendstoUniformlyOn_weightedCoeff_atTop hδ)

/-- **The weighted path of loops at `-∞`**: if `κ'` tends to `-δ` at `-∞`, the path of loops of
the weighted field tends to the limit loop at `-∞` shifted by `δ`. -/
theorem tendsto_weightedLoop_atBot {κ : ℝ → ℝ} {δ : ℝ}
    (hκ : Continuous (deriv κ)) (hδ : Tendsto (deriv κ) atBot (𝓝 (-δ))) :
    Tendsto (Φ.weightedLoop hκ) atBot (𝓝 (Φ.shiftedLimitLoopAtBot δ)) :=
  Φ.tendsto_weightedLoop_of_tendstoUniformlyOn hκ (Φ.tendstoUniformlyOn_weightedCoeff_atBot hδ)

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
  -- On `H1 F`, the weighted field is that of a path of loops between the shifted limit loops.
  have hidx := Floer.index_jetOperator_comp_subtypeL_eq_conleyZehnderIndex_sub
    ((Φ i).continuous_weightedLoop hκc)
    ((Φ i).tendsto_weightedLoop_atBot hκc hκ.tendsto_deriv_atBot)
    ((Φ i).tendsto_weightedLoop_atTop hκc hκ.tendsto_deriv_atTop)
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
    (imInnerSymplecticForm_dysonSeriesLeftPath _
      fun r ↦ (Φ i).im_inner_shiftedLimitLoopAtBot_add_eq_zero δ r)
    (imInnerSymplecticForm_dysonSeriesLeftPath _
      fun r ↦ (Φ i).im_inner_shiftedLimitLoopAtTop_add_eq_zero δ r)
    (dysonSeriesLeftPath_apply _) (dysonSeriesLeftPath_apply _)
  -- The shifts can be taken off the limit loops: by `δ` at `+∞` and by `-δ` at `-∞`.
  have hbot := conleyZehnderIndex_dysonSeriesLeftPath_eq_of_sub_smul_I
    (T' := (Φ i).shiftedLimitLoopAtBot δ) (c := -δ) (Φ i).im_inner_limitLoopAtBot_add_eq_zero
    (fun θ ↦ by rw [shiftedLimitLoopAtBot_apply, neg_smul, sub_neg_eq_add])
    ((Φ i).im_inner_shiftedLimitLoopAtBot_add_eq_zero δ)
    (fun c' hc' ↦ by
      rw [uIcc_of_ge (neg_nonpos.2 hκ.pos.le)] at hc'
      simpa only [shiftedLimitLoopAtBot_apply, neg_smul, ← sub_eq_add_neg] using
        hκ.isNondegenerateDysonSeriesLeft_shiftedLimitLoopAtBot i (-c')
          ⟨neg_nonneg.2 hc'.2, neg_le.1 hc'.1⟩)
  have htop := conleyZehnderIndex_dysonSeriesLeftPath_eq_of_sub_smul_I
    (T' := (Φ i).shiftedLimitLoopAtTop δ) (c := δ) (Φ i).im_inner_limitLoopAtTop_add_eq_zero
    ((Φ i).shiftedLimitLoopAtTop_apply δ) ((Φ i).im_inner_shiftedLimitLoopAtTop_add_eq_zero δ)
    (fun c' hc' ↦ by
      rw [uIcc_of_le hκ.pos.le] at hc'
      simpa only [shiftedLimitLoopAtTop_apply] using
        hκ.isNondegenerateDysonSeriesLeft_shiftedLimitLoopAtTop i c' hc')
  -- `Frame.lean` gives the difference.
  rw [hbot, htop, (Φ i).conleyZehnderIndex_limitLoop_sub _ _ (dysonSeriesLeftPath_apply _) _ _
      (dysonSeriesLeftPath_apply _) ha hb hab] at hidx
  rw [weightedOperatorL_def]
  exact_mod_cast hidx

end CylinderFrame

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
