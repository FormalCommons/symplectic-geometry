/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.UnitaryCoframe
public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Basic
import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.Basic
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Chart
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# `∂̄` of a `(0,1)`-form in the unitary coframe of a holomorphic chart

Let `M` be a complex manifold modelled on a finite-dimensional `E`, with a smooth Riemannian
metric, `b` a complex basis of `E` indexed by a finite linear order `ι`, `p` a point, `φ` the
extended chart at `p`, `U = SymplecticGeometry.unitaryCoframeDomain E p` and
`ω' j = SymplecticGeometry.unitaryCoframeCutoffForm b p j` the cut-off unitary frame of
`(0,1)`-forms of `Dbar/UnitaryCoframe.lean`. At a point `z` of `D = φ '' U` write
`X j z = ∑ l, unitaryCoframeDualCoeffAt b p j l z • b l` for the dual frame, read in the chart,
and, for a `1`-form `f`, `Fⱼ z = ⟪ω' j, f⟫ (φ.symm z)` for its coefficients.

This file computes the reading in `φ` of `∂̄ f` on the pair `X j z, X k z`, for a smooth
`1`-form `f` of type `(0,1)`:

`∂̄ f (X j z, X k z) = ∂̄_{X j z} Fₖ - ∂̄_{X k z} Fⱼ + ∑ m, e j k m z * Fₘ z`,

the derivatives being conjugate Wirtinger derivatives at `z` in the constant directions `X j z`,
`X k z`. The coefficient `e j k m z = SymplecticGeometry.unitaryCoframeDbarCoeff b p j k m z` is
the reading in `φ` of `∂̄ ω' m` on the same pair: it does not depend on `f`, and it is bounded
on `D`. No hypothesis on the support of `f` is needed: `D` is open and the expansion
`f = ∑ m, Fₘ • ω' m` holds on `U` for every form of type `(0,1)`.

The proof reads `∂̄ f` on a pair through
`TauCeti.SmoothForm.mpullbackWithin_extChartAt_symm_delBar_apply_pair` (`Dbar/Basic.lean`),
writes the reading of `f` on a constant vector as `∑ m, Fₘ * ω'_m(·)` near `z`, and applies
Tau Ceti's Leibniz rule `TauCeti.conjWirtingerDeriv_fun_mul`: where the derivative falls on
`Fₘ`, the duality `SymplecticGeometry.unitaryCoframeAt_apply_unitaryCoframeDualCoeffAt` leaves
the two first-order terms, and where it falls on the frame it gives `e`. The bound on `e`
writes the reading of `ω' m` on a constant vector `w` as `∑ l, aₘₗ * conj (b.coord l w)` in the
coefficients `a = unitaryCoframeCoeffAt b p` of the frame, and bounds these coefficients, their
first derivatives and the dual coefficients on the compact image of `closure U`.

## Main definitions

* `SymplecticGeometry.unitaryCoframeDbarCoeff b p j k m z`: the reading in the chart of
  `∂̄ (ω' m)` on `X j z, X k z`.

## Main results

* `SymplecticGeometry.mpullbackWithin_extChartAt_symm_apply_eq_sum_unitaryCoframeCutoffForm`:
  on `D`, the reading of a `1`-form of type `(0,1)` on a vector is `∑ m, Fₘ` times that of
  `ω' m`.
* `SymplecticGeometry.mpullbackWithin_extChartAt_symm_unitaryCoframeCutoffForm_apply`: on `D`,
  the reading of `ω' m` on `w` is `∑ l, aₘₗ * conj (b.coord l w)`.
* `SymplecticGeometry.mpullbackWithin_extChartAt_symm_delBar_apply_unitaryCoframeDual`: the
  identity above, and `SymplecticGeometry.delBar_apply_mfderivWithin_unitaryCoframeDual`, the
  same with `∂̄ f` evaluated at `φ.symm z` on the images of the vectors under `dφ.symm`.
* `SymplecticGeometry.exists_norm_unitaryCoframeDbarCoeff_le`: `e` is bounded on `D`.

## References

* L. Hörmander, *An introduction to complex analysis in several variables*, 3rd ed.,
  North-Holland, 1990, §4.1 and §5.2.
-/

public section

noncomputable section

open Bundle Set TauCeti Filter
open scoped Topology Manifold ContDiff TauCeti.ComplexManifold ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {ι : Type*}

namespace SymplecticGeometry

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  (b : Module.Basis ι ℂ E) (p : M)

local instance : IsManifold 𝓘(ℝ, E) ∞ M :=
  IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, E) ∞ M)

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [T2Space M] [LinearOrder ι] [LocallyFiniteOrderBot ι] [Fintype ι]

local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, E)) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)

/-- The coefficients of `∂̄` in the unitary coframe of the chart at `p`: at a point `z` of the
chart, `unitaryCoframeDbarCoeff b p j k m z` is the reading in the chart of `∂̄ (ω' m)` on the
vectors `∑ l, unitaryCoframeDualCoeffAt b p j l z • b l` and
`∑ l, unitaryCoframeDualCoeffAt b p k l z • b l` of the dual frame, where
`ω' m = unitaryCoframeCutoffForm b p m`. -/
def unitaryCoframeDbarCoeff (j k m : ι) (z : E) : ℂ :=
  mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E))
    ((SmoothAlmostComplexStructure.ofComplexManifold E M).delBar
      (unitaryCoframeCutoffForm b p m)).val (F := ℂ) (k := 2) z
    ![∑ l, unitaryCoframeDualCoeffAt b p j l z • b l,
      ∑ l, unitaryCoframeDualCoeffAt b p k l z • b l]

/-- The definition of `unitaryCoframeDbarCoeff`. -/
theorem unitaryCoframeDbarCoeff_def (j k m : ι) (z : E) :
    unitaryCoframeDbarCoeff b p j k m z =
      mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E))
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).delBar
          (unitaryCoframeCutoffForm b p m)).val (F := ℂ) (k := 2) z
        ![∑ l, unitaryCoframeDualCoeffAt b p j l z • b l,
          ∑ l, unitaryCoframeDualCoeffAt b p k l z • b l] :=
  (rfl)

/-- **A `(0,1)`-form in the cut-off frame, read in the chart.** Let `f` be a complex `1`-form
and `y` a point of `φ '' U`, `φ` being the chart at `p` and `U = unitaryCoframeDomain E p`, such
that `f` has type `(0,1)` at `φ.symm y`. Then the reading of `f` in `φ` at `y` on `w` is
`∑ m, Fₘ y * ω'_m(y)(w)`, where `Fₘ y = ⟪ω' m, f⟫ (φ.symm y)` and `ω'_m(y)(w)` is the reading
of `ω' m = unitaryCoframeCutoffForm b p m` at `y` on `w`. -/
theorem mpullbackWithin_extChartAt_symm_apply_eq_sum_unitaryCoframeCutoffForm
    {f : RoughForm 𝓘(ℝ, E) M ℂ 1} {y : E}
    (hy : y ∈ extChartAt 𝓘(ℝ, E) p '' unitaryCoframeDomain E p)
    (hf : (f ((extChartAt 𝓘(ℝ, E) p).symm y)).IsOfType
      ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism
        ((extChartAt 𝓘(ℝ, E) p).symm y)) 0 1) (w : E) :
    mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) f y ![w] =
      ∑ m, complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm y)) 1
          ((unitaryCoframeCutoffForm b p m).val ((extChartAt 𝓘(ℝ, E) p).symm y))
          (f ((extChartAt 𝓘(ℝ, E) p).symm y)) *
        mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E))
          (unitaryCoframeCutoffForm b p m).val y ![w] := by
  rw [(extChartAt 𝓘(ℝ, E) p).image_eq_target_inter_inv_preimage (by
    simpa only [extChartAt_source] using unitaryCoframeDomain_subset_source p)] at hy
  have hx := hy.2
  simp only [mpullbackWithin_apply]
  conv_lhs => rw [eq_sum_inner_smul_unitaryCoframeCutoffForm b p hf fun h ↦ absurd hx h]
  simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul]

/-- **The cut-off frame in the coordinate forms, read in the chart.** At a point `y` of `φ '' U`,
`φ` being the chart at `p` and `U = unitaryCoframeDomain E p`, the reading in `φ` of
`ω' m = unitaryCoframeCutoffForm b p m` on `w` is `∑ l, aₘₗ (φ.symm y) * conj (b.coord l w)`,
where `a = unitaryCoframeCoeffAt b p` are the coefficients of the frame in the coordinate
forms. -/
theorem mpullbackWithin_extChartAt_symm_unitaryCoframeCutoffForm_apply {y : E}
    (hy : y ∈ extChartAt 𝓘(ℝ, E) p '' unitaryCoframeDomain E p) (m : ι) (w : E) :
    mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E))
        (unitaryCoframeCutoffForm b p m).val y ![w] =
      ∑ l, unitaryCoframeCoeffAt b p m l ((extChartAt 𝓘(ℝ, E) p).symm y) *
        conj (b.coord l w) := by
  rw [(extChartAt 𝓘(ℝ, E) p).image_eq_target_inter_inv_preimage (by
    simpa only [extChartAt_source] using unitaryCoframeDomain_subset_source p)] at hy
  have hx := hy.2
  have hxs : (extChartAt 𝓘(ℝ, E) p).symm y ∈ (chartAt E p).source :=
    unitaryCoframeDomain_subset_source p hx
  have hyx : extChartAt 𝓘(ℝ, E) p ((extChartAt 𝓘(ℝ, E) p).symm y) = y :=
    (extChartAt 𝓘(ℝ, E) p).right_inv hy.1
  rw [mpullbackWithin_apply, unitaryCoframeCutoffForm_apply_of_mem_closure b p (subset_closure hx),
    unitaryCoframeAt_eq_sum_smul b p hxs m, ContinuousAlternatingMap.sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  congr 1
  have h := conjCoordFormAt_apply_mfderivWithin_extChartAt_symm b p l hxs w
  rw [hyx] at h
  rw [← h]
  congr 1
  ext i
  fin_cases i
  rfl

/-- **`∂̄` of a `(0,1)`-form on pairs of the dual unitary frame, read in a chart.** Let `f` be a
smooth `1`-form of type `(0,1)` on `M`, `φ` the chart at `p`, `U = unitaryCoframeDomain E p`,
`ω' m = unitaryCoframeCutoffForm b p m`, `Fₘ z = ⟪ω' m, f⟫ (φ.symm z)`, and
`X j z = ∑ l, unitaryCoframeDualCoeffAt b p j l z • b l`. At every `z ∈ φ '' U`, the reading in
`φ` of `∂̄ f` on `X j z, X k z` is
`∂̄_{X j z} Fₖ - ∂̄_{X k z} Fⱼ + ∑ m, unitaryCoframeDbarCoeff b p j k m z * Fₘ z`, the
derivatives being conjugate Wirtinger derivatives at `z`. -/
theorem mpullbackWithin_extChartAt_symm_delBar_apply_unitaryCoframeDual
    {f : SmoothForm 𝓘(ℝ, E) M ℂ 1}
    (hf : f.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1) {z : E}
    (hz : z ∈ extChartAt 𝓘(ℝ, E) p '' unitaryCoframeDomain E p) (j k : ι) :
    mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E))
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).delBar f).val (F := ℂ) (k := 2) z
        ![∑ l, unitaryCoframeDualCoeffAt b p j l z • b l,
          ∑ l, unitaryCoframeDualCoeffAt b p k l z • b l] =
      conjWirtingerDeriv (fun y ↦ complexAlternatingFormInner
          (TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm y)) 1
          ((unitaryCoframeCutoffForm b p k).val ((extChartAt 𝓘(ℝ, E) p).symm y))
          (f.val ((extChartAt 𝓘(ℝ, E) p).symm y))) z
          (∑ l, unitaryCoframeDualCoeffAt b p j l z • b l) -
        conjWirtingerDeriv (fun y ↦ complexAlternatingFormInner
          (TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm y)) 1
          ((unitaryCoframeCutoffForm b p j).val ((extChartAt 𝓘(ℝ, E) p).symm y))
          (f.val ((extChartAt 𝓘(ℝ, E) p).symm y))) z
          (∑ l, unitaryCoframeDualCoeffAt b p k l z • b l) +
        ∑ m, unitaryCoframeDbarCoeff b p j k m z *
          complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm z)) 1
            ((unitaryCoframeCutoffForm b p m).val ((extChartAt 𝓘(ℝ, E) p).symm z))
            (f.val ((extChartAt 𝓘(ℝ, E) p).symm z)) := by
  -- The vectors of `E` are read in the tangent space at `z`, a type synonym.
  refine (SmoothForm.mpullbackWithin_extChartAt_symm_delBar_apply_pair f p
    ((image_mono subset_closure).trans (image_closure_unitaryCoframeDomain_subset_target p) hz)
    _ _).trans ?_
  set φ := extChartAt 𝓘(ℝ, E) p
  have hD : φ '' unitaryCoframeDomain E p =
      φ.target ∩ φ.symm ⁻¹' unitaryCoframeDomain E p :=
    φ.image_eq_target_inter_inv_preimage (by
      simpa only [φ, extChartAt_source] using unitaryCoframeDomain_subset_source p)
  have hzt : z ∈ φ.target := (hD ▸ hz).1
  have hzU : φ.symm z ∈ unitaryCoframeDomain E p := (hD ▸ hz).2
  set F : ι → E → ℂ := fun m y ↦ complexAlternatingFormInner
    (TangentSpace 𝓘(ℝ, E) (φ.symm y)) 1 ((unitaryCoframeCutoffForm b p m).val (φ.symm y))
    (f.val (φ.symm y))
  set R : ι → E → E → ℂ := fun m w y ↦ mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (range 𝓘(ℝ, E))
    (unitaryCoframeCutoffForm b p m).val y ![w] with hR
  -- Near `z`, the reading of `f` on a constant vector is `∑ m, Fₘ * ω'_m(·)`, so its
  -- conjugate Wirtinger derivative follows from the Leibniz rule.
  have hderiv (v w : E) : conjWirtingerDeriv (fun y ↦ mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm
      (range 𝓘(ℝ, E)) f.val (F := ℂ) (k := 1) y ![w]) z v =
        ∑ m, (F m z * conjWirtingerDeriv (R m w) z v + R m w z * conjWirtingerDeriv (F m) z v) := by
    have hDo : IsOpen (φ '' unitaryCoframeDomain E p) := by
      rw [image_extChartAt_unitaryCoframeDomain]
      exact Metric.isOpen_ball
    have heq : (fun y ↦ mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (range 𝓘(ℝ, E)) f.val
        (F := ℂ) (k := 1) y ![w]) =ᶠ[𝓝 z] fun y ↦ ∑ m, F m y * R m w y := by
      filter_upwards [hDo.mem_nhds hz] with y hy
      exact mpullbackWithin_extChartAt_symm_apply_eq_sum_unitaryCoframeCutoffForm b p hy
        ((SmoothForm.isOfType_iff_forall.1 hf).2 (φ.symm y)) w
    have hzn : φ.target ∈ 𝓝 z := (isOpen_extChartAt_target p).mem_nhds hzt
    have hFd (m : ι) : DifferentiableAt ℝ (F m) z :=
      (((contMDiff_inner_unitaryCoframeCutoffForm b p m f).contDiffOn_comp_extChartAt_symm
        p).contDiffAt hzn).differentiableAt (by simp)
    have hRd (m : ι) : DifferentiableAt ℝ (R m w) z :=
      (ContinuousAlternatingMap.apply ℝ E ℂ ![w]).differentiableAt.comp z
        (((SmoothForm.contDiffOn_mpullbackWithin_extChartAt_symm (unitaryCoframeCutoffForm b p m)
          p).contDiffAt hzn).differentiableAt (by simp))
    rw [heq.conjWirtingerDeriv_eq, conjWirtingerDeriv_fun_sum (g := fun m y ↦ F m y * R m w y)
      fun m _ ↦ (hFd m).mul (hRd m), FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [conjWirtingerDeriv_fun_mul (hFd m) (hRd m)]
    rfl
  -- The dual frame is dual to the frame.
  have hdual (m i : ι) : R m (∑ l, unitaryCoframeDualCoeffAt b p i l z • b l) z =
      if m = i then 1 else 0 := by
    simp only [hR]
    rw [mpullbackWithin_apply,
      unitaryCoframeCutoffForm_apply_of_mem_closure b p (subset_closure hzU),
      ← unitaryCoframeAt_apply_unitaryCoframeDualCoeffAt b p hzt i m]
    congr 1
    ext l
    fin_cases l
    rfl
  set v := ∑ l, unitaryCoframeDualCoeffAt b p j l z • b l
  set w := ∑ l, unitaryCoframeDualCoeffAt b p k l z • b l
  have hpair (m : ι) : unitaryCoframeDbarCoeff b p j k m z =
      conjWirtingerDeriv (R m w) z v - conjWirtingerDeriv (R m v) z w :=
    SmoothForm.mpullbackWithin_extChartAt_symm_delBar_apply_pair _ p hzt v w
  refine (congrArg₂ (· - ·) (hderiv v w) (hderiv w v)).trans ?_
  have hv (m : ι) : R m v z = if m = j then 1 else 0 := hdual m j
  have hw (m : ι) : R m w z = if m = k then 1 else 0 := hdual m k
  -- Read the right side through `F`.
  refine Eq.trans ?_ (show conjWirtingerDeriv (F k) z v - conjWirtingerDeriv (F j) z w +
    ∑ m, unitaryCoframeDbarCoeff b p j k m z * F m z = _ from rfl)
  simp only [hv, hw, hpair, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_mul, Finset.sum_sub_distrib,
    mul_comm (F _ z)]
  ring

/-- **`∂̄` of a `(0,1)`-form on pairs of the dual unitary frame.** The identity of
`mpullbackWithin_extChartAt_symm_delBar_apply_unitaryCoframeDual`, with `∂̄ f` evaluated at
`φ.symm z` on the tangent vectors that the differential of `φ.symm` gives the vectors of the
dual frame, `φ` being the chart at `p`. -/
theorem delBar_apply_mfderivWithin_unitaryCoframeDual {f : SmoothForm 𝓘(ℝ, E) M ℂ 1}
    (hf : f.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1) {z : E}
    (hz : z ∈ extChartAt 𝓘(ℝ, E) p '' unitaryCoframeDomain E p) (j k : ι) :
    ((SmoothAlmostComplexStructure.ofComplexManifold E M).delBar f).val
        ((extChartAt 𝓘(ℝ, E) p).symm z)
        ![mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) z
            (∑ l, unitaryCoframeDualCoeffAt b p j l z • b l),
          mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) z
            (∑ l, unitaryCoframeDualCoeffAt b p k l z • b l)] =
      conjWirtingerDeriv (fun y ↦ complexAlternatingFormInner
          (TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm y)) 1
          ((unitaryCoframeCutoffForm b p k).val ((extChartAt 𝓘(ℝ, E) p).symm y))
          (f.val ((extChartAt 𝓘(ℝ, E) p).symm y))) z
          (∑ l, unitaryCoframeDualCoeffAt b p j l z • b l) -
        conjWirtingerDeriv (fun y ↦ complexAlternatingFormInner
          (TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm y)) 1
          ((unitaryCoframeCutoffForm b p j).val ((extChartAt 𝓘(ℝ, E) p).symm y))
          (f.val ((extChartAt 𝓘(ℝ, E) p).symm y))) z
          (∑ l, unitaryCoframeDualCoeffAt b p k l z • b l) +
        ∑ m, unitaryCoframeDbarCoeff b p j k m z *
          complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm z)) 1
            ((unitaryCoframeCutoffForm b p m).val ((extChartAt 𝓘(ℝ, E) p).symm z))
            (f.val ((extChartAt 𝓘(ℝ, E) p).symm z)) := by
  rw [← mpullbackWithin_extChartAt_symm_delBar_apply_unitaryCoframeDual b p hf hz j k,
    mpullbackWithin_apply]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- **The coefficients of `∂̄` in the unitary coframe are bounded.** One constant bounds
`‖unitaryCoframeDbarCoeff b p j k m z‖` for all `j`, `k`, `m` and every `z` in the image under
the chart at `p` of `U = unitaryCoframeDomain E p`. -/
theorem exists_norm_unitaryCoframeDbarCoeff_le :
    ∃ C, ∀ j k m, ∀ z ∈ extChartAt 𝓘(ℝ, E) p '' unitaryCoframeDomain E p,
      ‖unitaryCoframeDbarCoeff b p j k m z‖ ≤ C := by
  set φ := extChartAt 𝓘(ℝ, E) p
  have hK := isCompact_image_closure_unitaryCoframeDomain (E := E) p
  have hKt := image_closure_unitaryCoframeDomain_subset_target (E := E) p
  obtain ⟨C₁, hC₁⟩ :=
    exists_norm_iteratedFDeriv_unitaryCoframeCoeffAt_extChartAt_symm_le b p hK hKt 1
  obtain ⟨C₂, hC₂⟩ := exists_norm_iteratedFDeriv_unitaryCoframeDualCoeffAt_le b p hK hKt 0
  set C₁' := max C₁ 0
  set C₂' := max C₂ 0
  set B := C₂' * ∑ l, ‖b l‖
  refine ⟨2 * (Fintype.card ι * (C₂' * (C₁' * B))), fun j k m z hz ↦ ?_⟩
  have hzK : z ∈ φ '' closure (unitaryCoframeDomain E p) := image_mono subset_closure hz
  have hzt : z ∈ φ.target := hKt hzK
  -- The dual coefficients, and so the vectors of the dual frame, are bounded at `z`.
  have hc (i l : ι) : ‖unitaryCoframeDualCoeffAt b p i l z‖ ≤ C₂' :=
    (show _ ≤ C₂ by simpa only [norm_iteratedFDeriv_zero] using hC₂ i l 0 le_rfl z hzK).trans
      (le_max_left _ _)
  have hX (i : ι) : ‖∑ l, unitaryCoframeDualCoeffAt b p i l z • b l‖ ≤ B := by
    refine (norm_sum_le _ _).trans ?_
    rw [show B = ∑ l, C₂' * ‖b l‖ from Finset.mul_sum _ _ _]
    exact Finset.sum_le_sum fun l _ ↦ by rw [norm_smul]; gcongr; exact hc i l
  -- The coefficients of the frame have bounded first derivatives at `z`.
  have hA (l : ι) : DifferentiableAt ℝ (fun y ↦ unitaryCoframeCoeffAt b p m l (φ.symm y)) z :=
    ((contDiffOn_unitaryCoframeCoeffAt_extChartAt_symm b p m l).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hzt)).differentiableAt (by simp)
  have hAn (l : ι) :
      ‖fderiv ℝ (fun y ↦ unitaryCoframeCoeffAt b p m l (φ.symm y)) z‖ ≤ C₁' := by
    rw [← norm_iteratedFDeriv_one]
    exact (hC₁ m l 1 le_rfl z hzK).trans (le_max_left _ _)
  have h0 (c : ℂ) : conjWirtingerDeriv (fun _ : E ↦ c) z = 0 := by
    ext u
    simp
  have hDo : IsOpen (φ '' unitaryCoframeDomain E p) := by
    rw [image_extChartAt_unitaryCoframeDomain]
    exact Metric.isOpen_ball
  -- The reading of `ω' m` on a vector of the dual frame has a bounded derivative at `z`.
  have hR (i : ι) (u : E) : ‖conjWirtingerDeriv (fun y ↦ mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E)
      φ.symm (range 𝓘(ℝ, E)) (unitaryCoframeCutoffForm b p m).val (F := ℂ) (k := 1) y
        ![∑ l, unitaryCoframeDualCoeffAt b p i l z • b l]) z u‖ ≤
        Fintype.card ι * (C₂' * (C₁' * ‖u‖)) := by
    set c : ι → ℂ := fun l ↦ conj (b.coord l (∑ l, unitaryCoframeDualCoeffAt b p i l z • b l))
    have heq : (fun y ↦ mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (range 𝓘(ℝ, E))
        (unitaryCoframeCutoffForm b p m).val (F := ℂ) (k := 1) y
          ![∑ l, unitaryCoframeDualCoeffAt b p i l z • b l]) =ᶠ[𝓝 z]
        fun y ↦ ∑ l, unitaryCoframeCoeffAt b p m l (φ.symm y) * c l := by
      filter_upwards [hDo.mem_nhds hz] with y hy
      exact mpullbackWithin_extChartAt_symm_unitaryCoframeCutoffForm_apply b p hy m _
    rw [heq.conjWirtingerDeriv_eq, conjWirtingerDeriv_fun_sum
      (g := fun l y ↦ unitaryCoframeCoeffAt b p m l (φ.symm y) * c l)
      fun l _ ↦ (hA l).mul_const _, FunLike.coe_sum, Finset.sum_apply]
    refine (norm_sum_le _ _).trans ?_
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    rw [conjWirtingerDeriv_fun_mul (hA l) (differentiableAt_const _), h0, smul_zero, zero_add,
      FunLike.coe_smul, Pi.smul_apply, norm_smul]
    have hcl : ‖c l‖ ≤ C₂' := by
      simp only [c, Complex.norm_conj, Module.Basis.coord_apply, Module.Basis.repr_sum_self]
      exact hc i l
    gcongr
    exact (norm_conjWirtingerDeriv_apply_le _ _ u).trans (by gcongr; exact hAn l)
  rw [unitaryCoframeDbarCoeff_def]
  refine (congrArg norm
    (SmoothForm.mpullbackWithin_extChartAt_symm_delBar_apply_pair _ p hzt _ _)).trans_le
    ((norm_sub_le _ _).trans ?_)
  rw [two_mul]
  gcongr
  · exact (hR k _).trans (by gcongr; exact hX j)
  · exact (hR j _).trans (by gcongr; exact hX k)

end SymplecticGeometry

end
