/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.IsManifold.RestrictScalars
public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.UnitaryCoframe
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Basic
import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.Basic
import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.CoframeTwoForm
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
`X j z = unitaryCoframeDualAt b p j z` for the dual frame, read in the chart,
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
writes the reading of `f` on a constant vector as `∑ m, Fₘ * ω'_m(·)` near `z`
(`SymplecticGeometry.mpullbackWithin_extChartAt_symm_apply_eq_sum_unitaryCoframeCutoffForm`), and
applies Tau Ceti's Leibniz rule `TauCeti.conjWirtingerDeriv_fun_mul`: where the derivative falls
on `Fₘ`, the duality of the cut-off frame with the dual frame, read in the chart, leaves the two
first-order terms, and where it falls on the frame it gives `e`. The coefficient `e` is
continuous on the chart target, so it is bounded on the compact image of `closure U`.

Since `∂̄ f` has type `(0,2)`, Parseval's identity for `(0,2)`-forms in the unitary coframe
(`SymplecticGeometry.norm_toWithHermitianGram_sq_eq_sum_apply_unitaryCoframeDual`,
`Dbar/CoframeTwoForm.lean`) turns these values into the pointwise squared norm of `∂̄ f` for the
Hermitian Gram product:

`|∂̄ f (φ.symm z)|² = ∑ j < k, ‖∂̄_{X j z} Fₖ - ∂̄_{X k z} Fⱼ + ∑ m, e j k m z * Fₘ z‖²`.

## Main definitions

* `SymplecticGeometry.unitaryCoframeDbarCoeff b p j k m z`: the reading in the chart of
  `∂̄ (ω' m)` on `X j z, X k z`.

## Main results

* `SymplecticGeometry.mpullbackWithin_extChartAt_symm_delBar_apply_unitaryCoframeDual`: the
  identity above, and `SymplecticGeometry.delBar_apply_mfderivWithin_unitaryCoframeDual`, the
  same with `∂̄ f` evaluated at `φ.symm z` on the images of the vectors under `dφ.symm`.
* `SymplecticGeometry.norm_toWithHermitianGram_delBar_sq_eq_sum_unitaryCoframeDual`: the squared
  pointwise norm of `∂̄ f` as the sum over `j < k` of the squared norms of these values.
* `SymplecticGeometry.continuousOn_unitaryCoframeDbarCoeff`: `e` is continuous on the chart
  target.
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

attribute [local instance] IsManifold.restrictScalars_real

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [T2Space M] [LinearOrder ι] [LocallyFiniteOrderBot ι] [Fintype ι]

local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, E)) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)

/-- The coefficients of `∂̄` in the unitary coframe of the chart at `p`: at a point `z` of the
chart, `unitaryCoframeDbarCoeff b p j k m z` is the reading in the chart of `∂̄ (ω' m)` on the
vectors `unitaryCoframeDualAt b p j z` and
`unitaryCoframeDualAt b p k z` of the dual frame, where
`ω' m = unitaryCoframeCutoffForm b p m`. -/
def unitaryCoframeDbarCoeff (j k m : ι) (z : E) : ℂ :=
  mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E))
    ((SmoothAlmostComplexStructure.ofComplexManifold E M).delBar
      (unitaryCoframeCutoffForm b p m)).val (F := ℂ) (k := 2) z
    ![(unitaryCoframeDualAt b p j z : E), (unitaryCoframeDualAt b p k z : E)]

/-- The definition of `unitaryCoframeDbarCoeff`. -/
theorem unitaryCoframeDbarCoeff_def (j k m : ι) (z : E) :
    unitaryCoframeDbarCoeff b p j k m z =
      mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E))
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).delBar
          (unitaryCoframeCutoffForm b p m)).val (F := ℂ) (k := 2) z
        ![(unitaryCoframeDualAt b p j z : E), (unitaryCoframeDualAt b p k z : E)] :=
  (rfl)

/-- **`∂̄` of a `(0,1)`-form on pairs of the dual unitary frame, read in a chart.** Let `f` be a
smooth `1`-form of type `(0,1)` on `M`, `φ` the chart at `p`, `U = unitaryCoframeDomain E p`,
`ω' m = unitaryCoframeCutoffForm b p m`, `Fₘ z = ⟪ω' m, f⟫ (φ.symm z)`, and
`X j z = unitaryCoframeDualAt b p j z`. At every `z ∈ φ '' U`, the reading in
`φ` of `∂̄ f` on `X j z, X k z` is
`∂̄_{X j z} Fₖ - ∂̄_{X k z} Fⱼ + ∑ m, unitaryCoframeDbarCoeff b p j k m z * Fₘ z`, the
derivatives being conjugate Wirtinger derivatives at `z`. -/
theorem mpullbackWithin_extChartAt_symm_delBar_apply_unitaryCoframeDual
    {f : SmoothForm 𝓘(ℝ, E) M ℂ 1}
    (hf : f.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1) {z : E}
    (hz : z ∈ extChartAt 𝓘(ℝ, E) p '' unitaryCoframeDomain E p) (j k : ι) :
    mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E))
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).delBar f).val (F := ℂ) (k := 2) z
        ![(unitaryCoframeDualAt b p j z : E), (unitaryCoframeDualAt b p k z : E)] =
      conjWirtingerDeriv (fun y ↦ complexAlternatingFormInner
          (TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm y)) 1
          ((unitaryCoframeCutoffForm b p k).val ((extChartAt 𝓘(ℝ, E) p).symm y))
          (f.val ((extChartAt 𝓘(ℝ, E) p).symm y))) z
          (unitaryCoframeDualAt b p j z) -
        conjWirtingerDeriv (fun y ↦ complexAlternatingFormInner
          (TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm y)) 1
          ((unitaryCoframeCutoffForm b p j).val ((extChartAt 𝓘(ℝ, E) p).symm y))
          (f.val ((extChartAt 𝓘(ℝ, E) p).symm y))) z
          (unitaryCoframeDualAt b p k z) +
        ∑ m, unitaryCoframeDbarCoeff b p j k m z *
          complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm z)) 1
            ((unitaryCoframeCutoffForm b p m).val ((extChartAt 𝓘(ℝ, E) p).symm z))
            (f.val ((extChartAt 𝓘(ℝ, E) p).symm z)) := by
  obtain ⟨hzt, -⟩ := (mem_image_extChartAt_unitaryCoframeDomain_iff p).1 hz
  -- The vectors of `E` are read in the tangent space at `z`, a type synonym.
  refine (SmoothForm.mpullbackWithin_extChartAt_symm_delBar_apply_pair f p hzt _ _).trans ?_
  set φ := extChartAt 𝓘(ℝ, E) p
  set F : ι → E → ℂ := fun m y ↦ complexAlternatingFormInner
    (TangentSpace 𝓘(ℝ, E) (φ.symm y)) 1 ((unitaryCoframeCutoffForm b p m).val (φ.symm y))
    (f.val (φ.symm y))
  set R : ι → E → E → ℂ := fun m w y ↦ mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (range 𝓘(ℝ, E))
    (unitaryCoframeCutoffForm b p m).val y ![w]
  -- Near `z`, the reading of `f` on a constant vector is `∑ m, Fₘ * ω'_m(·)`, so its
  -- conjugate Wirtinger derivative follows from the Leibniz rule.
  have hderiv (v w : E) : conjWirtingerDeriv (fun y ↦ mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm
      (range 𝓘(ℝ, E)) f.val (F := ℂ) (k := 1) y ![w]) z v =
        ∑ m, (F m z * conjWirtingerDeriv (R m w) z v + R m w z * conjWirtingerDeriv (F m) z v) := by
    have heq : (fun y ↦ mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (range 𝓘(ℝ, E)) f.val
        (F := ℂ) (k := 1) y ![w]) =ᶠ[𝓝 z] fun y ↦ ∑ m, F m y * R m w y := by
      filter_upwards [(isOpen_image_extChartAt_unitaryCoframeDomain p).mem_nhds hz] with y hy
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
  set v := unitaryCoframeDualAt b p j z
  set w := unitaryCoframeDualAt b p k z
  have hpair (m : ι) : unitaryCoframeDbarCoeff b p j k m z =
      conjWirtingerDeriv (R m w) z v - conjWirtingerDeriv (R m v) z w :=
    SmoothForm.mpullbackWithin_extChartAt_symm_delBar_apply_pair _ p hzt v w
  refine (congrArg₂ (· - ·) (hderiv v w) (hderiv w v)).trans ?_
  have hv (m : ι) : R m v z = if m = j then 1 else 0 :=
    mpullbackWithin_extChartAt_symm_unitaryCoframeCutoffForm_apply_unitaryCoframeDualAt
      b p hz j m
  have hw (m : ι) : R m w z = if m = k then 1 else 0 :=
    mpullbackWithin_extChartAt_symm_unitaryCoframeCutoffForm_apply_unitaryCoframeDualAt
      b p hz k m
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
            (unitaryCoframeDualAt b p j z : E),
          mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) z
            (unitaryCoframeDualAt b p k z : E)] =
      conjWirtingerDeriv (fun y ↦ complexAlternatingFormInner
          (TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm y)) 1
          ((unitaryCoframeCutoffForm b p k).val ((extChartAt 𝓘(ℝ, E) p).symm y))
          (f.val ((extChartAt 𝓘(ℝ, E) p).symm y))) z
          (unitaryCoframeDualAt b p j z) -
        conjWirtingerDeriv (fun y ↦ complexAlternatingFormInner
          (TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm y)) 1
          ((unitaryCoframeCutoffForm b p j).val ((extChartAt 𝓘(ℝ, E) p).symm y))
          (f.val ((extChartAt 𝓘(ℝ, E) p).symm y))) z
          (unitaryCoframeDualAt b p k z) +
        ∑ m, unitaryCoframeDbarCoeff b p j k m z *
          complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm z)) 1
            ((unitaryCoframeCutoffForm b p m).val ((extChartAt 𝓘(ℝ, E) p).symm z))
            (f.val ((extChartAt 𝓘(ℝ, E) p).symm z)) := by
  rw [← mpullbackWithin_extChartAt_symm_delBar_apply_unitaryCoframeDual b p hf hz j k,
    mpullbackWithin_apply]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- **The pointwise norm of `∂̄` of a `(0,1)`-form in the unitary coframe.** Let `f` be a smooth
`1`-form of type `(0,1)` on `M`, `φ` the chart at `p`, `U = unitaryCoframeDomain E p`,
`ω' m = unitaryCoframeCutoffForm b p m`, `Fₘ z = ⟪ω' m, f⟫ (φ.symm z)`, and
`X j z = unitaryCoframeDualAt b p j z`. At every `z ∈ φ '' U`, the squared norm of `∂̄ f` at
`φ.symm z`, for the Hermitian Gram product of `2`-forms, is
`∑ j < k, ‖∂̄_{X j z} Fₖ - ∂̄_{X k z} Fⱼ + ∑ m, unitaryCoframeDbarCoeff b p j k m z * Fₘ z‖ ^ 2`,
the derivatives being conjugate Wirtinger derivatives at `z`. -/
theorem norm_toWithHermitianGram_delBar_sq_eq_sum_unitaryCoframeDual
    {f : SmoothForm 𝓘(ℝ, E) M ℂ 1}
    (hf : f.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1) {z : E}
    (hz : z ∈ extChartAt 𝓘(ℝ, E) p '' unitaryCoframeDomain E p) :
    ‖WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 2 ((extChartAt 𝓘(ℝ, E) p).symm z)
        (((SmoothAlmostComplexStructure.ofComplexManifold E M).delBar f).val
          ((extChartAt 𝓘(ℝ, E) p).symm z))‖ ^ 2 =
      ∑ j, ∑ k with j < k,
        ‖conjWirtingerDeriv (fun y ↦ complexAlternatingFormInner
            (TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm y)) 1
            ((unitaryCoframeCutoffForm b p k).val ((extChartAt 𝓘(ℝ, E) p).symm y))
            (f.val ((extChartAt 𝓘(ℝ, E) p).symm y))) z
            (unitaryCoframeDualAt b p j z) -
          conjWirtingerDeriv (fun y ↦ complexAlternatingFormInner
            (TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm y)) 1
            ((unitaryCoframeCutoffForm b p j).val ((extChartAt 𝓘(ℝ, E) p).symm y))
            (f.val ((extChartAt 𝓘(ℝ, E) p).symm y))) z
            (unitaryCoframeDualAt b p k z) +
          ∑ m, unitaryCoframeDbarCoeff b p j k m z *
            complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm z)) 1
              ((unitaryCoframeCutoffForm b p m).val ((extChartAt 𝓘(ℝ, E) p).symm z))
              (f.val ((extChartAt 𝓘(ℝ, E) p).symm z))‖ ^ 2 := by
  rw [norm_toWithHermitianGram_sq_eq_sum_apply_unitaryCoframeDual b p hz
    ((SmoothForm.isOfType_iff_forall.1 hf.delBar).2 _)]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [delBar_apply_mfderivWithin_unitaryCoframeDual b p hf hz j k]

/-- The coefficients of `∂̄` in the unitary coframe are continuous on the target of the chart at
`p`. -/
theorem continuousOn_unitaryCoframeDbarCoeff (j k m : ι) :
    ContinuousOn (unitaryCoframeDbarCoeff b p j k m) (extChartAt 𝓘(ℝ, E) p).target := by
  have hv : ContinuousOn
      (fun z ↦ ![(unitaryCoframeDualAt b p j z : E), (unitaryCoframeDualAt b p k z : E)])
      (extChartAt 𝓘(ℝ, E) p).target :=
    continuousOn_pi.2 fun i ↦ by
      fin_cases i <;> simpa using (contDiffOn_unitaryCoframeDualAt b p _).continuousOn
  exact ((SmoothForm.contDiffOn_mpullbackWithin_extChartAt_symm
    ((SmoothAlmostComplexStructure.ofComplexManifold E M).delBar
      (unitaryCoframeCutoffForm b p m)) p).continuousOn.eval hv).congr
    fun z _ ↦ unitaryCoframeDbarCoeff_def b p j k m z

/-- **The coefficients of `∂̄` in the unitary coframe are bounded.** One constant bounds
`‖unitaryCoframeDbarCoeff b p j k m z‖` for all `j`, `k`, `m` and every `z` in the image under
the chart at `p` of `U = unitaryCoframeDomain E p`. -/
theorem exists_norm_unitaryCoframeDbarCoeff_le :
    ∃ C, ∀ j k m, ∀ z ∈ extChartAt 𝓘(ℝ, E) p '' unitaryCoframeDomain E p,
      ‖unitaryCoframeDbarCoeff b p j k m z‖ ≤ C := by
  choose C hC using fun q : ι × ι × ι ↦
    (isCompact_image_closure_unitaryCoframeDomain (E := E) p).exists_bound_of_continuousOn
      ((continuousOn_unitaryCoframeDbarCoeff b p q.1 q.2.1 q.2.2).mono
        (image_closure_unitaryCoframeDomain_subset_target p))
  refine ⟨∑ q, |C q|, fun j k m z hz ↦ (hC (j, k, m) z (image_mono subset_closure hz)).trans ?_⟩
  exact (le_abs_self _).trans
    (Finset.single_le_sum (f := fun q ↦ |C q|) (fun q _ ↦ abs_nonneg _) (Finset.mem_univ _))

end SymplecticGeometry

end
