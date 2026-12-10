/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Density.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Measure
import TauCeti.LinearAlgebra.Density.Orientation
import TauCeti.Geometry.Manifold.Density.TopForm
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity

/-!
# Integrating a top form against its measure

A top form `φ` on a `k`-dimensional manifold `M` has a measure `|φ|`
(`TauCeti.RoughForm.measure`), which uses no orientation. On an oriented manifold, a continuous
top form `φ` that is nonnegative on the positively oriented bases of each tangent space and
nonpositive on the negatively oriented ones has the same chart coefficients, with the signs of
the orientation, as `|φ|` has densities. Hence integrating the top form `f • φ` against the
orientation is integrating `f` against `|φ|`:

`∫_M f φ = ∫ f d|φ|`

for every continuous compactly supported function `f`
(`TauCeti.integralTopForm_smul_eq_integral_measure`).

In positive dimension the sign condition on negatively oriented bases follows from the one on
positively oriented bases. In dimension `0` the tangent space has only one basis, and it may be
negatively oriented, so the condition is stated with the relative sign
`Orientation.signBasis (o.orientationAt x) c`, which makes the theorem hold in every dimension.

The proof follows `TauCeti.integralTopForm_smul_riemannianVolumeForm`
(`TauCeti/Geometry/Manifold/Riemannian/VolumeForm/Measure.lean`) as it was at Tau Ceti commit
`75c8aed5fea6`, for an arbitrary top form in place of the Riemannian volume form: both integrals
are sums of chart integrals over the disjointed pieces of a chart cover of the support of `f`. At
the pinned commit Tau Ceti proves that theorem through densities, and the same chart sum is the
proof of `TauCeti.integral_riemannianVolume_eq_integralDensity`
(`TauCeti/Geometry/Manifold/Riemannian/VolumeDensity/Density.lean`). Tau Ceti has no
comparison of `|φ|` with the integral of a density, so the chart sum stays here. The integral
against `|φ|` over a piece is computed in coordinates by Tau Ceti's
`TauCeti.RoughForm.setIntegral_measure_of_subset`. The chart coefficient of `φ`, with the
signs of an orientation lift, is the chart coefficient of the density `φ.toDensity o`
(`TauCeti.RoughDensity.inChartAt_toDensity`), and under the sign condition that density is `|φ|`
(`TauCeti.RoughForm.toDensity_apply_eq_abs_of_forall_basis`, from Tau Ceti's
`AlternatingMap.toDensity_apply_eq_abs` on one basis).

## Main results

* `TauCeti.RoughForm.toDensity_apply_eq_abs_of_forall_basis`: at a point where a form is
  nonnegative for the orientation, its density there is its absolute value.
* `TauCeti.signBasis_mul_signedInChartAt_eq_abs`: for a form nonnegative for the orientation,
  the signed chart coefficient is the absolute value of the chart coefficient.
* `TauCeti.signBasis_orientationAt_mul_nonneg_of_iff`: the sign condition on `φ`, for an
  orientation described by the bases on which `φ` is positive.
* `TauCeti.integralTopForm_smul_eq_integral_measure`: `∫_M f φ = ∫ f d|φ|`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Chapter 16
  (integration of top forms and of densities).
-/

public section

noncomputable section

open Module MeasureTheory Set
open scoped ENNReal Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {k : ℕ}

/-- **The density of a top form nonnegative for the orientation.** Let `φ` be a top form which,
at the point `x`, is nonnegative on the positively oriented bases of the tangent space and
nonpositive on the negatively oriented ones. Then its density `φ.toDensity o` at `x` is `|φ x|`:
on every tuple `v` of tangent vectors at `x` it takes the value `|φ x v|`. -/
theorem RoughForm.toDensity_apply_eq_abs_of_forall_basis (o : Manifold.Orientation I M (Fin k))
    {φ : RoughForm I M ℝ k} {x : M}
    (hφ : ∀ c : Basis (Fin k) ℝ (TangentSpace I x),
      0 ≤ (Orientation.signBasis (o.orientationAt x) c : ℝ) * φ x c)
    (v : Fin k → TangentSpace I x) : φ.toDensity o x v = |φ x v| := by
  have := o.fact_finrank_tangentSpace x
  -- `RoughForm.toDensity` is not exposed, so pass to the linear-algebra density through a basis.
  let c := finBasisOfFinrankEq ℝ (TangentSpace I x) (Fact.out : finrank ℝ (TangentSpace I x) = k)
  rw [(φ.toDensity o x).apply_eq_abs_det_mul c, φ.toDensity_apply_basis,
    ← ContinuousAlternatingMap.coe_toAlternatingMap,
    ← AlternatingMap.toDensity_apply_basis, ← Density.apply_eq_abs_det_mul]
  exact AlternatingMap.toDensity_apply_eq_abs _ (b := c)
    (by rw [AlternatingMap.toDensity_apply_basis]; exact hφ c) v

/-- **The signed chart coefficient of a nonnegative top form.** Let `φ` be a top form which, at
every point, is nonnegative on the positively oriented bases of the orientation of the lift `l`
and nonpositive on the negatively oriented ones. In a chart, its coefficient on a model basis
`b`, with the chart sign of `l` and the sign of `b` against the model orientation, is the
absolute value of the coefficient. -/
theorem signBasis_mul_signedInChartAt_eq_abs (l : Manifold.OrientationLift I M (Fin k))
    {φ : RoughForm I M ℝ k}
    (hφ : ∀ x (c : Basis (Fin k) ℝ (TangentSpace I x)),
      0 ≤ (Orientation.signBasis (l.orientationAt x) c : ℝ) * φ x c)
    (b : Basis (Fin k) ℝ E) {α x : M} (hx : x ∈ (extChartAt I α).source) :
    (Orientation.signBasis l.modelOrientation b : ℝ) *
        φ.signedInChartAt b α (fun z ↦ l.signAt α z) (extChartAt I α x) =
      |φ.inChartAt α (extChartAt I α x) b| := by
  rw [← RoughDensity.inChartAt_toDensity,
    RoughDensity.inChartAt_of_mem_target _ _ _ ((extChartAt I α).map_source hx),
    RoughForm.toDensity_apply_eq_abs_of_forall_basis _ (fun c ↦ by simpa using hφ _ c),
    RoughForm.inChartAt_apply]

/-- **The sign condition from a description of the orientation.** If a top form `φ` is positive
on a tangent basis exactly when the basis is positively oriented for `o`, then at every point
`φ` is nonnegative on the positively oriented bases and nonpositive on the negatively oriented
ones: the product of `φ(c)` with the sign of `c` against `o` is nonnegative. -/
theorem signBasis_orientationAt_mul_nonneg_of_iff (o : Manifold.Orientation I M (Fin k))
    {φ : RoughForm I M ℝ k}
    (hpos : ∀ x (c : Basis (Fin k) ℝ (TangentSpace I x)),
      c.orientation = o.orientationAt x ↔ 0 < φ x c)
    (x : M) (c : Basis (Fin k) ℝ (TangentSpace I x)) :
    0 ≤ (Orientation.signBasis (o.orientationAt x) c : ℝ) * φ x c := by
  rcases c.orientation_eq_or_eq_neg (o.orientationAt x) with ho | ho
  · rw [ho, Orientation.signBasis_orientation, Units.val_one, Int.cast_one, one_mul]
    exact ((hpos x c).1 ho.symm).le
  · rw [ho, Orientation.signBasis_neg, Orientation.signBasis_orientation, Units.val_neg,
      Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul, neg_nonneg]
    refine not_lt.1 fun hp ↦ Module.Ray.ne_neg_self c.orientation ?_
    exact ((hpos x c).2 hp).trans ho

section Integral

variable [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] [hk : Fact (finrank ℝ E = k)]

attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- **Integrating a top form is integrating against its measure.** On an oriented manifold, let
`φ` be a continuous top form which, at every point, is nonnegative on the positively oriented
bases of the tangent space and nonpositive on the negatively oriented ones. Then for every
continuous compactly supported function `f`, the integral of the top form `f φ` is the integral
of `f` against the measure `|φ|` of `φ`: `∫_M f φ = ∫ f d|φ|`. -/
theorem integralTopForm_smul_eq_integral_measure (o : Manifold.Orientation I M (Fin k))
    {φ : RoughForm I M ℝ k} (hφ : IsSmoothForm I 0 φ)
    (hφo : ∀ x (c : Basis (Fin k) ℝ (TangentSpace I x)),
      0 ≤ (Orientation.signBasis (o.orientationAt x) c : ℝ) * φ x c)
    {f : M → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    integralTopForm o (fun x ↦ f x • φ x) = ∫ x, f x ∂φ.measure := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have := RoughForm.isLocallyFiniteMeasure_measure hφ
  obtain ⟨l, rfl⟩ := o.exists_lift
  simp only [Manifold.Orientation.orientationAt_mk] at hφo
  set b := finBasisOfFinrankEq ℝ E hk.out
  set ψ : RoughForm I M ℝ k := fun x ↦ f x • φ x
  -- `f φ` is a continuous top form supported in the support of `f`.
  have hψ : IsSmoothForm I 0 ψ := hφ.fun_smul_of_continuous hf
  have hsupp : _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) ψ ⊆ tsupport f :=
    -- `simp` leaves the zero of the fibre at `x` against the value at `x` of the zero form.
    closure_mono fun x hx ↦ Function.mem_support.2 fun h ↦ hx (by simp [ψ, h]; rfl)
  have hi : IntegrableTopForm ψ :=
    hψ.integrableTopForm (hc.of_isClosed_subset isClosed_closure hsupp) b
  -- Compute both integrals on the disjointed pieces of a chart cover of the support of `f`.
  obtain ⟨n, α, u, _, hu, hcover⟩ := exists_finite_precompact_chart_cover (I := I) hc
  have hpiece (i : Fin n) : disjointed u i ⊆ (extChartAt I (α i)).source :=
    (disjointed_subset u i).trans (hu i).2.1
  have hmeas (i : Fin n) : MeasurableSet (disjointed u i) := by
    rw [disjointed_apply, Finset.sup_set_eq_biUnion]
    exact (hu i).1.measurableSet.diff
      (Finset.measurableSet_biUnion _ fun j _ ↦ (hu j).1.measurableSet)
  rw [integralTopForm_eq_sum_disjointed_chart_integrals l ψ hi b α u (fun i ↦ (hu i).1)
    (fun i ↦ (hu i).2.1) (hsupp.trans hcover), Finset.mul_sum,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ⋃ i, disjointed u i) fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (by rw [iUnion_disjointed]; exact hcover h),
    integral_iUnion_fintype hmeas (disjoint_disjointed u)
      fun i ↦ (hf.integrable_of_hasCompactSupport hc).integrableOn]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RoughForm.setIntegral_measure_of_subset hφ (hmeas i) (hpiece i), ← integral_const_mul]
  refine setIntegral_congr_fun ((hmeas i).image_extChartAt (α i) (hpiece i)) ?_
  rintro _ ⟨x, hx, rfl⟩
  dsimp only
  rw [RoughForm.signedInChartAt_fun_smul, (extChartAt I (α i)).left_inv (hpiece i hx),
    mul_left_comm, signBasis_mul_signedInChartAt_eq_abs l hφo b (hpiece i hx), smul_eq_mul,
    mul_comm]

end Integral

end TauCeti
