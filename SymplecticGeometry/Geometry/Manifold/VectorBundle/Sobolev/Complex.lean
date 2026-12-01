/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Scalar
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Complex
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ContMDiffSection
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Sobolev.LowerOrder

/-!
# The complex structure on Sobolev sections of smooth sections

Let `A` be a finite bundle atlas of a complex vector bundle `V` over a complex curve `M`. Tau Ceti
gives the Sobolev space `TauCeti.SobolevSection A μ p k` of sections of `V` the fibrewise
multiplication by `i`, `TauCeti.SobolevSection.complexStructureL`, and sends a `Cᵏ` section `s`
of `V` to its Sobolev section `TauCeti.SobolevSection.ofContMDiffSection A μ p k s`. This file
shows that the two commute: multiplying the Sobolev section of `s` by `i` gives the Sobolev
section of the smooth section `Complex.I • s`. Regarding a Sobolev section of higher order as one
of order one (`TauCeti.SectionChartData.toOrderOne`) also commutes with multiplication by `i`.

## Main results

* `TauCeti.SobolevSection.complexStructureL_ofContMDiffSection`: multiplication by `i` on the
  Sobolev section of a `Cᵏ` section `s` gives the Sobolev section of `Complex.I • s`.
* `TauCeti.SobolevSection.isComplexLinearMap_toOrderOne`: lowering the order of a Sobolev section
  to one intertwines `TauCeti.SobolevSection.almostComplexStructure` at both orders.

## Proof

Both sides have, in every chart, the chart coordinates of `Complex.I • s` as chart data almost
everywhere, by Tau Ceti's `TauCeti.SobolevSection.chartValueL_complexStructureL_ae_coord` and
`TauCeti.SobolevSection.chartValueL_ofContMDiffSection_ae`. Lowering the order keeps the chart
data (`TauCeti.SectionChartData.chartValueL_toOrderOne`), so it commutes with multiplication by
`i` chart by chart.

## References

* [D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix C.1.
-/

public section

open Bundle MeasureTheory
open scoped Manifold ENNReal

namespace TauCeti

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℂ F V]

local instance instVectorBundleRealSobolevComplexSmooth : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

namespace SobolevSection

variable {A : FiniteBundleAtlas ℂ M F V}
  {μ : Measure ℂ} [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}
  [IsManifold 𝓘(ℝ, ℂ) k M] [ContMDiffVectorBundle k F V 𝓘(ℝ, ℂ)]

/-- Multiplication by `i` on the Sobolev section of a `Cᵏ` section `s` of a complex vector
bundle is the Sobolev section of the `Cᵏ` section `i • s`. -/
theorem complexStructureL_ofContMDiffSection (s : Cₛ^k⟮𝓘(ℝ, ℂ); F, V⟯) :
    complexStructureL A μ p k (ofContMDiffSection A μ p k s) =
      ofContMDiffSection A μ p k (Complex.I • s) := by
  refine SectionChartData.eq_of_chartValueL_ae_eq fun i ↦ ?_
  have h := chartValueL_ofContMDiffSection_ae A μ p k (Complex.I • s) i
  rw [ContMDiffSection.coe_smul_of_normedAlgebra, Pi.smul_def] at h
  exact (chartValueL_complexStructureL_ae_coord
    (chartValueL_ofContMDiffSection_ae A μ p k s i)).trans h.symm

omit [IsManifold 𝓘(ℝ, ℂ) k M] [ContMDiffVectorBundle k F V 𝓘(ℝ, ℂ)] in
/-- Regarding a Sobolev section of order `k + 1` as one of order one commutes with multiplication
by `i`. -/
theorem toOrderOne_complexStructureL (w : SobolevSection A μ p (k + 1)) :
    A.sectionChartData.toOrderOne μ p k (complexStructureL A μ p (k + 1) w) =
      complexStructureL A μ p 1 (A.sectionChartData.toOrderOne μ p k w) := by
  refine SectionChartData.eq_of_chartValueL_ae_eq fun i ↦ ?_
  filter_upwards [chartValueL_complexStructureL_ae w i,
    chartValueL_complexStructureL_ae (A.sectionChartData.toOrderOne μ p k w) i] with y h₁ h₂
  rw [SectionChartData.chartValueL_toOrderOne, h₁, h₂, SectionChartData.chartValueL_toOrderOne]

omit [IsManifold 𝓘(ℝ, ℂ) k M] [ContMDiffVectorBundle k F V 𝓘(ℝ, ℂ)] in
/-- Regarding a Sobolev section of order `k + 1` as one of order one is complex linear for the
complex structures of the Sobolev sections of orders `k + 1` and `1`. -/
theorem isComplexLinearMap_toOrderOne :
    IsComplexLinearMap (almostComplexStructure A μ p (k + 1)) (almostComplexStructure A μ p 1)
      (A.sectionChartData.toOrderOne μ p k :
        SobolevSection A μ p (k + 1) →ₗ[ℝ] SobolevSection A μ p 1) :=
  (isComplexLinearMap_iff_apply _ _ _).2 fun w ↦ by
    rw [ContinuousLinearMap.coe_coe, almostComplexStructure_apply, almostComplexStructure_apply,
      toOrderOne_complexStructureL]

end SobolevSection

end TauCeti

end
