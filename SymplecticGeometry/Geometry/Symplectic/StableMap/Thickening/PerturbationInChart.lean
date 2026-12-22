/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.FibreChart
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Datum

/-!
# The perturbation of a thickening datum read in a fibre chart

For a thickening datum `α` (`SymplecticGeometry.StableMap.Datum`) and a partial diffeomorphism
`σ` from `B × ℂ` to the smooth locus of the family of its chart, over the base, such as
`SymplecticGeometry.NodalCurveFamily.exists_fibreChart` gives, the perturbation `α.perturbation e`
of a vector `e` of the obstruction space is read in `σ` at `(q, y)` as a real linear map from `ℂ`
to `T_y M` (`SymplecticGeometry.NodalCurveFamily.relativeFormInChart`). Followed by the
trivialization of `TM` at a point `y₀`, this reading is smooth jointly in `q`, in `e` and in `y`
(`SymplecticGeometry.StableMap.Datum.contMDiffOn_continuousLinearMapAt_comp_relativeFormInChart`),
since the obstruction space is finite-dimensional and the perturbation is linear with smooth
values. A finite sum of such readings over a set of data is then smooth by Mathlib's
`contMDiffOn_finsetSum`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], proof of Theorem 9.2.10.
-/

public section

open Set
open scoped Manifold ContDiff

namespace SymplecticGeometry

namespace StableMap.Datum

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n : ℕ}

/-- **The perturbation of a datum read in a fibre chart is jointly smooth.** For a thickening datum
`α` and a partial diffeomorphism `σ` over the base of its chart, the perturbation of `e` read in
`σ` at `(q, y)`, followed by the trivialization of `TM` at `y₀`, is smooth jointly in `(q, e, y)`,
on the source of `σ` times the obstruction space times the chart source at `y₀`. -/
theorem contMDiffOn_continuousLinearMapAt_comp_relativeFormInChart (α : Datum I M g n)
    {σ : PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n α.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n α.r).prod 𝓘(ℝ, ℂ)) (α.chart.B × ℂ) α.chart.Y ∞}
    (hσ : ∀ q ∈ σ.source, α.chart.family.proj (α.chart.family.incl (σ q)) = q.1) (y₀ : M) :
    ContMDiffOn ((𝓘(ℝ, CurveChartModel g n α.r).prod 𝓘(ℝ, ℂ)).prod (𝓘(ℝ, α.E).prod I))
      𝓘(ℝ, ℂ →L[ℝ] F) ∞
      (fun p : (α.chart.B × ℂ) × α.E × M ↦
        (trivializationAt F (TangentSpace I) y₀).continuousLinearMapAt ℝ p.2.2 ∘L
          LinearMap.toContinuousLinearMap
            (α.chart.family.relativeFormInChart I M σ p.1 p.2.2 (α.perturbation p.2.1)))
      (σ.source ×ˢ univ ×ˢ (chartAt H y₀).source) :=
  NodalCurveFamily.contMDiffOn_continuousLinearMapAt_comp_relativeFormInChart_linearMap hσ
    (L := (α.chart.perturbationForms I M).subtype ∘ₗ α.perturbation)
    (fun e ↦ α.chart.perturbationForms_le_smoothRelativeForms (α.perturbation e).property) y₀

end StableMap.Datum

end SymplecticGeometry

end
