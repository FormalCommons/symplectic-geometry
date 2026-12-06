/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.DifferentialForm.CoordFrameReading
public import SymplecticGeometry.Geometry.Manifold.Complex.ConjCoordForm
public import SymplecticGeometry.Topology.Algebra.Module.Alternating.AlmostComplexType
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.DifferentialForm.AlmostComplexType
public import SymplecticGeometry.Geometry.Manifold.DifferentialForm.PartialDiffeomorph
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# A `(0,1)`-form with prescribed readings on the coordinate frame of a chart

Let `M` be a complex manifold modelled on a finite-dimensional complex normed space `E`, `p` a
point of `M`, `φ = extChartAt 𝓘(ℝ, E) p` and `b` a complex basis of `E`, indexed by a finite type
`ι`. Given a smooth function `g : E → (ι → ℂ)` with compact support in `φ.target`, this file builds
a smooth complex `1`-form on `M` of type `(0,1)` whose readings on the vectors `b k` in the chart
at `p` (`TauCeti.RoughForm.coordFrameReading`) are the entries of `g`.

On `E` it is the flat form `Module.Basis.sumConjCoordForm b g`, that is `∑ k, g k dz̄ₖ`, defined
in `Topology/Algebra/Module/Alternating/AlmostComplexType.lean`. Its extension by zero along
the chart, restricted to its target as a partial diffeomorphism
(`TauCeti.extChartPartialDiffeomorph`), is the form `SymplecticGeometry.coordFrameForm b p g`
(`TauCeti.SmoothForm.extendByZeroAlong`). On the source of the chart it is
`∑ k, gₖ • SymplecticGeometry.conjCoordFormAt b p k`, with `gₖ` read through the chart, and off
the source it is zero; it has type `(0,1)` since each coordinate form `dz̄ₖ` of the holomorphic
chart has.

## Main definitions

* `SymplecticGeometry.coordFrameForm b p g hg hgc hgs`: the extension by zero to `M` along the
  chart at `p` of `∑ k, g k dz̄ₖ`, as a smooth form.

## Main results

* `SymplecticGeometry.coordFrameForm_apply_of_mem`,
  `SymplecticGeometry.coordFrameForm_apply_of_notMem`: its value on and off the chart source.
* `SymplecticGeometry.isOfType_coordFrameForm`: the form has type `(0,1)` for the complex
  structure of `M`.
* `SymplecticGeometry.hasCompactSupport_coordFrameForm`,
  `SymplecticGeometry.tsupport_coordFrameForm_subset`: it has compact support, inside the image of
  the support of `g` under the inverse chart.
* `SymplecticGeometry.coordFrameReading_coordFrameForm`: on the chart target, its readings on the
  vectors `b k` are the entries of `g`.
* `SymplecticGeometry.coordFrameForm_add`, `SymplecticGeometry.coordFrameForm_smul`: it is complex
  linear in `g`.

## References

* L. Hörmander, *An introduction to complex analysis in several variables*, 3rd ed.,
  North-Holland, 1990, §5.2.
-/

public section

noncomputable section

open Set TauCeti
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {ι : Type*} [Fintype ι]

/-! ### The form on the manifold -/

namespace SymplecticGeometry

attribute [local instance] TauCeti.ComplexManifold.isManifold_real

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] (b : Module.Basis ι ℂ E) (p : M) {g g' : E → ι → ℂ}

omit [T2Space M] in
/-- If `g` is supported in the target of the extended chart at `p`, then `b.sumConjCoordForm g` is
supported in the target of that chart restricted to the interior of its target. -/
theorem tsupport_sumConjCoordForm_subset_target
    (hgs : tsupport g ⊆ (extChartAt 𝓘(ℝ, E) p).target) :
    tsupport (b.sumConjCoordForm g) ⊆ (extChartPartialDiffeomorph 𝓘(ℝ, E) ∞ p).target :=
  (b.tsupport_sumConjCoordForm_subset g).trans
    (hgs.trans (extChartPartialDiffeomorph_target_of_boundaryless 𝓘(ℝ, E) ∞ p).ge)

/-- The smooth complex `1`-form on `M` that is `∑ k, g k dz̄ₖ` in the chart at `p` for the basis
`b`, and zero outside the chart: the extension by zero of `b.sumConjCoordForm g` along the extended
chart at `p`, for a smooth `g` with compact support in the chart target. -/
def coordFrameForm (g : E → ι → ℂ) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hgs : tsupport g ⊆ (extChartAt 𝓘(ℝ, E) p).target) : SmoothForm 𝓘(ℝ, E) M ℂ 1 :=
  SmoothForm.extendByZeroAlong (extChartPartialDiffeomorph 𝓘(ℝ, E) ∞ p) (b.sumConjCoordForm g)
    (b.contDiff_sumConjCoordForm g hg) (b.hasCompactSupport_sumConjCoordForm g hgc)
    (tsupport_sumConjCoordForm_subset_target b p hgs)

variable (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
  (hgs : tsupport g ⊆ (extChartAt 𝓘(ℝ, E) p).target)

/-- The definition of `coordFrameForm`. -/
theorem coordFrameForm_def :
    coordFrameForm b p g hg hgc hgs =
      SmoothForm.extendByZeroAlong (extChartPartialDiffeomorph 𝓘(ℝ, E) ∞ p)
        (b.sumConjCoordForm g) (b.contDiff_sumConjCoordForm g hg)
        (b.hasCompactSupport_sumConjCoordForm g hgc)
        (tsupport_sumConjCoordForm_subset_target b p hgs) :=
  (rfl)

/-- The underlying rough form of `coordFrameForm b p g` is the extension by zero of
`b.sumConjCoordForm g` along the restricted extended chart at `p`. -/
@[simp]
theorem coe_coordFrameForm :
    (coordFrameForm b p g hg hgc hgs).val =
      RoughForm.extendByZeroAlong (extChartPartialDiffeomorph 𝓘(ℝ, E) ∞ p)
        (b.sumConjCoordForm g) :=
  by rw [coordFrameForm_def, SmoothForm.coe_extendByZeroAlong]

/-- On the source of the chart at `p`, the form `coordFrameForm b p g` is `∑ k, gₖ • dz̄ₖ`, with
the coefficients `g` read at the image of the point under the extended chart. -/
theorem coordFrameForm_apply_of_mem {x : M} (hx : x ∈ (chartAt E p).source) :
    (coordFrameForm b p g hg hgc hgs).val x =
      ∑ k, g (extChartAt 𝓘(ℝ, E) p x) k • conjCoordFormAt b p k x := by
  rw [← extChartAt_source 𝓘(ℝ, E),
    ← extChartPartialDiffeomorph_source_of_boundaryless 𝓘(ℝ, E) ∞ p] at hx
  rw [coe_coordFrameForm, RoughForm.extendByZeroAlong_apply_of_mem _ hx,
    coe_extChartPartialDiffeomorph]
  ext v
  refine (mpullback_apply (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) _
    (b.sumConjCoordForm g : RoughForm 𝓘(ℝ, E) E ℂ 1) x v).trans ?_
  simp only [conjCoordFormAt_apply, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  exact b.sumConjCoordForm_apply g _ _

/-- Off the source of the chart at `p`, the form `coordFrameForm b p g` vanishes. -/
theorem coordFrameForm_apply_of_notMem {x : M} (hx : x ∉ (chartAt E p).source) :
    (coordFrameForm b p g hg hgc hgs).val x = 0 := by
  rw [← extChartAt_source 𝓘(ℝ, E),
    ← extChartPartialDiffeomorph_source_of_boundaryless 𝓘(ℝ, E) ∞ p] at hx
  rw [coe_coordFrameForm, RoughForm.extendByZeroAlong_apply_of_notMem _ hx]

/-- The form `coordFrameForm b p g` has type `(0,1)` for the complex structure of `M`. -/
theorem isOfType_coordFrameForm :
    (coordFrameForm b p g hg hgc hgs).IsOfType
      (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1 := by
  rw [SmoothForm.isOfType_iff_forall]
  refine ⟨rfl, fun x ↦ ?_⟩
  by_cases hx : x ∈ (chartAt E p).source
  · rw [coordFrameForm_apply_of_mem b p hg hgc hgs hx]
    exact ContinuousAlternatingMap.IsOfType.sum rfl fun k _ ↦
      (isOfType_conjCoordFormAt b p k hx).smul _
  · rw [coordFrameForm_apply_of_notMem b p hg hgc hgs hx]
    exact ContinuousAlternatingMap.isOfType_zero_iff.2 rfl

/-- The form `coordFrameForm b p g` is supported in the image of the support of `g` under the
inverse of the extended chart at `p`. -/
theorem tsupport_coordFrameForm_subset :
    tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) (coordFrameForm b p g hg hgc hgs).val ⊆
      (extChartAt 𝓘(ℝ, E) p).symm '' tsupport g := by
  rw [coe_coordFrameForm]
  refine (RoughForm.tsupport_extendByZeroAlong_subset _ (b.hasCompactSupport_sumConjCoordForm g hgc)
    (tsupport_sumConjCoordForm_subset_target b p hgs)).trans ?_
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨z, b.tsupport_sumConjCoordForm_subset g hz,
    (extChartPartialDiffeomorph_symm_apply 𝓘(ℝ, E) ∞ p z).symm⟩

/-- The form `coordFrameForm b p g` has compact support. -/
theorem hasCompactSupport_coordFrameForm :
    HasCompactSupport (β := E [⋀^Fin 1]→L[ℝ] ℂ) (coordFrameForm b p g hg hgc hgs).val := by
  rw [coe_coordFrameForm]
  exact RoughForm.isCompact_tsupport_extendByZeroAlong _
    (b.hasCompactSupport_sumConjCoordForm g hgc)
    (tsupport_sumConjCoordForm_subset_target b p hgs)

/-- On the target of the extended chart at `p`, the readings of `coordFrameForm b p g` on the
vectors of the basis `b` are the entries of `g`. -/
theorem coordFrameReading_coordFrameForm {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) p).target) :
    RoughForm.coordFrameReading b p (coordFrameForm b p g hg hgc hgs).val z = g z := by
  have hz' := (extChartPartialDiffeomorph_target_of_boundaryless 𝓘(ℝ, E) ∞ p).ge hz
  ext k
  rw [RoughForm.coordFrameReading_apply, ← mpullback_symm_eq_inChartAt _ p hz', coe_coordFrameForm,
    mpullback_symm_extendByZeroAlong _ _ (by simp) hz']
  exact b.sumConjCoordForm_apply_basis g z k

/-- The form `coordFrameForm b p g` is additive in `g`. -/
theorem coordFrameForm_add (hg' : ContDiff ℝ ∞ g') (hgc' : HasCompactSupport g')
    (hgs' : tsupport g' ⊆ (extChartAt 𝓘(ℝ, E) p).target) (hgg : ContDiff ℝ ∞ (g + g'))
    (hggc : HasCompactSupport (g + g'))
    (hggs : tsupport (g + g') ⊆ (extChartAt 𝓘(ℝ, E) p).target) :
    coordFrameForm b p (g + g') hgg hggc hggs =
      coordFrameForm b p g hg hgc hgs + coordFrameForm b p g' hg' hgc' hgs' := by
  refine Subtype.ext ?_
  rw [Submodule.coe_add, coe_coordFrameForm, coe_coordFrameForm, coe_coordFrameForm,
    b.sumConjCoordForm_add, RoughForm.extendByZeroAlong_add]

/-- The form `coordFrameForm b p g` commutes with multiplication of `g` by a complex constant. -/
theorem coordFrameForm_smul (c : ℂ) (hcg : ContDiff ℝ ∞ (c • g))
    (hcgc : HasCompactSupport (c • g)) (hcgs : tsupport (c • g) ⊆ (extChartAt 𝓘(ℝ, E) p).target) :
    coordFrameForm b p (c • g) hcg hcgc hcgs = c • coordFrameForm b p g hg hgc hgs := by
  refine Subtype.ext (funext fun x ↦ ?_)
  rw [SmoothForm.smul_toRoughForm, Pi.smul_apply]
  by_cases hx : x ∈ (chartAt E p).source
  · rw [coordFrameForm_apply_of_mem b p hcg hcgc hcgs hx,
      coordFrameForm_apply_of_mem b p hg hgc hgs hx, Finset.smul_sum]
    simp [smul_smul]
  · rw [coordFrameForm_apply_of_notMem b p hcg hcgc hcgs hx,
      coordFrameForm_apply_of_notMem b p hg hgc hgs hx, smul_zero]

end SymplecticGeometry

end
