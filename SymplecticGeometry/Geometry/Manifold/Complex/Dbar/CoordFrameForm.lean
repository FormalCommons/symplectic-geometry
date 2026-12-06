/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.DifferentialForm.CoordFrameReading
public import SymplecticGeometry.Topology.Algebra.Module.Alternating.AlmostComplexType
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.DifferentialForm.AlmostComplexType
public import SymplecticGeometry.Geometry.Manifold.DifferentialForm.PartialDiffeomorph
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
import SymplecticGeometry.Geometry.Manifold.Complex.TangentCoordinates
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# A `(0,1)`-form with prescribed readings on the coordinate frame of a chart

Let `M` be a complex manifold modelled on a finite-dimensional complex normed space `E`, `p` a
point of `M`, `φ = extChartAt 𝓘(ℝ, E) p` and `b` a complex basis of `E`, indexed by a finite type
`ι`. Given a smooth function `g : E → (ι → ℂ)` with compact support in `φ.target`, this file builds
a smooth complex `1`-form on `M` of type `(0,1)` whose readings on the vectors `b k` in the chart
at `p` (`TauCeti.RoughForm.coordFrameReading`) are the entries of `g`.

On `E` it is the flat form `Module.Basis.sumConjCoordForm b g`, the map
`z ↦ ∑ k, g z k • b.conjCoordForm k`, that is `∑ k, g k dz̄ₖ`. Its value at `z` on `b k` is `g z k`,
and it is conjugate linear, of type `(0,1)` for multiplication by `i`. Its extension by zero along
the chart, restricted to its target as a partial diffeomorphism
(`TauCeti.extChartPartialDiffeomorph`), is the form `SymplecticGeometry.coordFrameForm b p g`
(`TauCeti.SmoothForm.extendByZeroAlong`). The chart is holomorphic, so its differential carries
the complex structure of `M` to multiplication by `i`, and the extension stays of type `(0,1)`.

## Main definitions

* `Module.Basis.sumConjCoordForm b g`: the flat form `∑ k, g k dz̄ₖ` on `E`.
* `SymplecticGeometry.coordFrameForm b p g hg hgc hgs`: its extension by zero to `M` along the
  chart at `p`, as a smooth form.

## Main results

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

open Set Complex TauCeti
open scoped Manifold ContDiff ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {ι : Type*} [Fintype ι]

/-! ### The flat form on the model space -/

namespace Module.Basis

variable (b : Module.Basis ι ℂ E) (g : E → ι → ℂ)

/-- The flat `1`-form `∑ k, g k dz̄ₖ` on `E`: at `z`, the combination of the conjugate coordinate
forms `b.conjCoordForm k` with the coefficients `g z k`. -/
def sumConjCoordForm (z : E) : E [⋀^Fin 1]→L[ℝ] ℂ :=
  ∑ k, g z k • b.conjCoordForm k

/-- The definition of `Module.Basis.sumConjCoordForm`. -/
theorem sumConjCoordForm_def (z : E) :
    b.sumConjCoordForm g z = ∑ k, g z k • b.conjCoordForm k :=
  (rfl)

/-- The value of `b.sumConjCoordForm g` at `z` on `v` is `∑ k, g z k * conj (b.coord k (v 0))`. -/
theorem sumConjCoordForm_apply (z : E) (v : Fin 1 → E) :
    b.sumConjCoordForm g z v = ∑ k, g z k * conj (b.coord k (v 0)) := by
  simp [sumConjCoordForm_def]

/-- The value of `b.sumConjCoordForm g` at `z` on the basis vector `b k` is `g z k`. -/
@[simp]
theorem sumConjCoordForm_apply_basis (z : E) (k : ι) : b.sumConjCoordForm g z ![b k] = g z k := by
  classical
  rw [sumConjCoordForm_apply, Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [Module.Basis.coord_apply, Ne.symm hj]
  · simp

/-- At every point, `b.sumConjCoordForm g` has type `(0,1)` for multiplication by `i`. -/
theorem isOfType_sumConjCoordForm (z : E) :
    (b.sumConjCoordForm g z).IsOfType (I • ContinuousLinearMap.id ℝ E) 0 1 :=
  ContinuousAlternatingMap.IsOfType.sum rfl fun k _ ↦ (b.isOfType_conjCoordForm k).smul _

/-- The flat form `b.sumConjCoordForm g` is as smooth as `g`. -/
theorem contDiff_sumConjCoordForm {n : WithTop ℕ∞} (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (b.sumConjCoordForm g) := by
  rw [funext (b.sumConjCoordForm_def g)]
  exact ContDiff.sum fun k _ ↦ (contDiff_pi.1 hg k).smul_const _

/-- The flat form `b.sumConjCoordForm g` is supported in the support of `g`. -/
theorem tsupport_sumConjCoordForm_subset : tsupport (b.sumConjCoordForm g) ⊆ tsupport g :=
  closure_mono fun z hz h ↦ hz (by ext v; simp [sumConjCoordForm_apply, h])

/-- If `g` has compact support, so does `b.sumConjCoordForm g`. -/
theorem hasCompactSupport_sumConjCoordForm (hg : HasCompactSupport g) :
    HasCompactSupport (b.sumConjCoordForm g) :=
  hg.mono' ((subset_tsupport _).trans (b.tsupport_sumConjCoordForm_subset g))

/-- The flat form `b.sumConjCoordForm g` is additive in `g`. -/
theorem sumConjCoordForm_add (g' : E → ι → ℂ) :
    b.sumConjCoordForm (g + g') = b.sumConjCoordForm g + b.sumConjCoordForm g' := by
  ext z v
  simp [sumConjCoordForm_apply, add_mul, Finset.sum_add_distrib]

/-- The flat form `b.sumConjCoordForm g` is complex linear in `g`. -/
theorem sumConjCoordForm_smul (c : ℂ) :
    b.sumConjCoordForm (c • g) = c • b.sumConjCoordForm g := by
  ext z v
  simp [sumConjCoordForm_apply, Finset.mul_sum, mul_assoc]

end Module.Basis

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

/-- The underlying rough form of `coordFrameForm b p g` is the extension by zero of
`b.sumConjCoordForm g` along the restricted extended chart at `p`. -/
theorem coordFrameForm_val :
    (coordFrameForm b p g hg hgc hgs).val =
      RoughForm.extendByZeroAlong (extChartPartialDiffeomorph 𝓘(ℝ, E) ∞ p)
        (b.sumConjCoordForm g) :=
  SmoothForm.coe_extendByZeroAlong _ _ _ _ _

/-- The form `coordFrameForm b p g` has type `(0,1)` for the complex structure of `M`. -/
theorem isOfType_coordFrameForm :
    (coordFrameForm b p g hg hgc hgs).IsOfType
      (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1 := by
  rw [SmoothForm.isOfType_iff_forall]
  refine ⟨rfl, fun x ↦ ?_⟩
  set ψ := extChartPartialDiffeomorph 𝓘(ℝ, E) ∞ p
  rw [coordFrameForm_val]
  by_cases hx : x ∈ ψ.source
  · rw [RoughForm.extendByZeroAlong_apply_of_mem _ hx, coe_extChartPartialDiffeomorph,
      mpullback_apply_eq_compContinuousLinearMapCLM (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) _
        (b.sumConjCoordForm g : RoughForm 𝓘(ℝ, E) E ℂ 1) x]
    have hxc : x ∈ (chartAt E p).source := by
      rw [extChartPartialDiffeomorph_source, extChartAt_source] at hx
      exact hx.1
    -- `compContinuousLinearMapCLM f` applied to a form is its composite with `f`.
    exact (b.isOfType_sumConjCoordForm g _).compContinuousLinearMap fun w ↦
      (mfderiv_chart_toEndomorphism_ofComplexManifold
        (IsManifold.chart_mem_maximalAtlas (n := 1) p) hxc w).symm
  · rw [RoughForm.extendByZeroAlong_apply_of_notMem _ hx]
    exact ContinuousAlternatingMap.isOfType_zero_iff.2 rfl

/-- The form `coordFrameForm b p g` is supported in the image of the support of `g` under the
inverse of the extended chart at `p`. -/
theorem tsupport_coordFrameForm_subset :
    tsupport (α := E [⋀^Fin 1]→L[ℝ] ℂ) (coordFrameForm b p g hg hgc hgs).val ⊆
      (extChartAt 𝓘(ℝ, E) p).symm '' tsupport g := by
  rw [coordFrameForm_val]
  refine (RoughForm.tsupport_extendByZeroAlong_subset _ (b.hasCompactSupport_sumConjCoordForm g hgc)
    (tsupport_sumConjCoordForm_subset_target b p hgs)).trans ?_
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨z, b.tsupport_sumConjCoordForm_subset g hz,
    (extChartPartialDiffeomorph_symm_apply 𝓘(ℝ, E) ∞ p z).symm⟩

/-- The form `coordFrameForm b p g` has compact support. -/
theorem hasCompactSupport_coordFrameForm :
    HasCompactSupport (β := E [⋀^Fin 1]→L[ℝ] ℂ) (coordFrameForm b p g hg hgc hgs).val := by
  rw [coordFrameForm_val]
  exact RoughForm.isCompact_tsupport_extendByZeroAlong _
    (b.hasCompactSupport_sumConjCoordForm g hgc)
    (tsupport_sumConjCoordForm_subset_target b p hgs)

/-- On the target of the extended chart at `p`, the readings of `coordFrameForm b p g` on the
vectors of the basis `b` are the entries of `g`. -/
theorem coordFrameReading_coordFrameForm {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) p).target) :
    RoughForm.coordFrameReading b p (coordFrameForm b p g hg hgc hgs).val z = g z := by
  have hz' := (extChartPartialDiffeomorph_target_of_boundaryless 𝓘(ℝ, E) ∞ p).ge hz
  ext k
  rw [RoughForm.coordFrameReading_apply, ← mpullback_symm_eq_inChartAt _ p hz', coordFrameForm_val,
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
  rw [Submodule.coe_add, coordFrameForm_val, coordFrameForm_val, coordFrameForm_val,
    b.sumConjCoordForm_add, RoughForm.extendByZeroAlong_add]

/-- The form `coordFrameForm b p g` commutes with multiplication of `g` by a complex constant. -/
theorem coordFrameForm_smul (c : ℂ) (hcg : ContDiff ℝ ∞ (c • g))
    (hcgc : HasCompactSupport (c • g)) (hcgs : tsupport (c • g) ⊆ (extChartAt 𝓘(ℝ, E) p).target) :
    coordFrameForm b p (c • g) hcg hcgc hcgs = c • coordFrameForm b p g hg hgc hgs := by
  refine Subtype.ext (funext fun x ↦ ?_)
  rw [SmoothForm.smul_toRoughForm, coordFrameForm_val, coordFrameForm_val, b.sumConjCoordForm_smul,
    Pi.smul_apply]
  by_cases hx : x ∈ (extChartPartialDiffeomorph 𝓘(ℝ, E) ∞ p).source
  · rw [RoughForm.extendByZeroAlong_apply_of_mem _ hx,
      RoughForm.extendByZeroAlong_apply_of_mem _ hx]
    exact congrFun (mpullback_smul (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) _ c
      (b.sumConjCoordForm g : RoughForm 𝓘(ℝ, E) E ℂ 1)) x
  · rw [RoughForm.extendByZeroAlong_apply_of_notMem _ hx,
      RoughForm.extendByZeroAlong_apply_of_notMem _ hx, smul_zero]

end SymplecticGeometry

end
