/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import SymplecticGeometry.Geometry.Manifold.IsManifold.InteriorBoundary
public import SymplecticGeometry.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import TauCeti.Geometry.Manifold.Boundary.OfHomeomorph
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.ProjKerAlong
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import SymplecticGeometry.Analysis.InnerProductSpace.PiL2
import SymplecticGeometry.LinearAlgebra.Dual.Finrank
import SymplecticGeometry.Topology.Algebra.Module.ContinuousLinearMap.HalfSpace
import SymplecticGeometry.Geometry.Manifold.ModelTransport.Homeomorph
import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
import TauCeti.Geometry.Manifold.Boundary.Charts
import TauCeti.Geometry.Manifold.ModelTransport.Homeomorph
import TauCeti.Topology.Algebra.Module.Equiv.Basic
import TauCeti.Topology.Constructions.Basic
import TauCeti.Topology.OpenPartialHomeomorph.Constructions
import TauCeti.Topology.Homeomorph.ULift

/-!
# The half-space cut out by a continuous linear functional as a model with corners

For a real normed space `E` and a nonzero continuous linear functional `f : StrongDual ℝ E`,
the closed half-space `{x : E | 0 ≤ f x}` is a model with corners on `E`,
`ContinuousLinearMap.halfSpaceModelWithCorners f hf`. Its map is the inclusion `Subtype.val`;
its inverse moves a point `x` with `f x < 0` along a fixed vector `v` with `f v = 1` until it
meets the hyperplane `f = 0`, and is the identity on the half-space.

The range of the model is the half-space, the interior of the range is the open half-space
`{x | 0 < f x}` and its frontier the hyperplane `{x | f x = 0}`. So a point of a space charted
on the half-space is an interior point exactly when its chart sends it to a point where `f` is
positive (`ContinuousLinearMap.isInteriorPoint_halfSpaceModelWithCorners_iff`).

When `E` is finite dimensional, the boundary of a space `M` charted on the half-space is charted on
the hyperplane `LinearMap.ker f`, one dimension lower
(`ContinuousLinearMap.halfSpaceBoundaryChartedSpace`; the dimension count is
`Module.Dual.finrank_ker_eq_of_ne_zero`). Its charts are the charts of `M` restricted to the
boundary and followed by Tau Ceti's projection `ContinuousLinearMap.projKerAlong` onto `ker f`
along a vector on which `f` is `1`; on the boundary this projection is the identity. A point is on
the boundary exactly when `f` vanishes at its image under any chart whose source contains it
(`ContinuousLinearMap.mem_boundary_halfSpaceModelWithCorners_iff_of_mem_source`, adapting Tau
Ceti's `TauCeti.mem_boundary_modelWithCornersHalfSpace_iff`). This is Tau
Ceti's general construction `ModelWithCorners.boundaryChartedSpaceOfHomeomorph`, applied as Tau
Ceti's `TauCeti.halfSpaceBoundaryChartedSpace` applies it to `TauCeti.modelWithCornersHalfSpace`;
the structure and its chart lemmas adapt that definition and its lemmas
`TauCeti.halfSpaceBoundaryChartedSpace_atlas` and `TauCeti.halfSpaceBoundaryChartedSpace_chartAt_*`.
The inclusion of the hyperplane `ker f` into the half-space is
`ContinuousLinearMap.kerToHalfSpace`, and the projection `projKerAlong` is a left inverse of it
(`ContinuousLinearMap.leftInverse_projKerAlong_kerToHalfSpace`).

A chart `e` of a space `M` with values in `F × {x | 0 ≤ f x}` restricts to a chart
`OpenPartialHomeomorph.kerChart` of a set `s ⊆ M` with values in `F × ker f`, when the points of
`s` in the source of `e` are those whose second coordinate lies on the hyperplane `f = 0`. It
reads a point through `e` and projects the second coordinate onto `ker f` along a vector on which
`f` does not vanish. The construction and its lemmas `OpenPartialHomeomorph.kerChart_source`,
`OpenPartialHomeomorph.kerChart_target`, `OpenPartialHomeomorph.kerChart_apply` and
`OpenPartialHomeomorph.coe_kerChart_symm_apply` adapt Tau Ceti's
`OpenPartialHomeomorph.hyperplaneChart` and its lemmas, made for
`EuclideanHalfSpace (n + 1) × F`, to the half-space of a functional: both are Tau Ceti's
`OpenPartialHomeomorph.subtypeCoord`, here with `ContinuousLinearMap.kerToHalfSpace` and
`ContinuousLinearMap.projKerAlong` in place of the boundary parametrization and projection.

The construction follows Tau Ceti's `TauCeti.modelWithCornersHalfSpace`, the half-space of
`E × ℝ` cut out by the last coordinate, which is the case `f = ContinuousLinearMap.snd`; the
lemmas on its range, the interior and the frontier of the range adapt
`TauCeti.range_modelWithCornersHalfSpace`, `TauCeti.interior_range_modelWithCornersHalfSpace`
and `TauCeti.frontier_range_modelWithCornersHalfSpace`.

Mathlib's `EuclideanHalfSpace m` is, up to `ULift`, the half-space of the first coordinate
`SymplecticGeometry.euclideanHalfSpaceFunctional m` on `ULift (EuclideanSpace ℝ (Fin m))`, through
the homeomorphism `SymplecticGeometry.euclideanHalfSpaceHomeomorph m`.
Reading the charts of an `m`-manifold with boundary in that half-space gives
`SymplecticGeometry.chartedSpaceHalfSpace m M`. Used as a local instance, it lets lemmas stated
for spaces charted on `{x : E | 0 ≤ f x}`, such as Tau Ceti's local homology lemmas, apply to
`M` as they are; the `ULift` lets the model live in the universe of `M`, which those lemmas
ask for. The transport adapts the one inside the proof of Tau Ceti's
`TauCeti.isZero_localHomology_of_isCompact_euclideanHalfSpace`, which is made in universe `0`.

A model of every dimension `n`, `0` included, is
`SymplecticGeometry.modelWithCornersHalfSpaceOrSelf n` on
`SymplecticGeometry.HalfSpaceOrSelf n`, the set where
`SymplecticGeometry.halfSpaceFunctionalOrZero n` is nonnegative. For `n ≥ 1` that functional is
`euclideanHalfSpaceFunctional n` and the model is `halfSpaceModelWithCorners`; for `n = 0` there
is no nonzero functional, so the functional is `0` and the model is the identity of the whole
one-point space. A point is sent into the interior of the range of the model exactly when `n = 0`
or the functional is positive at it
(`SymplecticGeometry.modelWithCornersHalfSpaceOrSelf_mem_interior_range_iff`), and the model of
dimension `0` is boundaryless (an instance of `ModelWithCorners.Boundaryless`); and `ℝⁿ` embeds
openly into that interior (`SymplecticGeometry.exists_isOpenEmbedding_halfSpaceOrSelf`), onto a
ball for `n ≥ 1` (`OpenPartialHomeomorph.univBall`). So a chart with values in `ℝⁿ × G`, or in
`EuclideanHalfSpace n × G` for `n ≥ 1`, gives one in `HalfSpaceOrSelf n × G` with the same source
and second factor
(`SymplecticGeometry.exists_openPartialHomeomorph_halfSpaceOrSelf_prod_of_euclideanSpace` and
`SymplecticGeometry.exists_openPartialHomeomorph_halfSpaceOrSelf_prod_of_euclideanHalfSpace`).
For a set `B` that the first chart misses and that the second reads as the hyperplane `x₀ = 0`,
the new chart reads `B` as the points whose first factor the model does not send into the
interior of its range (`SymplecticGeometry.exists_openPartialHomeomorph_halfSpaceOrSelf_prod`).

In the other direction, when `E` has dimension `n + 1`, a space `M` charted on
`{x : E | 0 ≤ f x}` is charted on `EuclideanHalfSpace (n + 1)` by
`ContinuousLinearMap.euclideanHalfSpaceChartedSpace hf hn M`, meant as a local instance too. Its
charts are those of `M` followed by the homeomorphism
`ContinuousLinearMap.halfSpaceEuclideanHomeomorph hf hn`, the restriction of a linear isomorphism
`E ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1))` that carries `f` to the first coordinate, which the
library's `ContinuousLinearMap.exists_continuousLinearEquiv_euclideanSpace_apply_zero` gives.
For it, the boundary and the interior of `M` for the model `𝓡∂ (n + 1)` are those for
`f.halfSpaceModelWithCorners hf` (`ContinuousLinearMap.boundary_euclideanHalfSpaceChartedSpace`,
`ContinuousLinearMap.interior_euclideanHalfSpaceChartedSpace` and
`ContinuousLinearMap.interiorOpens_euclideanHalfSpaceChartedSpace`), by Tau Ceti's
`TauCeti.ModelWithCorners.mem_boundary_euclideanHalfSpace_iff`.

For a real normed space `F`, the product `F × {x | 0 ≤ f x}` is the half-space of the functional
`f ∘L snd` on `F × E` (`ContinuousLinearMap.prodHalfSpaceHomeomorph`), which is nonzero with `f`
(`ContinuousLinearMap.comp_snd_ne_zero`). Following the product charts of `F × M` with this
homeomorphism charts `F × M` on that half-space
(`ContinuousLinearMap.prodHalfSpaceChartedSpace F f M`, a local instance too); for it the boundary
of `F × M` is `univ ×ˢ ∂M` (`ContinuousLinearMap.boundary_prodHalfSpaceChartedSpace`). This
adapts Tau Ceti's `TauCeti.prodHalfSpaceChartedSpace` and
`TauCeti.boundary_prodHalfSpaceChartedSpace`, made for the models `ℝᵖ` and `EuclideanHalfSpace`,
to the half-space of a functional.

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], Chapter 1
-/

public section

open Set

universe w

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : StrongDual ℝ E)

/-- A vector on which the nonzero functional `f` is `1`. -/
private theorem exists_apply_eq_one (hf : f ≠ 0) : ∃ v : E, f v = 1 :=
  LinearMap.surjective_iff_ne_zero.mpr (fun h => hf (coe_injective (by simpa using h))) 1

/-- The closed half-space `{x : E | 0 ≤ f x}` cut out by a nonzero continuous linear
functional `f`, as a model with corners on `E`. Its map is the inclusion of the half-space. -/
noncomputable def halfSpaceModelWithCorners (hf : f ≠ 0) :
    ModelWithCorners ℝ E {x : E | 0 ≤ f x} := by
  have hs : ∃ v, f v = 1 := exists_apply_eq_one f hf
  let v := hs.choose
  have hv : f v = 1 := hs.choose_spec
  have hr : ∀ x : E, 0 ≤ f (x + max 0 (-f x) • v) := fun x => by
    simp only [map_add, map_smul, hv, smul_eq_mul, mul_one]
    linarith [le_max_right 0 (-f x)]
  let φ : PartialEquiv {x : E | 0 ≤ f x} E := {
    toFun := Subtype.val
    invFun := fun x => ⟨x + max 0 (-f x) • v, hr x⟩
    source := univ
    target := {x | 0 ≤ f x}
    map_source' := fun x _ => x.property
    map_target' := fun _ _ => mem_univ _
    left_inv' := fun x _ => Subtype.ext <| by
      have hx : 0 ≤ f x := x.property
      simp [max_eq_left (neg_nonpos.mpr hx)]
    right_inv' := fun x (hx : 0 ≤ f x) => by
      simp [max_eq_left (neg_nonpos.mpr hx)] }
  apply ModelWithCorners.ofConvexRange φ rfl (convex_halfSpace_ge f.isLinear 0)
    continuous_subtypeVal
    ((continuous_id.add
      ((continuous_const.max f.continuous.neg).smul continuous_const)).subtype_mk _)
  exact ⟨v, mem_interior_iff_mem_nhds.mpr <| Filter.mem_of_superset
    ((isOpen_lt continuous_const f.continuous).mem_nhds (by simp [hv])) fun _ h => le_of_lt h⟩

variable (hf : f ≠ 0)

/-- The half-space model is the inclusion of the half-space. -/
@[simp] theorem coe_halfSpaceModelWithCorners :
    ⇑(f.halfSpaceModelWithCorners hf) = Subtype.val := (rfl)

/-- On the half-space, the inverse of the half-space model is the identity. -/
theorem halfSpaceModelWithCorners_symm_apply {x : E} (hx : 0 ≤ f x) :
    (f.halfSpaceModelWithCorners hf).symm x = ⟨x, hx⟩ := by
  rw [← (f.halfSpaceModelWithCorners hf).left_inv ⟨x, hx⟩, coe_halfSpaceModelWithCorners]

/-- The range of the half-space model is the half-space. -/
theorem range_halfSpaceModelWithCorners :
    range (f.halfSpaceModelWithCorners hf) = {x : E | 0 ≤ f x} := by
  rw [coe_halfSpaceModelWithCorners, Subtype.range_val]

/-- The interior of the range of the half-space model is the open half-space. -/
theorem interior_range_halfSpaceModelWithCorners :
    interior (range (f.halfSpaceModelWithCorners hf)) = {x : E | 0 < f x} := by
  rw [range_halfSpaceModelWithCorners, f.interior_setOfPred_nonneg hf]

/-- The frontier of the range of the half-space model is the hyperplane `{x | f x = 0}`. -/
theorem frontier_range_halfSpaceModelWithCorners :
    frontier (range (f.halfSpaceModelWithCorners hf)) = {x : E | f x = 0} := by
  rw [range_halfSpaceModelWithCorners, f.frontier_setOfPred_nonneg hf]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace {x : E | 0 ≤ f x} M]

/-- A point of a space charted on the half-space `{x | 0 ≤ f x}` is an interior point exactly
when `f` is positive at its image under its chart. -/
theorem isInteriorPoint_halfSpaceModelWithCorners_iff {x : M} :
    (f.halfSpaceModelWithCorners hf).IsInteriorPoint x ↔
      0 < f (chartAt {x : E | 0 ≤ f x} x x) := by
  rw [ModelWithCorners.IsInteriorPoint, interior_range_halfSpaceModelWithCorners, extChartAt_coe]
  simp

/-- A point of a space charted on the half-space `{x | 0 ≤ f x}` lies in its interior exactly
when `f` is positive at its image under its chart. -/
theorem mem_interior_halfSpaceModelWithCorners_iff {x : M} :
    x ∈ (f.halfSpaceModelWithCorners hf).interior M ↔ 0 < f (chartAt {x : E | 0 ≤ f x} x x) :=
  f.isInteriorPoint_halfSpaceModelWithCorners_iff hf

/-- A point of a space charted on the half-space `{x | 0 ≤ f x}` is a boundary point exactly
when `f` vanishes at its image under its chart. -/
theorem isBoundaryPoint_halfSpaceModelWithCorners_iff {x : M} :
    (f.halfSpaceModelWithCorners hf).IsBoundaryPoint x ↔
      f (chartAt {x : E | 0 ≤ f x} x x) = 0 := by
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_halfSpaceModelWithCorners,
    extChartAt_coe]
  simp

/-- A point of a space charted on the half-space `{x | 0 ≤ f x}` lies in its boundary exactly
when `f` vanishes at its image under its chart. -/
theorem mem_boundary_halfSpaceModelWithCorners_iff {x : M} :
    x ∈ (f.halfSpaceModelWithCorners hf).boundary M ↔ f (chartAt {x : E | 0 ≤ f x} x x) = 0 :=
  f.isBoundaryPoint_halfSpaceModelWithCorners_iff hf

/-- A point of the half-space `{x | 0 ≤ f x}` is sent by the half-space model to the frontier of
its range exactly when `f` vanishes at it. -/
theorem halfSpaceModelWithCorners_mem_frontier_range_iff (x : {x : E | 0 ≤ f x}) :
    f.halfSpaceModelWithCorners hf x ∈ frontier (range (f.halfSpaceModelWithCorners hf)) ↔
      f x = 0 := by
  rw [frontier_range_halfSpaceModelWithCorners, coe_halfSpaceModelWithCorners, mem_ofPred_eq]

/-- When `E` is finite dimensional, a point of a space charted on the half-space `{x | 0 ≤ f x}`
lies in its boundary exactly when `f` vanishes at its image under any chart `e` whose source
contains it. -/
theorem mem_boundary_halfSpaceModelWithCorners_iff_of_mem_source [FiniteDimensional ℝ E]
    {e : OpenPartialHomeomorph M {x : E | 0 ≤ f x}} {x : M} (hx : x ∈ e.source) :
    x ∈ (f.halfSpaceModelWithCorners hf).boundary M ↔ f (e x) = 0 :=
  (ModelWithCorners.mem_boundary_iff_mem_frontier_range_of_finiteDimensional hx).trans
    (f.halfSpaceModelWithCorners_mem_frontier_range_iff hf _)

section Ker

variable {f}

/-- The inclusion of the hyperplane `ker f` into the half-space `{x | 0 ≤ f x}`. -/
def kerToHalfSpace (x : LinearMap.ker (f : E →ₗ[ℝ] ℝ)) : {x : E | 0 ≤ f x} :=
  ⟨x, (LinearMap.mem_ker.1 x.property).ge⟩

@[simp]
theorem coe_kerToHalfSpace (x : LinearMap.ker (f : E →ₗ[ℝ] ℝ)) :
    (kerToHalfSpace x : E) = x := (rfl)

@[fun_prop]
theorem continuous_kerToHalfSpace :
    Continuous (kerToHalfSpace : LinearMap.ker (f : E →ₗ[ℝ] ℝ) → {x : E | 0 ≤ f x}) :=
  continuous_subtypeVal.subtype_mk _

/-- The projection `projKerAlong` onto `ker f` along a vector `v` with `f v ≠ 0`, restricted to
the half-space, is a left inverse of the inclusion of `ker f` into the half-space. -/
theorem leftInverse_projKerAlong_kerToHalfSpace {v : E} (hv : f v ≠ 0) :
    Function.LeftInverse (fun x : {x : E | 0 ≤ f x} ↦ f.projKerAlong v hv x) kerToHalfSpace :=
  fun x ↦ by simp only [coe_kerToHalfSpace, projKerAlong_apply_idem]

/-- A point of the half-space at which `f` vanishes is the inclusion of its projection onto
`ker f` along a vector `v` with `f v ≠ 0`. -/
theorem kerToHalfSpace_projKerAlong {v : E} (hv : f v ≠ 0) {x : {x : E | 0 ≤ f x}}
    (hx : f x = 0) : kerToHalfSpace (f.projKerAlong v hv x) = x :=
  Subtype.ext <| by
    rw [coe_kerToHalfSpace, coe_projKerAlong_apply, hx, zero_div, zero_smul, sub_zero]

end Ker

section Boundary

variable (E) in
/-- The points of the half-space that the half-space model sends to the frontier of its range are
the points of the hyperplane `ker f`. -/
private noncomputable def frontierHomeomorph :
    {x : {x : E | 0 ≤ f x} //
      f.halfSpaceModelWithCorners hf x ∈ frontier (range (f.halfSpaceModelWithCorners hf))} ≃ₜ
      LinearMap.ker (f : E →ₗ[ℝ] ℝ) where
  toFun x := ⟨x.val.val, (f.halfSpaceModelWithCorners_mem_frontier_range_iff hf _).1 x.property⟩
  invFun y := ⟨kerToHalfSpace y,
    (f.halfSpaceModelWithCorners_mem_frontier_range_iff hf _).2 (LinearMap.mem_ker.1 y.property)⟩
  left_inv _ := Subtype.ext <| Subtype.ext <| coe_kerToHalfSpace _
  right_inv y := Subtype.ext <| coe_kerToHalfSpace y
  continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := continuous_kerToHalfSpace.subtype_mk _

/-- The identification of the frontier points of the half-space with `ker f` keeps each point. -/
private theorem coe_frontierHomeomorph_apply
    (x : {x : {x : E | 0 ≤ f x} //
      f.halfSpaceModelWithCorners hf x ∈ frontier (range (f.halfSpaceModelWithCorners hf))}) :
    (frontierHomeomorph E f hf x : E) = x.val.val := (rfl)

/-- The projection onto `ker f` along a vector `v` with `f v ≠ 0` extends the identification of
the frontier points of the half-space with `ker f`. -/
private theorem projKerAlong_eq_frontierHomeomorph {v : E} (hv : f v ≠ 0)
    (x : {x : {x : E | 0 ≤ f x} //
      f.halfSpaceModelWithCorners hf x ∈ frontier (range (f.halfSpaceModelWithCorners hf))}) :
    f.projKerAlong v hv x.val.val = frontierHomeomorph E f hf x := by
  rw [← coe_frontierHomeomorph_apply f hf x, f.projKerAlong_apply_idem v hv]

/-- The inverse of the identification of the frontier points of the half-space with `ker f`,
as a point of the half-space, is the inverse of the half-space model. -/
private theorem coe_frontierHomeomorph_symm (y : LinearMap.ker (f : E →ₗ[ℝ] ℝ)) :
    ((frontierHomeomorph E f hf).symm y : {x : E | 0 ≤ f x}) =
      (f.halfSpaceModelWithCorners hf).symm (y : E) :=
  (f.halfSpaceModelWithCorners_symm_apply hf (LinearMap.mem_ker.1 y.property).ge).symm

variable [FiniteDimensional ℝ E] (M)

/-- The charted-space structure on the boundary of a space `M` charted on the half-space
`{x | 0 ≤ f x}`, with `E` finite dimensional, modelled on the hyperplane `ker f`. Its charts are
the charts of `M` restricted to the boundary and followed by the projection
`ContinuousLinearMap.projKerAlong` of `E` onto `ker f` along a vector on which `f` is `1`. The
implementation is opaque; use the characteristic lemmas below to reason about its charts. -/
@[irreducible, instance] noncomputable def halfSpaceBoundaryChartedSpace :
    ChartedSpace (LinearMap.ker (f : E →ₗ[ℝ] ℝ)) ((f.halfSpaceModelWithCorners hf).boundary M) :=
  (f.halfSpaceModelWithCorners hf).boundaryChartedSpaceOfHomeomorph M (frontierHomeomorph E f hf)
    (fun x => f.projKerAlong (exists_apply_eq_one f hf).choose
      (by simp [(exists_apply_eq_one f hf).choose_spec]) x.val)
    (f.projKerAlong_eq_frontierHomeomorph hf _)

/-- The atlas of the boundary is the range of its preferred charts. -/
theorem halfSpaceBoundaryChartedSpace_atlas :
    atlas (LinearMap.ker (f : E →ₗ[ℝ] ℝ)) ((f.halfSpaceModelWithCorners hf).boundary M) =
      range fun p : (f.halfSpaceModelWithCorners hf).boundary M =>
        chartAt (LinearMap.ker (f : E →ₗ[ℝ] ℝ)) p := by
  unfold halfSpaceBoundaryChartedSpace
  exact ModelWithCorners.boundaryChartedSpaceOfHomeomorph_atlas _ _ _ _ _

variable {M}

/-- The source of the preferred boundary chart at `p` is the part of the boundary that the
preferred chart of `M` at `p` sees. -/
theorem halfSpaceBoundaryChartedSpace_chartAt_source
    (p : (f.halfSpaceModelWithCorners hf).boundary M) :
    (chartAt (LinearMap.ker (f : E →ₗ[ℝ] ℝ)) p).source =
      Subtype.val ⁻¹' (chartAt {x : E | 0 ≤ f x} (p : M)).source := by
  unfold halfSpaceBoundaryChartedSpace
  exact ModelWithCorners.boundaryChartedSpaceOfHomeomorph_chartAt_source p

/-- The target of the preferred boundary chart at `p` is the part of the hyperplane `ker f` that
lies in the target of the preferred chart of `M` at `p`. -/
theorem halfSpaceBoundaryChartedSpace_chartAt_target
    (p : (f.halfSpaceModelWithCorners hf).boundary M) :
    (chartAt (LinearMap.ker (f : E →ₗ[ℝ] ℝ)) p).target =
      {y : LinearMap.ker (f : E →ₗ[ℝ] ℝ) | (f.halfSpaceModelWithCorners hf).symm (y : E) ∈
        (chartAt {x : E | 0 ≤ f x} (p : M)).target} := by
  unfold halfSpaceBoundaryChartedSpace
  simp_rw [ModelWithCorners.boundaryChartedSpaceOfHomeomorph_chartAt_target,
    coe_frontierHomeomorph_symm]

/-- The preferred boundary chart at `p` reads a boundary point `q` in its source at the point of
`ker f` that the preferred chart of `M` at `p` gives it. -/
theorem coe_halfSpaceBoundaryChartedSpace_chartAt_apply
    (p : (f.halfSpaceModelWithCorners hf).boundary M)
    {q : (f.halfSpaceModelWithCorners hf).boundary M}
    (hq : (q : M) ∈ (chartAt {x : E | 0 ≤ f x} (p : M)).source) :
    (chartAt (LinearMap.ker (f : E →ₗ[ℝ] ℝ)) p q : E) = chartAt {x : E | 0 ≤ f x} (p : M) q := by
  unfold halfSpaceBoundaryChartedSpace
  rw [ModelWithCorners.boundaryChartedSpaceOfHomeomorph_chartAt_apply]
  exact congrArg Subtype.val (f.projKerAlong_eq_frontierHomeomorph hf _ ⟨_,
    (f.halfSpaceModelWithCorners_mem_frontier_range_iff hf _).2
      ((f.mem_boundary_halfSpaceModelWithCorners_iff_of_mem_source hf hq).1 q.property)⟩)

/-- On its target, the inverse of the preferred boundary chart at `p` is the inverse of the
preferred chart of `M` at `p`. -/
theorem coe_halfSpaceBoundaryChartedSpace_chartAt_symm_apply
    (p : (f.halfSpaceModelWithCorners hf).boundary M) {y : LinearMap.ker (f : E →ₗ[ℝ] ℝ)}
    (hy : (f.halfSpaceModelWithCorners hf).symm (y : E) ∈
      (chartAt {x : E | 0 ≤ f x} (p : M)).target) :
    ((chartAt (LinearMap.ker (f : E →ₗ[ℝ] ℝ)) p).symm y : M) =
      (chartAt {x : E | 0 ≤ f x} (p : M)).symm ((f.halfSpaceModelWithCorners hf).symm y) := by
  unfold halfSpaceBoundaryChartedSpace
  rw [← coe_frontierHomeomorph_symm f hf] at hy ⊢
  exact ModelWithCorners.coe_boundaryChartedSpaceOfHomeomorph_chartAt_symm_apply p hy

/-- The half-space `{x | 0 ≤ f x}`, charted by itself: its boundary is charted on `ker f` by the
inclusion, each boundary point being read as itself. -/
example (p q : (f.halfSpaceModelWithCorners hf).boundary {x : E | 0 ≤ f x}) :
    (chartAt (LinearMap.ker (f : E →ₗ[ℝ] ℝ)) p q : E) = q := by
  rw [coe_halfSpaceBoundaryChartedSpace_chartAt_apply f hf p (by simp)]
  simp

end Boundary

end ContinuousLinearMap

/-! ### Restricting a chart to the points it sends to the hyperplane -/

namespace OpenPartialHomeomorph

open ContinuousLinearMap (kerToHalfSpace)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : StrongDual ℝ E}
  {M : Type*} [TopologicalSpace M] {F : Type*} [TopologicalSpace F]
  {e : OpenPartialHomeomorph M (F × {x : E | 0 ≤ f x})} {s : Set M}

/-- Points of the target of `e` on the hyperplane `F × ker f` come from `s`. -/
private theorem symm_prodMap_kerToHalfSpace_mem (he : ∀ w ∈ e.source, w ∈ s ↔ f (e w).2 = 0)
    {z : F × LinearMap.ker (f : E →ₗ[ℝ] ℝ)} (hz : Prod.map id kerToHalfSpace z ∈ e.target) :
    e.symm (Prod.map id kerToHalfSpace z) ∈ s :=
  (he _ (e.map_target hz)).2 <| by
    rw [e.right_inv hz, Prod.map_snd, ContinuousLinearMap.coe_kerToHalfSpace]
    exact LinearMap.mem_ker.1 z.2.property

/-- Points of `s` in the source of `e` are not moved by the projection onto `F × ker f`. -/
private theorem prodMap_kerToHalfSpace_projKerAlong (he : ∀ w ∈ e.source, w ∈ s ↔ f (e w).2 = 0)
    {v : E} (hv : f v ≠ 0) {w : M} (hw : w ∈ e.source) (hws : w ∈ s) :
    Prod.map id kerToHalfSpace
      (Prod.map id (fun y : {x : E | 0 ≤ f x} ↦ f.projKerAlong v hv y) (e w)) = e w :=
  Prod.ext rfl (ContinuousLinearMap.kerToHalfSpace_projKerAlong hv ((he w hw).1 hws))

variable (e) in
/-- **A chart to a half-space, restricted to the hyperplane.** A chart `e` with values in
`F × {x | 0 ≤ f x}` restricts to a chart of a set `s` with values in `F × ker f` when, on the
source of `e`, a point lies in `s` exactly when `f` vanishes at its second coordinate: read a point
of `s` through `e` and project its second coordinate to `ker f` along a vector `v` with
`f v ≠ 0`, which does not move it. The point `x` only witnesses that `s` is nonempty. -/
noncomputable def kerChart (he : ∀ w ∈ e.source, w ∈ s ↔ f (e w).2 = 0) (x : s) (v : E)
    (hv : f v ≠ 0) : OpenPartialHomeomorph s (F × LinearMap.ker (f : E →ₗ[ℝ] ℝ)) :=
  e.subtypeCoord s ⟨x⟩ (Prod.map id kerToHalfSpace)
    (Prod.map id fun y : {x : E | 0 ≤ f x} ↦ f.projKerAlong v hv y)
    (symm_prodMap_kerToHalfSpace_mem he) (prodMap_kerToHalfSpace_projKerAlong he hv)
    ((Function.LeftInverse.prodMap (fun _ ↦ rfl)
      (ContinuousLinearMap.leftInverse_projKerAlong_kerToHalfSpace hv)).leftInvOn _)
    (continuous_id.prodMap ContinuousLinearMap.continuous_kerToHalfSpace)
    (continuous_id.prodMap (by fun_prop)).continuousOn

variable (he : ∀ w ∈ e.source, w ∈ s ↔ f (e w).2 = 0) (x : s) (v : E) (hv : f v ≠ 0)

/-- The source of `e.kerChart` is the part of `s` in the source of `e`. -/
@[simp]
theorem kerChart_source : (e.kerChart he x v hv).source = Subtype.val ⁻¹' e.source := by
  unfold kerChart
  exact subtypeCoord_source ..

/-- The target of `e.kerChart` is the part of `F × ker f` in the target of `e`. -/
@[simp]
theorem kerChart_target :
    (e.kerChart he x v hv).target = Prod.map id kerToHalfSpace ⁻¹' e.target := by
  unfold kerChart
  exact subtypeCoord_target ..

/-- `e.kerChart` reads a point through `e` and projects its second coordinate to `ker f`
along `v`. -/
@[simp]
theorem kerChart_apply (w : s) :
    e.kerChart he x v hv w =
      Prod.map id (fun y : {x : E | 0 ≤ f x} ↦ f.projKerAlong v hv y) (e w) := by
  unfold kerChart
  exact subtypeCoord_apply ..

/-- On its source, `e.kerChart` followed by the inclusion of `F × ker f` into
`F × {x | 0 ≤ f x}` is `e`. -/
theorem prodMap_kerToHalfSpace_kerChart_apply {w : s} (hw : (w : M) ∈ e.source) :
    Prod.map id kerToHalfSpace (e.kerChart he x v hv w) = e w := by
  rw [kerChart_apply]
  exact prodMap_kerToHalfSpace_projKerAlong he hv hw w.property

/-- On its target, the inverse of `e.kerChart` is the inverse of `e` on the included point. -/
theorem coe_kerChart_symm_apply {z : F × LinearMap.ker (f : E →ₗ[ℝ] ℝ)}
    (hz : Prod.map id kerToHalfSpace z ∈ e.target) :
    ((e.kerChart he x v hv).symm z : M) = e.symm (Prod.map id kerToHalfSpace z) := by
  unfold kerChart
  exact coe_subtypeCoord_symm_apply _ _ _ _ _ (symm_prodMap_kerToHalfSpace_mem he)
    (prodMap_kerToHalfSpace_projKerAlong he hv) _ _ _ hz

end OpenPartialHomeomorph

namespace SymplecticGeometry

/-! ### The first coordinate functional -/

section Functional

variable (m : ℕ) [NeZero m]

/-- The first coordinate `x ↦ x 0` on `ULift (EuclideanSpace ℝ (Fin m))`, a continuous linear
functional whose half-space `{x | 0 ≤ x 0}` is Mathlib's `EuclideanHalfSpace m`, up to
`ULift`. -/
noncomputable def euclideanHalfSpaceFunctional :
    StrongDual ℝ (ULift.{w} (EuclideanSpace ℝ (Fin m))) :=
  (EuclideanSpace.proj (0 : Fin m)).comp
    (ContinuousLinearEquiv.ulift (R₁ := ℝ) (M₁ := EuclideanSpace ℝ (Fin m))).toContinuousLinearMap

variable {m} in
@[simp]
lemma euclideanHalfSpaceFunctional_apply (x : ULift.{w} (EuclideanSpace ℝ (Fin m))) :
    euclideanHalfSpaceFunctional m x = x.down 0 := by
  simp [euclideanHalfSpaceFunctional]

/-- In positive dimension the first-coordinate functional is nonzero. -/
@[simp]
lemma euclideanHalfSpaceFunctional_ne_zero : euclideanHalfSpaceFunctional.{w} m ≠ 0 := fun h ↦ by
  simpa using congr($h (ULift.up (EuclideanSpace.single (0 : Fin m) 1)))

/-- Mathlib's `EuclideanHalfSpace m` is homeomorphic to the half-space
`{x | 0 ≤ euclideanHalfSpaceFunctional m x}` of `ULift.{w} (EuclideanSpace ℝ (Fin m))`, by
`x ↦ ULift.up x`. -/
noncomputable def euclideanHalfSpaceHomeomorph :
    EuclideanHalfSpace m ≃ₜ {x : ULift.{w} (EuclideanSpace ℝ (Fin m)) |
      0 ≤ euclideanHalfSpaceFunctional m x} :=
  Homeomorph.ulift.symm.subtype fun x ↦ by simp

variable {m}

/-- The homeomorphism `euclideanHalfSpaceHomeomorph m` sends `x` to `ULift.up x`. -/
@[simp]
lemma coe_euclideanHalfSpaceHomeomorph_apply (x : EuclideanHalfSpace m) :
    (euclideanHalfSpaceHomeomorph.{w} m x : ULift (EuclideanSpace ℝ (Fin m))) =
      ULift.up (Subtype.val x) := by
  rw [euclideanHalfSpaceHomeomorph, Homeomorph.subtype_apply_coe, Homeomorph.ulift_symm_apply]

/-- The inverse of `euclideanHalfSpaceHomeomorph m` sends `x` to `x.down`. -/
@[simp]
lemma coe_euclideanHalfSpaceHomeomorph_symm_apply
    (x : {x : ULift.{w} (EuclideanSpace ℝ (Fin m)) | 0 ≤ euclideanHalfSpaceFunctional m x}) :
    Subtype.val ((euclideanHalfSpaceHomeomorph.{w} m).symm x) = (Subtype.val x).down := by
  rw [euclideanHalfSpaceHomeomorph, Homeomorph.subtype_symm_apply_coe, Homeomorph.symm_symm,
    Homeomorph.ulift_apply]

end Functional

/-! ### The half-space model in every dimension -/

section OrSelf

open Topology

/-- The first coordinate `x ↦ x 0` on `ULift (EuclideanSpace ℝ (Fin n))` for `n ≥ 1`, and the
zero functional for `n = 0`. -/
noncomputable def halfSpaceFunctionalOrZero :
    (n : ℕ) → StrongDual ℝ (ULift.{w} (EuclideanSpace ℝ (Fin n)))
  | 0 => 0
  | m + 1 => euclideanHalfSpaceFunctional (m + 1)

@[simp]
theorem halfSpaceFunctionalOrZero_zero : halfSpaceFunctionalOrZero.{w} 0 = 0 :=
  (rfl)

@[simp]
theorem halfSpaceFunctionalOrZero_succ (m : ℕ) :
    halfSpaceFunctionalOrZero.{w} (m + 1) = euclideanHalfSpaceFunctional (m + 1) :=
  (rfl)

/-- In positive dimension the functional is nonzero. -/
theorem halfSpaceFunctionalOrZero_succ_ne_zero (m : ℕ) :
    halfSpaceFunctionalOrZero.{w} (m + 1) ≠ 0 := by
  simp

/-- The functional is nonzero exactly in positive dimension. -/
theorem halfSpaceFunctionalOrZero_ne_zero_iff {n : ℕ} :
    halfSpaceFunctionalOrZero.{w} n ≠ 0 ↔ n ≠ 0 := by
  cases n <;> simp

/-- The functional vanishes exactly in dimension zero. -/
@[simp]
theorem halfSpaceFunctionalOrZero_eq_zero_iff {n : ℕ} :
    halfSpaceFunctionalOrZero.{w} n = 0 ↔ n = 0 :=
  not_iff_not.1 halfSpaceFunctionalOrZero_ne_zero_iff

/-- If the functional is nonzero in dimension `m`, it is nonzero in every dimension `n ≥ m`. -/
theorem halfSpaceFunctionalOrZero_ne_zero_of_le {m n : ℕ} (hmn : m ≤ n)
    (hf : halfSpaceFunctionalOrZero.{w} m ≠ 0) : halfSpaceFunctionalOrZero.{w} n ≠ 0 := by
  rw [halfSpaceFunctionalOrZero_ne_zero_iff] at hf ⊢
  omega

/-- The model space of dimension `n`: the half-space `{x | 0 ≤ x 0}` of
`ULift (EuclideanSpace ℝ (Fin n))` for `n ≥ 1`, and all of it for `n = 0`. -/
abbrev HalfSpaceOrSelf (n : ℕ) : Type w :=
  {x : ULift.{w} (EuclideanSpace ℝ (Fin n)) | 0 ≤ halfSpaceFunctionalOrZero n x}

/-- In dimension `0` the model space is the whole space. -/
private noncomputable def halfSpaceOrSelfZeroHomeomorph :
    HalfSpaceOrSelf.{w} 0 ≃ₜ ULift.{w} (EuclideanSpace ℝ (Fin 0)) :=
  (Homeomorph.setCongr (by ext; simp)).trans (Homeomorph.Set.univ _)

/-- The model with corners of dimension `0`, the identity of the whole space. -/
private noncomputable def modelWithCornersHalfSpaceOrSelfZero :
    ModelWithCorners ℝ (ULift.{w} (EuclideanSpace ℝ (Fin 0))) (HalfSpaceOrSelf.{w} 0) :=
  ModelWithCorners.ofTargetUniv ℝ
    halfSpaceOrSelfZeroHomeomorph.toOpenPartialHomeomorph.toPartialEquiv (by simp) (by simp)
    halfSpaceOrSelfZeroHomeomorph.continuous halfSpaceOrSelfZeroHomeomorph.symm.continuous

/-- The model with corners of dimension `n` on `HalfSpaceOrSelf n`: the library's half-space model
`ContinuousLinearMap.halfSpaceModelWithCorners` of the first coordinate for `n ≥ 1`, and the
identity for `n = 0`. -/
noncomputable def modelWithCornersHalfSpaceOrSelf :
    (n : ℕ) → ModelWithCorners ℝ (ULift.{w} (EuclideanSpace ℝ (Fin n))) (HalfSpaceOrSelf.{w} n)
  | 0 => modelWithCornersHalfSpaceOrSelfZero
  | m + 1 => (halfSpaceFunctionalOrZero (m + 1)).halfSpaceModelWithCorners
      (halfSpaceFunctionalOrZero_succ_ne_zero m)

/-- In dimension `m + 1`, the model is the half-space model of the first coordinate. -/
theorem modelWithCornersHalfSpaceOrSelf_succ (m : ℕ) :
    modelWithCornersHalfSpaceOrSelf.{w} (m + 1) =
      (halfSpaceFunctionalOrZero (m + 1)).halfSpaceModelWithCorners
        (halfSpaceFunctionalOrZero_succ_ne_zero m) :=
  (rfl)

/-- Where the functional `halfSpaceFunctionalOrZero n` is nonzero, its half-space model is the
model `modelWithCornersHalfSpaceOrSelf n`. -/
theorem halfSpaceModelWithCorners_halfSpaceFunctionalOrZero {n : ℕ}
    (hf : halfSpaceFunctionalOrZero.{w} n ≠ 0) :
    (halfSpaceFunctionalOrZero n).halfSpaceModelWithCorners hf =
      modelWithCornersHalfSpaceOrSelf n := by
  cases n with
  | zero => exact absurd halfSpaceFunctionalOrZero_zero hf
  | succ m => rfl

/-- Where the functional `halfSpaceFunctionalOrZero n` is nonzero, the model space has dimension
`(n - 1) + 1`, the form of the dimension of a half-space whose boundary has dimension `n - 1`. -/
theorem finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero {n : ℕ}
    (hf : halfSpaceFunctionalOrZero.{w} n ≠ 0) :
    Module.finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin n))) = (n - 1) + 1 := by
  cases n with
  | zero => exact absurd halfSpaceFunctionalOrZero_zero hf
  | succ m => simp

/-- The kernel of `halfSpaceFunctionalOrZero n` has dimension `n - 1`: it is a hyperplane for
`n ≥ 1`, and the zero space for `n = 0`. -/
theorem finrank_ker_halfSpaceFunctionalOrZero (n : ℕ) :
    Module.finrank ℝ (LinearMap.ker
      (halfSpaceFunctionalOrZero.{w} n : ULift.{w} (EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] ℝ)) =
      n - 1 := by
  cases n with
  | zero =>
    have h := Submodule.finrank_le
      (LinearMap.ker
        (halfSpaceFunctionalOrZero.{w} 0 : ULift.{w} (EuclideanSpace ℝ (Fin 0)) →ₗ[ℝ] ℝ))
    rw [Module.finrank_ulift_euclideanSpace_fin] at h
    omega
  | succ m =>
    exact Module.Dual.finrank_ker_eq_of_ne_zero
      (fun h ↦ halfSpaceFunctionalOrZero_succ_ne_zero m (ContinuousLinearMap.coe_injective h))
      (by simp)

/-- The hyperplane `ker f` of the functional `f = halfSpaceFunctionalOrZero n.toNat` and the
space `ULift (EuclideanSpace ℝ (Fin (n - 1).toNat))` have the same dimension: for `n ≥ 1` both
have dimension `n - 1`, and for `n ≤ 0` both are zero. -/
theorem finrank_ker_halfSpaceFunctionalOrZero_toNat (n : ℤ) :
    Module.finrank ℝ (LinearMap.ker (halfSpaceFunctionalOrZero.{w} n.toNat :
        ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)) →ₗ[ℝ] ℝ)) =
      Module.finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin (n - 1).toNat))) := by
  rw [finrank_ker_halfSpaceFunctionalOrZero, Module.finrank_ulift_euclideanSpace_fin]
  omega

/-- In dimension `m + 1`, `euclideanHalfSpaceHomeomorph` as a homeomorphism from Mathlib's
`EuclideanHalfSpace (m + 1)` onto the model space `HalfSpaceOrSelf (m + 1)`, `x ↦ ULift.up x`. -/
noncomputable def euclideanHalfSpaceHomeomorphHalfSpaceOrSelf (m : ℕ) :
    EuclideanHalfSpace (m + 1) ≃ₜ HalfSpaceOrSelf.{w} (m + 1) :=
  euclideanHalfSpaceHomeomorph (m + 1)

/-- The homeomorphism `euclideanHalfSpaceHomeomorphHalfSpaceOrSelf m` sends `x` to
`ULift.up x`. -/
@[simp]
theorem coe_euclideanHalfSpaceHomeomorphHalfSpaceOrSelf_apply {m : ℕ}
    (x : EuclideanHalfSpace (m + 1)) :
    (euclideanHalfSpaceHomeomorphHalfSpaceOrSelf.{w} m x : ULift (EuclideanSpace ℝ (Fin (m + 1)))) =
      ULift.up (Subtype.val x) :=
  coe_euclideanHalfSpaceHomeomorph_apply x

/-- The inverse of `euclideanHalfSpaceHomeomorphHalfSpaceOrSelf m` sends `x` to `x.down`. -/
@[simp]
theorem coe_euclideanHalfSpaceHomeomorphHalfSpaceOrSelf_symm_apply {m : ℕ}
    (x : HalfSpaceOrSelf.{w} (m + 1)) :
    Subtype.val ((euclideanHalfSpaceHomeomorphHalfSpaceOrSelf.{w} m).symm x) =
      (Subtype.val x).down :=
  coe_euclideanHalfSpaceHomeomorph_symm_apply x

/-- The model with corners `modelWithCornersHalfSpaceOrSelf n` is the inclusion of the
half-space. -/
@[simp]
theorem coe_modelWithCornersHalfSpaceOrSelf (n : ℕ) :
    ⇑(modelWithCornersHalfSpaceOrSelf.{w} n) = Subtype.val := by
  cases n with
  -- In dimension `0` the model is, by construction, the inclusion of the whole space.
  | zero => rfl
  | succ m =>
    rw [modelWithCornersHalfSpaceOrSelf_succ, ContinuousLinearMap.coe_halfSpaceModelWithCorners]

/-- A point of the model space is sent into the interior of the range of the model exactly when
the dimension is `0` or its first coordinate is positive. -/
theorem modelWithCornersHalfSpaceOrSelf_mem_interior_range_iff {n : ℕ}
    (y : HalfSpaceOrSelf.{w} n) :
    modelWithCornersHalfSpaceOrSelf n y ∈ interior (range (modelWithCornersHalfSpaceOrSelf n)) ↔
      n = 0 ∨ 0 < halfSpaceFunctionalOrZero n y := by
  cases n with
  | zero => simp
  | succ m =>
    rw [modelWithCornersHalfSpaceOrSelf_succ,
      ContinuousLinearMap.interior_range_halfSpaceModelWithCorners]
    simp

/-- A point `z` of Mathlib's `EuclideanHalfSpace (m + 1)`, carried to the model space by
`euclideanHalfSpaceHomeomorphHalfSpaceOrSelf m`, is sent by the model into the interior of its
range exactly when its first coordinate is nonzero. -/
theorem euclideanHalfSpaceHomeomorphHalfSpaceOrSelf_mem_interior_range_iff {m : ℕ}
    (z : EuclideanHalfSpace (m + 1)) :
    modelWithCornersHalfSpaceOrSelf _ (euclideanHalfSpaceHomeomorphHalfSpaceOrSelf.{w} m z) ∈
        interior (range (modelWithCornersHalfSpaceOrSelf (m + 1))) ↔
      z.val 0 ≠ 0 := by
  rw [modelWithCornersHalfSpaceOrSelf_mem_interior_range_iff]
  simp only [halfSpaceFunctionalOrZero_succ, euclideanHalfSpaceFunctional_apply,
    coe_euclideanHalfSpaceHomeomorphHalfSpaceOrSelf_apply, Nat.add_one_ne_zero, false_or]
  exact ⟨ne_of_gt, fun h ↦ lt_of_le_of_ne z.property (Ne.symm h)⟩

/-- The model of dimension `0` is the inclusion of the whole one-point space, so it is
boundaryless. -/
instance : (modelWithCornersHalfSpaceOrSelf.{w} 0).Boundaryless :=
  ⟨by rw [coe_modelWithCornersHalfSpaceOrSelf, Subtype.range_coe]; ext; simp⟩

/-- The model of a dimension `n` equal to `0` is boundaryless. Unlike the instance for the literal
`0`, this applies to a dimension that is only known to be `0`, such as the dimension of a regular
locus. -/
theorem modelWithCornersHalfSpaceOrSelf_boundaryless_of_eq_zero {n : ℕ} (hn : n = 0) :
    (modelWithCornersHalfSpaceOrSelf.{w} n).Boundaryless := by
  subst hn
  infer_instance

/-- A space charted on the model space `HalfSpaceOrSelf N` has a boundary point only if `N ≠ 0`,
since the model of dimension `0` is boundaryless. -/
theorem ne_zero_of_mem_boundary_modelWithCornersHalfSpaceOrSelf {N : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (HalfSpaceOrSelf.{w} N) M] {x : M}
    (hx : x ∈ (modelWithCornersHalfSpaceOrSelf.{w} N).boundary M) : N ≠ 0 := by
  rintro rfl
  simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx

/-- The model space contains an open copy of `ℝⁿ` in the interior of the range of the model: the
whole model space for `n = 0`, and a ball in the open half-space `{x | 0 < x 0}` for `n ≥ 1`. -/
theorem exists_isOpenEmbedding_halfSpaceOrSelf (n : ℕ) :
    ∃ j : EuclideanSpace ℝ (Fin n) → HalfSpaceOrSelf.{w} n, IsOpenEmbedding j ∧
      ∀ v, n = 0 ∨ 0 < halfSpaceFunctionalOrZero n (j v) := by
  -- Corestrict an open embedding `u` into the ambient space whose range lies in the half-space.
  have key (u : EuclideanSpace ℝ (Fin n) → ULift.{w} (EuclideanSpace ℝ (Fin n)))
      (hu : IsOpenEmbedding u) (hpos : ∀ v, n = 0 ∨ 0 < halfSpaceFunctionalOrZero n (u v))
      (hnn : ∀ v, 0 ≤ halfSpaceFunctionalOrZero n (u v)) :
      ∃ j : EuclideanSpace ℝ (Fin n) → HalfSpaceOrSelf.{w} n, IsOpenEmbedding j ∧
        ∀ v, n = 0 ∨ 0 < halfSpaceFunctionalOrZero n (j v) := by
    let s : Set (ULift.{w} (EuclideanSpace ℝ (Fin n))) := {x | 0 ≤ halfSpaceFunctionalOrZero n x}
    exact ⟨codRestrict u s hnn, hu.codRestrict s hnn, hpos⟩
  cases n with
  | zero =>
    exact key ULift.up Homeomorph.ulift.symm.isOpenEmbedding (fun _ ↦ Or.inl rfl) (by simp)
  | succ m =>
    let c : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 2
    have hpos (v : EuclideanSpace ℝ (Fin (m + 1))) :
        0 < halfSpaceFunctionalOrZero.{w} (m + 1)
          (ULift.up (OpenPartialHomeomorph.univBall c 1 v)) := by
      have hv := OpenPartialHomeomorph.univBall_mem_ball one_pos c v
      have h0 := (PiLp.norm_apply_le (OpenPartialHomeomorph.univBall c 1 v - c) 0).trans_lt
        (by rwa [← dist_eq_norm])
      simp only [halfSpaceFunctionalOrZero_succ, euclideanHalfSpaceFunctional_apply]
      simp only [PiLp.sub_apply, c, Real.norm_eq_abs] at h0
      simp at h0
      linarith [abs_lt.1 h0]
    exact key (fun v ↦ ULift.up (OpenPartialHomeomorph.univBall c 1 v))
      (Homeomorph.ulift.symm.isOpenEmbedding.comp
        (OpenPartialHomeomorph.isOpenEmbedding_univBall c 1))
      (fun v ↦ Or.inr (hpos v)) (fun v ↦ (hpos v).le)

/-- A chart `e` with values in `ℝᵐ × G` gives a chart `c` with values in `HalfSpaceOrSelf m × G`,
with the same source and the same second factor, whose first factor the model sends into the
interior of its range at every point: the first factor of `e` followed by the open embedding of
`exists_isOpenEmbedding_halfSpaceOrSelf`. -/
theorem exists_openPartialHomeomorph_halfSpaceOrSelf_prod_of_euclideanSpace {M G : Type*}
    [TopologicalSpace M] [TopologicalSpace G] {m : ℕ}
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin m) × G)) :
    ∃ c : OpenPartialHomeomorph M (HalfSpaceOrSelf.{w} m × G), c.source = e.source ∧
      ∀ y, (c y).2 = (e y).2 ∧
        modelWithCornersHalfSpaceOrSelf m (c y).1 ∈
          interior (range (modelWithCornersHalfSpaceOrSelf m)) := by
  obtain ⟨j, hj, hjpos⟩ := exists_isOpenEmbedding_halfSpaceOrSelf.{w} m
  let c := e.trans ((hj.toOpenPartialHomeomorph j).prod (OpenPartialHomeomorph.refl G))
  have happ (y : M) : c y = (j (e y).1, (e y).2) := by simp [c]
  refine ⟨c, by simp [c], fun y ↦ ⟨by rw [happ], ?_⟩⟩
  rw [happ, modelWithCornersHalfSpaceOrSelf_mem_interior_range_iff]
  exact hjpos _

/-- A chart `e` with values in `EuclideanHalfSpace (m + 1) × G` gives a chart `c` with values in
`HalfSpaceOrSelf (m + 1) × G`, with the same source and the same second factor, whose first factor
the model fails to send into the interior of its range exactly at the points where the first
coordinate of the first factor of `e` vanishes: the first factor of `e` followed by
`euclideanHalfSpaceHomeomorphHalfSpaceOrSelf`. -/
theorem exists_openPartialHomeomorph_halfSpaceOrSelf_prod_of_euclideanHalfSpace {M G : Type*}
    [TopologicalSpace M] [TopologicalSpace G] {m : ℕ}
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace (m + 1) × G)) :
    ∃ c : OpenPartialHomeomorph M (HalfSpaceOrSelf.{w} (m + 1) × G), c.source = e.source ∧
      ∀ y, (c y).2 = (e y).2 ∧
        (modelWithCornersHalfSpaceOrSelf _ (c y).1 ∉
          interior (range (modelWithCornersHalfSpaceOrSelf (m + 1))) ↔ (e y).1.val 0 = 0) := by
  let c := e.transHomeomorph
    ((euclideanHalfSpaceHomeomorphHalfSpaceOrSelf.{w} m).prodCongr (Homeomorph.refl G))
  have happ (y : M) :
      c y = (euclideanHalfSpaceHomeomorphHalfSpaceOrSelf.{w} m (e y).1, (e y).2) := by
    simp [c, Prod.map]
  refine ⟨c, e.transHomeomorph_source _, fun y ↦ ⟨by rw [happ], ?_⟩⟩
  rw [happ, euclideanHalfSpaceHomeomorphHalfSpaceOrSelf_mem_interior_range_iff, not_not]

/-- **Product charts with a boundary on the model space.** Let `B ⊆ M`, `g : M → G` and `x : M`.
Suppose that `x` lies in the source of a chart `e` with second factor `g`, either with values in
`ℝᵐ × G` and source disjoint from `B`, where `m = N`, or with values in
`EuclideanHalfSpace (m + 1) × G` and in which `B` is the hyperplane `x₀ = 0`, where `m + 1 = N`.
Then `x` lies in the source of a chart with values in `HalfSpaceOrSelf N.toNat × G` and second
factor `g`, in which a point lies in `B` exactly when the model does not send its first factor
into the interior of its range: the chart of
`exists_openPartialHomeomorph_halfSpaceOrSelf_prod_of_euclideanSpace` or of
`exists_openPartialHomeomorph_halfSpaceOrSelf_prod_of_euclideanHalfSpace`. -/
theorem exists_openPartialHomeomorph_halfSpaceOrSelf_prod {M G : Type*} [TopologicalSpace M]
    [TopologicalSpace G] {N : ℤ} {B : Set M} {g : M → G} {x : M}
    (h : (∃ m : ℕ, (m : ℤ) = N ∧ ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin m) × G),
        x ∈ e.source ∧ Disjoint e.source B ∧ ∀ y ∈ e.source, (e y).2 = g y) ∨
      (∃ m : ℕ, (m + 1 : ℤ) = N ∧ ∃ e : OpenPartialHomeomorph M (EuclideanHalfSpace (m + 1) × G),
        x ∈ e.source ∧ (∀ y ∈ e.source, y ∈ B ↔ (e y).1.val 0 = 0) ∧
          ∀ y ∈ e.source, (e y).2 = g y)) :
    ∃ c : OpenPartialHomeomorph M (HalfSpaceOrSelf.{w} N.toNat × G), x ∈ c.source ∧
      (∀ y ∈ c.source, y ∈ B ↔ modelWithCornersHalfSpaceOrSelf _ (c y).1 ∉
        interior (range (modelWithCornersHalfSpaceOrSelf N.toNat))) ∧
      ∀ y ∈ c.source, (c y).2 = g y := by
  rcases h with ⟨m, hm, e, hxe, hdisj, hg⟩ | ⟨m, hm, e, hxe, hB, hg⟩
  · obtain rfl : N.toNat = m := by omega
    obtain ⟨c, hsrc, hc⟩ := exists_openPartialHomeomorph_halfSpaceOrSelf_prod_of_euclideanSpace e
    refine ⟨c, hsrc ▸ hxe, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · rw [hsrc] at hy
      exact iff_of_false (disjoint_left.1 hdisj hy) (not_not.2 (hc y).2)
    · rw [hsrc] at hy
      rw [(hc y).1, hg y hy]
  · obtain hN : N.toNat = m + 1 := by omega
    rw [hN]
    obtain ⟨c, hsrc, hc⟩ :=
      exists_openPartialHomeomorph_halfSpaceOrSelf_prod_of_euclideanHalfSpace e
    refine ⟨c, hsrc ▸ hxe, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · rw [hsrc] at hy
      rw [(hc y).2, hB y hy]
    · rw [hsrc] at hy
      rw [(hc y).1, hg y hy]

end OrSelf

/-! ### Charts in a half-space cut out by a functional -/

section HalfSpace

open scoped Manifold

variable (m : ℕ) [NeZero m] (M : Type*) [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace m) M]

/-- The charts of an `m`-manifold `M` with boundary, modelled on `EuclideanHalfSpace m`, read in
the half-space `{x | 0 ≤ euclideanHalfSpaceFunctional m x}` of
`ULift.{w} (EuclideanSpace ℝ (Fin m))`: each chart is followed by the homeomorphism
`euclideanHalfSpaceHomeomorph m` between the two half-spaces. With it as a local instance, Tau
Ceti's local homology lemmas for spaces charted on a half-space `{x : E | 0 ≤ f x}`, which ask for
`E` in the universe of the space, apply to `M : Type w`. -/
@[instance_reducible]
noncomputable def chartedSpaceHalfSpace :
    ChartedSpace {x : ULift.{w} (EuclideanSpace ℝ (Fin m)) |
      0 ≤ euclideanHalfSpaceFunctional m x} M :=
  (euclideanHalfSpaceHomeomorph.{w} m).chartedSpaceComp M

variable {m M}

/-- The chart at `x` of `chartedSpaceHalfSpace m M` has the source of the chart at `x` of `M`. -/
lemma chartedSpaceHalfSpace_chartAt_source (x : M) :
    letI := chartedSpaceHalfSpace.{w} m M
    (chartAt {x : ULift.{w} (EuclideanSpace ℝ (Fin m)) | 0 ≤ euclideanHalfSpaceFunctional m x}
      x).source = (chartAt (EuclideanHalfSpace m) x).source := by
  rw [chartedSpaceHalfSpace, Homeomorph.chartAt_chartedSpaceComp_source]

/-- The chart at `x` of `chartedSpaceHalfSpace m M` is the chart at `x` of `M`, followed by
`ULift.up`. -/
@[simp]
lemma chartedSpaceHalfSpace_chartAt_apply (x y : M) :
    letI := chartedSpaceHalfSpace.{w} m M
    ((chartAt {x : ULift.{w} (EuclideanSpace ℝ (Fin m)) | 0 ≤ euclideanHalfSpaceFunctional m x}
      x y : ULift _).down : EuclideanSpace ℝ (Fin m)) =
      Subtype.val (chartAt (EuclideanHalfSpace m) x y) := by
  rw [chartedSpaceHalfSpace, Homeomorph.chartAt_chartedSpaceComp, OpenPartialHomeomorph.coe_trans,
    Function.comp_apply, Homeomorph.toOpenPartialHomeomorph_apply,
    coe_euclideanHalfSpaceHomeomorph_apply, ULift.down_up]

end HalfSpace

end SymplecticGeometry

/-! ### Charts in `EuclideanHalfSpace (n + 1)` -/

namespace ContinuousLinearMap

section EuclideanHalfSpace

open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : StrongDual ℝ E} {n : ℕ}
  (hf : f ≠ 0) (hn : Module.finrank ℝ E = n + 1)

/-- The half-space `{x | 0 ≤ f x}` of a nonzero functional `f` on a real normed space of
dimension `n + 1` is homeomorphic to Mathlib's `EuclideanHalfSpace (n + 1)`, by a linear
isomorphism that carries `f` to the first coordinate
(`ContinuousLinearMap.exists_continuousLinearEquiv_euclideanSpace_apply_zero`). -/
noncomputable def halfSpaceEuclideanHomeomorph :
    {x : E | 0 ≤ f x} ≃ₜ EuclideanHalfSpace (n + 1) :=
  (exists_continuousLinearEquiv_euclideanSpace_apply_zero hf hn).choose.toHomeomorph.subtype
    fun x => by
      simp [(exists_continuousLinearEquiv_euclideanSpace_apply_zero hf hn).choose_spec x]

/-- The homeomorphism `halfSpaceEuclideanHomeomorph hf hn` carries `f` to the first
coordinate. -/
@[simp]
theorem halfSpaceEuclideanHomeomorph_apply_zero (x : {x : E | 0 ≤ f x}) :
    (halfSpaceEuclideanHomeomorph hf hn x).val 0 = f x := by
  rw [halfSpaceEuclideanHomeomorph, Homeomorph.subtype_apply_coe,
    ContinuousLinearEquiv.coe_toHomeomorph,
    (exists_continuousLinearEquiv_euclideanSpace_apply_zero hf hn).choose_spec]

/-- The inverse of `halfSpaceEuclideanHomeomorph hf hn` carries the first coordinate to `f`. -/
@[simp]
theorem halfSpaceEuclideanHomeomorph_symm_apply (y : EuclideanHalfSpace (n + 1)) :
    f ((halfSpaceEuclideanHomeomorph hf hn).symm y) = y.val 0 := by
  rw [← halfSpaceEuclideanHomeomorph_apply_zero hf hn, Homeomorph.apply_symm_apply]

variable (M : Type*) [TopologicalSpace M] [ChartedSpace {x : E | 0 ≤ f x} M]

/-- The charts of a space `M` charted on the half-space `{x | 0 ≤ f x}` of a nonzero functional
`f` on a space of dimension `n + 1`, read in `EuclideanHalfSpace (n + 1)`: each chart is followed
by the homeomorphism `halfSpaceEuclideanHomeomorph hf hn`. Used as a local instance, it lets
lemmas stated for the model `𝓡∂ (n + 1)` apply to `M`; it has the same boundary
(`ContinuousLinearMap.boundary_euclideanHalfSpaceChartedSpace`) and interior
(`ContinuousLinearMap.interiorOpens_euclideanHalfSpaceChartedSpace`) as the half-space model
`f.halfSpaceModelWithCorners hf`. -/
@[instance_reducible]
noncomputable def euclideanHalfSpaceChartedSpace : ChartedSpace (EuclideanHalfSpace (n + 1)) M :=
  (halfSpaceEuclideanHomeomorph hf hn).chartedSpaceComp M

variable {M}

/-- The chart at `x` of `euclideanHalfSpaceChartedSpace hf hn M` has the source of the chart at
`x` of `M`. -/
theorem euclideanHalfSpaceChartedSpace_chartAt_source (x : M) :
    letI := euclideanHalfSpaceChartedSpace hf hn M
    (chartAt (EuclideanHalfSpace (n + 1)) x).source = (chartAt {x : E | 0 ≤ f x} x).source := by
  rw [euclideanHalfSpaceChartedSpace, Homeomorph.chartAt_chartedSpaceComp_source]

/-- The chart at `x` of `euclideanHalfSpaceChartedSpace hf hn M` reads `y` with first coordinate
the value of `f` at the point that the chart at `x` of `M` gives it. -/
@[simp]
theorem euclideanHalfSpaceChartedSpace_chartAt_apply_zero (x y : M) :
    letI := euclideanHalfSpaceChartedSpace hf hn M
    (chartAt (EuclideanHalfSpace (n + 1)) x y).val 0 =
      f (chartAt {x : E | 0 ≤ f x} x y) := by
  rw [euclideanHalfSpaceChartedSpace, Homeomorph.chartAt_chartedSpaceComp,
    OpenPartialHomeomorph.coe_trans, Function.comp_apply, Homeomorph.toOpenPartialHomeomorph_apply,
    halfSpaceEuclideanHomeomorph_apply_zero]

variable (M)

/-- Read in `EuclideanHalfSpace (n + 1)` through `euclideanHalfSpaceChartedSpace hf hn M`, a space
charted on the half-space `{x | 0 ≤ f x}` has the boundary that it has for the half-space model
`f.halfSpaceModelWithCorners hf`. -/
theorem boundary_euclideanHalfSpaceChartedSpace :
    letI := euclideanHalfSpaceChartedSpace hf hn M
    (𝓡∂ (n + 1)).boundary M = (f.halfSpaceModelWithCorners hf).boundary M := by
  let := euclideanHalfSpaceChartedSpace hf hn M
  ext x
  rw [TauCeti.ModelWithCorners.mem_boundary_euclideanHalfSpace_iff (mem_chart_source _ x),
    euclideanHalfSpaceChartedSpace_chartAt_apply_zero, mem_boundary_halfSpaceModelWithCorners_iff]

/-- Read in `EuclideanHalfSpace (n + 1)` through `euclideanHalfSpaceChartedSpace hf hn M`, a space
charted on the half-space `{x | 0 ≤ f x}` has the interior that it has for the half-space model
`f.halfSpaceModelWithCorners hf`. -/
theorem interior_euclideanHalfSpaceChartedSpace :
    letI := euclideanHalfSpaceChartedSpace hf hn M
    (𝓡∂ (n + 1)).interior M = (f.halfSpaceModelWithCorners hf).interior M := by
  let := euclideanHalfSpaceChartedSpace hf hn M
  rw [← ModelWithCorners.compl_boundary, ← ModelWithCorners.compl_boundary,
    boundary_euclideanHalfSpaceChartedSpace]

/-- Read in `EuclideanHalfSpace (n + 1)` through `euclideanHalfSpaceChartedSpace hf hn M`, a space
charted on the half-space `{x | 0 ≤ f x}` has, as an open set, the interior that it has for the
half-space model `f.halfSpaceModelWithCorners hf`. -/
theorem interiorOpens_euclideanHalfSpaceChartedSpace [FiniteDimensional ℝ E] :
    letI := euclideanHalfSpaceChartedSpace hf hn M
    (𝓡∂ (n + 1)).interiorOpens M = (f.halfSpaceModelWithCorners hf).interiorOpens M := by
  let := euclideanHalfSpaceChartedSpace hf hn M
  ext1
  rw [ModelWithCorners.coe_interiorOpens, ModelWithCorners.coe_interiorOpens,
    interior_euclideanHalfSpaceChartedSpace]

end EuclideanHalfSpace

/-! ### The product of a normed space with a space charted on a half-space -/

section Prod

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Type*) [NormedAddCommGroup F]
  [NormedSpace ℝ F] (f : StrongDual ℝ E)

/-- The product of `F` with the half-space `{x | 0 ≤ f x}` of `E` is the half-space of the
functional `f ∘L snd` on `F × E`, the set of `(v, x)` with `0 ≤ f x`. -/
def prodHalfSpaceHomeomorph :
    F × {x : E | 0 ≤ f x} ≃ₜ {p : F × E | 0 ≤ (f ∘L snd ℝ F E) p} where
  toFun p := ⟨(p.1, p.2.val), p.2.property⟩
  invFun q := (q.val.1, ⟨q.val.2, q.property⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)).subtype_mk _
  continuous_invFun :=
    (continuous_fst.comp continuous_subtypeVal).prodMk
      ((continuous_snd.comp continuous_subtypeVal).subtype_mk _)

variable {F f}

/-- `prodHalfSpaceHomeomorph F f` sends `(v, x)` to `(v, x)`. -/
theorem coe_prodHalfSpaceHomeomorph_apply (p : F × {x : E | 0 ≤ f x}) :
    (prodHalfSpaceHomeomorph F f p : F × E) = (p.1, p.2.val) :=
  (rfl)

/-- The inverse of `prodHalfSpaceHomeomorph F f` sends `(v, x)` to `(v, x)`. -/
theorem prodHalfSpaceHomeomorph_symm_apply (q : {p : F × E | 0 ≤ (f ∘L snd ℝ F E) p}) :
    (prodHalfSpaceHomeomorph F f).symm q = (q.val.1, ⟨q.val.2, q.property⟩) :=
  (rfl)

variable (F f) (M : Type*) [TopologicalSpace M] [ChartedSpace {x : E | 0 ≤ f x} M]

/-- The product charts of `F × M`, for `M` charted on the half-space `{x | 0 ≤ f x}`, read in the
half-space of `f ∘L snd` on `F × E`: the chart at `(v, x)` is the product of the identity of `F`
with the chart at `x` of `M`, followed by `prodHalfSpaceHomeomorph F f`. -/
@[instance_reducible]
noncomputable def prodHalfSpaceChartedSpace :
    ChartedSpace {p : F × E | 0 ≤ (f ∘L snd ℝ F E) p} (F × M) :=
  letI : ChartedSpace (F × {x : E | 0 ≤ f x}) (F × M) := prodChartedSpace _ _ _ _
  (prodHalfSpaceHomeomorph F f).chartedSpaceComp (F × M)

variable {F f M}

/-- The chart at `x` of `prodHalfSpaceChartedSpace F f M` is defined on `F` times the source of the
chart at `x.2` of `M`. -/
theorem prodHalfSpaceChartedSpace_chartAt_source (x : F × M) :
    letI := prodHalfSpaceChartedSpace F f M
    (chartAt {p : F × E | 0 ≤ (f ∘L snd ℝ F E) p} x).source =
      univ ×ˢ (chartAt {z : E | 0 ≤ f z} x.2).source := by
  let : ChartedSpace (F × {x : E | 0 ≤ f x}) (F × M) := prodChartedSpace _ _ _ _
  rw [prodHalfSpaceChartedSpace, Homeomorph.chartAt_chartedSpaceComp_source,
    prodChartedSpace_chartAt, OpenPartialHomeomorph.prod_source, chartAt_self_eq,
    OpenPartialHomeomorph.refl_source]

/-- The chart at `x` of `prodHalfSpaceChartedSpace F f M` sends `y` to its first coordinate and the
image of its second under the chart at `x.2` of `M`. -/
theorem coe_prodHalfSpaceChartedSpace_chartAt_apply (x y : F × M) :
    letI := prodHalfSpaceChartedSpace F f M
    (chartAt {p : F × E | 0 ≤ (f ∘L snd ℝ F E) p} x y : F × E) =
      (y.1, (chartAt {z : E | 0 ≤ f z} x.2 y.2).val) := by
  let : ChartedSpace (F × {x : E | 0 ≤ f x}) (F × M) := prodChartedSpace _ _ _ _
  rw [prodHalfSpaceChartedSpace, Homeomorph.chartAt_chartedSpaceComp,
    OpenPartialHomeomorph.coe_trans, Function.comp_apply, Homeomorph.toOpenPartialHomeomorph_apply,
    coe_prodHalfSpaceHomeomorph_apply, prodChartedSpace_chartAt, OpenPartialHomeomorph.prod_apply,
    chartAt_self_eq, OpenPartialHomeomorph.refl_apply]
  simp only [id_eq]

variable (F M) (hf : f ≠ 0)

/-- For the product charts `prodHalfSpaceChartedSpace F f M`, the boundary of `F × M` for the
half-space model of `f ∘L snd` is `F` times the boundary of `M` for the half-space model of
`f`. -/
theorem boundary_prodHalfSpaceChartedSpace :
    letI := prodHalfSpaceChartedSpace F f M
    ((f ∘L snd ℝ F E).halfSpaceModelWithCorners
        (comp_snd_ne_zero F hf)).boundary (F × M) =
      univ ×ˢ (f.halfSpaceModelWithCorners hf).boundary M := by
  let := prodHalfSpaceChartedSpace F f M
  ext x
  rw [mem_boundary_halfSpaceModelWithCorners_iff, mem_prod, comp_apply, coe_snd',
    coe_prodHalfSpaceChartedSpace_chartAt_apply, mem_boundary_halfSpaceModelWithCorners_iff]
  simp

end Prod

end ContinuousLinearMap

end
