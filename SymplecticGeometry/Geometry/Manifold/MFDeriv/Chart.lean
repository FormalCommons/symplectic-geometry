/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Topology.Algebra.Module.Complement
public import SymplecticGeometry.Geometry.Manifold.C1CloseInCharts
import Mathlib.Analysis.LocallyConvex.HahnBanach
import SymplecticGeometry.Analysis.Calculus.FDeriv.Perturbation
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Atlas
import SymplecticGeometry.Geometry.Manifold.IsManifold.Basic
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Atlas
import SymplecticGeometry.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Analysis.Calculus.FDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.Boundary.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.VectorBundle.Submersion
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Order.Filter.Cofinite.Basic
import TauCeti.Topology.OpenPartialHomeomorph.Composition

/-!
# Differentials read in a chart

This file reads differentials in an extended chart, in both directions: for maps from a manifold
into a normed space, and for maps from a normed space into a manifold through the inverse chart.
It also reads the tangent map of a map between manifolds in the charts of the tangent bundles.

For a map `f : M → F` into a normed space and a point `y` of the source of the extended chart at
`x`, which need not be centred at `y`, the range of `mvfderiv I f y` is the range of the Fréchet
derivative of the coordinate expression `f ∘ (extChartAt I x).symm` at the chart image of `y`.
This is the off-centre form of Tau Ceti's
`TauCeti.range_mvfderiv_eq_range_fderiv_comp_extChartAt_symm`, and its proof reads `mvfderiv I f y`
in the chart by Tau Ceti's `TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt`.

For a map `h` from a normed space into the target of the extended chart at `x`, the differential
of `(extChartAt I x).symm ∘ h` is the derivative of `h` followed by the differential of the
inverse chart, which is invertible by Tau Ceti's `TauCeti.isInvertible_mfderiv_extChartAt_symm`;
so it is injective where the derivative of `h` is. Over a model with boundary or corners, the
inverse chart still has invertible differential at the chart image of an interior point of `M`:
there the chart target is a neighbourhood, by Tau Ceti's
`TauCeti.ModelWithCorners.extChartAt_target_mem_nhds_of_isInteriorPoint`, so the differential is
the one within the target, which Mathlib's `isInvertible_mfderivWithin_extChartAt_symm` inverts.

In the charts of the tangent bundles that Mathlib builds from base charts, the tangent map of
`f : M → M'` reads as `(z, v) ↦ (f̃ z, Df̃(z) v)`, where
`f̃ = extChartAt I' y ∘ f ∘ (extChartAt I x).symm` is the expression of `f` in the base charts and
the derivative is taken within the target of the chart at `x`. The fibre coordinate of a
tangent-bundle chart is a tangent coordinate change, so this rests on Tau Ceti's
`ContinuousAt.fderivWithin_extChartAt_comp_extChartAt_symm`, which writes the derivative of `f̃`
within `range I` as `mfderiv I I' f` conjugated by tangent coordinate changes. The targets and
sources of the tangent-bundle charts are described by Mathlib's `FiberBundle.extChartAt_target`
and `TangentBundle.mem_chart_source_iff`.

## Main results

* `SymplecticGeometry.range_mvfderiv_eq_range_fderiv_comp_extChartAt_symm_of_mem_source`: the
  range of `mvfderiv I f y` is that of the coordinate derivative at the chart image of `y`.
* `SymplecticGeometry.fderiv_comp_extChartAt_symm`: on a boundaryless manifold, the derivative of
  the coordinate expression at the chart image of `y` is the differential at `y` precomposed
  with a tangent coordinate change; the boundaryless form of Tau Ceti's
  `TauCeti.fderivWithin_comp_extChartAt_symm`.
* `writtenInExtChartAt_model_space_left`: the reading of a map from a normed space in extended
  charts.
* `MDifferentiableAt.mfderiv_eq_fderiv_writtenInExtChartAt`: the differential of a map from a
  normed space, differentiable at `x`, is the Fréchet derivative at `x` of its reading in the
  chart of the target. It is Tau Ceti's `MDifferentiableAt.fderiv_writtenInExtChartAt` with the
  chart of the source, which is the identity, unfolded.
* `SymplecticGeometry.isInvertible_mfderiv_extChartAt_symm_of_isInteriorPoint`: the inverse
  extended chart has invertible differential at the chart image of an interior point, over a
  model of any kind.
* `MDifferentiableAt.hasFDerivWithinAt_comp_extChartAt_symm_prodMap`: on a product `M × E'` with a
  normed space `E'`, the derivative of a map read in the chart `(y, v) ↦ (φ⁻¹ y, v)`, within the
  range of the model, is its differential; the chart formulas are Tau Ceti's
  `TauCeti.extChartAt_prod_modelSpace_apply` and `TauCeti.extChartAt_prod_modelSpace_symm_apply`.
* `SymplecticGeometry.injective_mfderiv_extChartAt_symm_comp`: a map into the chart target with
  injective derivative, composed with the inverse chart, has injective differential.
* `ContinuousAt.extChartAt_tangentMap_extChartAt_symm`: the tangent map of a map continuous at a
  point, read in the charts of the tangent bundles.
* `TangentBundle.extChartAt_target`, `tangentMap_extChartAt_symm_mem_extChartAt_source_iff`: the
  target of a tangent-bundle chart is the product of the base chart target with the fibre, and
  the tangent map of `f` meets the source of a tangent-bundle chart where `f` meets the base one.
* `MDifferentiableAt.hasFDerivAt_extChartAt_comp_comp_extChartAt_symm`: a map differentiable at
  `x`, read in the extended charts at `x₀` and `y`, has a Fréchet derivative at the chart image
  of `x` when that image is an interior point of `range I`: the differential at `x` between
  two tangent coordinate changes. It turns Tau Ceti's
  `ContinuousAt.fderivWithin_extChartAt_comp_extChartAt_symm`, a derivative within `range I`,
  into a derivative on a neighbourhood. On a boundaryless source Tau Ceti's
  `MDifferentiableAt.fderiv_writtenInExtChartAt_eq_inTangentCoordinates` covers every point.
* `MDifferentiableAt.isInvertible_fderivWithin_extChartAt_iff`: on a boundaryless source, the
  derivative of a map read in any pair of extended charts is invertible at a point exactly when
  its manifold derivative is invertible there.
* `MDifferentiableAt.injective_mfderiv_of_det_fderiv_ne_zero`: between manifolds modelled on the
  same finite-dimensional space, a map whose reading in the charts at `x` and at its image has a
  derivative of nonzero determinant has injective differential at `x`.
* `SymplecticGeometry.exists_linearEquiv_mfderiv_chart_apply_and_isTopCompl`: a subspace `U` of
  the tangent space at `z`, read in a chart `e` of the maximal `C¹` atlas of a manifold modelled
  on a finite-dimensional real space: its image `V` under the differential of `e`, the linear
  equivalence `D : U ≃ V` that this differential gives, and a topological complement `H` of `V`.
  `D` is Mathlib's `Submodule.equivMapOfInjective`, and `H` comes from
  `Submodule.ClosedComplemented.of_finiteDimensional`.
* `MDifferentiableAt.hasFDerivAt_comp_comp_symm_of_mem_maximalAtlas`: a map between manifolds
  without boundary, read from a chart of the maximal `C¹` atlas of its source to one of its
  target, has as derivative the composite of the differentials of the inverse of the first chart,
  of the map and of the second chart: the chain rule for `mfderiv`, turned into a Fréchet
  derivative by Mathlib's `HasMFDerivAt.hasFDerivAt`.
* `OpenPartialHomeomorph.hasFDerivAt_comp_comp_comp_symm`: the chain rule through three charts.
  The derivative of `G ∘ F` read from `q₀` to `q₂` is that of `G` read from `q₁` to `q₂` composed
  with that of `F` read from `q₀` to `q₁`, as soon as `F` is continuous and both readings are
  differentiable. Near `q₀ x` the two maps agree by Tau Ceti's
  `OpenPartialHomeomorph.eventuallyEq_comp_symm_comp`.
* `SymplecticGeometry.mvfderiv_modelWithCornersSelf_eq_zero_iff_fderiv_comp_symm_eq_zero`: on a
  manifold modelled on `E` itself, the differential of a map into a normed space vanishes at a
  point exactly when the derivative of its expression in a chart `e`, on `e` itself, vanishes.
* `SymplecticGeometry.exists_pos_forall_mem_and_norm_comp_sub_lt_of_c1CloseInCharts`: if a map
  from a normed space is close enough in finitely many charts `e k`, on compact sets `C k`, in
  value and derivative (`SymplecticGeometry.C1CloseInCharts`), to a map `a` that is `C¹` there,
  then its composite with a map `g` that is `C¹` near the image of `a` is as close as we like to
  `g ∘ a`. In each chart it applies `IsCompact.exists_pos_forall_mem_and_norm_comp_sub_lt` to
  `e k ∘ a` and to the expression `g ∘ (e k).symm` of `g` in the chart.
* `SymplecticGeometry.exists_pos_c1CloseInCharts_comp`: the same with the charts on the other
  side. A map `T` from a normed space into a normed space, close enough to a `C¹` map `a` on
  compact sets in value and derivative, has `g ∘ T` `C¹`-close to `g ∘ a` along finitely many
  charts (`SymplecticGeometry.C1CloseInCharts`), for a map `g` into a manifold that is `C¹` near
  the image of `a`. It applies `IsCompact.exists_pos_forall_mem_and_norm_comp_sub_lt` to `a` and
  to the expression `e k ∘ g` of `g` in each chart.
* `ContMDiffAt.eventually_deriv_extChartAt_apply_eq`: for a family of maps `f s` jointly `C¹` at
  `(t, x)`, near `x` the `s`-derivative at `t` of the reading of `f s y` in a chart is the
  manifold derivative of `s ↦ f s y` carried by the derivative of the chart. Pointwise it is Tau
  Ceti's `ContinuousAt.fderiv_extChartAt_comp_apply`; the joint regularity makes it hold near `x`.
* `MDifferentiableAt.mfderiv_apply_eq_fderiv_of_eventuallyEq_slice`: on a boundaryless manifold
  modelled on a product `E₁ × E₂`, the differential at `y` of a map into a normed space, on a
  vector of the form `(0, w)`, is the derivative at the chart image of `y` of its slice in the
  second factor, read in the extended chart at `y`, applied to `w`. The step from the chart to
  the manifold is Tau Ceti's `MDifferentiableAt.fderiv_writtenInExtChartAt`. When the second
  factor is a normed field `𝕜'` over `𝕜` and the slice is `𝕜'`-differentiable, the value is
  `w • deriv m`, by `MDifferentiableAt.mfderiv_apply_eq_smul_deriv_of_eventuallyEq_slice`, which
  combines it with Tau Ceti's `DifferentiableAt.fderiv_restrictScalars_eq_smul_deriv`.
  The slice of the inverse chart is continuous (`continuousAt_extChartAt_symm_slice`).

## References

* [M. W. Hirsch, *Differential Topology*][Hirsch1976], Chapter 1, §2
-/

public section

open scoped Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : M → F} {x y : M}

namespace SymplecticGeometry

/-- At a point `y` of the source of the extended chart at `x`, the range of the differential of a
map into a normed space is the range of the Fréchet derivative of its coordinate expression at the
chart image of `y`, provided the coordinate expression is differentiable there. -/
theorem range_mvfderiv_eq_range_fderiv_comp_extChartAt_symm_of_mem_source [IsManifold I 1 M]
    (hy : y ∈ (extChartAt I x).source)
    (hf : DifferentiableAt 𝕜 (f ∘ (extChartAt I x).symm) (extChartAt I x y)) :
    (mvfderiv I f y).range = (fderiv 𝕜 (f ∘ (extChartAt I x).symm) (extChartAt I x y)).range := by
  obtain ⟨L, hL⟩ := isInvertible_mfderiv_extChartAt hy
  rw [mvfderiv_eq_mfderiv, TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt hy hf, ← hL]
  exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr L.surjective)

/-- On a `C¹` manifold over a model of any kind, the inverse of the extended chart at `x` has
invertible differential at the chart image of an interior point `y` of its source. -/
theorem isInvertible_mfderiv_extChartAt_symm_of_isInteriorPoint [IsManifold I 1 M]
    (hy : y ∈ (extChartAt I x).source) (hint : I.IsInteriorPoint y) :
    (mfderiv 𝓘(𝕜, E) I (extChartAt I x).symm (extChartAt I x y)).IsInvertible := by
  rw [← mfderivWithin_of_mem_nhds (Filter.mem_of_superset
    (TauCeti.ModelWithCorners.extChartAt_target_mem_nhds_of_isInteriorPoint one_ne_zero x hy hint)
    (extChartAt_target_subset_range x))]
  exact isInvertible_mfderivWithin_extChartAt_symm ((extChartAt I x).map_source hy)

/-- On a boundaryless model, let `h` map a normed space `F` into the target of the extended chart
at `x`. If `h` has injective derivative at `z`, then the map `w ↦ (extChartAt I x).symm (h w)`
into `M` has injective differential at `z`. -/
theorem injective_mfderiv_extChartAt_symm_comp [I.Boundaryless] [IsManifold I 1 M] {h : F → E}
    {z : F} (hz : h z ∈ (extChartAt I x).target) (hinj : Function.Injective (fderiv 𝕜 h z)) :
    Function.Injective (mfderiv 𝓘(𝕜, F) I (fun w ↦ (extChartAt I x).symm (h w)) z) :=
  TauCeti.injective_mfderiv_comp (f := h)
    (TauCeti.isInvertible_mfderiv_extChartAt_symm (I := I) hz).injective
    (by rwa [mfderiv_eq_fderiv'])

/-- On a boundaryless `C¹` manifold, at a point `y` of the source of the extended chart at `x`,
the Fréchet derivative of the coordinate expression `f ∘ (extChartAt I x).symm` of a map into a
normed space, at the chart image of `y`, is the differential of `f` at `y` precomposed with the
change of tangent coordinates from the chart at `x` to the chart at `y`. Both sides vanish when
`f` is not differentiable at `y`. -/
theorem fderiv_comp_extChartAt_symm [I.Boundaryless] [IsManifold I 1 M]
    (hy : y ∈ (extChartAt I x).source) :
    fderiv 𝕜 (f ∘ (extChartAt I x).symm) (extChartAt I x y) =
      -- `TangentSpace I y` and `TangentSpace 𝓘(𝕜, F) (f y)` unfold to `E` and `F`.
      (mfderiv I 𝓘(𝕜, F) f y ∘L tangentCoordChange I x y y : E →L[𝕜] F) := by
  rw [← fderivWithin_univ, ← ModelWithCorners.Boundaryless.range_eq_univ (I := I),
    TauCeti.fderivWithin_comp_extChartAt_symm x hy]

end SymplecticGeometry

/-- The reading of a map `g` from a normed space into `M` in extended charts at `x` and at
`g x` is `extChartAt I (g x) ∘ g`: the chart of the normed space is the identity. -/
@[simp, mfld_simps]
theorem writtenInExtChartAt_model_space_left (g : F → M) (x : F) :
    writtenInExtChartAt 𝓘(𝕜, F) I x g = extChartAt I (g x) ∘ g :=
  rfl

/-- The differential at `x` of a map `g` from a normed space `F` to a manifold, differentiable at
`x`, is the Fréchet derivative at `x` of `g` read in the chart of the manifold at `g x`. -/
theorem MDifferentiableAt.mfderiv_eq_fderiv_writtenInExtChartAt {g : F → M} {x : F}
    (hg : MDifferentiableAt 𝓘(𝕜, F) I g x) :
    mfderiv 𝓘(𝕜, F) I g x = fderiv 𝕜 (writtenInExtChartAt 𝓘(𝕜, F) I x g) x := by
  rw [← hg.fderiv_writtenInExtChartAt, extChartAt_self_apply, modelWithCornersSelf_coe, id_eq]

/-- Let `g : M × E' → F` be differentiable at `x`, for a normed space `E'`. In the chart
`(y, v) ↦ (φ⁻¹ y, v)`, where `φ` is the extended chart of `M` at `x.1`, the derivative of `g`
within the range `range I ×ˢ univ` of the product model at the image of `x` is `mvfderiv` of
`g` at `x`. -/
theorem MDifferentiableAt.hasFDerivWithinAt_comp_extChartAt_symm_prodMap {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {g : M × E' → F} {x : M × E'}
    (hg : MDifferentiableAt (I.prod 𝓘(𝕜, E')) 𝓘(𝕜, F) g x) :
    HasFDerivWithinAt (fun p : E × E' ↦ g ((extChartAt I x.1).symm p.1, p.2))
      (mvfderiv (I.prod 𝓘(𝕜, E')) g x : E × E' →L[𝕜] F) (Set.range I ×ˢ Set.univ)
      (extChartAt I x.1 x.1, x.2) := by
  have h := hg.differentiableWithinAt_writtenInExtChartAt.hasFDerivWithinAt
  rw [← hg.mvfderiv] at h
  have hw : writtenInExtChartAt (I.prod 𝓘(𝕜, E')) 𝓘(𝕜, F) x g =
      fun p : E × E' ↦ g ((extChartAt I x.1).symm p.1, p.2) :=
    funext fun p ↦ by
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
        Function.comp_apply, id_eq, TauCeti.extChartAt_prod_modelSpace_symm_apply]
  rwa [hw, TauCeti.extChartAt_prod_modelSpace_apply,
    ModelWithCorners.range_prod_of_boundaryless] at h

section TangentMap

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I 1 M] [IsManifold I' 1 M']

/-- **Chart expression of a tangent map.** Let `p` be a tangent vector of `M` and `q` one of
`M'`. A point `w = (z, v)` of the target of the tangent-bundle chart at `p` whose base point
`x = (extChartAt I p.proj).symm z` is sent by `f` into the source of the chart at `q.proj` is
sent by the tangent map of `f`, read in the tangent-bundle charts at `p` and `q`, to
`(f̃ z, Df̃(z) v)`, where `f̃ = extChartAt I' q.proj ∘ f ∘ (extChartAt I p.proj).symm` and the
derivative is taken within the target of the chart at `p.proj`. Only continuity of `f` at `x` is
assumed: where `f` is not differentiable both derivatives are zero. -/
theorem ContinuousAt.extChartAt_tangentMap_extChartAt_symm {f : M → M'}
    {p : TangentBundle I M} {q : TangentBundle I' M'} {w : E × E}
    (hw : w ∈ (extChartAt I.tangent p).target)
    (hc : ContinuousAt f ((extChartAt I p.proj).symm w.1))
    (hf : f ((extChartAt I p.proj).symm w.1) ∈ (extChartAt I' q.proj).source) :
    extChartAt I'.tangent q (tangentMap I I' f ((extChartAt I.tangent p).symm w)) =
      ((extChartAt I' q.proj ∘ f ∘ (extChartAt I p.proj).symm) w.1,
        fderivWithin 𝕜 (extChartAt I' q.proj ∘ f ∘ (extChartAt I p.proj).symm)
          (extChartAt I p.proj).target w.1 w.2) := by
  set b := (extChartAt I.tangent p).symm w
  set x := (extChartAt I p.proj).symm w.1
  have hz : w.1 ∈ (extChartAt I p.proj).target := Bundle.fst_mem_extChartAt_target p hw
  have hbx : b.proj = x := Bundle.proj_extChartAt_symm p hw
  have hx : x ∈ (extChartAt I p.proj).source := (extChartAt I p.proj).map_target hz
  have hxw : extChartAt I p.proj x = w.1 := (extChartAt I p.proj).right_inv hz
  obtain ⟨-, hbv⟩ := TauCeti.Manifold.extChartAt_tangent_symm_mem_baseSet_and_snd p hw
  rw [TangentBundle.trivializationAt_snd_eq_tangentCoordChange b.snd, hbx] at hbv
  have hfb : (tangentMap I I' f b).proj ∈
      (trivializationAt E' (TangentSpace I') q.proj).baseSet := by
    rw [tangentMap_proj, hbx]
    exact TangentBundle.mem_trivializationAt_baseSet_of_mem_extChartAt_source hf
  rw [Bundle.extChartAt_apply_of_mem_baseSet q hfb]
  refine Prod.ext ?_ ?_
  · simp [tangentMap_proj, hbx, x]
  clear_value b x
  obtain ⟨y, u⟩ := b
  obtain rfl : y = x := hbx
  rw [fderivWithin_congr_set (extChartAt_target_eventuallyEqSet_of_mem hz), ← hxw,
    hc.fderivWithin_extChartAt_comp_extChartAt_symm hx hf, ← hbv, tangentMap,
    TangentBundle.trivializationAt_snd_eq_tangentCoordChange]
  -- `TangentSpace I y` is `E` by definition, which hides the composite from
  -- `ContinuousLinearMap.comp_apply`; it is the nested application by definition.
  exact congrArg _ (congrArg _
    (TauCeti.tangentCoordChange_tangentCoordChange (mem_extChartAt_source y) hx u).symm)

/-- The target of the chart of the tangent bundle at `p` is the product of the target of the base
chart at `p.proj` with the whole fibre. -/
theorem TangentBundle.extChartAt_target (p : TangentBundle I M) :
    (extChartAt I.tangent p).target = (extChartAt I p.proj).target ×ˢ Set.univ := by
  rw [FiberBundle.extChartAt_target, Set.inter_eq_left.mpr fun z hz ↦
    TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hz]

/-- For any `w : E × E`, the tangent map of `f` sends the inverse image of `w` under the
tangent-bundle chart at `p` into the source of the tangent-bundle chart at `q` exactly when `f`
sends the inverse image of `w.1` under the base chart at `p.proj` into the source of the base
chart at `q.proj`. -/
theorem tangentMap_extChartAt_symm_mem_extChartAt_source_iff (f : M → M')
    {p : TangentBundle I M} {q : TangentBundle I' M'} {w : E × E} :
    tangentMap I I' f ((extChartAt I.tangent p).symm w) ∈ (extChartAt I'.tangent q).source ↔
      f ((extChartAt I p.proj).symm w.1) ∈ (extChartAt I' q.proj).source := by
  rw [extChartAt_source, extChartAt_source, TangentBundle.mem_chart_source_iff, tangentMap_proj,
    extChartAt_coe_symm, extChartAt_coe_symm, Function.comp_apply, Function.comp_apply,
    TangentBundle.coe_chartAt_symm_fst, ModelWithCorners.tangent, modelWithCorners_prod_coe_symm,
    Prod.map_fst]

/-- Let `g : M → M'` be differentiable at `x`, a point of the source of the extended chart at
`x₀` whose chart image is an interior point of `range I`, and let `g x` lie in the source of the
extended chart at `y`. Then `g` read in these charts has at the chart image of `x` the Fréchet
derivative `T₂ ∘ dg_x ∘ T₁`, where `T₁` and `T₂` are the tangent coordinate changes at `x` from the
chart at `x₀` to the chart at `x`, and at `g x` from the chart at `g x` to the chart at `y`. -/
theorem MDifferentiableAt.hasFDerivAt_extChartAt_comp_comp_extChartAt_symm {g : M → M'}
    {x x₀ : M} {y : M'} (hg : MDifferentiableAt I I' g x) (hx : x ∈ (extChartAt I x₀).source)
    (hgx : g x ∈ (extChartAt I' y).source)
    (hint : extChartAt I x₀ x ∈ interior (Set.range I)) :
    HasFDerivAt (extChartAt I' y ∘ g ∘ (extChartAt I x₀).symm)
      (tangentCoordChange I' (g x) y (g x) ∘L mfderiv I I' g x ∘L tangentCoordChange I x₀ x x :
        E →L[𝕜] E') (extChartAt I x₀ x) := by
  have hd := ((mdifferentiableAt_iff_of_mem_source (by rwa [← extChartAt_source I])
    (by rwa [← extChartAt_source I'])).1 hg).2
  have h := hd.hasFDerivWithinAt.hasFDerivAt (mem_interior_iff_mem_nhds.1 hint)
  rwa [hg.continuousAt.fderivWithin_extChartAt_comp_extChartAt_symm hx hgx] at h

end TangentMap

section InvertibleDerivative

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [I.Boundaryless] [IsManifold I 1 M] [IsManifold I' 1 M']

/-- On a boundaryless source, the derivative of `g` read in the extended charts at `x` and at `y`
is invertible at a point `z` of the source chart target whose image lies in the target chart,
exactly when the manifold derivative of `g` is invertible at the point of `M` that `z`
represents. The charts need not be centred at that point or at its image. -/
theorem MDifferentiableAt.isInvertible_fderivWithin_extChartAt_iff {g : M → M'} {x : M} {y : M'}
    {z : E} (hg : MDifferentiableAt I I' g ((extChartAt I x).symm z))
    (hz : z ∈ (extChartAt I x).target)
    (hgz : g ((extChartAt I x).symm z) ∈ (extChartAt I' y).source) :
    (fderivWithin 𝕜 (extChartAt I' y ∘ g ∘ (extChartAt I x).symm) (extChartAt I x).target
        z).IsInvertible ↔
      (mfderiv I I' g ((extChartAt I x).symm z)).IsInvertible := by
  obtain ⟨a, ha⟩ := isInvertible_mfderiv_extChartAt (I := I') hgz
  obtain ⟨b, hb⟩ := TauCeti.isInvertible_mfderiv_extChartAt_symm (I := I) (M := M) hz
  have hsymm : MDifferentiableAt 𝓘(𝕜, E) I (extChartAt I x).symm z :=
    mdifferentiableAt_extChartAt_symm hz
  have hy : MDifferentiableAt I' 𝓘(𝕜, E') (extChartAt I' y) ((g ∘ (extChartAt I x).symm) z) :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source (I := I')])
  -- Between normed spaces, `mfderiv` is `fderiv` up to the identifications of tangent spaces.
  have hfd :
      (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E') (extChartAt I' y ∘ g ∘ (extChartAt I x).symm) z).IsInvertible ↔
        (fderiv 𝕜 (extChartAt I' y ∘ g ∘ (extChartAt I x).symm) z).IsInvertible := by
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.isInvertible_equiv_comp,
      ContinuousLinearMap.isInvertible_comp_equiv]
  rw [fderivWithin_of_isOpen (isOpen_extChartAt_target x) hz, ← hfd,
    mfderiv_comp z hy (hg.comp z hsymm), mfderiv_comp z hg hsymm]
  simp only [Function.comp_apply] at ha ⊢
  rw [← ha, ← hb, ContinuousLinearMap.isInvertible_equiv_comp,
    ContinuousLinearMap.isInvertible_comp_equiv]

end InvertibleDerivative

section Determinant

variable [FiniteDimensional 𝕜 E] {X Y : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace Y] [ChartedSpace E Y]

/-- Let `X` and `Y` be manifolds modelled on the same finite-dimensional space `E`, and let
`g : X → Y` be differentiable at `x`. If the derivative of `g` read in the charts at `x` and at
`g x` has nonzero determinant at the chart image of `x`, then the differential of `g` at `x` is
injective. -/
theorem MDifferentiableAt.injective_mfderiv_of_det_fderiv_ne_zero {g : X → Y} {x : X}
    (hg : MDifferentiableAt 𝓘(𝕜, E) 𝓘(𝕜, E) g x)
    (hdet : (fderiv 𝕜 (chartAt E (g x) ∘ g ∘ (chartAt E x).symm) (chartAt E x x)).det ≠ 0) :
    Function.Injective (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) g x) := by
  rw [hg.mfderiv_eq_fderiv_extChartAt_conj rfl]
  simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id] at hdet ⊢
  exact ((Module.End.isUnit_iff _).1
    ((LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet))).1

end Determinant

section Subspace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- **A subspace of a tangent space, read in a chart.** For a chart `e` of the maximal `C¹` atlas
at `z`, the differential of `e` at `z` carries a subspace `U` of the tangent space `E` at `z` onto
a subspace `V` of `E`, through a linear equivalence `D : U ≃ V`, and `V` has a topological
complement `H`. -/
theorem SymplecticGeometry.exists_linearEquiv_mfderiv_chart_apply_and_isTopCompl
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) {z : M}
    (hz : z ∈ e.source) (U : Submodule ℝ E) :
    ∃ (V H : Submodule ℝ E) (D : U ≃ₗ[ℝ] V),
      (∀ v, (D v : E) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e z (v : E)) ∧ V.IsTopCompl H := by
  obtain ⟨H, hH⟩ := (Submodule.ClosedComplemented.of_finiteDimensional
    (U.map ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e z).toLinearMap : E →ₗ[ℝ] E))).exists_isTopCompl
  -- The second component is `Submodule.coe_equivMapOfInjective_apply`, which does not elaborate
  -- here: the differential acts on the tangent space at `z`, which is `E` only by definition.
  exact ⟨_, H, Submodule.equivMapOfInjective _
    (TauCeti.isInvertible_mfderiv_chart he hz).injective U, fun _ ↦ rfl, hH⟩

end Subspace

section CompSymm

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace E' N']

/-- Let `g : N → N'` be differentiable at `x`, and let `q`, `q'` be charts of the maximal `C¹`
atlases of `N` and `N'` with `x` in the source of `q` and `g x` in the source of `q'`. Then `g`
read from `q` to `q'` has, at `q x`, the derivative obtained by composing the differentials of
`q.symm` at `q x`, of `g` at `x` and of `q'` at `g x`. -/
theorem MDifferentiableAt.hasFDerivAt_comp_comp_symm_of_mem_maximalAtlas {g : N → N'} {x : N}
    (hg : MDifferentiableAt 𝓘(𝕜, E) 𝓘(𝕜, E') g x) {q : OpenPartialHomeomorph N E}
    {q' : OpenPartialHomeomorph N' E'} (hq : q ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) 1 N)
    (hq' : q' ∈ IsManifold.maximalAtlas 𝓘(𝕜, E') 1 N') (hx : x ∈ q.source)
    (hgx : g x ∈ q'.source) :
    HasFDerivAt (q' ∘ g ∘ q.symm)
      ((mfderiv 𝓘(𝕜, E') 𝓘(𝕜, E') q' (g x)).comp
        ((mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E') g x).comp
          (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) q.symm (q x))) : E →L[𝕜] E') (q x) := by
  have h : HasMFDerivAt 𝓘(𝕜, E) 𝓘(𝕜, E') (q' ∘ g) (q.symm (q x))
      ((mfderiv 𝓘(𝕜, E') 𝓘(𝕜, E') q' (g x)).comp
        (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E') g x) : E →L[𝕜] E') := by
    rw [q.left_inv hx]
    exact (mdifferentiableAt_of_mem_maximalAtlas hq' hgx).hasMFDerivAt.comp x hg.hasMFDerivAt
  exact (h.comp (q x)
    (mdifferentiableAt_symm_of_mem_maximalAtlas hq (q.map_source hx)).hasMFDerivAt).hasFDerivAt

/-- **The chain rule through three charts.** Let `F : X → Y` be continuous at `x` and `G : Y → Z`,
and let `q₀`, `q₁` be charts of `X` and `Y` with `x` in the source of `q₀` and `F x` in the source
of `q₁`. If `F` read from `q₀` to `q₁` is differentiable at `q₀ x` and `G` read from `q₁` to a map
`q₂ : Z → E''` is differentiable at `q₁ (F x)`, then `G ∘ F` read from `q₀` to `q₂` has, at `q₀ x`,
the composite of these two derivatives as derivative. -/
theorem OpenPartialHomeomorph.hasFDerivAt_comp_comp_comp_symm {E'' : Type*}
    [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {F : X → Y} {G : Y → Z} {q₀ : OpenPartialHomeomorph X E}
    {q₁ : OpenPartialHomeomorph Y E'} {q₂ : Z → E''} {x : X} (hx : x ∈ q₀.source)
    (hF : ContinuousAt F x) (hFx : F x ∈ q₁.source)
    (hG : DifferentiableAt 𝕜 (q₂ ∘ G ∘ q₁.symm) (q₁ (F x)))
    (hF' : DifferentiableAt 𝕜 (q₁ ∘ F ∘ q₀.symm) (q₀ x)) :
    HasFDerivAt (q₂ ∘ (G ∘ F) ∘ q₀.symm)
      ((fderiv 𝕜 (q₂ ∘ G ∘ q₁.symm) (q₁ (F x))).comp (fderiv 𝕜 (q₁ ∘ F ∘ q₀.symm) (q₀ x)))
      (q₀ x) := by
  have hG' : HasFDerivAt (q₂ ∘ G ∘ q₁.symm) (fderiv 𝕜 (q₂ ∘ G ∘ q₁.symm) (q₁ (F x)))
      ((q₁ ∘ F ∘ q₀.symm) (q₀ x)) := by
    simpa [q₀.left_inv hx] using hG.hasFDerivAt
  -- Near `q₀ x`, `F ∘ q₀.symm` stays near `F x`, where `G` is `(G ∘ q₁.symm) ∘ q₁`.
  have h := (q₁.eventuallyEq_comp_symm_comp (f := G) hFx).comp_tendsto
    (hF.tendsto.comp (q₀.tendsto_symm hx))
  refine (hG'.comp (q₀ x) hF'.hasFDerivAt).congr_of_eventuallyEq ?_
  filter_upwards [h] with z hz
  simp only [Function.comp_apply] at hz ⊢
  rw [hz]

end CompSymm

section ModelSelf

variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace E M'] {g : M' → F} {z : M'}

namespace SymplecticGeometry

/-- On a manifold modelled on a normed space `E` itself, the differential of a map `g` into a
normed space vanishes at `z` exactly when the derivative of `g ∘ e.symm` vanishes at `e z`, for
any chart `e` of the `C¹` maximal atlas whose source contains `z`. This is Tau Ceti's
`TauCeti.mvfderiv_eq_zero_iff_fderiv_comp_extend_symm_eq_zero` for the model `𝓘(𝕜, E)`, read in
`e` itself rather than in its extension. -/
theorem mvfderiv_modelWithCornersSelf_eq_zero_iff_fderiv_comp_symm_eq_zero
    {e : OpenPartialHomeomorph M' E} (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) 1 M')
    (hz : z ∈ e.source) :
    mvfderiv 𝓘(𝕜, E) g z = 0 ↔ fderiv 𝕜 (g ∘ e.symm) (e z) = 0 := by
  rw [TauCeti.mvfderiv_eq_zero_iff_fderiv_comp_extend_symm_eq_zero he hz,
    e.extend_modelWithCornersSelf, e.coe_toPartialEquiv, e.coe_toPartialEquiv_symm]

end SymplecticGeometry

end ModelSelf

section CompNear

/-! ### Closeness read in a chart, after a `C¹` map -/

open Set Filter Topology

variable {G N : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [TopologicalSpace N]
  [ChartedSpace E N]

/-- Closeness in one chart gives closeness after a `C¹` map. Let `e` be a chart in the `C¹`
maximal atlas of `N`, `g : N → G` a map `C¹` on an open `W`, and `a : F → N` a map `C¹` on an
open `Ua` that sends a compact `C ⊆ Ua` into `e.source ∩ W`. For every `ε > 0` there is `η > 0`
such that every `ψ : F → N` continuous at the points of `C`, with `e ∘ ψ` differentiable there, and
which at every `x ∈ C` lies in `e.source` with `e ∘ ψ` and its derivative within `η` of
`e ∘ a` and its derivative, satisfies at every `x ∈ C`: `ψ x ∈ W`, and `g ∘ ψ` and its
derivative are within `ε` of `g ∘ a` and its derivative. -/
private theorem IsCompact.exists_pos_forall_mem_and_norm_comp_sub_lt_of_mem_atlas {C : Set F}
    (hC : IsCompact C) {e : OpenPartialHomeomorph N E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) 1 N)
    {g : N → G} {W : Set N} (hWo : IsOpen W) (hg : ContMDiffOn 𝓘(𝕜, E) 𝓘(𝕜, G) 1 g W)
    {a : F → N} {Ua : Set F} (hUa : IsOpen Ua) (hCUa : C ⊆ Ua)
    (ha : ContMDiffOn 𝓘(𝕜, F) 𝓘(𝕜, E) 1 a Ua) (haC : MapsTo a C (e.source ∩ W))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ ψ : F → N, (∀ x ∈ C, ContinuousAt ψ x) →
      (∀ x ∈ C, DifferentiableAt 𝕜 (e ∘ ψ) x) →
      (∀ x ∈ C, ψ x ∈ e.source ∧ ‖e (ψ x) - e (a x)‖ < η ∧
        ‖fderiv 𝕜 (e ∘ ψ) x - fderiv 𝕜 (e ∘ a) x‖ < η) → ∀ x ∈ C,
      ψ x ∈ W ∧ ‖g (ψ x) - g (a x)‖ < ε ∧
        ‖fderiv 𝕜 (g ∘ ψ) x - fderiv 𝕜 (g ∘ a) x‖ < ε := by
  -- `f₁ = e ∘ a` is `C¹` on the open set `Ua ∩ a ⁻¹' e.source`
  set Ue := Ua ∩ a ⁻¹' e.source
  have hUe : IsOpen Ue := ha.continuousOn.isOpen_inter_preimage hUa e.open_source
  have hCUe : C ⊆ Ue := fun x hx ↦ ⟨hCUa hx, (haC hx).1⟩
  have hf₁ : ContDiffOn 𝕜 1 (e ∘ a) Ue := ha.contDiffOn_extend_comp_of_mem_maximalAtlas he
  -- `f₂ = g ∘ e.symm` is `C¹` on the open set `Wj = e.target ∩ e.symm ⁻¹' W`
  set Wj := e.target ∩ e.symm ⁻¹' W
  have hWj : IsOpen Wj := e.continuousOn_symm.isOpen_inter_preimage e.open_target hWo
  have hf₂ : ContDiffOn 𝕜 1 (g ∘ e.symm) Wj := hg.contDiffOn_comp_symm_of_mem_maximalAtlas he
  have hf₁W : MapsTo (e ∘ a) C Wj := fun x hx ↦
    ⟨e.map_source (haC hx).1, by simpa [e.left_inv (haC hx).1] using (haC hx).2⟩
  obtain ⟨η, hη, H⟩ := hC.exists_pos_forall_mem_and_norm_comp_sub_lt
    (fun x hx ↦ (hf₁.differentiableOn one_ne_zero x (hCUe hx)).differentiableAt
      (hUe.mem_nhds (hCUe hx)))
    ((hf₁.continuousOn_fderiv_of_isOpen hUe le_rfl).mono hCUe) hWj hf₁W hf₂ hε
  refine ⟨η, hη, fun ψ hψc hψd hψ x hx ↦ ?_⟩
  obtain ⟨hψe, -⟩ := hψ x hx
  obtain ⟨hWψ, H0, H1⟩ := H (e ∘ ψ) hψd (fun x hx ↦ (hψ x hx).2.1)
    (fun x hx ↦ (hψ x hx).2.2) x hx
  -- near `x`, `g ∘ ψ` and `g ∘ a` factor through `e` as `(g ∘ e.symm) ∘ (e ∘ _)`
  have hψeq : g ∘ ψ =ᶠ[𝓝 x] (g ∘ e.symm) ∘ (e ∘ ψ) := by
    filter_upwards [(hψc x hx).preimage_mem_nhds (e.open_source.mem_nhds hψe)] with y hy
    simp [e.left_inv hy]
  have haeq : g ∘ a =ᶠ[𝓝 x] (g ∘ e.symm) ∘ (e ∘ a) := by
    filter_upwards [((ha x (hCUa hx)).continuousWithinAt.continuousAt
      (hUa.mem_nhds (hCUa hx))).preimage_mem_nhds (e.open_source.mem_nhds (haC hx).1)]
      with y hy
    simp [e.left_inv hy]
  refine ⟨by simpa [e.left_inv hψe] using hWψ.2, ?_, ?_⟩
  · simpa [e.left_inv hψe, e.left_inv (haC hx).1] using H0
  · rwa [hψeq.fderiv_eq, haeq.fderiv_eq]

/-- **Closeness in charts gives closeness after a `C¹` map.** Let `e k` be charts in the `C¹`
maximal atlas of `N`, for `k` in a finite type, `g : N → G` a map `C¹` on an open `W`, and
`a : F → N` a map `C¹` on an open `Ua` that sends compact sets `C k ⊆ Ua` into
`(e k).source ∩ W`. For every `ε > 0` there is `η > 0` such that every `ψ : F → N` continuous at
the points of the `C k`, with each `e k ∘ ψ` differentiable at the points of `C k`, and
`C¹`-close to `a` within `η` along `(e, C)`, satisfies at every point `x` of each `C k`:
`ψ x ∈ W`, and `g ∘ ψ` and its derivative are within `ε` of `g ∘ a` and its derivative. -/
theorem SymplecticGeometry.exists_pos_forall_mem_and_norm_comp_sub_lt_of_c1CloseInCharts
    {κ : Type*} [Finite κ] {e : κ → OpenPartialHomeomorph N E}
    (he : ∀ k, e k ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) 1 N)
    {C : κ → Set F} (hC : ∀ k, IsCompact (C k)) {g : N → G} {W : Set N} (hWo : IsOpen W)
    (hg : ContMDiffOn 𝓘(𝕜, E) 𝓘(𝕜, G) 1 g W) {a : F → N} {Ua : Set F} (hUa : IsOpen Ua)
    (hCUa : ∀ k, C k ⊆ Ua) (ha : ContMDiffOn 𝓘(𝕜, F) 𝓘(𝕜, E) 1 a Ua)
    (haC : ∀ k, MapsTo a (C k) ((e k).source ∩ W)) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ ψ : F → N, (∀ k, ∀ x ∈ C k, ContinuousAt ψ x) →
      (∀ k, ∀ x ∈ C k, DifferentiableAt 𝕜 (e k ∘ ψ) x) → C1CloseInCharts 𝕜 e C η a ψ →
      ∀ k, ∀ x ∈ C k, ψ x ∈ W ∧ ‖g (ψ x) - g (a x)‖ < ε ∧
        ‖fderiv 𝕜 (g ∘ ψ) x - fderiv 𝕜 (g ∘ a) x‖ < ε := by
  -- an `η k` for each chart, and a common lower bound `η₀` for them
  choose η hη H using fun k ↦ (hC k).exists_pos_forall_mem_and_norm_comp_sub_lt_of_mem_atlas
    (he k) hWo hg hUa (hCUa k) ha (haC k) hε
  obtain ⟨η₀, hη₀, hη₀η⟩ := Filter.Tendsto.exists_gt_forall_le (by simp [Filter.cofinite_eq_bot]) hη
  refine ⟨η₀, hη₀, fun ψ hψc hψd hψ k ↦ H k ψ (hψc k) (hψd k) fun x hx ↦ ?_⟩
  obtain ⟨hs, h0, h1⟩ := c1CloseInCharts_def.1 hψ k x hx
  exact ⟨hs, h0.trans_le (hη₀η k), h1.trans_le (hη₀η k)⟩

/-- **Closeness in a normed space gives closeness in charts after a `C¹` map.** Let
`g : G → N` be a map from a normed space into a charted space, `C¹` on an open `W`, `e k`
charts in the `C¹` maximal atlas of `N` for `k` in a finite type, and `a : F → G` a map
differentiable at the points of compact sets `C k`, with derivative continuous on each `C k`,
that maps each `C k` into `W ∩ g ⁻¹' (e k).source`. For every `ε > 0` there is `η > 0` such
that every `T : F → G` differentiable at the points of the `C k` and within `η` of `a` there in
value and derivative has `g ∘ T` `C¹`-close to `g ∘ a` within `ε` along `(e, C)`. -/
theorem SymplecticGeometry.exists_pos_c1CloseInCharts_comp {κ : Type*} [Finite κ] {g : G → N}
    {W : Set G} (hWo : IsOpen W) (hg : ContMDiffOn 𝓘(𝕜, G) 𝓘(𝕜, E) 1 g W)
    {e : κ → OpenPartialHomeomorph N E} (he : ∀ k, e k ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) 1 N)
    {C : κ → Set F}
    (hC : ∀ k, IsCompact (C k)) {a : F → G} (hda : ∀ k, ∀ x ∈ C k, DifferentiableAt 𝕜 a x)
    (hDa : ∀ k, ContinuousOn (fderiv 𝕜 a) (C k))
    (haW : ∀ k, MapsTo a (C k) (W ∩ g ⁻¹' (e k).source)) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ T : F → G, (∀ k, ∀ x ∈ C k, DifferentiableAt 𝕜 T x) →
      (∀ k, ∀ x ∈ C k, ‖T x - a x‖ < η) →
      (∀ k, ∀ x ∈ C k, ‖fderiv 𝕜 T x - fderiv 𝕜 a x‖ < η) →
      C1CloseInCharts 𝕜 e C ε (g ∘ a) (g ∘ T) := by
  -- in each chart, an `η k` that works, from `e k ∘ g` being `C¹` on the open set
  -- `W ∩ g ⁻¹' (e k).source`
  have hk (k : κ) := (hC k).exists_pos_forall_mem_and_norm_comp_sub_lt (hda k) (hDa k)
    (hg.continuousOn.isOpen_inter_preimage hWo (e k).open_source) (haW k)
    (hg.contDiffOn_extend_comp_of_mem_maximalAtlas (he k)) hε
  -- a common lower bound `η₀` for the `η k`
  choose η hη H using hk
  obtain ⟨η₀, hη₀, hη₀η⟩ := Filter.Tendsto.exists_gt_forall_le (by simp [Filter.cofinite_eq_bot]) hη
  refine ⟨η₀, hη₀, fun T hT hTa hDTa ↦ c1CloseInCharts_def.2 fun k x hx ↦ ?_⟩
  obtain ⟨hTW, h0, h1⟩ := H k T (hT k) (fun x hx ↦ (hTa k x hx).trans_le (hη₀η k))
    (fun x hx ↦ (hDTa k x hx).trans_le (hη₀η k)) x hx
  exact ⟨hTW.2, h0, h1⟩

end CompNear

section Family

/-! ### The variation of a family of maps, read in a chart -/

open Filter Topology

variable {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace 𝕜 EN] [TopologicalSpace HN]
  {IN : ModelWithCorners 𝕜 EN HN} [TopologicalSpace N] [ChartedSpace HN N]

/-- Let `f : 𝕜 → N → M` be a family of maps, jointly `C¹` at `(t, x)`, and let `f t x` lie in the
source of the extended chart of `M` at `p`. Then for `y` near `x`, the derivative at `t` of the
reading `s ↦ extChartAt I p (f s y)` is the variation `∂ₛ f s y` at `s = t` (the manifold
derivative of `s ↦ f s y` on the unit vector) carried by the derivative of the chart. -/
theorem ContMDiffAt.eventually_deriv_extChartAt_apply_eq [IsManifold I 1 M] [IsManifold IN 1 N]
    {f : 𝕜 → N → M} {t : 𝕜} {x : N} {p : M}
    (hf : ContMDiffAt (𝓘(𝕜).prod IN) I 1 (Function.uncurry f) (t, x))
    (hp : f t x ∈ (extChartAt I p).source) :
    ∀ᶠ y in 𝓝 x, deriv (fun s ↦ extChartAt I p (f s y)) t =
      mfderiv I 𝓘(𝕜, E) (extChartAt I p) (f t y) (mfderiv 𝓘(𝕜) I (fun s ↦ f s y) t (1 : 𝕜)) := by
  have ht : Tendsto (fun y : N ↦ (t, y)) (𝓝 x) (𝓝 (t, x)) :=
    (continuous_const.prodMk continuous_id).tendsto' _ _ rfl
  filter_upwards [ht.eventually ((contMDiffAt_iff_contMDiffAt_nhds (by decide)).1 hf),
    hf.curry_right.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source p).mem_nhds hp)] with y hy hs
  rw [← fderiv_apply_one_eq_deriv]
  exact hy.curry_left.continuousAt.fderiv_extChartAt_comp_apply hs 1

end Family

section Slice

/-! ### Vertical vectors on a manifold modelled on a product -/

open Filter Topology

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [NormedAddCommGroup E₂]
  [NormedSpace 𝕜 E₂] {J : ModelWithCorners 𝕜 (E₁ × E₂) H}

/-- On a manifold modelled on a product `E₁ × E₂`, let `p` be the image of `y` in the extended
chart at `y`. The slice `u ↦ (extChartAt J y).symm (p.1, u)` of the inverse of that chart is
continuous at `p.2`. -/
theorem continuousAt_extChartAt_symm_slice (y : M) :
    ContinuousAt (fun u : E₂ ↦ (extChartAt J y).symm ((extChartAt J y y).1, u))
      (extChartAt J y y).2 :=
  ContinuousAt.comp (g := (extChartAt J y).symm) (f := fun u : E₂ ↦ ((extChartAt J y y).1, u))
    (continuousAt_extChartAt_symm y) (continuous_const.prodMk continuous_id).continuousAt

/-- On a boundaryless manifold modelled on a product `E₁ × E₂`, let `g` be a map into a normed
space, differentiable at `y`, and let `p` be the image of `y` in the extended chart at `y`. If,
near `p.2`, the slice `u ↦ g ((extChartAt J y).symm (p.1, u))` agrees with a map `m`
differentiable at `p.2`, then the differential of `g` at `y` sends a vector `v` with `v.1 = 0` to
the derivative of `m` at `p.2` applied to `v.2`. -/
theorem MDifferentiableAt.mfderiv_apply_eq_fderiv_of_eventuallyEq_slice [J.Boundaryless]
    {g : M → F} (hg : MDifferentiableAt J 𝓘(𝕜, F) g y) {m : E₂ → F}
    (hm : DifferentiableAt 𝕜 m (extChartAt J y y).2)
    (heq : (fun u ↦ g ((extChartAt J y).symm ((extChartAt J y y).1, u))) =ᶠ[𝓝 (extChartAt J y y).2]
      m)
    (v : E₁ × E₂) (hv : v.1 = 0) :
    mfderiv J 𝓘(𝕜, F) g y v = fderiv 𝕜 m (extChartAt J y y).2 v.2 := by
  set p := extChartAt J y y
  -- With a normed space as target, the coordinate expression is `g` after the inverse chart.
  have hw : writtenInExtChartAt J 𝓘(𝕜, F) y g = g ∘ (extChartAt J y).symm := by
    simp [writtenInExtChartAt]
  have hd : DifferentiableAt 𝕜 (g ∘ (extChartAt J y).symm) p := by
    rw [← hw]
    exact hg.differentiableAt_writtenInExtChartAt
  have h1 := hd.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := 𝕜) p.1 p.2)
  have h2 := hm.hasFDerivAt.congr_of_eventuallyEq heq
  rw [← hg.fderiv_writtenInExtChartAt, hw, show v = (0, v.2) from Prod.ext hv rfl]
  exact congrArg (· v.2) (h1.unique h2)

variable {𝕜' : Type*} [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜'] [NormedSpace 𝕜' F]
  [IsScalarTower 𝕜 𝕜' F] {J' : ModelWithCorners 𝕜 (E₁ × 𝕜') H}

/-- On a boundaryless manifold over `𝕜` modelled on a product `E₁ × 𝕜'`, where `𝕜'` is a normed
field over `𝕜`, let `g` be a map into a normed space over `𝕜'`, differentiable at `y`, and let
`p` be the image of `y` in the extended chart at `y`. If, near `p.2`, the slice
`u ↦ g ((extChartAt J' y).symm (p.1, u))` agrees with a map `m` that is `𝕜'`-differentiable at
`p.2`, then the differential of `g` at `y` sends a vector `v` with `v.1 = 0` to
`v.2 • deriv m p.2`. -/
theorem MDifferentiableAt.mfderiv_apply_eq_smul_deriv_of_eventuallyEq_slice [J'.Boundaryless]
    {g : M → F} (hg : MDifferentiableAt J' 𝓘(𝕜, F) g y) {m : 𝕜' → F}
    (hm : DifferentiableAt 𝕜' m (extChartAt J' y y).2)
    (heq : (fun u ↦ g ((extChartAt J' y).symm ((extChartAt J' y y).1, u))) =ᶠ[𝓝
      (extChartAt J' y y).2] m)
    (v : E₁ × 𝕜') (hv : v.1 = 0) :
    (mfderiv J' 𝓘(𝕜, F) g y v : F) = v.2 • deriv m (extChartAt J' y y).2 := by
  rw [hg.mfderiv_apply_eq_fderiv_of_eventuallyEq_slice (hm.restrictScalars 𝕜) heq v hv,
    hm.fderiv_restrictScalars_eq_smul_deriv 𝕜]

end Slice

end
