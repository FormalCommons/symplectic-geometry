/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Slices of a family of maps read in charts

Let `P` be a topological space and `f : P × X → M` a family of maps between manifolds, indexed by
`p ∈ P`, with slices `f (p, ·)` differentiable near `(p₀, z₀)`. Read in the extended charts at
`z₀` and at `f (p₀, z₀)`, the family becomes
`F (p, u) = extChartAt J (f (p₀, z₀)) (f (p, (extChartAt I z₀).symm u))`, a family of maps between
model spaces. This file computes the derivatives of the slices `F (p, ·)` and shows that they
have the properties that an implicit function theorem with a topological parameter, such as
`SymplecticGeometry.exists_continuousOn_zero_continuation`, asks of them.

At a point `x` of the source of the chart at `x₀` whose chart image is an interior point of
`range I`, a map `g : X → M` differentiable at `x`, read in the extended charts at `x₀` and `y`,
has a Fréchet derivative at the chart image of `x`: the differential of `g` at `x` composed with
the tangent coordinate changes of the two charts
(`MDifferentiableAt.hasFDerivAt_extChartAt_comp_comp_extChartAt_symm`). This is Tau Ceti's
`ContinuousAt.fderivWithin_extChartAt_comp_extChartAt_symm`, which computes the derivative within
`range I`, made a derivative in a neighbourhood. Over a model without boundary every point is
such a point, and Tau Ceti's `MDifferentiableAt.fderiv_writtenInExtChartAt_eq_inTangentCoordinates`
gives the derivative in that case.

For the family `f`, and `z₀` an interior point of `X`, it follows that near
`(p₀, extChartAt I z₀ z₀)` the slice `F (p, ·)` has at `u` the derivative `F' (p, u)`, the
differential of `f (p, ·)` at `(extChartAt I z₀).symm u` read in the tangent coordinates at
`(p₀, z₀)` and `f (p₀, z₀)` (`SymplecticGeometry.eventually_hasFDerivAt_extChartAt_slice`). If the
differentials of the slices are continuous at `(p₀, z₀)` in these tangent coordinates, then `F'`
is continuous at `(p₀, extChartAt I z₀ z₀)`
(`SymplecticGeometry.continuousAt_inTangentCoordinates_slice_extChartAt_symm`), and at that point
it is the differential of `f (p₀, ·)` at `z₀` (`SymplecticGeometry.inTangentCoordinates_self`). If
`f` is continuous at `(p₀, z₀)` and continuous in `p` near it, then so is `F` in `p` near
`(p₀, extChartAt I z₀ z₀)` (`SymplecticGeometry.eventually_continuousAt_extChartAt_slice`).

A map `g : X → M` is the case of a family over a one-point parameter space.

## Main results

* `MDifferentiableAt.hasFDerivAt_extChartAt_comp_comp_extChartAt_symm`: the derivative of a map
  read in charts, at the chart image of a point that is interior in the model.
* `SymplecticGeometry.eventually_hasFDerivAt_extChartAt_slice`: the derivatives of the slices of a
  family read in charts.
* `SymplecticGeometry.continuousAt_inTangentCoordinates_slice_extChartAt_symm`: their continuity.
* `SymplecticGeometry.inTangentCoordinates_self`: tangent coordinates at the base point.
* `SymplecticGeometry.eventually_continuousAt_extChartAt_slice`: continuity of the family read in
  charts in the parameter.

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], Chapter 3.
-/

public section

open Bundle Filter Set Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 F H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I 1 X] [IsManifold J 1 M]

/-- Let `g : X → M` be differentiable at `x`, a point of the source of the extended chart at
`x₀` whose chart image is an interior point of `range I`, and let `g x` lie in the source of the
extended chart at `y`. Then `g` read in these charts has at the chart image of `x` the Fréchet
derivative `T₂ ∘ dg_x ∘ T₁`, where `T₁` and `T₂` are the tangent coordinate changes at `x` from the
chart at `x₀` to the chart at `x`, and at `g x` from the chart at `g x` to the chart at `y`. -/
theorem MDifferentiableAt.hasFDerivAt_extChartAt_comp_comp_extChartAt_symm {g : X → M} {x x₀ : X}
    {y : M} (hg : MDifferentiableAt I J g x) (hx : x ∈ (extChartAt I x₀).source)
    (hgx : g x ∈ (extChartAt J y).source) (hint : extChartAt I x₀ x ∈ interior (range I)) :
    HasFDerivAt (extChartAt J y ∘ g ∘ (extChartAt I x₀).symm)
      (tangentCoordChange J (g x) y (g x) ∘L mfderiv I J g x ∘L tangentCoordChange I x₀ x x :
        E →L[𝕜] F) (extChartAt I x₀ x) := by
  have hd := ((mdifferentiableAt_iff_of_mem_source (by rwa [← extChartAt_source I])
    (by rwa [← extChartAt_source J])).1 hg).2
  have h := hd.hasFDerivWithinAt.hasFDerivAt (mem_interior_iff_mem_nhds.1 hint)
  rwa [hg.continuousAt.fderivWithin_extChartAt_comp_extChartAt_symm hx hgx] at h

namespace SymplecticGeometry

/-- A family of linear maps between tangent spaces, read in the tangent coordinates at its own
base point, is the map at that point. -/
@[simp]
theorem inTangentCoordinates_self {N : Type*} (f : N → X) (g : N → M)
    (ϕ : Π x : N, TangentSpace I (f x) →L[𝕜] TangentSpace J (g x)) (x₀ : N) :
    inTangentCoordinates I J f g ϕ x₀ x₀ = ϕ x₀ := by
  ext v
  rw [inTangentCoordinates_eq f g ϕ (mem_chart_source H (f x₀)) (mem_chart_source H' (g x₀))]
  exact ((tangentBundleCore J M).coordChange_self _ _ (mem_achart_source H' (g x₀)) _).trans
    (congrArg (ϕ x₀) ((tangentBundleCore I X).coordChange_self _ _ (mem_achart_source H (f x₀)) v))

variable {P : Type*} [TopologicalSpace P]

omit [IsManifold I 1 X] [IsManifold J 1 M] in
/-- The map `(p, u) ↦ (p, (extChartAt I z₀).symm u)` on `P × E` is continuous at
`(p₀, extChartAt I z₀ z₀)`. -/
theorem continuousAt_prodMk_extChartAt_symm (p₀ : P) (z₀ : X) :
    ContinuousAt (fun q : P × E ↦ (q.1, (extChartAt I z₀).symm q.2)) (p₀, extChartAt I z₀ z₀) :=
  continuousAt_fst.prodMk
    ((continuousAt_extChartAt_symm z₀).comp (x := (p₀, extChartAt I z₀ z₀)) continuousAt_snd)

/-- Let `f : P × X → M` be continuous at `(p₀, z₀)`, with `z₀` an interior point of `X`, and let
the slices `f (p, ·)` be differentiable at `z` for `(p, z)` near `(p₀, z₀)`. Read `f` in the
extended charts at `z₀` and at `f (p₀, z₀)`. Then for `(p, u)` near `(p₀, extChartAt I z₀ z₀)`,
the slice `u ↦ extChartAt J (f (p₀, z₀)) (f (p, (extChartAt I z₀).symm u))` has at `u` the
derivative of `f (p, ·)` at `(extChartAt I z₀).symm u`, read in the tangent coordinates at
`(p₀, z₀)` and at `f (p₀, z₀)`. -/
theorem eventually_hasFDerivAt_extChartAt_slice
    {f : P × X → M} {p₀ : P} {z₀ : X} (hf : ContinuousAt f (p₀, z₀))
    (hd : ∀ᶠ q in 𝓝 (p₀, z₀), MDifferentiableAt I J (fun z ↦ f (q.1, z)) q.2)
    (hz₀ : I.IsInteriorPoint z₀) :
    ∀ᶠ q in 𝓝 (p₀, extChartAt I z₀ z₀),
      HasFDerivAt (fun u ↦ extChartAt J (f (p₀, z₀)) (f (q.1, (extChartAt I z₀).symm u)))
        (inTangentCoordinates I J Prod.snd f (fun q ↦ mfderiv I J (fun z ↦ f (q.1, z)) q.2)
          (p₀, z₀) (q.1, (extChartAt I z₀).symm q.2)) q.2 := by
  have hΦ := (continuousAt_prodMk_extChartAt_symm (I := I) p₀ z₀).tendsto
  simp only [extChartAt_to_inv] at hΦ
  have htgt := I.isInteriorPoint_iff.1 hz₀
  filter_upwards [hΦ.eventually hd,
    hΦ.eventually (hf.eventually_mem (extChartAt_source_mem_nhds (I := J) _)),
    continuousAt_snd.eventually_mem (mem_interior_iff_mem_nhds.1 htgt),
    continuousAt_snd.eventually_mem (isOpen_interior.mem_nhds hz₀)] with q hdq hsrc htq hint
  have hx := (extChartAt I z₀).map_target htq
  have e := (extChartAt I z₀).right_inv htq
  have h := hdq.hasFDerivAt_extChartAt_comp_comp_extChartAt_symm hx hsrc (by rwa [e])
  rw [e] at h
  rw [inTangentCoordinates_eq Prod.snd f _ (by rwa [← extChartAt_source I])
    (by rwa [← extChartAt_source J])]
  exact h

/-- If the differentials of the slices `f (p, ·)` of `f : P × X → M`, read in the tangent
coordinates at `(p₀, z₀)` and `f (p₀, z₀)`, are continuous at `(p₀, z₀)`, then so is their reading
at `(p, (extChartAt I z₀).symm u)` as a function of `(p, u)` at `(p₀, extChartAt I z₀ z₀)`. -/
theorem continuousAt_inTangentCoordinates_slice_extChartAt_symm {f : P × X → M} {p₀ : P}
    {z₀ : X} (hc : ContinuousAt (fun q ↦ inTangentCoordinates I J Prod.snd f
      (fun q ↦ mfderiv I J (fun z ↦ f (q.1, z)) q.2) (p₀, z₀) q) (p₀, z₀)) :
    ContinuousAt (fun q : P × E ↦ inTangentCoordinates I J Prod.snd f
      (fun q ↦ mfderiv I J (fun z ↦ f (q.1, z)) q.2) (p₀, z₀)
        (q.1, (extChartAt I z₀).symm q.2)) (p₀, extChartAt I z₀ z₀) :=
  hc.comp_of_eq (continuousAt_prodMk_extChartAt_symm p₀ z₀)
    (by rw [extChartAt_to_inv])

omit [IsManifold I 1 X] [IsManifold J 1 M] in
/-- Let `f : P × X → M` be continuous at `(p₀, z₀)`, and continuous in `p` at `(p, z)` for
`(p, z)` near `(p₀, z₀)`. Then `p ↦ extChartAt J (f (p₀, z₀)) (f (p, (extChartAt I z₀).symm u))`
is continuous at `p` for `(p, u)` near `(p₀, extChartAt I z₀ z₀)`. -/
theorem eventually_continuousAt_extChartAt_slice {f : P × X → M} {p₀ : P} {z₀ : X}
    (hf : ContinuousAt f (p₀, z₀))
    (hp : ∀ᶠ q in 𝓝 (p₀, z₀), ContinuousAt (fun p ↦ f (p, q.2)) q.1) :
    ∀ᶠ q in 𝓝 (p₀, extChartAt I z₀ z₀),
      ContinuousAt (fun p ↦ extChartAt J (f (p₀, z₀)) (f (p, (extChartAt I z₀).symm q.2))) q.1 := by
  have hΦ := (continuousAt_prodMk_extChartAt_symm (I := I) p₀ z₀).tendsto
  simp only [extChartAt_to_inv] at hΦ
  filter_upwards [hΦ.eventually hp,
    hΦ.eventually (hf.eventually_mem (extChartAt_source_mem_nhds (I := J) _))] with q hpq hsrc
  exact ContinuousAt.comp (f := fun p ↦ f (p, (extChartAt I z₀).symm q.2))
    (continuousAt_extChartAt' hsrc) hpq

end SymplecticGeometry

end
