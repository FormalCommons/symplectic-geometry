/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Chart

/-!
# Slices of a family of maps read in charts

Let `P` be a topological space and `f : P × X → M` a family of maps between manifolds, indexed by
`p ∈ P`, with slices `f (p, ·)` differentiable near `(p₀, z₀)`. Read in the extended charts at
`z₀` and at `f (p₀, z₀)`, the family becomes
`F (p, u) = extChartAt J (f (p₀, z₀)) (f (p, (extChartAt I z₀).symm u))`, a family of maps between
model spaces. This file computes the derivatives of the slices `F (p, ·)` and shows that they
have the properties that an implicit function theorem with a topological parameter, such as
`SymplecticGeometry.exists_continuousOn_zero_continuation`, asks of them.

For the family `f`, and `z₀` an interior point of `X`, it follows that near
`(p₀, extChartAt I z₀ z₀)` the slice `F (p, ·)` has at `u` the derivative `F' (p, u)`, the
differential of `f (p, ·)` at `(extChartAt I z₀).symm u` read in the tangent coordinates at
`(p₀, z₀)` and `f (p₀, z₀)` (`SymplecticGeometry.eventually_hasFDerivAt_extChartAt_slice`). If the
differentials of the slices are continuous at `(p₀, z₀)` in these tangent coordinates, then `F'`
is continuous at `(p₀, extChartAt I z₀ z₀)`
(`SymplecticGeometry.continuousAt_inTangentCoordinates_slice_extChartAt_symm`), and at that point
it is the differential of `f (p₀, ·)` at `z₀`, by Mathlib's `extChartAt_to_inv` and Tau Ceti's
`TauCeti.Manifold.inTangentCoordinates_eq_self_of_eq`. Conversely, if the derivatives of the
slices `F (p, ·)` are continuous at `(p₀, extChartAt I z₀ z₀)`, then the differentials in tangent
coordinates are continuous at `(p₀, z₀)`, by uniqueness of the derivative
(`SymplecticGeometry.continuousAt_inTangentCoordinates_slice_of_continuousAt_fderiv`). If
`f` is continuous at `(p₀, z₀)` and continuous in `p` near it, then so is `F` in `p` near
`(p₀, extChartAt I z₀ z₀)` (`SymplecticGeometry.eventually_continuousAt_extChartAt_slice`).

A map `g : X → M` is the case of a family over a one-point parameter space.

## Main results

* `SymplecticGeometry.continuousAt_comp_prodMk_extChartAt_symm_iff`: a map on `P × X` is
  continuous at `(p₀, z₀)` if and only if its reading in the extended chart at `z₀` is.
* `SymplecticGeometry.eventually_hasFDerivAt_extChartAt_slice`: the derivatives of the slices of a
  family read in charts.
* `SymplecticGeometry.continuousAt_inTangentCoordinates_slice_extChartAt_symm`: their continuity.
* `SymplecticGeometry.continuousAt_inTangentCoordinates_slice_of_continuousAt_fderiv`: conversely,
  continuity of the derivatives of the slices read in charts gives that of the differentials in
  tangent coordinates.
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

namespace SymplecticGeometry

variable {P : Type*} [TopologicalSpace P]

omit [IsManifold I 1 X] [IsManifold J 1 M] in
/-- The map `(p, u) ↦ (p, (extChartAt I z₀).symm u)` on `P × E` is continuous at
`(p₀, extChartAt I z₀ z₀)`. -/
theorem continuousAt_prodMk_extChartAt_symm (p₀ : P) (z₀ : X) :
    ContinuousAt (fun q : P × E ↦ (q.1, (extChartAt I z₀).symm q.2)) (p₀, extChartAt I z₀ z₀) :=
  continuousAt_fst.prodMk
    ((continuousAt_extChartAt_symm z₀).comp (x := (p₀, extChartAt I z₀ z₀)) continuousAt_snd)

omit [IsManifold I 1 X] [IsManifold J 1 M] in
/-- A map `g : P × X → Y` is continuous at `(p₀, z₀)` if and only if its reading
`(p, u) ↦ g (p, (extChartAt I z₀).symm u)` in the extended chart at `z₀` is continuous at
`(p₀, extChartAt I z₀ z₀)`. -/
theorem continuousAt_comp_prodMk_extChartAt_symm_iff {Y : Type*} [TopologicalSpace Y]
    {g : P × X → Y} {p₀ : P} {z₀ : X} :
    ContinuousAt (fun q : P × E ↦ g (q.1, (extChartAt I z₀).symm q.2))
      (p₀, extChartAt I z₀ z₀) ↔ ContinuousAt g (p₀, z₀) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_of_eq (continuousAt_prodMk_extChartAt_symm p₀ z₀)
    (by rw [extChartAt_to_inv])⟩
  have hΨ : ContinuousAt (fun q : P × X ↦ (q.1, extChartAt I z₀ q.2)) (p₀, z₀) :=
    continuousAt_id.prodMap (continuousAt_extChartAt z₀)
  refine (h.comp (f := fun q : P × X ↦ (q.1, extChartAt I z₀ q.2)) hΨ).congr ?_
  filter_upwards [continuousAt_snd.eventually_mem (extChartAt_source_mem_nhds (I := I) z₀)]
    with q hq
  simp only [Function.comp_apply, (extChartAt I z₀).left_inv hq]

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

/-- A converse of `continuousAt_inTangentCoordinates_slice_extChartAt_symm`. Let `f : P × X → M`
be continuous at `(p₀, z₀)`, with `z₀` an interior point of `X`, and let the slices `f (p, ·)` be
differentiable at `z` for `(p, z)` near `(p₀, z₀)`. If the derivative
`(p, u) ↦ fderiv 𝕜 (fun u ↦ F (p, u)) u` of the slices of the family read in charts,
`F (p, u) = extChartAt J (f (p₀, z₀)) (f (p, (extChartAt I z₀).symm u))`, is continuous at
`(p₀, extChartAt I z₀ z₀)`, then the differentials of the slices `f (p, ·)`, read in the tangent
coordinates at `(p₀, z₀)` and `f (p₀, z₀)`, are continuous at `(p₀, z₀)`. -/
theorem continuousAt_inTangentCoordinates_slice_of_continuousAt_fderiv
    {f : P × X → M} {p₀ : P} {z₀ : X} (hf : ContinuousAt f (p₀, z₀))
    (hd : ∀ᶠ q in 𝓝 (p₀, z₀), MDifferentiableAt I J (fun z ↦ f (q.1, z)) q.2)
    (hz₀ : I.IsInteriorPoint z₀)
    (hF : ContinuousAt (fun q : P × E ↦ fderiv 𝕜
      (fun u ↦ extChartAt J (f (p₀, z₀)) (f (q.1, (extChartAt I z₀).symm u))) q.2)
      (p₀, extChartAt I z₀ z₀)) :
    ContinuousAt (fun q ↦ inTangentCoordinates I J Prod.snd f
      (fun q ↦ mfderiv I J (fun z ↦ f (q.1, z)) q.2) (p₀, z₀) q) (p₀, z₀) :=
  continuousAt_comp_prodMk_extChartAt_symm_iff.1
    (hF.congr ((eventually_hasFDerivAt_extChartAt_slice hf hd hz₀).mono fun _ h ↦ h.fderiv))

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
