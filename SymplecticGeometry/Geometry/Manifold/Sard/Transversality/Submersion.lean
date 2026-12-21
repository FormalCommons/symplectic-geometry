/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Measure
public import TauCeti.Geometry.Manifold.RegularValue
import SymplecticGeometry.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Sard.Transversality.Basic

/-!
# Generic slices of a submersive family are transverse to a map

Let `F : M × S → N` be a `C^n` family of maps between manifolds without boundary over
finite-dimensional models, and `g : Z → N` a `C^n` map, with `M` and `Z` second countable and
`n > dim M + dim Z - dim N`, `n ≥ 1`. If `F` is a submersion at every point that it maps into the
range of `g`, then the parameters `s` for which the slice `F (·, s)` fails to be transverse to
`g` form a null set of `S` (`ContMDiff.isNullSet_setOf_exists_not_transverse_of_isRegularPoint`).

The transversality condition is stated with the tangent image of `g` first, as the library's
other transversality conditions are, and compares the two tangent images in the model space of
`N`, without Mathlib's identification `tangentSpaceCast` of the tangent spaces at the equal
points `g z` and `F (x, s)`.

## Proof

A submersion is transverse to every map, so Tau Ceti's
`ContMDiff.isNullSet_setOf_exists_not_transverse_of_secondCountableTopology` applies. Its
conclusion composes the derivative of `g` with `tangentSpaceCast`, which does not change the
range (`range_tangentSpaceCast_comp`).

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], 2nd ed., Theorem 6.35 (the parametric
  transversality theorem).
-/

public section

open Module Set TauCeti
open scoped Manifold ContDiff

variable {EM HM M ES HS S EN HN N EZ HZ Z : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [TopologicalSpace HZ]
  {IM : ModelWithCorners ℝ EM HM} {IS : ModelWithCorners ℝ ES HS}
  {IN : ModelWithCorners ℝ EN HN} {IZ : ModelWithCorners ℝ EZ HZ}
  [TopologicalSpace M] [ChartedSpace HM M] [TopologicalSpace S] [ChartedSpace HS S]
  [TopologicalSpace N] [ChartedSpace HN N] [TopologicalSpace Z] [ChartedSpace HZ Z]
  [IM.Boundaryless] [IS.Boundaryless] [IN.Boundaryless] [IZ.Boundaryless]
  [FiniteDimensional ℝ EM] [FiniteDimensional ℝ ES] [FiniteDimensional ℝ EN]
  [FiniteDimensional ℝ EZ]
  {n : ℕ∞ω} [IsManifold IM n M] [IsManifold IS n S] [IsManifold IN n N] [IsManifold IZ n Z]

/-- **Parametric transversality for a submersive family.** Let `F : M × S → N` be a `C^n` family
of maps and `g : Z → N` a `C^n` map between manifolds without boundary over finite-dimensional
models, with `M` and `Z` second countable and `n > dim M + dim Z - dim N`, `n ≥ 1`. If `F` is a
submersion at every point that it maps into the range of `g`, then the parameters `s` for which
the slice `F (·, s)` meets `g` at a pair of points `(x, z)` where the tangent images of `g` and
of the slice do not span the tangent space of `N` form a null set of `S`. -/
theorem ContMDiff.isNullSet_setOf_exists_not_transverse_of_isRegularPoint
    [SecondCountableTopology M] [SecondCountableTopology Z] [MeasurableSpace ES] [BorelSpace ES]
    {F : M × S → N} {g : Z → N} (hF : ContMDiff (IM.prod IS) IN n F) (hg : ContMDiff IZ IN n g)
    (hk : ((finrank ℝ EM + finrank ℝ EZ - finrank ℝ EN + 1 : ℕ) : ℕ∞ω) ≤ n)
    (hreg : ∀ p, F p ∈ range g → IsRegularPoint (IM.prod IS) IN F p) :
    IsNullSet IS {s | ∃ p : M × Z, F (p.1, s) = g p.2 ∧
      (mfderiv IZ IN g p.2).range ⊔ (mfderiv IM IN (fun x ↦ F (x, s)) p.1).range ≠ ⊤} := by
  refine (hF.isNullSet_setOf_exists_not_transverse_of_secondCountableTopology hg hk
    fun p hp ↦ by
      rw [LinearMap.range_eq_top.2 (isRegularPoint_iff.1 (hreg p.1 ⟨p.2, hp.symm⟩)),
        top_sup_eq]).mono ?_
  rintro s ⟨p, hp, hne⟩
  refine ⟨p, hp, fun htop ↦ hne ?_⟩
  rw [range_tangentSpaceCast_comp] at htop
  exact (sup_comm _ _).trans htop
