/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Measure
public import TauCeti.Geometry.Manifold.RegularValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import SymplecticGeometry.Geometry.Manifold.RegularValue.Basic
import TauCeti.Geometry.Manifold.Sard.Transversality.Basic

/-!
# Generic slices of a submersive family miss a countable set

Let `F : M × S → N` be a `C^k` family, `k ≥ 1`, of maps between manifolds without boundary over
finite-dimensional models, with `M` second countable, and suppose `dim M < dim N`. Let `P` be a
countable subset of `N` such that `F` is a submersion at every point of `F⁻¹(P)`. Then the
parameters `s` whose slice `F (·, s)` meets `P` form a null set of `S`
(`ContMDiff.isNullSet_setOf_exists_mem_of_finrank_lt`).

## Proof

A point `c` of `N` is the image of the constant map to `c` from the zero-dimensional space. A
submersion is transverse to every map, and the dimension of `M` plus that of the zero space is
less than that of `N`, so by Tau Ceti's `ContMDiff.isNullSet_setOf_exists_eq_of_finrank_add_lt`
the parameters whose slice meets `c` form a null set. A countable union of null sets is null
(`TauCeti.IsNullSet.biUnion`).

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], 2nd ed., Theorem 6.35 (the parametric
  transversality theorem).
-/

public section

open Module Set TauCeti
open scoped Manifold ContDiff

variable {EM HM M ES HS S EN HN N : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {IM : ModelWithCorners ℝ EM HM} {IS : ModelWithCorners ℝ ES HS}
  {IN : ModelWithCorners ℝ EN HN}
  [TopologicalSpace M] [ChartedSpace HM M] [TopologicalSpace S] [ChartedSpace HS S]
  [TopologicalSpace N] [ChartedSpace HN N]
  [IM.Boundaryless] [IS.Boundaryless] [IN.Boundaryless]
  [FiniteDimensional ℝ EM] [FiniteDimensional ℝ ES] [FiniteDimensional ℝ EN]
  {k : ℕ∞ω} [IsManifold IM k M] [IsManifold IS k S] [IsManifold IN k N]

/-- **Generic slices of a submersive family miss a countable set.** Let `F : M × S → N` be a
`C^k` map, `k ≥ 1`, between manifolds without boundary over finite-dimensional models, with `M`
second countable and `dim M < dim N`, and let `P ⊆ N` be a countable set such that `F` is a
submersion at every point of `F⁻¹(P)`. Then the parameters `s` for which `F (x, s) ∈ P` for
some `x` form a null set of `S`. -/
theorem ContMDiff.isNullSet_setOf_exists_mem_of_finrank_lt [SecondCountableTopology M]
    [MeasurableSpace ES] [BorelSpace ES] {F : M × S → N}
    (hF : ContMDiff (IM.prod IS) IN k F) (hk : 1 ≤ k) (hdim : finrank ℝ EM < finrank ℝ EN)
    {P : Set N} (hreg : ∀ p, F p ∈ P → IsRegularPoint (IM.prod IS) IN F p) (hP : P.Countable) :
    IsNullSet IS {s | ∃ x, F (x, s) ∈ P} := by
  -- A point `c` of `N` is the image of the constant map from the zero space.
  have hpt (c : N) (hc : c ∈ P) :
      IsNullSet IS {s | ∃ p : M × EuclideanSpace ℝ (Fin 0), F (p.1, s) = c} :=
    hF.isNullSet_setOf_exists_eq_of_finrank_add_lt (IZ := 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)))
      (contMDiff_const (c := c)) hk (by simpa using hdim) fun p hp ↦
        (hreg p.1 (hp ▸ hc)).range_mfderiv_sup_eq_top _
  refine (IsNullSet.biUnion hP fun c hc ↦ hpt c hc).mono ?_
  rintro s ⟨x, hx⟩
  exact mem_iUnion₂.2 ⟨_, hx, (x, 0), rfl⟩
