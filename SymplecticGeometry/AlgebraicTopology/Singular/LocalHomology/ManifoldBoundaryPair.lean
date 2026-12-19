/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.System
public import TauCeti.Topology.Stratification.CellLike
import Mathlib.LinearAlgebra.Dimension.Constructions
import SymplecticGeometry.Geometry.Manifold.Instances.FunctionalHalfSpace
import SymplecticGeometry.Topology.Category.TopPair
import SymplecticGeometry.Topology.Constructions.ULift
import SymplecticGeometry.Topology.Stratification.ManifoldBoundaryPair
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Basic
import TauCeti.AlgebraicTopology.Singular.LocalHomology.HalfSpace
import TauCeti.Topology.Stratification.Dimension

/-!
# Local homology of a topological manifold with boundary at a point

Let `(Y, B)` be a topological manifold with boundary of dimension `n` inside a space `X`, in the
sense of Tau Ceti's `TauCeti.IsManifoldBoundaryPair Y B n`, and let `y ∈ Y`. This file computes
the local homology `Hₖ(Y, Y ∖ {y})`, with coefficients in an object `R` of an abelian category:

* at a point of the boundary `B` it vanishes in every degree
  (`TauCeti.IsManifoldBoundaryPair.isZero_localHomology_of_mem`);
* at a point of `Y ∖ B` it vanishes in every degree other than `n`
  (`TauCeti.IsManifoldBoundaryPair.isZero_localHomology_of_notMem`), and in degree `n` it is
  isomorphic to `R` (`TauCeti.IsManifoldBoundaryPair.nonempty_localHomology_iso_of_notMem`).
  Such a point exists only when `n ≥ 0` (`TauCeti.IsManifoldBoundaryPair.nonneg`).

The charts of `IsManifoldBoundaryPair` take values in `ℝᵐ` and in `EuclideanHalfSpace (m + 1)`,
in the universe `0`. They are read in `ULift (EuclideanSpace ℝ (Fin m))` and in the half-space of
the first coordinate `SymplecticGeometry.euclideanHalfSpaceFunctional` on it, in the universe of
`X`, where Tau Ceti's computations through a chart apply
(`TauCeti.singularHomologyComplSingletonIsoOfChart`,
`TauCeti.isZero_localHomology_halfSpace_singleton`,
`TauCeti.isZero_singularHomology_complSingleton_of_ne` and
`TauCeti.singularHomologyComplSingletonFinrankIso`). These ask the space to be `T₁`, which a
manifold with boundary always is (`TauCeti.IsManifoldBoundaryPair.t1Space`), so no separation
axiom is assumed. The boundary case follows the proof of Tau Ceti's
`TauCeti.isZero_localHomology_singleton_of_mem_source_halfSpace_of_eq_zero`, which asks the
space to be Hausdorff.

The same results are stated for the pair `(Y, Y ∩ {y}ᶜ)` of subsets of `X`
(`TopPair.ofInclusion`), the form in which the pairs of closed strata
`SymplecticGeometry.stratumPair` are given. It is the pair of the space `Y` and the complement
of `y` (`TopPair.ofSubsetComplSingletonIso`).

## Main results

* `TauCeti.IsManifoldBoundaryPair.isZero_localHomology_of_mem`,
  `TauCeti.IsManifoldBoundaryPair.isZero_localHomology_of_notMem`,
  `TauCeti.IsManifoldBoundaryPair.nonempty_localHomology_iso_of_notMem`: the local homology of
  `Y` at a point.
* `TauCeti.IsManifoldBoundaryPair.isZero_singularHomology_ofInclusion_of_mem`,
  `TauCeti.IsManifoldBoundaryPair.isZero_singularHomology_ofInclusion_of_notMem`,
  `TauCeti.IsManifoldBoundaryPair.nonempty_singularHomology_ofInclusion_iso_of_notMem`: the same
  for the pair `(Y, Y ∩ {y}ᶜ)` of subsets of `X`.
* `TauCeti.IsManifoldBoundaryPair.acyclic_singularChainComplex_ofSubset_compl_singleton_of_mem`:
  when the whole space `X` is a manifold with boundary `B`, the relative chains of
  `(X, X ∖ {x})` are acyclic at a point `x ∈ B`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 3.3: the local homology groups of a
  manifold at a point.
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology

universe w v u

namespace TauCeti

namespace IsManifoldBoundaryPair

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {X : Type w} [TopologicalSpace X] {Y B : Set X} {n : ℤ}

/-- **The local homology of a manifold with boundary vanishes at the boundary.** If `(Y, B)` is a
topological manifold with boundary and `y ∈ B`, then `Hₖ(Y, Y ∖ {y})` vanishes in every degree:
a boundary chart at `y` identifies it with the local homology of a half-space at a point of its
boundary hyperplane. -/
theorem isZero_localHomology_of_mem (h : IsManifoldBoundaryPair Y B n) {y : Y}
    (hyB : (y : X) ∈ B) (k : ℕ) : IsZero (localHomology R {y} k) := by
  have := h.t1Space
  rcases (isManifoldBoundaryPair_iff.1 h).2 y y.property with
    ⟨m, -, e, hy, heB⟩ | ⟨m, -, e, hy, heB⟩
  · exact (heB y hy hyB).elim
  -- Read the boundary chart in the half-space of the first coordinate, in the universe of `X`.
  let ψ : EuclideanHalfSpace (m + 1) ≃ₜ {x : ULift.{w} (EuclideanSpace ℝ (Fin (m + 1))) |
      0 ≤ SymplecticGeometry.euclideanHalfSpaceFunctional (m + 1) x} :=
    Homeomorph.ulift.symm.subtype fun x ↦ by simp
  let e' := e.transHomeomorph ψ
  have hy' : y ∈ e'.source := hy
  refine (isZero_localHomology_halfSpace_singleton R
    (SymplecticGeometry.euclideanHalfSpaceFunctional_ne_zero (m + 1)) ?_ k).of_iso
    (singularHomologyComplSingletonIsoOfChart R e' hy' k)
  rw [OpenPartialHomeomorph.transHomeomorph_apply, Function.comp_apply,
    Homeomorph.subtype_apply_coe, SymplecticGeometry.euclideanHalfSpaceFunctional_apply,
    Homeomorph.coe_ulift_symm]
  exact (heB y hy).1 hyB

/-- **The local homology of a manifold with boundary off the boundary vanishes outside the
dimension.** If `(Y, B)` is an `n`-dimensional topological manifold with boundary and
`y ∈ Y ∖ B`, then `Hₖ(Y, Y ∖ {y})` vanishes for `k ≠ n`. -/
theorem isZero_localHomology_of_notMem (h : IsManifoldBoundaryPair Y B n) {y : Y}
    (hyB : (y : X) ∉ B) {k : ℕ} (hk : (k : ℤ) ≠ n) : IsZero (localHomology R {y} k) := by
  have := h.t1Space
  obtain ⟨m, rfl, e, hy, -⟩ := h.exists_openPartialHomeomorph_of_notMem y.property hyB
  -- The interior chart, read in `ULift (EuclideanSpace ℝ (Fin m))`, in the universe of `X`.
  exact isZero_singularHomology_complSingleton_of_ne R
    (e.transHomeomorph Homeomorph.ulift.symm) hy
    (by rw [finrank_ulift, finrank_euclideanSpace_fin]) (by exact_mod_cast hk)

/-- **The local homology of a manifold with boundary off the boundary in the dimension.** If
`(Y, B)` is an `n`-dimensional topological manifold with boundary and `y ∈ Y ∖ B`, then
`Hₙ(Y, Y ∖ {y})` is isomorphic to `R`, through an interior chart at `y`. -/
theorem nonempty_localHomology_iso_of_notMem (h : IsManifoldBoundaryPair Y B n) {y : Y}
    (hyB : (y : X) ∉ B) {k : ℕ} (hk : (k : ℤ) = n) : Nonempty (localHomology R {y} k ≅ R) := by
  have := h.t1Space
  obtain ⟨m, hm, e, hy, -⟩ := h.exists_openPartialHomeomorph_of_notMem y.property hyB
  obtain rfl : k = m := by omega
  -- The interior chart, read in `ULift (EuclideanSpace ℝ (Fin k))`, in the universe of `X`.
  have hd : Module.finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin k))) = k := by
    rw [finrank_ulift, finrank_euclideanSpace_fin]
  exact ⟨(TopPair.singularHomologyCongrDegreeIso _ R hd).symm ≪≫
    singularHomologyComplSingletonFinrankIso R (e.transHomeomorph Homeomorph.ulift.symm) hy⟩

/-! ### The pair `(Y, Y ∩ {y}ᶜ)` of subsets of `X` -/

/-- **The homology of `(Y, Y ∩ {y}ᶜ)` vanishes at the boundary.** If `(Y, B)` is a topological
manifold with boundary in `X` and `y ∈ B`, then the relative homology of the pair `(Y, Y ∩ {y}ᶜ)`
of subsets of `X` vanishes in every degree. -/
theorem isZero_singularHomology_ofInclusion_of_mem (h : IsManifoldBoundaryPair Y B n) {y : X}
    (hyB : y ∈ B) (k : ℕ) :
    IsZero ((TopPair.ofInclusion (X := TopCat.of X)
      (inter_subset_left : Y ∩ {y}ᶜ ⊆ Y)).singularHomology R k) :=
  (h.isZero_localHomology_of_mem R (y := ⟨y, h.subset hyB⟩) hyB k).of_iso
    (TopPair.singularHomologyMapIso R (TopPair.ofSubsetComplSingletonIso (h.subset hyB)) k).symm

/-- **The homology of `(Y, Y ∩ {y}ᶜ)` off the boundary vanishes outside the dimension.** If
`(Y, B)` is an `n`-dimensional topological manifold with boundary in `X` and `y ∈ Y ∖ B`, then
the relative homology of the pair `(Y, Y ∩ {y}ᶜ)` of subsets of `X` vanishes in degrees
`k ≠ n`. -/
theorem isZero_singularHomology_ofInclusion_of_notMem (h : IsManifoldBoundaryPair Y B n) {y : X}
    (hy : y ∈ Y) (hyB : y ∉ B) {k : ℕ} (hk : (k : ℤ) ≠ n) :
    IsZero ((TopPair.ofInclusion (X := TopCat.of X)
      (inter_subset_left : Y ∩ {y}ᶜ ⊆ Y)).singularHomology R k) :=
  (h.isZero_localHomology_of_notMem R (y := ⟨y, hy⟩) hyB hk).of_iso
    (TopPair.singularHomologyMapIso R (TopPair.ofSubsetComplSingletonIso hy) k).symm

/-- **The homology of `(Y, Y ∩ {y}ᶜ)` off the boundary in the dimension.** If `(Y, B)` is an
`n`-dimensional topological manifold with boundary in `X` and `y ∈ Y ∖ B`, then the relative
homology in degree `n` of the pair `(Y, Y ∩ {y}ᶜ)` of subsets of `X` is isomorphic to `R`. -/
theorem nonempty_singularHomology_ofInclusion_iso_of_notMem (h : IsManifoldBoundaryPair Y B n)
    {y : X} (hy : y ∈ Y) (hyB : y ∉ B) {k : ℕ} (hk : (k : ℤ) = n) :
    Nonempty ((TopPair.ofInclusion (X := TopCat.of X)
      (inter_subset_left : Y ∩ {y}ᶜ ⊆ Y)).singularHomology R k ≅ R) :=
  let ⟨i⟩ := h.nonempty_localHomology_iso_of_notMem R (y := ⟨y, hy⟩) hyB hk
  ⟨(TopPair.singularHomologyMapIso R (TopPair.ofSubsetComplSingletonIso hy) k).symm ≪≫ i⟩

/-! ### A manifold with boundary filling its space -/

/-- **The relative chains of a manifold with boundary at a boundary point are acyclic.** If the
whole space `X` is a topological manifold with boundary `B` and `x ∈ B`, then the relative
singular chains of `(X, X ∖ {x})` have zero homology in every degree. -/
theorem acyclic_singularChainComplex_ofSubset_compl_singleton_of_mem
    (h : IsManifoldBoundaryPair (univ : Set X) B n) {x : X} (hxB : x ∈ B) :
    ((TopPair.ofSubset ({x}ᶜ : Set (TopCat.of X))).singularChainComplex R).Acyclic := fun k ↦ by
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact (h.isZero_singularHomology_ofInclusion_of_mem R hxB k).of_iso
    (TopPair.singularHomologyMapIso R
      (TopPair.ofInclusionIsoOfSubset _ mem_univ fun _ ↦ by simp) k).symm

end IsManifoldBoundaryPair

end TauCeti

end
