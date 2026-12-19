/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.Triple
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.System
public import TauCeti.AlgebraicTopology.Singular.Triple
public import TauCeti.Topology.Stratification.CellLike
import Mathlib.LinearAlgebra.Dimension.Constructions
import SymplecticGeometry.Geometry.Manifold.Instances.FunctionalHalfSpace
import SymplecticGeometry.Topology.Category.TopPair
import SymplecticGeometry.Topology.Category.TopTriple
import SymplecticGeometry.Topology.Constructions.ULift
import SymplecticGeometry.Topology.Stratification.ManifoldBoundaryPair
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Basic
import TauCeti.AlgebraicTopology.Singular.LocalHomology.HalfSpace
import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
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

The last two sections give the collar suspension at a point `p` of a subset `B` of a Hausdorff
space `X`. The first one works with a given local collar: a subset `D ⊆ B`, open in `B`, a collar
`c : D × [0, 1) → X` of `D` and `z ∈ D`, such that the segment `K = c ({z} × [0, 1 / 2])` meets
`B` only in `z` (`TauCeti.IsCollar.inter_collarSegment_subset` checks this when the points of
positive depth of the collar miss `B`). For `q = c (z, 1 / 2)`, the inclusion of pairs
`(B, B ∖ {z}) ⟶ (X ∖ {q}, X ∖ K)` (`TauCeti.IsCollar.boundaryCollarSegmentMap`) followed by the
inverse of the connecting morphism of the triple `(X, X ∖ {q}, X ∖ K)` is an isomorphism
`Hₖ(B, B ∖ {z}) ≅ Hₖ₊₁(X, X ∖ {q})` (`TauCeti.IsCollar.localHomologyCollarSuspensionIso`), for
every coefficient object, and it is natural in the coefficients. This is the boundary step in
Pardon's proof of Proposition 6.2.3 [Pardon2016], for a local collar fixed once for all
coefficients.

When the whole space `X` is a Hausdorff manifold with boundary `B`, the last section gives the
collar suspension at a point `p ∈ B`
(`TauCeti.IsManifoldBoundaryPair.exists_collarSuspension`). Inside any neighbourhood of `p`, a
local collar of `B` at `p` (`TauCeti.IsManifoldBoundaryPair.exists_isCollar_of_mem_nhds`) gives
a point `q ∉ B` and the compact segment `K` of the collar from `p` to `q`, which meets `B` only
at `p`. The homology of `(X, X ∖ K)` vanishes, the connecting morphism of the triple
`(X, X ∖ {q}, X ∖ K)` is an isomorphism, and so is the map induced by the inclusion
`(B, B ∖ {p}) ⟶ (X ∖ {q}, X ∖ K)`. The first two facts and the isomorphism from `(D, D ∖ {p})`,
for the base `D` of the collar, are `TauCeti.IsCollar.isZero_localHomology_collarSegment`,
`TauCeti.IsCollar.isIso_singularHomologyδ_collarSegmentTriple` and
`TauCeti.IsCollar.isIso_singularHomologyMap_collarSegmentTripleInnerMap`, which adapt the steps
of Tau Ceti's collar suspension `TauCeti.IsCollar.localHomologySuccIso` for a global collar. The
passage from `D` to `B` is the excision of Tau Ceti's
`TauCeti.isIso_localHomologyMap_singleton_of_isOpenEmbedding`, `D` being open in `B`. This is
the boundary step in Pardon's proof of Proposition 6.2.3 [Pardon2016]. The Hausdorff hypothesis
is needed: in the half-line with a doubled origin, the homology of `(X, X ∖ K)` does not vanish
in degree `1`.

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
* `TauCeti.IsCollar.isIso_singularHomologyMap_boundaryCollarSegmentMap`: for a given local
  collar, the inclusion of `(B, B ∖ {z})` into the inner pair of the triple induces isomorphisms.
* `TauCeti.IsCollar.localHomologyCollarSuspensionIso`: the collar suspension isomorphism
  `Hₖ(B, B ∖ {z}) ≅ Hₖ₊₁(X, X ∖ {q})` for a given local collar, with its form
  `TauCeti.IsCollar.localHomologyCollarSuspensionIso_hom` and its naturality in the coefficients
  `TauCeti.IsCollar.localHomologyCollarSuspensionIso_hom_coefficient_naturality`.
* `TauCeti.IsManifoldBoundaryPair.exists_collarSuspension`: the collar suspension at a boundary
  point, through a segment of a local collar.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 3.3: the local homology groups of a
  manifold at a point.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], proof of Proposition 6.2.3:
  the collar suspension at a boundary point.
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
  let e' := e.transHomeomorph (SymplecticGeometry.euclideanHalfSpaceHomeomorph.{w} (m + 1))
  have hy' : y ∈ e'.source := hy
  refine (isZero_localHomology_halfSpace_singleton R
    (SymplecticGeometry.euclideanHalfSpaceFunctional_ne_zero (m + 1)) ?_ k).of_iso
    (singularHomologyComplSingletonIsoOfChart R e' hy' k)
  simpa [e'] using (heB y hy).1 hyB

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

/-! ### The collar suspension at a boundary point, for a given local collar -/

namespace IsCollar

variable {X : Type w} [TopologicalSpace X] {B D : Set X} {c : D × Ico (0 : ℝ) 1 → X}
  (hc : IsCollar (Subtype.val : D → X) c) (z : D)
include hc

/-- If the points of positive depth of a collar `c` of `D` miss `B`, then the segment
`c ({z} × [0, 1 / 2])` meets `B` at most in `z`. -/
lemma inter_collarSegment_subset (hcB : ∀ x, c x ∈ B → (x.2 : ℝ) = 0) :
    B ∩ collarSegment c z ⊆ {(z : X)} := by
  rintro x ⟨hxB, hxK⟩
  obtain ⟨t, -, rfl⟩ := (mem_collarSegment_iff c z).1 hxK
  have ht0 : t = ⟨0, by norm_num⟩ := Subtype.ext (hcB _ hxB)
  rw [ht0, hc.apply_zero, mem_singleton_iff]

variable (hDB : D ⊆ B) (hKB : B ∩ collarSegment c z ⊆ {(z : X)})
include hDB hKB

/-- For `D ⊆ B` and a collar segment `K = c ({z} × [0, 1 / 2])` that meets `B` at most in `z`, the
inclusion of pairs `(B, B ∖ {z}) ⟶ (X ∖ {c (z, 1 / 2)}, X ∖ K)`, into the inner pair of
`TauCeti.IsCollar.collarSegmentTriple`. -/
def boundaryCollarSegmentMap :
    TopPair.ofSubset ({⟨z, hDB z.property⟩}ᶜ : Set (TopCat.of B)) ⟶
      TopTriple.innerPair.obj (collarSegmentTriple c z) :=
  TopTriple.ofSubsetInnerPairMap _ (TopCat.ofHom (ContinuousMap.subtypeVal B))
    (fun x hx ↦ apply_half_notMem_of_inter_collarSegment_subset hc z hKB (by
      have hxq : (x : X) = c (z, CollarModel.half) := hx
      exact hxq ▸ x.property))
    (fun x hx hxK ↦ hx (Subtype.ext (hKB ⟨x.property, hxK⟩)))

/-- The inclusion `TauCeti.IsCollar.boundaryCollarSegmentMap` sends `x ∈ B` to `x`. -/
lemma boundaryCollarSegmentMap_fst_apply (x : B) :
    (TopPair.Hom.fst (boundaryCollarSegmentMap hc z hDB hKB) x).val = x := by
  rw [boundaryCollarSegmentMap]
  exact TopTriple.ofSubsetInnerPairMap_fst_apply _ _ _ _ _

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  [T2Space X] (hDo : IsOpen (Subtype.val ⁻¹' D : Set B))
include hDo

/-- If `X` is Hausdorff, `D` is open in `B` and the collar segment `K = c ({z} × [0, 1 / 2])`
meets `B` at most in `z`, then the inclusion of pairs
`(B, B ∖ {z}) ⟶ (X ∖ {c (z, 1 / 2)}, X ∖ K)` induces isomorphisms on singular homology in every
degree. -/
theorem isIso_singularHomologyMap_boundaryCollarSegmentMap (k : ℕ) :
    IsIso (TopPair.singularHomologyMap (boundaryCollarSegmentMap hc z hDB hKB) R k) := by
  -- The inclusion of `(D, D ∖ {z})` into `(B, B ∖ {z})` is an excision, since `D` is open in `B`.
  have hjp : ContinuousMap.inclusion hDB ⁻¹' {⟨z, hDB z.property⟩} ⊆ {z} := fun x hx ↦ by
    simpa [Subtype.ext_iff] using hx
  have : IsIso (localHomologyMap R _ hjp k) :=
    isIso_localHomologyMap_singleton_of_isOpenEmbedding R (ContinuousMap.inclusion hDB)
      (IsOpenEmbedding.inclusion hDB hDo) (a := z) rfl hjp k
  -- Composed with it, the inclusion is `TauCeti.IsCollar.collarSegmentTripleInnerMap`.
  refine (isIso_comp_left_iff (localHomologyMap R _ hjp k) _).1 ?_
  rw [localHomologyMap_def, ← TopPair.singularHomologyMap_comp,
    TopPair.hom_ext_of_fst (_ ≫ _) (g := collarSegmentTripleInnerMap hc z) ?_]
  · exact isIso_singularHomologyMap_collarSegmentTripleInnerMap hc z R k
  · ext x
    apply Subtype.ext
    rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply, boundaryCollarSegmentMap_fst_apply,
      collarSegmentTripleInnerMap_fst_apply, TopPair.ofSubsetMap_fst_apply]
    -- Both sides are `x` in `X`, since `ContinuousMap.inclusion` is `Set.inclusion`, for which
    -- Mathlib has no lemma on its coercion.
    rfl

/-- **The collar suspension at a boundary point, for a given local collar.** Let `X` be
Hausdorff, `D ⊆ B` open in `B`, `c` a collar of `D` in `X` and `z ∈ D` such that the segment
`K = c ({z} × [0, 1 / 2])` meets `B` at most in `z`, and write `q = c (z, 1 / 2)`. The isomorphism
`Hₖ(B, B ∖ {z}) ≅ Hₖ₊₁(X, X ∖ {q})` is the map induced by the inclusion
`(B, B ∖ {z}) ⟶ (X ∖ {q}, X ∖ K)` followed by the inverse of the connecting morphism of the
triple `(X, X ∖ {q}, X ∖ K)`. -/
def localHomologyCollarSuspensionIso (k : ℕ) :
    localHomology R ({⟨z, hDB z.property⟩} : Set B) k ≅
      localHomology R {c (z, CollarModel.half)} (k + 1) :=
  @asIso _ _ _ _ _ (isIso_singularHomologyMap_boundaryCollarSegmentMap hc z hDB hKB R hDo k) ≪≫
    (@asIso _ _ _ _ (TopTriple.singularHomologyδOfSubset R (compl_collarSegment_subset c z)
      (k + 1) k) (isIso_singularHomologyδ_collarSegmentTriple hc z R k)).symm

/-- The collar suspension `TauCeti.IsCollar.localHomologyCollarSuspensionIso` is the map induced by
the inclusion `(B, B ∖ {z}) ⟶ (X ∖ {q}, X ∖ K)`, followed by the inverse of the connecting
morphism of the triple `(X, X ∖ {q}, X ∖ K)`. -/
lemma localHomologyCollarSuspensionIso_hom (k : ℕ) :
    (localHomologyCollarSuspensionIso hc z hDB hKB R hDo k).hom =
      TopPair.singularHomologyMap (boundaryCollarSegmentMap hc z hDB hKB) R k ≫
        @inv _ _ _ _ (TopTriple.singularHomologyδOfSubset R (compl_collarSegment_subset c z)
          (k + 1) k) (isIso_singularHomologyδ_collarSegmentTriple hc z R k) :=
  (rfl)

/-- Followed by the connecting morphism of the triple `(X, X ∖ {q}, X ∖ K)`, the collar suspension
`TauCeti.IsCollar.localHomologyCollarSuspensionIso` is the map induced by the inclusion
`(B, B ∖ {z}) ⟶ (X ∖ {q}, X ∖ K)`. -/
@[reassoc]
lemma localHomologyCollarSuspensionIso_hom_comp_singularHomologyδOfSubset (k : ℕ) :
    (localHomologyCollarSuspensionIso hc z hDB hKB R hDo k).hom ≫
        TopTriple.singularHomologyδOfSubset R (compl_collarSegment_subset c z) (k + 1) k =
      TopPair.singularHomologyMap (boundaryCollarSegmentMap hc z hDB hKB) R k := by
  have := isIso_singularHomologyδ_collarSegmentTriple hc z R k
  rw [localHomologyCollarSuspensionIso_hom, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- **The collar suspension at a boundary point is natural in the coefficients**: it commutes
with the maps `TopPair.singularHomologyCoefficientMap φ` induced by a morphism `φ : R ⟶ R'` of
coefficients. -/
@[reassoc]
theorem localHomologyCollarSuspensionIso_hom_coefficient_naturality {R' : A} (φ : R ⟶ R')
    (k : ℕ) :
    (localHomologyCollarSuspensionIso hc z hDB hKB R hDo k).hom ≫
        TopPair.singularHomologyCoefficientMap φ _ (k + 1) =
      TopPair.singularHomologyCoefficientMap φ _ k ≫
        (localHomologyCollarSuspensionIso hc z hDB hKB R' hDo k).hom := by
  have := isIso_singularHomologyδ_collarSegmentTriple hc z R' k
  rw [← cancel_mono (TopTriple.singularHomologyδOfSubset R' (compl_collarSegment_subset c z)
    (k + 1) k)]
  rw [Category.assoc, Category.assoc,
    localHomologyCollarSuspensionIso_hom_comp_singularHomologyδOfSubset,
    ← TopTriple.singularHomologyδOfSubset_coefficient_naturality,
    localHomologyCollarSuspensionIso_hom_comp_singularHomologyδOfSubset_assoc,
    TopPair.singularHomologyMap_singularHomologyCoefficientMap]

/-- The inverse of the collar suspension at a boundary point is natural in the coefficients. -/
@[reassoc]
theorem localHomologyCollarSuspensionIso_inv_coefficient_naturality {R' : A} (φ : R ⟶ R')
    (k : ℕ) :
    (localHomologyCollarSuspensionIso hc z hDB hKB R hDo k).inv ≫
        TopPair.singularHomologyCoefficientMap φ _ k =
      (TopPair.ofSubset ({c (z, CollarModel.half)}ᶜ :
          Set (TopCat.of X))).singularHomologyCoefficientMap φ (k + 1) ≫
        (localHomologyCollarSuspensionIso hc z hDB hKB R' hDo k).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv,
    localHomologyCollarSuspensionIso_hom_coefficient_naturality]

end IsCollar

/-! ### The collar suspension at a boundary point -/

namespace IsManifoldBoundaryPair

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {X : Type w} [TopologicalSpace X] {B : Set X} {n : ℤ}

/-- **The collar suspension at a boundary point.** Let the Hausdorff space `X` be a topological
manifold with boundary `B`, and let `p ∈ B`. Every neighbourhood `V` of `p` contains a compact
set `K` and a point `q ∈ K ∖ B` with `p ∈ K` and `K ∩ B = {p}` (a segment of a local collar from
`p` to `q`), such that

* the homology of `(X, X ∖ K)` vanishes in every degree;
* the connecting morphism `Hₖ₊₁(X, X ∖ {q}) ⟶ Hₖ(X ∖ {q}, X ∖ K)` of the triple
  `(X, X ∖ {q}, X ∖ K)` is an isomorphism in every degree;
* the inclusion of pairs `(B, B ∖ {p}) ⟶ (X ∖ {q}, X ∖ K)` induces an isomorphism in every
  degree. -/
theorem exists_collarSuspension [T2Space X] (h : IsManifoldBoundaryPair (univ : Set X) B n)
    {p : X} (hp : p ∈ B) {V : Set X} (hV : V ∈ 𝓝 p) :
    ∃ (q : X) (K : Set X) (hqK : q ∈ K) (hqB : q ∉ B) (hKB : K ∩ B = {p}),
      p ∈ K ∧ K ⊆ V ∧ IsCompact K ∧ (∀ k, IsZero (localHomology R K k)) ∧
      (∀ k, IsIso ((TopTriple.ofSubset (X := TopCat.of X)
        (compl_subset_compl.2 (singleton_subset_iff.2 hqK))).singularHomologyδ R (k + 1) k)) ∧
      ∀ k, IsIso (TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (X := TopCat.of B) (Y := TopCat.of ↥({q}ᶜ : Set (TopCat.of X)))
          (TopCat.ofHom (ContinuousMap.inclusion fun x hx (hxq : x = q) ↦ hqB (hxq ▸ hx)))
          (B := ({⟨p, hp⟩}ᶜ : Set B)) (B' := Subtype.val ⁻¹' Kᶜ)
          (fun x hx hxK ↦ hx (Subtype.ext (hKB.subset (⟨hxK, x.property⟩ : (x : X) ∈ K ∩ B)))) ≫
        (TopPair.ofSubsetPreimageValIso (X := TopCat.of X)
          (compl_subset_compl.2 (singleton_subset_iff.2 hqK))).hom) R k) := by
  obtain ⟨D, c, hDB, hpD, hDo, hc, hcV, hcB⟩ := h.exists_isCollar_of_mem_nhds hp hV
  set z : D := ⟨p, hpD⟩
  have hKB := IsCollar.inter_collarSegment_subset hc z hcB
  have hpK : p ∈ IsCollar.collarSegment c z := IsCollar.coe_mem_collarSegment hc z
  refine ⟨_, _, IsCollar.apply_half_mem_collarSegment c z,
    IsCollar.apply_half_notMem_of_inter_collarSegment_subset hc z hKB,
    Subset.antisymm (fun x hx ↦ hKB ⟨hx.2, hx.1⟩) (singleton_subset_iff.2 ⟨hpK, hp⟩), hpK,
    (IsCollar.collarSegment_def c z ▸ image_subset_range _ _).trans hcV,
    IsCollar.isCompact_collarSegment hc z,
    IsCollar.isZero_localHomology_collarSegment hc z R,
    IsCollar.isIso_singularHomologyδ_collarSegmentTriple hc z R, fun k ↦ ?_⟩
  rw [TopPair.hom_ext_of_fst (_ ≫ _) (g := IsCollar.boundaryCollarSegmentMap hc z hDB hKB) ?_]
  · exact IsCollar.isIso_singularHomologyMap_boundaryCollarSegmentMap hc z hDB hKB R hDo k
  · ext x
    apply Subtype.ext
    rw [IsCollar.boundaryCollarSegmentMap_fst_apply, TopPair.Hom.fst_comp,
      TopPair.ofSubsetPreimageValIso_hom_fst, Category.comp_id]
    -- The rewrite with `TopPair.hom_ext_of_fst` gave the map `B ⟶ X ∖ {q}` the types of the inner
    -- pair of `collarSegmentTriple c z`, which `rw` does not match with those of this lemma.
    erw [TopPair.ofSubsetMap_fst_apply]
    simp only [ConcreteCategory.hom_ofHom]
    -- Both sides are `x` in `X`, since `ContinuousMap.inclusion` is `Set.inclusion`.
    rfl

end IsManifoldBoundaryPair

end TauCeti

end
