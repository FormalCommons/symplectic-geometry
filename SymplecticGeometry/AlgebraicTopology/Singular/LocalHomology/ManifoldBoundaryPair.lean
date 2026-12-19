/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.System
public import TauCeti.AlgebraicTopology.Singular.Triple
public import TauCeti.Topology.Stratification.CellLike
import Mathlib.LinearAlgebra.Dimension.Constructions
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.Triple
import SymplecticGeometry.Geometry.Manifold.Instances.FunctionalHalfSpace
import SymplecticGeometry.Topology.Category.TopPair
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
* `TauCeti.TopTriple.ofSubsetInnerPairInclusion`: the inclusion of a pair `(A, S)` of subsets
  into the inner pair `(U, U')` of the triple `(X, U, U')`.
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

/-! ### The collar suspension at a boundary point -/

namespace TopTriple

variable {X : Type w} [TopologicalSpace X] {U U' A : Set X}

/-- For subsets `U' ⊆ U` and `A ⊆ U` of `X`, and a subset `S` of `A` lying in `U'`, the inclusion
of the pair `(A, S)` into the inner pair `(U, U')` of the triple `(X, U, U')`. -/
def ofSubsetInnerPairInclusion (h : U' ⊆ U) (hA : A ⊆ U) {S : Set A}
    (hS : ∀ x ∈ S, (x : X) ∈ U') :
    TopPair.ofSubset (X := TopCat.of A) S ⟶ innerPair.obj (ofSubset (X := TopCat.of X) h) :=
  TopPair.ofHom (TopCat.ofHom (ContinuousMap.inclusion hA))
    (TopCat.ofHom ⟨fun x : S ↦ ⟨x, hS x x.property⟩, by fun_prop⟩) rfl

/-- The inclusion `TauCeti.TopTriple.ofSubsetInnerPairInclusion` sends `x ∈ A` to `x`. -/
@[simp]
lemma ofSubsetInnerPairInclusion_fst_apply (h : U' ⊆ U) (hA : A ⊆ U) {S : Set A}
    (hS : ∀ x ∈ S, (x : X) ∈ U') (x : A) :
    (TopPair.Hom.fst (ofSubsetInnerPairInclusion h hA hS) x).val = x :=
  (rfl)

end TopTriple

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
      ∀ k, IsIso (TopPair.singularHomologyMap (TopTriple.ofSubsetInnerPairInclusion
        (compl_subset_compl.2 (singleton_subset_iff.2 hqK))
        (fun x hx (hxq : x = q) ↦ hqB (hxq ▸ hx)) (S := ({⟨p, hp⟩}ᶜ : Set B))
        fun x hx hxK ↦ hx (Subtype.ext (by
          simpa using hKB.subset ⟨hxK, x.property⟩))) R k) := by
  obtain ⟨D, c, hDB, hpD, hDo, hc, hcV, hcB⟩ := h.exists_isCollar_of_mem_nhds hp hV
  set z : D := ⟨p, hpD⟩
  have hcz : c (z, ⟨0, by norm_num⟩) = p := hc.apply_zero z
  have hpK : p ∈ IsCollar.collarSegment c z :=
    (IsCollar.mem_collarSegment_iff c z).2 ⟨⟨0, by norm_num⟩, by norm_num, hcz⟩
  have hqB : c (z, CollarModel.half) ∉ B := fun hq ↦ by
    have := hcB _ hq
    rw [CollarModel.coe_half] at this
    norm_num at this
  have hKB : IsCollar.collarSegment c z ∩ B = {p} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨hpK, hp⟩)
    rintro x ⟨hxK, hxB⟩
    obtain ⟨t, -, rfl⟩ := (IsCollar.mem_collarSegment_iff c z).1 hxK
    have ht : t = ⟨0, by norm_num⟩ := Subtype.ext (hcB _ hxB)
    rw [ht, hcz, mem_singleton_iff]
  refine ⟨_, _, IsCollar.apply_half_mem_collarSegment c z, hqB, hKB, hpK,
    (IsCollar.collarSegment_def c z ▸ image_subset_range _ _).trans hcV,
    IsCollar.isCompact_collarSegment hc z,
    IsCollar.isZero_localHomology_collarSegment hc z R,
    IsCollar.isIso_singularHomologyδ_collarSegmentTriple hc z R, fun k ↦ ?_⟩
  -- The inclusion of `(D, D ∖ {p})` into `(B, B ∖ {p})` is an excision, since `D` is open in `B`.
  let j : C(D, B) := ⟨fun x ↦ ⟨x, hDB x.property⟩, by fun_prop⟩
  have hj : IsOpenEmbedding j := by
    refine ⟨IsEmbedding.of_comp j.continuous continuous_subtypeVal IsEmbedding.subtypeVal, ?_⟩
    have : range j = (Subtype.val ⁻¹' D : Set B) := by
      ext x
      exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.property, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
    exact this ▸ hDo
  have hjp : j ⁻¹' {⟨p, hp⟩} ⊆ {z} := fun x hx ↦ by simpa [j, Subtype.ext_iff, z] using hx
  have := isIso_localHomologyMap_singleton_of_isOpenEmbedding R j hj (a := z) rfl hjp k
  -- The inclusion of `(D, D ∖ {p})` into the inner pair of the triple factors through it.
  have hfac : IsCollar.collarSegmentTripleInnerMap hc z =
      TopPair.ofSubsetMap (X := TopCat.of D) (Y := TopCat.of B) (TopCat.ofHom j)
        ((mapsTo_preimage _ _).mono_left (compl_subset_compl.2 hjp)) ≫
      TopTriple.ofSubsetInnerPairInclusion
        (compl_subset_compl.2 (singleton_subset_iff.2 (IsCollar.apply_half_mem_collarSegment c z)))
        (fun x hx (hxq : x = _) ↦ hqB (hxq ▸ hx)) (S := ({⟨p, hp⟩}ᶜ : Set B))
        fun x hx hxK ↦ hx (Subtype.ext (by simpa using hKB.subset ⟨hxK, x.property⟩)) :=
    TopPair.hom_ext_of_fst _ (by
      ext x
      apply Subtype.ext
      rw [IsCollar.collarSegmentTripleInnerMap_fst_apply]
      simp only [TopPair.Hom.fst_comp, TopCat.hom_comp, ContinuousMap.comp_apply,
        TopPair.ofSubsetMap_fst_apply, ConcreteCategory.hom_ofHom]
      exact (TopTriple.ofSubsetInnerPairInclusion_fst_apply (S := ({⟨p, hp⟩}ᶜ : Set B)) _ _ _
        (j x)).symm)
  have hψ := IsCollar.isIso_singularHomologyMap_collarSegmentTripleInnerMap hc z R k
  rw [hfac, TopPair.singularHomologyMap_comp] at hψ
  rw [localHomologyMap_def] at this
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ this hψ

end IsManifoldBoundaryPair

end TauCeti

end
