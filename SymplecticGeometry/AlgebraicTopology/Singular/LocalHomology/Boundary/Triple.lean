/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.FundamentalClass
public import SymplecticGeometry.AlgebraicTopology.Singular.Triple
import all SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.FundamentalClass
import SymplecticGeometry.Topology.Category.TopTriple
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding

/-!
# The triple of a point of a collar and the segment below it

Let `c : D × [0, 1) → X` be a collar of a subset `D` of a Hausdorff space `X`, and `z ∈ D`. Write
`p = c (z, 1 / 2)` and `σ = c ({z} × [0, 1 / 2])` for the segment of the collar from `z` up to `p`
(`TauCeti.IsCollar.collarSegment`). This file studies the triple `(X, X ∖ {p}, X ∖ σ)`
(`TauCeti.IsCollar.collarSegmentTriple`) and the inclusion of pairs
`ψ : (D, D ∖ {z}) ⟶ (X ∖ {p}, X ∖ σ)` (`TauCeti.IsCollar.collarSegmentTripleInnerMap`):

* the local homology of `X` along `σ` vanishes, so the connecting morphism of the triple is an
  isomorphism;
* `ψ` induces isomorphisms on singular homology in every degree, with coefficients in any abelian
  category with coproducts;
* when `D = X ∖ S` is the complement of a subset, the connecting morphism `Hₖ₊₁(X, D) ⟶ Hₖ(D)`
  followed by the passage to `Hₖ(D, D ∖ {z})` and by `ψ` is the restriction to the local homology
  `Hₖ₊₁(X, X ∖ {p})` followed by the connecting morphism of the triple;
* the slice `m ↦ c (m, t)` of the collar, as a map of pairs into the inner pair of the triple,
  induces zero on singular homology when `t > 1 / 2`, and the same map as `ψ` when `t < 1 / 2`;
* for `D` a neighbourhood of `z` in a subset `B ⊇ D` of `X`, and `σ` meeting `B` at most in `z`,
  the inclusion `(B, B ∖ {z}) ⟶ (X ∖ {p}, X ∖ σ)` induces isomorphisms on singular homology too;
  followed by the inverse of the connecting morphism of the triple, it gives the collar
  suspension `Hₖ(B, B ∖ {z}) ≅ Hₖ₊₁(X, X ∖ {p})`, natural in the coefficients;
* the collar suspension is natural under continuous maps that send the top and the segment of
  one collar only into the top and the segment of another, and so under homeomorphisms, which
  carry a collar of `D` to a collar of its image.

Tau Ceti's collar suspension `TauCeti.IsCollar.localHomologySuccIso` is built from this triple,
but its construction is not visible from outside Tau Ceti's file, so computations of it in
positive degree go through the triple built here.

## Main definitions

* `TauCeti.IsCollar.collarSegment`: the segment `c ({z} × [0, 1 / 2])` of the collar.
* `TauCeti.IsCollar.collarSegmentTriple`: the triple `(X, X ∖ {c (z, 1 / 2)}, X ∖ σ)`.
* `TauCeti.IsCollar.collarSegmentTripleInnerMap`: the inclusion of `(D, D ∖ {z})` into the inner
  pair of that triple.
* `TauCeti.IsCollar.boundaryCollarSegmentMap`: the inclusion of `(B, B ∖ {z})` into the inner
  pair of the triple, for `z ∈ D ⊆ B`.
* `TauCeti.IsCollar.localHomologyCollarSuspensionIso`: the collar suspension
  `Hₖ(B, B ∖ {z}) ≅ Hₖ₊₁(X, X ∖ {c (z, 1 / 2)})` for a given collar of a neighbourhood `D` of `z`
  in `B`.
* `TauCeti.CollarModel.toLowerAt`: the inclusion `m ↦ (m, t)` of `(B, B ∖ {b})` into the model
  pair `TauCeti.CollarModel.lowerPair b`, at a depth `t < 1 / 2`.
* `TauCeti.IsCollar.collarSlicePairHom`: the slice `m ↦ c (m, t)` at a depth `t ≠ 1 / 2`, as a
  map of pairs into the inner pair of the triple.
* `TauCeti.IsCollar.collarSegmentTripleHom`: a continuous map `X → X'` that respects the tops and
  the segments of two collars, as a map of their segment triples.
* `TauCeti.IsCollar.homeomorphCollar`: a collar of `D` carried by a homeomorphism `e` to a collar
  of `e '' D`.

## Main results

* `TauCeti.IsCollar.isZero_localHomology_collarSegment`: the local homology of `X` along the
  segment vanishes.
* `TauCeti.IsCollar.isIso_singularHomologyδ_collarSegmentTriple`: the connecting morphism of the
  triple is an isomorphism.
* `TauCeti.IsCollar.isIso_singularHomologyMap_collarSegmentTripleInnerMap`: the inclusion induces
  isomorphisms on singular homology.
* `TauCeti.IsCollar.singularHomologyδ_comp_singularHomologyπ_comp_collarSegmentTripleInnerMap`:
  the connecting morphism of `(X, D)`, read at `z` through the inclusion, is the connecting
  morphism of the triple on the local homology at `c (z, 1 / 2)`.
* `TauCeti.CollarModel.singularHomologyMap_toLowerAt`: on homology, `TauCeti.CollarModel.toLowerAt`
  does not depend on the depth.
* `TauCeti.IsCollar.singularHomologyMap_collarSlicePairHom_of_gt` and
  `TauCeti.IsCollar.singularHomologyMap_collarSlicePairHom_of_lt`: the slice at a depth above
  `1 / 2` induces zero, and below `1 / 2` the same map as `ψ`.
* `TauCeti.IsCollar.inter_collarSegment_subset`: the segment meets `B` at most in `z` when the
  points of positive depth of the collar miss `B`.
* `TauCeti.IsCollar.isIso_singularHomologyMap_boundaryCollarSegmentMap`: for `D` a
  neighbourhood of `z` in `B`, the inclusion of `(B, B ∖ {z})` induces isomorphisms on singular
  homology.
* `TauCeti.IsCollar.localHomologyCollarSuspensionIso_hom`: the collar suspension is that inclusion
  followed by the inverse of the connecting morphism of the triple.
* `TauCeti.IsCollar.localHomologyCollarSuspensionIso_hom_coefficient_naturality` and
  `TauCeti.IsCollar.localHomologyCollarSuspensionIso_inv_coefficient_naturality`: the collar
  suspension and its inverse are natural in the coefficients.
* `TauCeti.IsCollar.localHomologyCollarSuspensionIso_hom_naturality` and
  `TauCeti.IsCollar.localHomologyCollarSuspensionIso_inv_naturality`: the collar suspension and
  its inverse commute with the maps induced by a continuous map that respects the tops and the
  segments of two collars.
* `TauCeti.IsCollar.isCollar_homeomorphCollar` and
  `TauCeti.IsCollar.collarSegment_homeomorphCollar`: the collar carried by a homeomorphism is a
  collar, and its segments are the images of those of the original collar.
* `TauCeti.IsCollar.localHomologyCollarSuspensionIso_hom_homeomorph` and
  `TauCeti.IsCollar.localHomologyCollarSuspensionIso_inv_homeomorph`: the collar suspension and
  its inverse are natural under homeomorphisms.

## Implementation notes

The model `D × [0, 1)`, the collar and the identity of `X` as maps of triples, and the facts about
them that Tau Ceti proves privately, are copied from Tau Ceti's
`TauCeti/AlgebraicTopology/Singular/LocalHomology/Boundary/FundamentalClass.lean` (pinned commit
`2843bb3f`) into
`SymplecticGeometry/AlgebraicTopology/Singular/LocalHomology/Boundary/FundamentalClass.lean`, under
Tau Ceti's names in the namespace `TauCeti.CollarModel`. The declarations of this file restate
some of Tau Ceti's private ones for the segment `TauCeti.IsCollar.collarSegment`, and adapt others
of them:
* `TauCeti.IsCollar.collarSegmentTriple`, `TauCeti.IsCollar.compl_collarSegment_subset` and
  `TauCeti.IsCollar.notMem_collarSegment` adapt `TauCeti.CollarModel.spaceTriple`,
  `TauCeti.CollarModel.compl_image_segment_subset` and `TauCeti.CollarModel.notMem_image_segment`;
* `TauCeti.IsCollar.isZero_localHomology_collarSegment` and
  `TauCeti.IsCollar.isIso_singularHomologyδ_collarSegmentTriple` adapt Tau Ceti's private
  `isZero_localHomology_image_segment` and `isIso_singularHomologyδ_spaceTriple`;
* the isomorphism of the inclusion follows the square of connecting morphisms in Tau Ceti's
  private `singularHomologyδ_boundaryTriple`;
* the naturality argument adapts `TauCeti.IsCollar.singularHomologyδ_comp_singularHomologyπ`;
* `TauCeti.CollarModel.toLowerAt` generalizes `TauCeti.CollarModel.toLower` to any depth below
  `1 / 2`, and `TauCeti.CollarModel.isIso_singularHomologyMap_fromLower` and
  `TauCeti.CollarModel.singularHomologyMap_toLowerAt` follow from
  `TauCeti.CollarModel.toLower_comp_fromLower` and the instance
  `TauCeti.CollarModel.isIso_singularHomologyMap_toLower`;
* `TauCeti.IsCollar.localHomologyCollarSuspensionIso` follows the construction of
  `TauCeti.IsCollar.localHomologySuccIso`, for a collar of a neighbourhood `D` of `z` in `B` in
  place of a collar of the whole of `B`; the passage from `D` to `B` is the excision
  `TauCeti.isIso_localHomologyMap_singleton_of_isEmbedding`.

The file imports the bodies of the definitions of the copied
`Boundary/FundamentalClass.lean` (`import all`), so that a slice of the collar can be compared with
the composite of `TauCeti.CollarModel.toLowerAt` and `TauCeti.CollarModel.collarTripleMap`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.1, the long exact
  sequence of a triple, and Section 3.3, local homology.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], proof of Proposition 6.2.3:
  the collar suspension at a boundary point, which
  `TauCeti.IsCollar.localHomologyCollarSuspensionIso` gives for a local collar fixed once for all
  coefficients.
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology

universe w v u

namespace TauCeti

namespace CollarModel

/-- The depth `TauCeti.CollarModel.half` of the collar coordinate is positive. -/
lemma coe_half_pos : 0 < (half : ℝ) := by
  rw [coe_half]
  norm_num

variable {B : Type w} [TopologicalSpace B] (b : B)

/-- The inclusion `m ↦ (m, t)` of `(B, B ∖ {b})` into `TauCeti.CollarModel.lowerPair b`, at a
depth `t < 1 / 2`. -/
def toLowerAt (t : Ico (0 : ℝ) 1) (ht : (t : ℝ) < 1 / 2) :
    TopPair.ofSubset ({b}ᶜ : Set (TopCat.of B)) ⟶ lowerPair b :=
  TopTriple.ofSubsetInnerPairMap (X := TopCat.of (B × Ico (0 : ℝ) 1)) inter_subset_left
    (TopCat.ofHom ⟨fun m ↦ (m, t), by fun_prop⟩) (fun _ ↦ ht) (fun _ hm ↦ ⟨ht, fun h ↦ hm h.1⟩)

/-- The first component of `TauCeti.CollarModel.toLowerAt b t ht` is `m ↦ (m, t)`. -/
lemma toLowerAt_fst (t : Ico (0 : ℝ) 1) (ht : (t : ℝ) < 1 / 2) :
    TopPair.Hom.fst (toLowerAt b t ht) =
      TopCat.ofHom ⟨fun m ↦ ⟨(m, t), ht⟩,
        (continuous_id.prodMk continuous_const).subtype_mk _⟩ := by
  ext m
  rw [toLowerAt]
  exact Subtype.ext (TopTriple.ofSubsetInnerPairMap_fst_apply _ _ _ _ _)

/-- The inclusion at depth `t` followed by the projection is the identity of `(B, B ∖ {b})`. -/
lemma toLowerAt_comp_fromLower (t : Ico (0 : ℝ) 1) (ht : (t : ℝ) < 1 / 2) :
    toLowerAt b t ht ≫ fromLower b = 𝟙 _ :=
  -- `fromLower` comes from Tau Ceti's file without a lemma for its first component, so the
  -- remaining equality is closed by unfolding it.
  TopPair.hom_ext_of_fst _ (by rw [TopPair.Hom.fst_comp, toLowerAt_fst]; rfl)

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

/-- The projection `(m, t) ↦ m` of `TauCeti.CollarModel.lowerPair b` onto `(B, B ∖ {b})` induces
isomorphisms on singular homology: it has the section `TauCeti.CollarModel.toLower`, which
induces isomorphisms. -/
instance isIso_singularHomologyMap_fromLower (k : ℕ) :
    IsIso (TopPair.singularHomologyMap (fromLower b) R k) := by
  have : IsIso (TopPair.singularHomologyMap (toLower b) R k ≫
      TopPair.singularHomologyMap (fromLower b) R k) := by
    rw [← TopPair.singularHomologyMap_comp, toLower_comp_fromLower,
      TopPair.singularHomologyMap_id]
    infer_instance
  exact IsIso.of_isIso_comp_left (TopPair.singularHomologyMap (toLower b) R k) _

/-- The inclusions `m ↦ (m, t)` and `m ↦ (m, 0)` of `(B, B ∖ {b})` into
`TauCeti.CollarModel.lowerPair b` induce the same map on singular homology. -/
lemma singularHomologyMap_toLowerAt (t : Ico (0 : ℝ) 1) (ht : (t : ℝ) < 1 / 2) (k : ℕ) :
    TopPair.singularHomologyMap (toLowerAt b t ht) R k =
      TopPair.singularHomologyMap (toLower b) R k := by
  rw [← cancel_mono (TopPair.singularHomologyMap (fromLower b) R k),
    ← TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMap_comp,
    toLowerAt_comp_fromLower, toLower_comp_fromLower]

end CollarModel

namespace IsCollar

/-! ### The segment and the triple -/

section Segment

variable {X : Type w} {D : Set X} (c : D × Ico (0 : ℝ) 1 → X) (z : D)

/-- The segment `c ({z} × [0, 1 / 2])` of a collar `c : D × [0, 1) → X`, from `z` up to the point
`c (z, 1 / 2)`. -/
def collarSegment : Set X := c '' {q | q.1 = z ∧ (q.2 : ℝ) ≤ 1 / 2}

lemma collarSegment_def :
    collarSegment c z = c '' {q | q.1 = z ∧ (q.2 : ℝ) ≤ 1 / 2} :=
  (rfl)

@[simp]
lemma mem_collarSegment_iff {x : X} :
    x ∈ collarSegment c z ↔ ∃ t : Ico (0 : ℝ) 1, (t : ℝ) ≤ 1 / 2 ∧ c (z, t) = x := by
  rw [collarSegment_def]
  constructor
  · rintro ⟨⟨w, t⟩, ⟨rfl, ht⟩, rfl⟩
    exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨(z, t), ⟨rfl, ht⟩, rfl⟩

/-- The segment of the collar is the image of the model segment `{z} × [0, 1 / 2]`. -/
lemma collarSegment_eq_image_segment : collarSegment c z = c '' CollarModel.segment z :=
  (rfl)

/-- The point `c (z, 1 / 2)` is the top of the segment `c ({z} × [0, 1 / 2])`. -/
lemma apply_half_mem_collarSegment : c (z, CollarModel.half) ∈ collarSegment c z :=
  (mem_collarSegment_iff c z).2 ⟨CollarModel.half, le_of_eq CollarModel.coe_half, rfl⟩

/-- The complement of the segment lies in the complement of its top `c (z, 1 / 2)`. -/
lemma compl_collarSegment_subset : (collarSegment c z)ᶜ ⊆ {c (z, CollarModel.half)}ᶜ :=
  compl_subset_compl.2 (singleton_subset_iff.2 (apply_half_mem_collarSegment c z))

variable [TopologicalSpace X]

/-- The triple `(X, X ∖ {c (z, 1 / 2)}, X ∖ c ({z} × [0, 1 / 2]))` of a point of a collar and the
segment of the collar below it. -/
abbrev collarSegmentTriple : TopTriple.{w} :=
  TopTriple.ofSubset (X := TopCat.of X) (compl_collarSegment_subset c z)

end Segment

/-! ### The comparison in `X` -/

section Collar

variable {X : Type w} [TopologicalSpace X] {D : Set X} {c : D × Ico (0 : ℝ) 1 → X}
  (hc : IsCollar (Subtype.val : D → X) c) (z : D)
include hc

/-- A point of `D` other than `z` does not lie on the segment of the collar above `z`. -/
lemma notMem_collarSegment {w : D} (hw : w ≠ z) : (w : X) ∉ collarSegment c z := by
  rw [collarSegment_eq_image_segment]
  exact CollarModel.notMem_image_segment hc z hw

/-- A point `c (m, t)` of a collar lies on the segment `c ({z} × [0, 1 / 2])` exactly when
`m = z` and `t ≤ 1 / 2`. -/
lemma apply_mem_collarSegment_iff {m : D} {t : Ico (0 : ℝ) 1} :
    c (m, t) ∈ collarSegment c z ↔ m = z ∧ (t : ℝ) ≤ 1 / 2 := by
  rw [collarSegment_def]
  exact hc.isOpenEmbedding.injective.mem_set_image

/-- The segment of a collar is compact. -/
lemma isCompact_collarSegment : IsCompact (collarSegment c z) := by
  rw [collarSegment_eq_image_segment]
  exact (CollarModel.isCompact_segment z).image hc.isOpenEmbedding.continuous

/-- The segment of a collar in a Hausdorff space is closed. -/
lemma isClosed_collarSegment [T2Space X] : IsClosed (collarSegment c z) :=
  (isCompact_collarSegment hc z).isClosed

/-- The base point `z` lies on the segment `c ({z} × [0, 1 / 2])` of the collar. -/
lemma coe_mem_collarSegment : (z : X) ∈ collarSegment c z :=
  (mem_collarSegment_iff c z).2 ⟨⟨0, by norm_num⟩, by norm_num, hc.apply_zero z⟩

/-- If a subset `N` meets the segment `c ({z} × [0, 1 / 2])` of the collar at most in `z`, then
the top `c (z, 1 / 2)` of the segment is not in `N`. -/
lemma apply_half_notMem_of_inter_collarSegment_subset {N : Set X}
    (hN : N ∩ collarSegment c z ⊆ {(z : X)}) : c (z, CollarModel.half) ∉ N := fun hp ↦
  hc.apply_half_notMem z
    ((hN ⟨hp, apply_half_mem_collarSegment c z⟩ : c (z, CollarModel.half) = z) ▸ z.property)

private lemma preimage_collarSegment : c ⁻¹' collarSegment c z = CollarModel.segment z := by
  rw [collarSegment_eq_image_segment]
  exact hc.isOpenEmbedding.injective.preimage_image _

/-- The inclusion `ψ : (D, D ∖ {z}) ⟶ (X ∖ {c (z, 1 / 2)}, X ∖ c ({z} × [0, 1 / 2]))` of pairs,
into the inner pair of `TauCeti.IsCollar.collarSegmentTriple`. -/
def collarSegmentTripleInnerMap :
    TopPair.ofSubset ({z}ᶜ : Set (TopCat.of D)) ⟶
      TopTriple.innerPair.obj (collarSegmentTriple c z) :=
  TopTriple.ofSubsetInnerPairMap _ (TopCat.ofHom (ContinuousMap.subtypeVal D))
    (fun w h ↦ hc.apply_half_notMem z (h ▸ w.property)) (fun _ hw ↦ notMem_collarSegment hc z hw)

/-- The inclusion `TauCeti.IsCollar.collarSegmentTripleInnerMap` sends `w ∈ D` to `w`. -/
lemma collarSegmentTripleInnerMap_fst_apply (w : D) :
    (TopPair.Hom.fst (collarSegmentTripleInnerMap hc z) w).val = w := by
  rw [collarSegmentTripleInnerMap]
  exact TopTriple.ofSubsetInnerPairMap_fst_apply _ _ _ _ _

-- `CollarModel.boundaryTripleMap hc z` is a map into `CollarModel.spaceTriple z`, which is
-- `collarSegmentTriple c z` after unfolding `collarSegment` and `CollarModel.segment`; its source
-- has inner pair `TopPair.ofSubset ({z}ᶜ : Set D)` after unfolding the `abbrev`s
-- `TopTriple.innerPair` and `TopTriple.of`.
private lemma innerPair_map_boundaryTripleMap :
    TopTriple.innerPair.map (CollarModel.boundaryTripleMap hc z) =
      collarSegmentTripleInnerMap hc z :=
  TopPair.hom_ext_of_fst _ (by
    ext w
    rw [← Subtype.coe_inj, collarSegmentTripleInnerMap_fst_apply]
    rfl)

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

variable [T2Space X]

/-- The local homology of `X` along the segment `c ({z} × [0, 1 / 2])` of a collar vanishes in
every degree. -/
lemma isZero_localHomology_collarSegment (k : ℕ) :
    IsZero (localHomology R (collarSegment c z) k) :=
  (isZero_localHomology_iff_of_isOpenEmbedding R ⟨c, hc.isOpenEmbedding.continuous⟩
    hc.isOpenEmbedding (preimage_collarSegment hc z) (isClosed_collarSegment hc z)
    (image_subset_range _ _) k).1 (CollarModel.isZero_localHomology_segment R z k)

/-- The connecting morphism `Hₖ₊₁(X, X ∖ {c (z, 1 / 2)}) ⟶ Hₖ(X ∖ {c (z, 1 / 2)}, X ∖ σ)` of the
triple `TauCeti.IsCollar.collarSegmentTriple` is an isomorphism. -/
theorem isIso_singularHomologyδ_collarSegmentTriple (k : ℕ) :
    IsIso ((collarSegmentTriple c z).singularHomologyδ R (k + 1) k) :=
  isIso_singularHomologyδ_ofSubset_compl R
    (singleton_subset_iff.2 (apply_half_mem_collarSegment c z)) k
    (isZero_localHomology_collarSegment hc z R _) (isZero_localHomology_collarSegment hc z R _)

/-- The collar induces isomorphisms from the homology of the inner pair of the model triple to
that of `TauCeti.IsCollar.collarSegmentTriple`: in the square of connecting morphisms, the other
three maps are isomorphisms. -/
private lemma isIso_singularHomologyMap_innerPair_collarTripleMap (k : ℕ) :
    IsIso (TopPair.singularHomologyMap
      (TopTriple.innerPair.map (CollarModel.collarTripleMap hc z)) R k) := by
  -- `CollarModel.spaceTriple z` is `collarSegmentTriple c z`, as in
  -- `innerPair_map_boundaryTripleMap`.
  have : IsIso ((CollarModel.spaceTriple (c := c) z).singularHomologyδ R (k + 1) k) :=
    isIso_singularHomologyδ_collarSegmentTriple hc z R k
  have : IsIso ((CollarModel.triple z).singularHomologyδ R (k + 1) k rfl ≫
      TopPair.singularHomologyMap
        (TopTriple.innerPair.map (CollarModel.collarTripleMap hc z)) R k) := by
    rw [TopTriple.singularHomologyδ_naturality (CollarModel.collarTripleMap hc z) R (k + 1) k rfl]
    infer_instance
  exact IsIso.of_isIso_comp_left ((CollarModel.triple z).singularHomologyδ R (k + 1) k rfl) _

omit [T2Space X] in
-- `CollarModel.boundaryTripleInnerMap z` is `CollarModel.boundaryMap z` by definition. The
-- target is named so that the composite is a map into the inner pair of `collarSegmentTriple c z`.
private lemma collarSegmentTripleInnerMap_eq :
    collarSegmentTripleInnerMap hc z =
      CategoryStruct.comp (Z := TopTriple.innerPair.obj (collarSegmentTriple c z))
        (CollarModel.boundaryMap z) (TopTriple.innerPair.map (CollarModel.collarTripleMap hc z)) :=
  (innerPair_map_boundaryTripleMap hc z).symm.trans
    (CollarModel.innerPair_map_boundaryTripleMap hc z)

/-- The inclusion `TauCeti.IsCollar.collarSegmentTripleInnerMap` of `(D, D ∖ {z})` into
`(X ∖ {c (z, 1 / 2)}, X ∖ c ({z} × [0, 1 / 2]))` induces isomorphisms on singular homology in
every degree. -/
instance isIso_singularHomologyMap_collarSegmentTripleInnerMap (k : ℕ) :
    IsIso (TopPair.singularHomologyMap (collarSegmentTripleInnerMap hc z) R k) := by
  rw [collarSegmentTripleInnerMap_eq, TopPair.singularHomologyMap_comp]
  exact IsIso.comp_isIso' inferInstance
    (isIso_singularHomologyMap_innerPair_collarTripleMap hc z R k)

end Collar

/-! ### The collar suspension at a boundary point, for a given local collar -/

section CollarSuspension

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

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A) [T2Space X]

/-- If `X` is Hausdorff, `D` is a neighbourhood of `z` in `B` and the collar segment
`K = c ({z} × [0, 1 / 2])` meets `B` at most in `z`, then the inclusion of pairs
`(B, B ∖ {z}) ⟶ (X ∖ {c (z, 1 / 2)}, X ∖ K)` induces isomorphisms on singular homology in every
degree. -/
theorem isIso_singularHomologyMap_boundaryCollarSegmentMap (hD : D ∈ 𝓝[B] (z : X)) (k : ℕ) :
    IsIso (TopPair.singularHomologyMap (boundaryCollarSegmentMap hc z hDB hKB) R k) := by
  -- The inclusion of `(D, D ∖ {z})` into `(B, B ∖ {z})` is an excision, since `D` is a
  -- neighbourhood of `z` in `B`.
  have hjp :
      (⟨inclusion hDB, continuous_inclusion hDB⟩ : C(D, B)) ⁻¹' {⟨z, hDB z.property⟩} ⊆ {z} :=
    fun w (hw : inclusion hDB w = inclusion hDB z) ↦ inclusion_injective hDB hw
  have : IsIso (localHomologyMap R _ hjp k) :=
    isIso_localHomologyMap_singleton_of_isEmbedding R (IsEmbedding.inclusion hDB) (x := z)
      (by rw [ContinuousMap.coe_mk, range_inclusion]; exact preimage_coe_mem_nhds_subtype.2 hD)
      hjp k
  -- Composed with it, the inclusion is `TauCeti.IsCollar.collarSegmentTripleInnerMap`.
  refine (isIso_comp_left_iff (localHomologyMap R _ hjp k) _).1 ?_
  rw [localHomologyMap_def, ← TopPair.singularHomologyMap_comp,
    TopPair.hom_ext_of_fst (_ ≫ _) (g := collarSegmentTripleInnerMap hc z) ?_]
  · exact isIso_singularHomologyMap_collarSegmentTripleInnerMap hc z R k
  · ext x
    apply Subtype.ext
    rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply, boundaryCollarSegmentMap_fst_apply,
      collarSegmentTripleInnerMap_fst_apply, TopPair.ofSubsetMap_fst_apply,
      ConcreteCategory.hom_ofHom]
    exact coe_inclusion hDB x

variable (hD : D ∈ 𝓝[B] (z : X))
include hD

/-- **The collar suspension at a boundary point, for a given local collar.** Let `X` be
Hausdorff, `c` a collar in `X` of a subset `D ⊆ B`, and `z ∈ D` such that `D` is a neighbourhood
of `z` in `B` and the segment `K = c ({z} × [0, 1 / 2])` meets `B` at most in `z`, and write
`q = c (z, 1 / 2)`. The isomorphism `Hₖ(B, B ∖ {z}) ≅ Hₖ₊₁(X, X ∖ {q})` is the map induced by the
inclusion `(B, B ∖ {z}) ⟶ (X ∖ {q}, X ∖ K)` followed by the inverse of the connecting morphism of
the triple `(X, X ∖ {q}, X ∖ K)`. -/
def localHomologyCollarSuspensionIso (k : ℕ) :
    localHomology R ({⟨z, hDB z.property⟩} : Set B) k ≅
      localHomology R {c (z, CollarModel.half)} (k + 1) :=
  @asIso _ _ _ _ _ (isIso_singularHomologyMap_boundaryCollarSegmentMap hc z hDB hKB R hD k) ≪≫
    (@asIso _ _ _ _ (TopTriple.singularHomologyδOfSubset R (compl_collarSegment_subset c z)
      (k + 1) k) (isIso_singularHomologyδ_collarSegmentTriple hc z R k)).symm

/-- The collar suspension `TauCeti.IsCollar.localHomologyCollarSuspensionIso` is the map induced by
the inclusion `(B, B ∖ {z}) ⟶ (X ∖ {q}, X ∖ K)`, followed by the inverse of the connecting
morphism of the triple `(X, X ∖ {q}, X ∖ K)`. -/
lemma localHomologyCollarSuspensionIso_hom (k : ℕ) :
    (localHomologyCollarSuspensionIso hc z hDB hKB R hD k).hom =
      TopPair.singularHomologyMap (boundaryCollarSegmentMap hc z hDB hKB) R k ≫
        @inv _ _ _ _ (TopTriple.singularHomologyδOfSubset R (compl_collarSegment_subset c z)
          (k + 1) k) (isIso_singularHomologyδ_collarSegmentTriple hc z R k) :=
  (rfl)

/-- Followed by the connecting morphism of the triple `(X, X ∖ {q}, X ∖ K)`, the collar suspension
`TauCeti.IsCollar.localHomologyCollarSuspensionIso` is the map induced by the inclusion
`(B, B ∖ {z}) ⟶ (X ∖ {q}, X ∖ K)`. -/
@[reassoc]
lemma localHomologyCollarSuspensionIso_hom_comp_singularHomologyδOfSubset (k : ℕ) :
    (localHomologyCollarSuspensionIso hc z hDB hKB R hD k).hom ≫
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
    (localHomologyCollarSuspensionIso hc z hDB hKB R hD k).hom ≫
        TopPair.singularHomologyCoefficientMap φ _ (k + 1) =
      TopPair.singularHomologyCoefficientMap φ _ k ≫
        (localHomologyCollarSuspensionIso hc z hDB hKB R' hD k).hom := by
  have := isIso_singularHomologyδ_collarSegmentTriple hc z R' k
  rw [← cancel_mono (TopTriple.singularHomologyδOfSubset R' (compl_collarSegment_subset c z)
    (k + 1) k), Category.assoc, Category.assoc,
    localHomologyCollarSuspensionIso_hom_comp_singularHomologyδOfSubset,
    ← TopTriple.singularHomologyδOfSubset_coefficient_naturality,
    localHomologyCollarSuspensionIso_hom_comp_singularHomologyδOfSubset_assoc,
    TopPair.singularHomologyMap_singularHomologyCoefficientMap]

/-- The inverse of the collar suspension at a boundary point is natural in the coefficients. -/
@[reassoc]
theorem localHomologyCollarSuspensionIso_inv_coefficient_naturality {R' : A} (φ : R ⟶ R')
    (k : ℕ) :
    (localHomologyCollarSuspensionIso hc z hDB hKB R hD k).inv ≫
        TopPair.singularHomologyCoefficientMap φ _ k =
      TopPair.singularHomologyCoefficientMap φ _ (k + 1) ≫
        (localHomologyCollarSuspensionIso hc z hDB hKB R' hD k).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv,
    localHomologyCollarSuspensionIso_hom_coefficient_naturality]

end CollarSuspension

/-! ### Naturality of the collar suspension under maps of spaces -/

section Naturality

section TripleHom

variable {X : Type w} [TopologicalSpace X] {D : Set X} (c : D × Ico (0 : ℝ) 1 → X) (z : D)
  {X' : Type w} [TopologicalSpace X'] {D' : Set X'} (c' : D' × Ico (0 : ℝ) 1 → X') (z' : D')
  (f : C(X, X')) (hfp : f ⁻¹' {c' (z', CollarModel.half)} ⊆ {c (z, CollarModel.half)})
  (hfK : f ⁻¹' collarSegment c' z' ⊆ collarSegment c z)

/-- A continuous map `f : X → X'` that sends only `c (z, 1 / 2)` to `c' (z', 1 / 2)` and only
points of the segment `c ({z} × [0, 1 / 2])` into the segment `c' ({z'} × [0, 1 / 2])`, as a map
of triples from `TauCeti.IsCollar.collarSegmentTriple c z` to
`TauCeti.IsCollar.collarSegmentTriple c' z'`. -/
def collarSegmentTripleHom : collarSegmentTriple c z ⟶ collarSegmentTriple c' z' :=
  TopTriple.homMk
    (TopCat.ofHom ⟨fun x : ↥(collarSegment c z)ᶜ ↦
      (⟨f x, fun h ↦ x.property (hfK h)⟩ : ↥(collarSegment c' z')ᶜ), by fun_prop⟩)
    (TopCat.ofHom ⟨fun x : ↥({c (z, CollarModel.half)}ᶜ : Set X) ↦
      (⟨f x, fun h ↦ x.property (hfp h)⟩ : ↥({c' (z', CollarModel.half)}ᶜ : Set X')),
      by fun_prop⟩)
    (TopCat.ofHom f) rfl rfl

/-- On outer pairs, `TauCeti.IsCollar.collarSegmentTripleHom` is the map of pairs
`(X, X ∖ {c (z, 1 / 2)}) ⟶ (X', X' ∖ {c' (z', 1 / 2)})` given by `f`. -/
lemma outerPair_map_collarSegmentTripleHom :
    TopTriple.outerPair.map (collarSegmentTripleHom c z c' z' f hfp hfK) =
      TopPair.ofSubsetMap (X := TopCat.of X) (Y := TopCat.of X') (TopCat.ofHom f)
        ((mapsTo_preimage _ _).mono_left (compl_subset_compl.2 hfp)) :=
  TopPair.hom_ext_of_fst _ (TopPair.ofSubsetMap_fst _ _).symm

/-- On inner pairs, `TauCeti.IsCollar.collarSegmentTripleHom` sends `x` to `f x`. -/
lemma innerPair_map_collarSegmentTripleHom_fst_apply
    (x : ↥({c (z, CollarModel.half)}ᶜ : Set X)) :
    (TopPair.Hom.fst (TopTriple.innerPair.map (collarSegmentTripleHom c z c' z' f hfp hfK))
      x).val = f x :=
  (rfl)

end TripleHom

variable {X : Type w} [TopologicalSpace X] [T2Space X] {B D : Set X} {c : D × Ico (0 : ℝ) 1 → X}
  (hc : IsCollar (Subtype.val : D → X) c) (z : D) (hDB : D ⊆ B)
  (hKB : B ∩ collarSegment c z ⊆ {(z : X)}) (hD : D ∈ 𝓝[B] (z : X))
  {X' : Type w} [TopologicalSpace X'] [T2Space X'] {B' D' : Set X'}
  {c' : D' × Ico (0 : ℝ) 1 → X'} (hc' : IsCollar (Subtype.val : D' → X') c') (z' : D')
  (hDB' : D' ⊆ B') (hKB' : B' ∩ collarSegment c' z' ⊆ {(z' : X')}) (hD' : D' ∈ 𝓝[B'] (z' : X'))
  {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  (f : C(X, X')) (hfp : f ⁻¹' {c' (z', CollarModel.half)} ⊆ {c (z, CollarModel.half)})
  (hfK : f ⁻¹' collarSegment c' z' ⊆ collarSegment c z) (g : C(B, B'))
  (hfg : ∀ x, (g x : X') = f x)
  (hg : g ⁻¹' {⟨z', hDB' z'.property⟩} ⊆ {⟨z, hDB z.property⟩})
include hfK hfg

/-- **The collar suspension is natural under maps that respect the collar segments.** Let
`f : X → X'` be continuous, sending only `c (z, 1 / 2)` to `c' (z', 1 / 2)` and only points of
the segment `c ({z} × [0, 1 / 2])` into the segment `c' ({z'} × [0, 1 / 2])`, and let
`g : B → B'` be the restriction of `f`, sending only `z` to `z'`. Then the collar suspension of
`c` at `z` followed by the map `Hₖ₊₁(X, X ∖ {c (z, 1 / 2)}) ⟶ Hₖ₊₁(X', X' ∖ {c' (z', 1 / 2)})` of
`f` is the map `Hₖ(B, B ∖ {z}) ⟶ Hₖ(B', B' ∖ {z'})` of `g` followed by the collar suspension of
`c'` at `z'`. -/
@[reassoc]
theorem localHomologyCollarSuspensionIso_hom_naturality (k : ℕ) :
    (localHomologyCollarSuspensionIso hc z hDB hKB R hD k).hom ≫
        localHomologyMap R f hfp (k + 1) =
      localHomologyMap R g hg k ≫
        (localHomologyCollarSuspensionIso hc' z' hDB' hKB' R hD' k).hom := by
  have := isIso_singularHomologyδ_collarSegmentTriple hc' z' R k
  have hδ := TopTriple.singularHomologyδ_naturality (collarSegmentTripleHom c z c' z' f hfp hfK)
    R (k + 1) k rfl
  rw [outerPair_map_collarSegmentTripleHom] at hδ
  rw [← cancel_mono (TopTriple.singularHomologyδOfSubset R (compl_collarSegment_subset c' z')
      (k + 1) k), Category.assoc, Category.assoc,
    localHomologyCollarSuspensionIso_hom_comp_singularHomologyδOfSubset, localHomologyMap_def,
    localHomologyMap_def, ← hδ,
    localHomologyCollarSuspensionIso_hom_comp_singularHomologyδOfSubset_assoc,
    ← TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMap_comp]
  congr 1
  refine TopPair.hom_ext_of_fst _ ?_
  ext x
  apply Subtype.ext
  rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, innerPair_map_collarSegmentTripleHom_fst_apply,
    boundaryCollarSegmentMap_fst_apply, boundaryCollarSegmentMap_fst_apply,
    TopPair.ofSubsetMap_fst_apply, ConcreteCategory.hom_ofHom, hfg]

/-- **The inverse of the collar suspension is natural under maps that respect the collar
segments**, in the setting of
`TauCeti.IsCollar.localHomologyCollarSuspensionIso_hom_naturality`. -/
@[reassoc]
theorem localHomologyCollarSuspensionIso_inv_naturality (k : ℕ) :
    (localHomologyCollarSuspensionIso hc z hDB hKB R hD k).inv ≫ localHomologyMap R g hg k =
      localHomologyMap R f hfp (k + 1) ≫
        (localHomologyCollarSuspensionIso hc' z' hDB' hKB' R hD' k).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv,
    localHomologyCollarSuspensionIso_hom_naturality hc z hDB hKB hD hc' z' hDB' hKB' hD' R f hfp
      hfK g hfg hg]

end Naturality

/-! ### Collars carried by homeomorphisms -/

section Homeomorph

variable {X : Type w} [TopologicalSpace X] {X' : Type w} [TopologicalSpace X'] (e : X ≃ₜ X')
  {D : Set X} (c : D × Ico (0 : ℝ) 1 → X)

/-- The map `c : D × [0, 1) → X` carried by a homeomorphism `e : X ≃ₜ X'` to a map
`e '' D × [0, 1) → X'`, sending `(e m, t)` to `e (c (m, t))`. It is a collar of `e '' D` when `c`
is a collar of `D` (`TauCeti.IsCollar.isCollar_homeomorphCollar`). -/
def homeomorphCollar : ↥(e '' D) × Ico (0 : ℝ) 1 → X' :=
  e ∘ c ∘ Prod.map (e.image D).symm id

lemma homeomorphCollar_def : homeomorphCollar e c = e ∘ c ∘ Prod.map (e.image D).symm id :=
  (rfl)

/-- The collar carried by `e` sends `(e m, t)` to `e (c (m, t))`. -/
@[simp]
lemma homeomorphCollar_image_apply (m : D) (t : Ico (0 : ℝ) 1) :
    homeomorphCollar e c (e.image D m, t) = e (c (m, t)) := by
  rw [homeomorphCollar_def, Function.comp_apply, Function.comp_apply, Prod.map_apply,
    Homeomorph.symm_apply_apply, id]

/-- A collar `c` of `D` carried by a homeomorphism `e` is a collar of `e '' D`. -/
theorem isCollar_homeomorphCollar (hc : IsCollar (Subtype.val : D → X) c) :
    IsCollar (Subtype.val : ↥(e '' D) → X') (homeomorphCollar e c) := by
  have h := (hc.comp_homeomorph (e.image D).symm).isOpenEmbedding_comp e.isOpenEmbedding
  -- `e` sends the point of `D` corresponding to `y ∈ e '' D` back to `y`.
  have hval : (e ∘ Subtype.val ∘ (e.image D).symm : ↥(e '' D) → X') = Subtype.val :=
    funext fun y ↦ congrArg Subtype.val ((e.image D).apply_symm_apply y)
  rw [hval] at h
  exact h

/-- The segment of the collar carried by `e`, above `e z`, is the image under `e` of the segment
of `c` above `z`. -/
lemma collarSegment_homeomorphCollar (z : D) :
    collarSegment (homeomorphCollar e c) (e.image D z) = e '' collarSegment c z := by
  ext x
  simp only [mem_collarSegment_iff, homeomorphCollar_image_apply, mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t, ht, rfl⟩

/-- If the segment of `c` above `z` meets `B` at most in `z`, then the segment of the collar
carried by `e`, above `e z`, meets `e '' B` at most in `e z`. -/
lemma image_inter_collarSegment_homeomorphCollar_subset {B : Set X} {z : D}
    (hKB : B ∩ collarSegment c z ⊆ {(z : X)}) :
    e '' B ∩ collarSegment (homeomorphCollar e c) (e.image D z) ⊆
      {((e.image D z : ↥(e '' D)) : X')} := by
  rw [collarSegment_homeomorphCollar, ← image_inter e.injective, Homeomorph.image_apply_coe,
    ← image_singleton]
  exact image_mono hKB

variable [T2Space X] [T2Space X'] {B : Set X} {c} (hc : IsCollar (Subtype.val : D → X) c)
  (z : D) (hDB : D ⊆ B) (hKB : B ∩ collarSegment c z ⊆ {(z : X)}) (hD : D ∈ 𝓝[B] (z : X))
  {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

/-- **The collar suspension is natural under homeomorphisms.** For a homeomorphism
`e : X ≃ₜ X'`, the collar suspension of `c` at `z` followed by the map
`Hₖ₊₁(X, X ∖ {c (z, 1 / 2)}) ⟶ Hₖ₊₁(X', X' ∖ {e (c (z, 1 / 2))})` of `e` is the map
`Hₖ(B, B ∖ {z}) ⟶ Hₖ(e '' B, e '' B ∖ {e z})` of the restriction of `e` followed by the collar
suspension at `e z` of the collar `TauCeti.IsCollar.homeomorphCollar e c` of `e '' D`. -/
@[reassoc]
theorem localHomologyCollarSuspensionIso_hom_homeomorph (k : ℕ) :
    (localHomologyCollarSuspensionIso hc z hDB hKB R hD k).hom ≫
        localHomologyMap R e.toContinuousMap
          (fun _ hx ↦ e.injective
            ((mem_singleton_iff.1 hx).trans (homeomorphCollar_image_apply e c z _))) (k + 1) =
      localHomologyMap R (e.image B).toContinuousMap
          (fun _ hx ↦ (e.image B).injective
            (Subtype.ext (congrArg Subtype.val (mem_singleton_iff.1 hx)))) k ≫
        (localHomologyCollarSuspensionIso (isCollar_homeomorphCollar e c hc) (e.image D z)
          (image_mono hDB) (image_inter_collarSegment_homeomorphCollar_subset e c hKB) R
          (e.isEmbedding.map_nhdsWithin_eq B z ▸ Filter.image_mem_map hD) k).hom :=
  localHomologyCollarSuspensionIso_hom_naturality _ _ _ _ _ _ _ _ _ _ R _ _
    (collarSegment_homeomorphCollar e c z ▸ (e.preimage_image _).subset) _ (fun _ ↦ rfl) _ k

/-- **The inverse of the collar suspension is natural under homeomorphisms**, in the setting of
`TauCeti.IsCollar.localHomologyCollarSuspensionIso_hom_homeomorph`. -/
@[reassoc]
theorem localHomologyCollarSuspensionIso_inv_homeomorph (k : ℕ) :
    (localHomologyCollarSuspensionIso hc z hDB hKB R hD k).inv ≫
        localHomologyMap R (e.image B).toContinuousMap
          (fun _ hx ↦ (e.image B).injective
            (Subtype.ext (congrArg Subtype.val (mem_singleton_iff.1 hx)))) k =
      localHomologyMap R e.toContinuousMap
          (fun _ hx ↦ e.injective
            ((mem_singleton_iff.1 hx).trans (homeomorphCollar_image_apply e c z _))) (k + 1) ≫
        (localHomologyCollarSuspensionIso (isCollar_homeomorphCollar e c hc) (e.image D z)
          (image_mono hDB) (image_inter_collarSegment_homeomorphCollar_subset e c hKB) R
          (e.isEmbedding.map_nhdsWithin_eq B z ▸ Filter.image_mem_map hD) k).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv,
    localHomologyCollarSuspensionIso_hom_homeomorph]

end Homeomorph

/-! ### The slices of the collar -/

section CollarSlice

variable {X : Type w} [TopologicalSpace X] {D : Set X} {c : D × Ico (0 : ℝ) 1 → X}
  (hc : IsCollar (Subtype.val : D → X) c) (z : D)
include hc

/-- The slice `m ↦ c (m, t)` of a collar at a depth `t ≠ 1 / 2`, as a map of pairs
`(D, D ∖ {z}) ⟶ (X ∖ {c (z, 1 / 2)}, X ∖ c ({z} × [0, 1 / 2]))` into the inner pair of
`TauCeti.IsCollar.collarSegmentTriple`. -/
def collarSlicePairHom (t : Ico (0 : ℝ) 1) (ht : (t : ℝ) ≠ 1 / 2) :
    TopPair.ofSubset ({z}ᶜ : Set (TopCat.of D)) ⟶
      TopTriple.innerPair.obj (collarSegmentTriple c z) :=
  TopTriple.ofSubsetInnerPairMap _
    (TopCat.ofHom ⟨fun m : D ↦ c (m, t), by have := hc.isOpenEmbedding.continuous; fun_prop⟩)
    (fun _ ↦ hc.apply_ne_apply_half z ht)
    (fun _ hm h ↦ hm ((apply_mem_collarSegment_iff hc z).1 h).1)

/-- The slice `TauCeti.IsCollar.collarSlicePairHom` at `t` sends `m` to `c (m, t)`. -/
lemma collarSlicePairHom_fst_apply (t : Ico (0 : ℝ) 1) (ht : (t : ℝ) ≠ 1 / 2) (m : D) :
    (TopPair.Hom.fst (collarSlicePairHom hc z t ht) m).val = c (m, t) := by
  rw [collarSlicePairHom]
  exact TopTriple.ofSubsetInnerPairMap_fst_apply _ _ _ _ _

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

/-- The slice `m ↦ c (m, t)` at a depth `t > 1 / 2` lies in `X ∖ c ({z} × [0, 1 / 2])`, so as a
map of pairs `(D, D ∖ {z}) ⟶ (X ∖ {c (z, 1 / 2)}, X ∖ c ({z} × [0, 1 / 2]))` it induces zero on
singular homology. -/
lemma singularHomologyMap_collarSlicePairHom_of_gt (t : Ico (0 : ℝ) 1) (ht : 1 / 2 < (t : ℝ))
    (k : ℕ) :
    TopPair.singularHomologyMap (collarSlicePairHom hc z t ht.ne') R k = 0 :=
  TopPair.singularHomologyMap_eq_zero_of_fac _ R
    (TopCat.ofHom ⟨fun m : D ↦ (⟨c (m, t), fun h ↦
      ht.not_ge ((apply_mem_collarSegment_iff hc z).1 h).2⟩ : ↥(collarSegment c z)ᶜ), by
        have := hc.isOpenEmbedding.continuous; fun_prop⟩)
    (by
      ext m
      rw [← Subtype.coe_inj, collarSlicePairHom_fst_apply]
      rfl) k

/-- The slice `m ↦ c (m, t)` at a depth `t < 1 / 2` induces the same map on singular homology as
the inclusion `TauCeti.IsCollar.collarSegmentTripleInnerMap`. -/
lemma singularHomologyMap_collarSlicePairHom_of_lt (t : Ico (0 : ℝ) 1) (ht : (t : ℝ) < 1 / 2)
    (k : ℕ) :
    TopPair.singularHomologyMap (collarSlicePairHom hc z t ht.ne) R k =
      TopPair.singularHomologyMap (collarSegmentTripleInnerMap hc z) R k := by
  -- The target is named, as in `collarSegmentTripleInnerMap_eq`, so that both composites are maps
  -- into the inner pair of `collarSegmentTriple c z`.
  have e₁ : collarSlicePairHom hc z t ht.ne =
      CategoryStruct.comp (Z := TopTriple.innerPair.obj (collarSegmentTriple c z))
        (CollarModel.toLowerAt z t ht)
        (CollarModel.lowerPairMap z ≫ TopTriple.innerPair.map (CollarModel.collarTripleMap hc z)) :=
    -- The first components agree pointwise by definition, once `lowerPairMap_fst` exposes the
    -- inclusion that `TopPair.ofInclusionMap` hides, and `toLowerAt_fst` the slice that
    -- `TopTriple.ofSubsetInnerPairMap` hides.
    TopPair.hom_ext_of_fst _ (by
      rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, CollarModel.lowerPairMap_fst,
        CollarModel.toLowerAt_fst]
      ext m
      rw [← Subtype.coe_inj, collarSlicePairHom_fst_apply]
      rfl)
  have e₀ : collarSegmentTripleInnerMap hc z =
      CategoryStruct.comp (Z := TopTriple.innerPair.obj (collarSegmentTriple c z))
        (CollarModel.toLower z)
        (CollarModel.lowerPairMap z ≫ TopTriple.innerPair.map (CollarModel.collarTripleMap hc z)) :=
    (collarSegmentTripleInnerMap_eq hc z).trans (Category.assoc _ _ _)
  rw [e₁, e₀, TopPair.singularHomologyMap_comp,
    TopPair.singularHomologyMap_comp (CollarModel.toLower z),
    CollarModel.singularHomologyMap_toLowerAt]

end CollarSlice

section Complement

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {X : Type w} [TopologicalSpace X] {S : Set X} {c : ↥Sᶜ × Ico (0 : ℝ) 1 → X}
  (hc : IsCollar (Subtype.val : ↥Sᶜ → X) c) (z : ↥Sᶜ)
include hc

-- The first component of the outer map of `CollarModel.boundaryTripleMap hc z` is the identity of
-- `X`, by the definition of `CollarModel.boundaryTripleMap`.
private lemma outerPair_map_boundaryTripleMap :
    TopTriple.outerPair.map (CollarModel.boundaryTripleMap hc z) =
      TopPair.ofSubsetMap (𝟙 (TopCat.of X))
        (compl_subset_compl.2 (singleton_subset_iff.2
          (notMem_compl_iff.1 (hc.apply_half_notMem z)))) :=
  TopPair.hom_ext_of_fst _ (TopPair.ofSubsetMap_fst _ _).symm

/-- **The connecting morphism of `(X, ∂X)` at a collared point, through the segment triple.** Let
`c` be a collar of the complement `∂X = X ∖ S` and `z ∈ ∂X`. The connecting morphism
`Hₖ₊₁(X, ∂X) ⟶ Hₖ(∂X)`, followed by the passage to `Hₖ(∂X, ∂X ∖ {z})` and by the inclusion
`TauCeti.IsCollar.collarSegmentTripleInnerMap`, is the restriction to the local homology
`Hₖ₊₁(X, X ∖ {c (z, 1 / 2)})` followed by the connecting morphism of the triple
`(X, X ∖ {c (z, 1 / 2)}, X ∖ c ({z} × [0, 1 / 2]))`. -/
@[reassoc]
theorem singularHomologyδ_comp_singularHomologyπ_comp_collarSegmentTripleInnerMap (k : ℕ) :
    (TopPair.ofSubset (X := TopCat.of X) Sᶜ).singularHomologyδ R (k + 1) k rfl ≫
        (TopPair.ofSubset ({z}ᶜ : Set (TopCat.of ↥Sᶜ))).singularHomologyπ R k ≫
          TopPair.singularHomologyMap (collarSegmentTripleInnerMap hc z) R k =
      localHomologyRestriction R
          (singleton_subset_iff.2 (notMem_compl_iff.1 (hc.apply_half_notMem z))) (k + 1) ≫
        TopTriple.singularHomologyδOfSubset R (compl_collarSegment_subset c z) (k + 1) k rfl := by
  have hδ := TopTriple.singularHomologyδ_naturality (CollarModel.boundaryTripleMap hc z) R
    (k + 1) k rfl
  rw [innerPair_map_boundaryTripleMap, outerPair_map_boundaryTripleMap] at hδ
  rw [localHomologyRestriction_def]
  refine .trans ?_ hδ
  rw [TopTriple.singularHomologyδ_eq_comp_singularHomologyπ (CollarModel.boundaryTriple z) R
    (k + 1) k rfl]
  -- The outer and inner pairs of `CollarModel.boundaryTriple z` unfold, by the `abbrev`s
  -- `TopTriple.outerPair`, `TopTriple.innerPair` and `TopTriple.of`, to `TopPair.ofSubset Sᶜ` and
  -- `TopPair.ofSubset ({z}ᶜ : Set ↥Sᶜ)`.
  exact (Category.assoc _ _ _).symm

end Complement

end IsCollar

end TauCeti

end
