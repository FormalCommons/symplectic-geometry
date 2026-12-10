/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.FundamentalClass
public import SymplecticGeometry.AlgebraicTopology.Singular.Triple
import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding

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
  `Hₖ₊₁(X, X ∖ {p})` followed by the connecting morphism of the triple.

Tau Ceti's collar suspension `TauCeti.IsCollar.localHomologySuccIso` is built from this triple,
but its construction is not visible from outside Tau Ceti's file, so computations of it in
positive degree go through the triple built here.

## Main definitions

* `TauCeti.IsCollar.collarSegment`: the segment `c ({z} × [0, 1 / 2])` of the collar.
* `TauCeti.IsCollar.collarSegmentTriple`: the triple `(X, X ∖ {c (z, 1 / 2)}, X ∖ σ)`.
* `TauCeti.IsCollar.collarSegmentTripleInnerMap`: the inclusion of `(D, D ∖ {z})` into the inner
  pair of that triple.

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
* the naturality argument adapts `TauCeti.IsCollar.singularHomologyδ_comp_singularHomologyπ`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 2.1, the long exact
  sequence of a triple, and Section 3.3, local homology.
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology

universe w v u

namespace TauCeti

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

private lemma preimage_collarSegment : c ⁻¹' collarSegment c z = CollarModel.segment z := by
  rw [collarSegment_eq_image_segment]
  exact hc.isOpenEmbedding.injective.preimage_image _

/-- The inclusion `ψ : (D, D ∖ {z}) ⟶ (X ∖ {c (z, 1 / 2)}, X ∖ c ({z} × [0, 1 / 2]))` of pairs,
into the inner pair of `TauCeti.IsCollar.collarSegmentTriple`. -/
def collarSegmentTripleInnerMap :
    TopPair.ofSubset ({z}ᶜ : Set (TopCat.of D)) ⟶
      TopTriple.innerPair.obj (collarSegmentTriple c z) :=
  TopPair.ofHom
    (TopCat.ofHom ⟨fun w : D ↦ ⟨w, fun h ↦ hc.apply_half_notMem z (h ▸ w.property)⟩,
      by fun_prop⟩)
    (TopCat.ofHom ⟨fun w : ↥({z}ᶜ : Set D) ↦
      ⟨(w : D), notMem_collarSegment hc z w.property⟩, by fun_prop⟩) rfl

/-- The inclusion `TauCeti.IsCollar.collarSegmentTripleInnerMap` sends `w ∈ D` to `w`. -/
@[simp]
lemma collarSegmentTripleInnerMap_fst_apply (w : D) :
    (TopPair.Hom.fst (collarSegmentTripleInnerMap hc z) w).val = w :=
  (rfl)

-- `CollarModel.boundaryTripleMap hc z` is a map into `CollarModel.spaceTriple z`, which is
-- `collarSegmentTriple c z` after unfolding `collarSegment` and `CollarModel.segment`; its source
-- has inner pair `TopPair.ofSubset ({z}ᶜ : Set D)` after unfolding the `abbrev`s
-- `TopTriple.innerPair` and `TopTriple.of`.
private lemma innerPair_map_boundaryTripleMap :
    TopTriple.innerPair.map (CollarModel.boundaryTripleMap hc z) =
      collarSegmentTripleInnerMap hc z :=
  TopPair.hom_ext_of_fst _ rfl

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
