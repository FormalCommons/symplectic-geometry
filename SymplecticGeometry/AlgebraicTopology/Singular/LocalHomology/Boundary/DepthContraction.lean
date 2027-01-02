/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.FundamentalClass
public import SymplecticGeometry.Topology.Category.TopTriple
import all SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.FundamentalClass

/-!
# Contracting the depth of a collar over a set

Let `c : N × [0, 1) → X` be a collar of `f : N → X` (Tau Ceti's `TauCeti.IsCollar f c`) and
`L ⊆ N` any subset. Write `U = c (N × [0, 1 / 2))` for the lower half of the collar and
`K = c (L × [0, 1 / 2])` (`TauCeti.CollarModel.segments L` is `L × [0, 1 / 2]`). This file shows
that `m ↦ f m` is a map of pairs

`(N, N ∖ L) ⟶ (U ∩ (Kᶜ ∪ range f), U ∩ Kᶜ)`

(`TauCeti.IsCollar.toLowerOutsideImage`) that induces isomorphisms on singular homology in every
degree, with coefficients in any abelian category with coproducts
(`TauCeti.IsCollar.isIso_singularHomologyMap_toLowerOutsideImage`).

In the model `N × [0, 1)` the pair on the right is
`((N ∖ L) × [0, 1 / 2) ∪ N × {0}, (N ∖ L) × [0, 1 / 2))`
(`TauCeti.CollarModel.lowerOutsidePair`). Scaling the depth to `0` keeps both of its sets, so the
projection `(m, s) ↦ m` is a homotopy inverse of `m ↦ (m, 0)`
(`TauCeti.CollarModel.isIso_singularHomologyMap_toLowerOutside`). The collar restricts to a
homeomorphism from this model pair onto the pair in `X`
(`TauCeti.IsCollar.lowerOutsidePairIso`), which carries the one statement to the other.

## Main definitions

* `TauCeti.CollarModel.segments`: the set `L × [0, 1 / 2]` of `N × [0, 1)`.
* `TauCeti.CollarModel.lowerOutsidePair`: the model pair.
* `TauCeti.CollarModel.toLowerOutside` and `TauCeti.CollarModel.fromLowerOutside`: the
  inclusion `m ↦ (m, 0)` of `(N, N ∖ L)` into the model pair and the projection back.
* `TauCeti.IsCollar.lowerOutsideImagePair`: the pair `(U ∩ (Kᶜ ∪ range f), U ∩ Kᶜ)`.
* `TauCeti.IsCollar.lowerOutsidePairIso`: the collar as an isomorphism from the model pair onto
  `(U ∩ (Kᶜ ∪ range f), U ∩ Kᶜ)`.
* `TauCeti.IsCollar.toLowerOutsideImage`: the map of pairs `m ↦ f m`.

## Main results

* `TauCeti.CollarModel.isCompact_segments`: `L × [0, 1 / 2]` is compact when `L` is.
* `TauCeti.CollarModel.isIso_singularHomologyMap_toLowerOutside`: the model inclusion induces
  isomorphisms on singular homology.
* `TauCeti.IsCollar.toLowerOutside_comp_lowerOutsidePairIso_hom`: the map `m ↦ f m` is the model
  inclusion followed by the collar.
* `TauCeti.IsCollar.isIso_singularHomologyMap_toLowerOutsideImage`: the map `m ↦ f m` induces
  isomorphisms on singular homology.

## Implementation notes

The model pair, the maps between it and `(N, N ∖ L)`, and the homotopy adapt Tau Ceti's private
`TauCeti.CollarModel.lowerPair`, `TauCeti.CollarModel.toLower`, `TauCeti.CollarModel.fromLower`
and `TauCeti.CollarModel.isIso_singularHomologyMap_toLower` (copied into
`SymplecticGeometry/AlgebraicTopology/Singular/LocalHomology/Boundary/FundamentalClass.lean`) from
a point `b` to a set `L`, with `N × {0}` added to the larger set. The homotopy is the restriction
of the copied `TauCeti.CollarModel.lowerHomotopy`. The file imports the bodies of the copied
definitions (`import all`) to compute the values of that homotopy. The proof of
`TauCeti.CollarModel.isCompact_segments` adapts that of the copied private
`TauCeti.CollarModel.isCompact_segment` from a point to a compact set.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.1: homotopy invariance
  of relative homology.
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology

universe w v u

namespace TauCeti

namespace CollarModel

section Model

variable {B : Type w} (L : Set B)

/-- The set `L × [0, 1 / 2]` of `B × [0, 1)`, the union of the segments `{b} × [0, 1 / 2]` for
`b ∈ L`. -/
def segments : Set (B × Ico (0 : ℝ) 1) := {q | q.1 ∈ L ∧ (q.2 : ℝ) ≤ 1 / 2}

@[simp]
lemma mem_segments_iff {q : B × Ico (0 : ℝ) 1} : q ∈ segments L ↔ q.1 ∈ L ∧ (q.2 : ℝ) ≤ 1 / 2 :=
  Iff.rfl

/-- The segments over a point are the segment over it. -/
lemma segments_singleton (b : B) : segments {b} = segment b :=
  Set.ext fun _ ↦ Iff.rfl

variable [TopologicalSpace B] in
/-- The set `L × [0, 1 / 2]` of `B × [0, 1)` is compact when `L` is. -/
lemma isCompact_segments {L : Set B} (hL : IsCompact L) : IsCompact (segments L) := by
  have hI : IsCompact (Iic half) := by
    rw [IsEmbedding.subtypeVal.isCompact_iff, Set.image_subtype_val_Ico_Iic half]
    exact isCompact_Icc (X := ℝ)
  have hs : segments L = L ×ˢ Iic half := by
    ext q
    simp [← Subtype.coe_le_coe, coe_half]
  rw [hs]
  exact hL.prod hI

@[simp]
lemma mem_lower_iff {q : B × Ico (0 : ℝ) 1} : q ∈ lower B ↔ (q.2 : ℝ) < 1 / 2 :=
  Iff.rfl

/-- The points `(m, s)` of `B × [0, 1)` with `s < 1 / 2` and `m ∉ L`. -/
def lowerOutside : Set (B × Ico (0 : ℝ) 1) := {q | (q.2 : ℝ) < 1 / 2 ∧ q.1 ∉ L}

@[simp]
lemma mem_lowerOutside_iff {q : B × Ico (0 : ℝ) 1} :
    q ∈ lowerOutside L ↔ (q.2 : ℝ) < 1 / 2 ∧ q.1 ∉ L :=
  Iff.rfl

/-- The points `(m, s)` of `B × [0, 1)` with `s < 1 / 2` and either `m ∉ L` or `s = 0`. -/
def lowerOutsideOrBottom : Set (B × Ico (0 : ℝ) 1) :=
  {q | (q.2 : ℝ) < 1 / 2 ∧ (q.1 ∉ L ∨ (q.2 : ℝ) = 0)}

@[simp]
lemma mem_lowerOutsideOrBottom_iff {q : B × Ico (0 : ℝ) 1} :
    q ∈ lowerOutsideOrBottom L ↔ (q.2 : ℝ) < 1 / 2 ∧ (q.1 ∉ L ∨ (q.2 : ℝ) = 0) :=
  Iff.rfl

lemma lowerOutside_subset_lowerOutsideOrBottom : lowerOutside L ⊆ lowerOutsideOrBottom L :=
  fun _ hq ↦ ⟨hq.1, Or.inl hq.2⟩

/-- A point of depth less than `1 / 2` lies outside `L × [0, 1 / 2]` exactly when it lies over
`B ∖ L`. -/
lemma notMem_segments_iff {q : B × Ico (0 : ℝ) 1} (hq : (q.2 : ℝ) < 1 / 2) :
    q ∉ segments L ↔ q.1 ∉ L :=
  ⟨fun h hL ↦ h ⟨hL, hq.le⟩, fun h hs ↦ h hs.1⟩

end Model

section ModelTop

variable {B : Type w} [TopologicalSpace B] (L : Set B)

/-- The pair `((B ∖ L) × [0, 1 / 2) ∪ B × {0}, (B ∖ L) × [0, 1 / 2))`. -/
abbrev lowerOutsidePair : TopPair.{w} :=
  TopPair.ofInclusion (X := TopCat.of (B × Ico (0 : ℝ) 1))
    (lowerOutside_subset_lowerOutsideOrBottom L)

/-- The inclusion `m ↦ (m, 0)` of `(B, B ∖ L)` into `TauCeti.CollarModel.lowerOutsidePair L`. -/
def toLowerOutside : TopPair.ofSubset (X := TopCat.of B) (Lᶜ : Set B) ⟶ lowerOutsidePair L :=
  TopPair.ofHom
    (TopCat.ofHom ⟨fun m ↦ ⟨(m, bottom), bottom_lt_half, Or.inr rfl⟩,
      (continuous_id.prodMk continuous_const).subtype_mk _⟩)
    (TopCat.ofHom ⟨fun m ↦ ⟨(m.val, bottom), bottom_lt_half, m.property⟩,
      (continuous_subtypeVal.prodMk continuous_const).subtype_mk _⟩) rfl

/-- The first component of `TauCeti.CollarModel.toLowerOutside L` is `m ↦ (m, 0)`. -/
@[simp]
lemma toLowerOutside_fst_apply (m : B) :
    (TopPair.Hom.fst (toLowerOutside L) m).val = (m, ⟨0, le_rfl, by norm_num⟩) :=
  (rfl)

/-- The projection `(m, s) ↦ m` of `TauCeti.CollarModel.lowerOutsidePair L` onto `(B, B ∖ L)`. -/
def fromLowerOutside : lowerOutsidePair L ⟶ TopPair.ofSubset (X := TopCat.of B) (Lᶜ : Set B) :=
  TopPair.ofHom
    (TopCat.ofHom ⟨fun q : lowerOutsideOrBottom L ↦ (q : B × Ico (0 : ℝ) 1).1, by fun_prop⟩)
    (TopCat.ofHom ⟨fun q : lowerOutside L ↦ ⟨(q : B × Ico (0 : ℝ) 1).1, q.property.2⟩,
      (continuous_fst.comp continuous_subtypeVal).subtype_mk _⟩) rfl

lemma toLowerOutside_comp_fromLowerOutside : toLowerOutside L ≫ fromLowerOutside L = 𝟙 _ :=
  TopPair.hom_ext_of_fst _ rfl

/-- Contracting the depth coordinate of `lowerOutsideOrBottom L` to `0`: the restriction of
`TauCeti.CollarModel.lowerContraction`. -/
def lowerOutsideContraction : C(lowerOutsideOrBottom L, lowerOutsideOrBottom L) :=
  ⟨fun q ↦ ⟨lowerContraction B ⟨q.val, q.property.1⟩, bottom_lt_half, Or.inr rfl⟩, by
    have := (lowerContraction B).continuous; fun_prop⟩

/-- Scaling the depth coordinate deforms `TauCeti.CollarModel.lowerOutsideContraction L` into the
identity: the restriction of `TauCeti.CollarModel.lowerHomotopy`. -/
def lowerOutsideHomotopy :
    (lowerOutsideContraction L).Homotopy (ContinuousMap.id (lowerOutsideOrBottom L)) where
  toFun x := ⟨lowerHomotopy B (x.1, ⟨x.2.val, x.2.property.1⟩),
    (lowerHomotopy B (x.1, ⟨x.2.val, x.2.property.1⟩)).property,
    -- The ascription unfolds the depth of the point of `lowerHomotopy B` to its value.
    x.2.property.2.imp id fun h ↦
      show (x.1 : ℝ) * ((x.2 : B × Ico (0 : ℝ) 1).2 : ℝ) = 0 by rw [h, mul_zero]⟩
  continuous_toFun := by
    have := (lowerHomotopy B).continuous; fun_prop
  map_zero_left q :=
    Subtype.ext (congrArg Subtype.val ((lowerHomotopy B).apply_zero ⟨q.val, q.property.1⟩) :)
  map_one_left q :=
    Subtype.ext (congrArg Subtype.val ((lowerHomotopy B).apply_one ⟨q.val, q.property.1⟩) :)

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

/-- `(B, B ∖ L) ⟶ TauCeti.CollarModel.lowerOutsidePair L`, `m ↦ (m, 0)`, induces isomorphisms on
relative singular homology: the projection is a homotopy inverse. -/
instance isIso_singularHomologyMap_toLowerOutside (k : ℕ) :
    IsIso (TopPair.singularHomologyMap (toLowerOutside L) R k) := by
  refine TopPair.isIso_singularHomologyMap _ (fromLowerOutside L)
    (toLowerOutside_comp_fromLowerOutside L ▸ TopPair.Homotopy.refl _) ?_ R k
  have h : fromLowerOutside L ≫ toLowerOutside L =
      TopPair.ofInclusionMap (lowerOutside_subset_lowerOutsideOrBottom L)
        (lowerOutside_subset_lowerOutsideOrBottom L) (lowerOutsideContraction L)
        fun q (hq : (q : B × Ico (0 : ℝ) 1) ∈ lowerOutside L) ↦
          ((mem_lowerOutside_iff L).2 ⟨bottom_lt_half, ((mem_lowerOutside_iff L).1 hq).2⟩ :
            ((lowerOutsideContraction L q : lowerOutsideOrBottom L) : B × Ico (0 : ℝ) 1) ∈
              lowerOutside L) :=
    TopPair.hom_ext_of_fst _ (by rw [TopPair.ofInclusionMap_fst]; rfl)
  rw [h, ← TopPair.ofInclusionMap_id]
  exact TopPair.ofInclusionHomotopy (hst := lowerOutside_subset_lowerOutsideOrBottom L)
    (hst' := lowerOutside_subset_lowerOutsideOrBottom L) (lowerOutsideHomotopy L)
    fun τ q (hq : (q : B × Ico (0 : ℝ) 1) ∈ lowerOutside L) ↦
      ((mem_lowerOutside_iff L).2
          ⟨(lowerOutsideHomotopy L (τ, q)).property.1, ((mem_lowerOutside_iff L).1 hq).2⟩ :
        ((lowerOutsideHomotopy L (τ, q) : lowerOutsideOrBottom L) : B × Ico (0 : ℝ) 1) ∈
          lowerOutside L)

end ModelTop

end CollarModel

namespace IsCollar

open CollarModel (lower segments lowerOutside lowerOutsideOrBottom notMem_segments_iff
  bottom_lt_half toLowerOutside toLowerOutside_fst_apply)

section Sets

variable {X N : Type w} {f : N → X} {c : N × Ico (0 : ℝ) 1 → X}
  [TopologicalSpace X] [TopologicalSpace N] (hc : IsCollar f c) (L : Set N)
include hc

/-- A point `c q` lies in `U ∩ Kᶜ` exactly when `q` lies in the model set
`TauCeti.CollarModel.lowerOutside L`. -/
lemma apply_mem_lowerOutside_iff {q : N × Ico (0 : ℝ) 1} :
    c q ∈ c '' lower N ∩ (c '' segments L)ᶜ ↔ q ∈ lowerOutside L := by
  rw [mem_inter_iff, mem_compl_iff, hc.isOpenEmbedding.injective.mem_set_image,
    hc.isOpenEmbedding.injective.mem_set_image]
  exact ⟨fun h ↦ ⟨h.1, (notMem_segments_iff L h.1).1 h.2⟩,
    fun h ↦ ⟨h.1, (notMem_segments_iff L h.1).2 h.2⟩⟩

/-- A point `c q` lies in `U ∩ (Kᶜ ∪ range f)` exactly when `q` lies in the model set
`TauCeti.CollarModel.lowerOutsideOrBottom L`. -/
lemma apply_mem_lowerOutsideOrBottom_iff {q : N × Ico (0 : ℝ) 1} :
    c q ∈ c '' lower N ∩ ((c '' segments L)ᶜ ∪ range f) ↔ q ∈ lowerOutsideOrBottom L := by
  rw [mem_inter_iff, mem_union, mem_compl_iff, hc.isOpenEmbedding.injective.mem_set_image,
    hc.isOpenEmbedding.injective.mem_set_image, hc.apply_mem_range_iff]
  refine and_congr_right fun h ↦ ?_
  rw [notMem_segments_iff L h]

end Sets

section Pairs

variable {X N : Type w} {f : N → X} {c : N × Ico (0 : ℝ) 1 → X} (L : Set N)

/-- The smaller set `U ∩ Kᶜ` of the pair lies in the larger set `U ∩ (Kᶜ ∪ range f)`. -/
lemma image_lower_inter_compl_subset :
    c '' lower N ∩ (c '' segments L)ᶜ ⊆ c '' lower N ∩ ((c '' segments L)ᶜ ∪ range f) :=
  inter_subset_inter_right _ subset_union_left

variable [TopologicalSpace X] [TopologicalSpace N] (hc : IsCollar f c)

variable (f c) in
/-- The pair `(U ∩ (Kᶜ ∪ range f), U ∩ Kᶜ)` for `U = c (N × [0, 1 / 2))` and
`K = c (L × [0, 1 / 2])`. -/
abbrev lowerOutsideImagePair : TopPair.{w} :=
  TopPair.ofInclusion (X := TopCat.of X) (image_lower_inter_compl_subset (f := f) (c := c) L)

include hc

/-- The collar restricted to the model pair, as a map of pairs into
`(U ∩ (Kᶜ ∪ range f), U ∩ Kᶜ)`. -/
def lowerOutsidePairHom : CollarModel.lowerOutsidePair L ⟶ lowerOutsideImagePair f c L :=
  TopPair.ofInclusionMap _ _
    ⟨fun q ↦ ⟨c q, (hc.apply_mem_lowerOutsideOrBottom_iff L).2 q.property⟩, by
      have := hc.isOpenEmbedding.continuous; fun_prop⟩
    fun _ hq ↦ (hc.apply_mem_lowerOutside_iff L).2 hq

/-- On ambient spaces, `TauCeti.IsCollar.lowerOutsidePairHom hc L` is `c`. -/
lemma lowerOutsidePairHom_fst_apply (q : lowerOutsideOrBottom L) :
    (TopPair.Hom.fst (hc.lowerOutsidePairHom L) q).val = c q := by
  rw [lowerOutsidePairHom, TopPair.ofInclusionMap_fst_apply, ContinuousMap.coe_mk]

/-- The collar restricted to the model pair is an isomorphism of pairs: `c` is an embedding,
and it maps each set of the model pair onto the corresponding set of
`(U ∩ (Kᶜ ∪ range f), U ∩ Kᶜ)`. -/
instance isIso_lowerOutsidePairHom : IsIso (hc.lowerOutsidePairHom L) := by
  have : IsIso (TopPair.Hom.fst (hc.lowerOutsidePairHom L)) := by
    rw [TopCat.isIso_iff_isHomeomorph, isHomeomorph_iff_isEmbedding_surjective]
    refine ⟨IsEmbedding.subtypeVal.of_comp_iff.1 ?_, ?_⟩
    · rw [show Subtype.val ∘ TopPair.Hom.fst (hc.lowerOutsidePairHom L) = c ∘ Subtype.val from
        funext (hc.lowerOutsidePairHom_fst_apply L)]
      exact hc.isOpenEmbedding.isEmbedding.comp IsEmbedding.subtypeVal
    · rintro ⟨x, hx⟩
      obtain ⟨q, -, rfl⟩ := hx.1
      exact ⟨⟨q, (hc.apply_mem_lowerOutsideOrBottom_iff L).1 hx⟩,
        Subtype.ext (hc.lowerOutsidePairHom_fst_apply L _)⟩
  refine TopPair.isIso_of_isIso_fst_of_surjective_snd _ ?_
  rintro ⟨x, hx⟩
  obtain ⟨q, -, rfl⟩ := hx.1
  refine ⟨⟨q, (hc.apply_mem_lowerOutside_iff L).1 hx⟩, Subtype.ext ?_⟩
  rw [lowerOutsidePairHom, TopPair.ofInclusionMap_snd_apply, ContinuousMap.coe_mk]

/-- The collar restricted to the model pair, as an isomorphism onto
`(U ∩ (Kᶜ ∪ range f), U ∩ Kᶜ)`. -/
def lowerOutsidePairIso : CollarModel.lowerOutsidePair L ≅ lowerOutsideImagePair f c L :=
  asIso (hc.lowerOutsidePairHom L)

/-- On ambient spaces, `TauCeti.IsCollar.lowerOutsidePairIso hc L` is `c`. -/
lemma lowerOutsidePairIso_hom_fst_apply (q : lowerOutsideOrBottom L) :
    (TopPair.Hom.fst (hc.lowerOutsidePairIso L).hom q).val = c q := by
  rw [lowerOutsidePairIso, asIso_hom, lowerOutsidePairHom_fst_apply]

/-- The map of pairs `(N, N ∖ L) ⟶ (U ∩ (Kᶜ ∪ range f), U ∩ Kᶜ)` given by `m ↦ f m`, for
`U = c (N × [0, 1 / 2))` and `K = c (L × [0, 1 / 2])`. -/
def toLowerOutsideImage :
    TopPair.ofSubset (X := TopCat.of N) (Lᶜ : Set N) ⟶ lowerOutsideImagePair f c L :=
  -- Each `show` states the point `TopCat.ofHom ⟨f, _⟩ m` as `f m`, so that `▸` can rewrite it
  -- along `hc.apply_zero m : c (m, 0) = f m`.
  TopTriple.ofSubsetInnerPairMap (X := TopCat.of X) _ (TopCat.ofHom ⟨f, hc.continuous⟩)
    (fun m ↦ show f m ∈ _ from hc.apply_zero m ▸
      (hc.apply_mem_lowerOutsideOrBottom_iff L).2 ⟨bottom_lt_half, Or.inr rfl⟩)
    fun m hm ↦ show f m ∈ _ from
      hc.apply_zero m ▸ (hc.apply_mem_lowerOutside_iff L).2 ⟨bottom_lt_half, hm⟩

/-- The map of pairs `TauCeti.IsCollar.toLowerOutsideImage hc L` sends `m` to `f m`. -/
@[simp]
lemma toLowerOutsideImage_fst_apply (m : N) :
    (TopPair.Hom.fst (hc.toLowerOutsideImage L) m).val = f m := by
  rw [toLowerOutsideImage]
  exact TopTriple.ofSubsetInnerPairMap_fst_apply (Y := TopCat.of N) (X := TopCat.of X) _ _ _ _ m

/-- The map `m ↦ f m` is the model inclusion `m ↦ (m, 0)` followed by the collar. -/
lemma toLowerOutside_comp_lowerOutsidePairIso_hom :
    toLowerOutside L ≫ (hc.lowerOutsidePairIso L).hom = hc.toLowerOutsideImage L :=
  TopPair.hom_ext_of_fst _ <| by
    ext m
    refine Subtype.ext ?_
    rw [TopPair.Hom.fst_comp, TopCat.comp_app, lowerOutsidePairIso_hom_fst_apply,
      toLowerOutside_fst_apply, toLowerOutsideImage_fst_apply, hc.apply_zero]

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

/-- **Contracting the depth of a collar over a set.** For a collar `c` of `f : N → X` and any
`L ⊆ N`, the map of pairs `(N, N ∖ L) ⟶ (U ∩ (Kᶜ ∪ range f), U ∩ Kᶜ)`, `m ↦ f m`, where
`U = c (N × [0, 1 / 2))` and `K = c (L × [0, 1 / 2])`, induces isomorphisms on relative singular
homology in every degree. -/
instance isIso_singularHomologyMap_toLowerOutsideImage (k : ℕ) :
    IsIso (TopPair.singularHomologyMap (hc.toLowerOutsideImage L) R k) := by
  rw [← hc.toLowerOutside_comp_lowerOutsidePairIso_hom, TopPair.singularHomologyMap_comp]
  have : IsIso (TopPair.singularHomologyMap (hc.lowerOutsidePairIso L).hom R k) :=
    (TopPair.singularHomologyMapIso R (hc.lowerOutsidePairIso L) k).isIso_hom
  infer_instance

end Pairs

end IsCollar

end TauCeti

end
