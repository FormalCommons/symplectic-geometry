/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.Triple
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Boundary.FundamentalClass
import TauCeti.AlgebraicTopology.Singular.Excision
import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding

/-!
# The triple of a point of a collar and the segment below it

Let `c : D × [0, 1) → X` be a collar of a subset `D` of a Hausdorff space `X`, and `z ∈ D`. Write
`p = c (z, 1 / 2)` and `σ = c ({z} × [0, 1 / 2])` for the segment of the collar from `z` up to `p`
(`TauCeti.IsCollar.collarSegment`). This file studies the triple `(X, X ∖ {p}, X ∖ σ)`
(`TauCeti.IsCollar.collarSegmentTriple`) and the inclusion of pairs
`ψ : (D, D ∖ {z}) ⟶ (X ∖ {p}, X ∖ σ)` (`TauCeti.IsCollar.collarSegmentTripleInnerMap`):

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

* `TauCeti.IsCollar.isIso_singularHomologyδ_collarSegmentTriple`: the connecting morphism of the
  triple is an isomorphism, since the local homology of `X` along the segment vanishes.
* `TauCeti.IsCollar.isIso_singularHomologyMap_collarSegmentTripleInnerMap`: the inclusion induces
  isomorphisms on singular homology.
* `TauCeti.IsCollar.singularHomologyδ_comp_singularHomologyπ_comp_collarSegmentTripleInnerMap`:
  the connecting morphism of `(X, D)`, read at `z` through the inclusion, is the connecting
  morphism of the triple on the local homology at `c (z, 1 / 2)`.

## Implementation notes

The proofs follow the private model of Tau Ceti's
`TauCeti/AlgebraicTopology/Singular/LocalHomology/Boundary/FundamentalClass.lean` (pinned commit
`2843bb3f`), whose declarations are not visible from this file and are built again here, as
private steps:
* the model segment, the push up the collar and the vanishing of the local homology of
  `D × [0, 1)` along the segment adapt `TauCeti.CollarModel.segment`,
  `TauCeti.CollarModel.pushUp` and `TauCeti.CollarModel.isZero_localHomology_segment`;
* the excision of the points of depth at least `1 / 2` and the contraction of the depth
  coordinate adapt `TauCeti.CollarModel.isIso_singularHomologyMap_lowerPairMap`,
  `TauCeti.CollarModel.isIso_singularHomologyMap_toLower` and
  `TauCeti.CollarModel.isIso_singularHomologyMap_boundaryMap`;
* the collar and the identity of `X` as maps of triples adapt
  `TauCeti.CollarModel.collarTripleMap` and `TauCeti.CollarModel.boundaryTripleMap`, and the
  vanishing of the local homology of `X` along `σ` adapts
  `TauCeti.CollarModel.isZero_localHomology_image_segment`;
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

/-- The point `c (z, 1 / 2)` is the top of the segment `c ({z} × [0, 1 / 2])`. -/
lemma apply_half_mem_collarSegment : c (z, CollarModel.half) ∈ collarSegment c z :=
  mem_image_of_mem c ⟨rfl, le_of_eq CollarModel.coe_half⟩

/-- The complement of the segment lies in the complement of its top `c (z, 1 / 2)`. -/
lemma compl_collarSegment_subset : (collarSegment c z)ᶜ ⊆ {c (z, CollarModel.half)}ᶜ :=
  compl_subset_compl.2 (singleton_subset_iff.2 (apply_half_mem_collarSegment c z))

variable [TopologicalSpace X]

/-- The triple `(X, X ∖ {c (z, 1 / 2)}, X ∖ c ({z} × [0, 1 / 2]))` of a point of a collar and the
segment of the collar below it. -/
abbrev collarSegmentTriple : TopTriple.{w} :=
  TopTriple.ofSubset (X := TopCat.of X) (compl_collarSegment_subset c z)

end Segment

/-! ### The model `B × [0, 1)` -/

section Model

variable {B : Type w} (b : B)

/-- The depth `0` of the collar coordinate. -/
private def bottom : Ico (0 : ℝ) 1 := ⟨0, le_rfl, by norm_num⟩

private lemma bottom_lt_half : ((bottom : Ico (0 : ℝ) 1) : ℝ) < 1 / 2 := by
  norm_num [bottom]

/-- The segment `{b} × [0, 1 / 2]` of `B × [0, 1)`. -/
private def segment : Set (B × Ico (0 : ℝ) 1) := {q | q.1 = b ∧ (q.2 : ℝ) ≤ 1 / 2}

/-- Pushing the depth coordinate up to at least `3τ / 4` at time `τ`. -/
private def pushUp (τ : unitInterval) (q : B × Ico (0 : ℝ) 1) : B × Ico (0 : ℝ) 1 :=
  (q.1, ⟨max q.2 (τ * (3 / 4)), le_max_of_le_left q.2.property.1,
    max_lt q.2.property.2 (by nlinarith [τ.property.1, τ.property.2])⟩)

private lemma pushUp_zero (q : B × Ico (0 : ℝ) 1) : pushUp 0 q = q :=
  Prod.ext rfl (Subtype.ext (by simp [pushUp, q.2.property.1]))

private lemma pushUp_one_notMem (q : B × Ico (0 : ℝ) 1) : pushUp 1 q ∉ segment b := fun h ↦ by
  have := h.2
  simp only [pushUp, Set.Icc.coe_one, one_mul] at this
  exact absurd ((le_max_right _ _).trans this) (by norm_num)

private lemma pushUp_notMem {τ : unitInterval} {q : B × Ico (0 : ℝ) 1} (hq : q ∉ segment b) :
    pushUp τ q ∉ segment b :=
  fun h ↦ hq ⟨h.1, (le_max_left _ _).trans h.2⟩

private lemma mem_segment_half : (b, CollarModel.half) ∈ segment b :=
  ⟨rfl, le_of_eq CollarModel.coe_half⟩

private lemma compl_segment_subset :
    (segment b)ᶜ ⊆ ({(b, CollarModel.half)}ᶜ : Set (B × Ico (0 : ℝ) 1)) :=
  compl_subset_compl.2 (singleton_subset_iff.2 (mem_segment_half b))

variable (B) in
/-- The points of `B × [0, 1)` of depth less than `1 / 2`. -/
private def lower : Set (B × Ico (0 : ℝ) 1) := {q | (q.2 : ℝ) < 1 / 2}

private lemma lower_subset :
    lower B ⊆ ({(b, CollarModel.half)}ᶜ : Set (B × Ico (0 : ℝ) 1)) := by
  rintro q hq rfl
  have h : ((CollarModel.half : Ico (0 : ℝ) 1) : ℝ) < 1 / 2 := hq
  rw [CollarModel.coe_half] at h
  exact lt_irrefl _ h

variable [TopologicalSpace B]

private lemma isClosed_segment [T1Space B] : IsClosed (segment b) :=
  (isClosed_singleton.preimage continuous_fst).inter
    (isClosed_le (continuous_subtypeVal.comp continuous_snd) continuous_const)

private lemma isCompact_segment : IsCompact (segment b) := by
  have hI : IsCompact (Iic CollarModel.half) := by
    rw [IsEmbedding.subtypeVal.isCompact_iff, Set.image_subtype_val_Ico_Iic CollarModel.half]
    exact isCompact_Icc (α := ℝ)
  have hs : segment b = {b} ×ˢ Iic CollarModel.half := by
    ext q
    simp [segment, ← Subtype.coe_le_coe, CollarModel.coe_half]
  rw [hs]
  exact isCompact_singleton.prod hI

private lemma continuous_pushUp : Continuous fun x : unitInterval × (B × Ico (0 : ℝ) 1) ↦
    pushUp x.1 x.2 := by
  unfold pushUp; fun_prop

/-- The model triple `(B × [0, 1), B × [0, 1) ∖ {(b, 1 / 2)}, B × [0, 1) ∖ {b} × [0, 1 / 2])`. -/
private abbrev triple : TopTriple.{w} :=
  TopTriple.ofSubset (X := TopCat.of (B × Ico (0 : ℝ) 1)) (compl_segment_subset b)

/-- The pair `(B × [0, 1 / 2), (B ∖ {b}) × [0, 1 / 2))`. -/
private abbrev lowerPair : TopPair.{w} :=
  TopPair.ofInclusion (X := TopCat.of (B × Ico (0 : ℝ) 1))
    (inter_subset_left : lower B ∩ (segment b)ᶜ ⊆ lower B)

/-- The inclusion of `lowerPair b` into the inner pair of the model triple. -/
private def lowerPairMap : lowerPair b ⟶ TopTriple.innerPair.obj (triple b) :=
  TopPair.ofInclusionMap _ (compl_segment_subset b) (ContinuousMap.inclusion (lower_subset b))
    -- The ascription unfolds the coercion of `ContinuousMap.inclusion` to `Subtype.val`.
    fun x hx ↦ show ((ContinuousMap.inclusion (lower_subset b) x : B × Ico (0 : ℝ) 1)) ∈
      (segment b)ᶜ from hx.2

private lemma lowerPairMap_fst :
    TopPair.Hom.fst (lowerPairMap b) = TopCat.ofHom (ContinuousMap.inclusion (lower_subset b)) :=
  TopPair.ofInclusionMap_fst _ _

/-- The inclusion `m ↦ (m, 0)` of `(B, B ∖ {b})` into `lowerPair b`. -/
private def toLower : TopPair.ofSubset ({b}ᶜ : Set (TopCat.of B)) ⟶ lowerPair b :=
  TopPair.ofHom
    (TopCat.ofHom ⟨fun m ↦ ⟨(m, bottom), bottom_lt_half⟩,
      (continuous_id.prodMk continuous_const).subtype_mk _⟩)
    (TopCat.ofHom ⟨fun m ↦ ⟨(m.val, bottom), bottom_lt_half, fun h ↦ m.property h.1⟩,
      (continuous_subtypeVal.prodMk continuous_const).subtype_mk _⟩) rfl

/-- The projection `(m, t) ↦ m` of `lowerPair b` onto `(B, B ∖ {b})`. -/
private def fromLower : lowerPair b ⟶ TopPair.ofSubset ({b}ᶜ : Set (TopCat.of B)) :=
  TopPair.ofHom
    (TopCat.ofHom ⟨fun q : lower B ↦ (q : B × Ico (0 : ℝ) 1).1, by fun_prop⟩)
    (TopCat.ofHom ⟨fun q : ↥(lower B ∩ (segment b)ᶜ) ↦
      ⟨(q : B × Ico (0 : ℝ) 1).1, fun h ↦ q.property.2 ⟨h, q.property.1.le⟩⟩,
      (continuous_fst.comp continuous_subtypeVal).subtype_mk _⟩) rfl

private lemma toLower_comp_fromLower : toLower b ≫ fromLower b = 𝟙 _ :=
  TopPair.hom_ext_of_fst _ rfl

variable (B) in
/-- Contracting the depth coordinate of `B × [0, 1 / 2)` to `0`. -/
private def lowerContraction : C(lower B, lower B) :=
  ⟨fun q ↦ ⟨((q : B × Ico (0 : ℝ) 1).1, bottom), bottom_lt_half⟩,
    ((continuous_fst.comp continuous_subtypeVal).prodMk continuous_const).subtype_mk _⟩

variable (B) in
/-- Scaling the depth coordinate deforms `lowerContraction B` into the identity of `lower B`. -/
private def lowerHomotopy :
    (lowerContraction B).Homotopy (ContinuousMap.id (lower B)) where
  toFun x := ⟨((x.2 : B × Ico (0 : ℝ) 1).1, ⟨x.1 * ((x.2 : B × Ico (0 : ℝ) 1).2 : ℝ),
      mul_nonneg x.1.property.1 (x.2 : B × Ico (0 : ℝ) 1).2.property.1,
      (mul_le_of_le_one_left (x.2 : B × Ico (0 : ℝ) 1).2.property.1 x.1.property.2).trans_lt
        (x.2 : B × Ico (0 : ℝ) 1).2.property.2⟩),
    (mul_le_of_le_one_left (x.2 : B × Ico (0 : ℝ) 1).2.property.1 x.1.property.2).trans_lt
        x.2.property⟩
  continuous_toFun := by fun_prop
  map_zero_left q := by
    refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
    simp [lowerContraction, bottom]
  map_one_left q := by
    refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
    simp

private lemma fromLower_comp_toLower :
    fromLower b ≫ toLower b =
      TopPair.ofInclusionMap inter_subset_left inter_subset_left (lowerContraction B)
        -- The ascription unfolds the point `lowerContraction B q` to its underlying pair.
        fun q (hq : (q : B × Ico (0 : ℝ) 1) ∈ lower B ∩ (segment b)ᶜ) ↦
          show ((lowerContraction B q : lower B) : B × Ico (0 : ℝ) 1) ∈ lower B ∩ (segment b)ᶜ
            from ⟨(lowerContraction B q).property, fun h ↦ hq.2 ⟨h.1, hq.1.le⟩⟩ :=
  TopPair.hom_ext_of_fst _ (by rw [TopPair.ofInclusionMap_fst]; rfl)

/-- The inclusion `m ↦ (m, 0)` of `(B, B ∖ {b})` into the inner pair of the model triple. -/
private def boundaryMap :
    TopPair.ofSubset ({b}ᶜ : Set (TopCat.of B)) ⟶ TopTriple.innerPair.obj (triple b) :=
  toLower b ≫ lowerPairMap b

private lemma boundaryMap_fst :
    TopPair.Hom.fst (boundaryMap b) =
      TopCat.ofHom ⟨fun m ↦ ⟨(m, bottom), lower_subset b bottom_lt_half⟩,
        (continuous_id.prodMk continuous_const).subtype_mk _⟩ := by
  rw [boundaryMap, TopPair.Hom.fst_comp, lowerPairMap_fst]
  rfl

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

/-- The local homology of `B × [0, 1)` along the segment `{b} × [0, 1 / 2]` vanishes: pushing the
depth coordinate up deforms the product into the complement of the segment. -/
private lemma isZero_localHomology_segment (k : ℕ) :
    IsZero (localHomology R (segment b) k) :=
  TopPair.isZero_singularHomology_ofSubset_of_homotopy (ρ := TopCat.ofHom
      ⟨pushUp 1, continuous_pushUp.comp (Continuous.prodMk_right 1)⟩)
    { toFun := fun x ↦ pushUp x.1 x.2
      continuous_toFun := continuous_pushUp
      map_zero_left := pushUp_zero
      map_one_left := fun _ ↦ rfl }
    (fun _ _ hq ↦ pushUp_notMem b hq) (pushUp_one_notMem b) R k

private lemma isIso_singularHomologyδ_triple (k : ℕ) :
    IsIso ((triple b).singularHomologyδ R (k + 1) k) :=
  isIso_singularHomologyδ_ofSubset_compl R (singleton_subset_iff.2 (mem_segment_half b)) k
    (isZero_localHomology_segment b R _) (isZero_localHomology_segment b R _)

/-- `lowerPairMap b` induces isomorphisms on singular homology, by excising the closed set of
points of depth at least `1 / 2` from `B × [0, 1) ∖ {(b, 1 / 2)}`. -/
private lemma isIso_singularHomologyMap_lowerPairMap [T1Space B] (k : ℕ) :
    IsIso (TopPair.singularHomologyMap (lowerPairMap b) R k) := by
  refine TopPair.isIso_singularHomologyMap_of_open_cover R (lowerPairMap b) ?_ ?_
    (fun i : Bool ↦ bif i then Subtype.val ⁻¹' lower B else Subtype.val ⁻¹' (segment b)ᶜ) ?_ ?_
    ?_ k
  · rw [lowerPairMap_fst]
    exact IsEmbedding.inclusion (lower_subset b)
  · rintro (x : lower B) ⟨(y : ((segment b)ᶜ : Set (B × Ico (0 : ℝ) 1))), hy⟩
    rw [lowerPairMap_fst] at hy
    have hyx : (y : B × Ico (0 : ℝ) 1) = x := congrArg Subtype.val hy
    exact ⟨⟨x, x.property, hyx ▸ y.property⟩, rfl⟩
  · rintro (_ | _)
    · exact (isClosed_segment b).isOpen_compl.preimage continuous_subtypeVal
    · exact (isOpen_lt (continuous_subtypeVal.comp continuous_snd) continuous_const).preimage
        continuous_subtypeVal
  · refine eq_univ_of_forall fun (w : ({(b, CollarModel.half)}ᶜ : Set (B × Ico (0 : ℝ) 1))) ↦
      mem_iUnion.2 ?_
    by_cases hw : ((w : B × Ico (0 : ℝ) 1).2 : ℝ) < 1 / 2
    · exact ⟨true, hw⟩
    · refine ⟨false, fun hs ↦ w.property (Prod.ext hs.1 (Subtype.ext ?_))⟩
      exact (le_antisymm hs.2 (not_lt.1 hw)).trans CollarModel.coe_half.symm
  · rintro (_ | _)
    · exact Or.inl fun (w : ({(b, CollarModel.half)}ᶜ : Set (B × Ico (0 : ℝ) 1))) hw ↦
        ⟨⟨w, hw⟩, rfl⟩
    · refine Or.inr fun (w : ({(b, CollarModel.half)}ᶜ : Set (B × Ico (0 : ℝ) 1))) hw ↦
        ⟨⟨w, hw⟩, ?_⟩
      rw [lowerPairMap_fst]
      rfl

/-- `toLower b` induces isomorphisms on singular homology: the projection is a homotopy
inverse. -/
private lemma isIso_singularHomologyMap_toLower (k : ℕ) :
    IsIso (TopPair.singularHomologyMap (toLower b) R k) := by
  refine TopPair.isIso_singularHomologyMap _ (fromLower b)
    (toLower_comp_fromLower b ▸ TopPair.Homotopy.refl _) ?_ R k
  rw [fromLower_comp_toLower, ← TopPair.ofInclusionMap_id]
  exact TopPair.ofInclusionHomotopy (hst := inter_subset_left) (hst' := inter_subset_left)
    -- As in `fromLower_comp_toLower`, the ascription unfolds the point to its underlying pair.
    (lowerHomotopy B) fun τ q (hq : (q : B × Ico (0 : ℝ) 1) ∈ lower B ∩ (segment b)ᶜ) ↦
      (⟨(lowerHomotopy B (τ, q)).property, fun h ↦ hq.2 ⟨h.1, hq.1.le⟩⟩ :
        ((lowerHomotopy B (τ, q) : lower B) : B × Ico (0 : ℝ) 1) ∈ lower B ∩ (segment b)ᶜ)

private lemma isIso_singularHomologyMap_boundaryMap [T1Space B] (k : ℕ) :
    IsIso (TopPair.singularHomologyMap (boundaryMap b) R k) := by
  have := isIso_singularHomologyMap_toLower b R k
  have := isIso_singularHomologyMap_lowerPairMap b R k
  rw [boundaryMap, TopPair.singularHomologyMap_comp]
  infer_instance

end Model

/-! ### The comparison in `X` -/

section Collar

variable {X : Type w} [TopologicalSpace X] {D : Set X} {c : D × Ico (0 : ℝ) 1 → X}
  (hc : IsCollar (Subtype.val : D → X) c) (z : D)
include hc

/-- A point of `D` other than `z` does not lie on the segment of the collar above `z`. -/
lemma notMem_collarSegment {w : D} (hw : w ≠ z) : (w : X) ∉ collarSegment c z := by
  rintro ⟨q, hq, hqw⟩
  have h0 : q.2 = ⟨0, by norm_num⟩ := Subtype.ext (hc.apply_mem_range_iff.1 ⟨w, hqw.symm⟩)
  refine hw (Subtype.ext ?_)
  rw [← hqw, ← hc.apply_zero z, ← hq.1, ← h0]

private lemma preimage_collarSegment : c ⁻¹' collarSegment c z = segment z :=
  hc.isOpenEmbedding.injective.preimage_image _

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

/-- The collar as a map from the model triple to `TauCeti.IsCollar.collarSegmentTriple`. -/
private def collarTripleMap : triple z ⟶ collarSegmentTriple c z :=
  ⟨ComposableArrows.homMk₂
    (TopCat.ofHom ⟨fun q : ↥(segment z)ᶜ ↦ ⟨c q, fun h ↦
      q.property (hc.isOpenEmbedding.injective.mem_set_image.1 h)⟩, by
        have := hc.isOpenEmbedding.continuous; fun_prop⟩)
    (TopCat.ofHom ⟨fun q : ↥({(z, CollarModel.half)}ᶜ : Set (D × Ico (0 : ℝ) 1)) ↦ ⟨c q,
      fun h ↦ q.property (hc.isOpenEmbedding.injective h)⟩, by
        have := hc.isOpenEmbedding.continuous; fun_prop⟩)
    (TopCat.ofHom ⟨c, hc.isOpenEmbedding.continuous⟩) rfl rfl⟩

/-- The triple `(X, D, D ∖ {z})`. -/
private abbrev boundaryTriple : TopTriple.{w} :=
  TopTriple.of (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ :
      TopCat.of ↥({z}ᶜ : Set D) ⟶ TopCat.of D)
    (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ : TopCat.of D ⟶ TopCat.of X)
    IsEmbedding.subtypeVal IsEmbedding.subtypeVal

/-- The identity of `X` as a map of triples `(X, D, D ∖ {z}) ⟶ (X, X ∖ {p}, X ∖ σ)`. -/
private def boundaryTripleMap : boundaryTriple z ⟶ collarSegmentTriple c z :=
  ⟨ComposableArrows.homMk₂
    (TopCat.ofHom ⟨fun w : ↥({z}ᶜ : Set D) ↦ ⟨(w : D), notMem_collarSegment hc z w.property⟩,
      by fun_prop⟩)
    (TopCat.ofHom ⟨fun w : D ↦ ⟨w, fun h ↦ hc.apply_half_notMem z (h ▸ w.property)⟩, by fun_prop⟩)
    (𝟙 _) rfl rfl⟩

-- The source of `collarSegmentTripleInnerMap hc z` is the inner pair of `boundaryTriple z` after
-- unfolding the `abbrev`s `TopTriple.innerPair` and `TopTriple.of`.
private lemma innerPair_map_boundaryTripleMap :
    TopTriple.innerPair.map (boundaryTripleMap hc z) = collarSegmentTripleInnerMap hc z :=
  TopPair.hom_ext_of_fst _ rfl

private lemma collarSegmentTripleInnerMap_eq :
    collarSegmentTripleInnerMap hc z =
      boundaryMap z ≫ TopTriple.innerPair.map (collarTripleMap hc z) := by
  refine TopPair.hom_ext_of_fst _ ?_
  rw [TopPair.Hom.fst_comp, boundaryMap_fst]
  ext w
  exact Subtype.ext (hc.apply_zero w).symm

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

variable [T2Space X]

private lemma isZero_localHomology_collarSegment (k : ℕ) :
    IsZero (localHomology R (collarSegment c z) k) :=
  have := isIso_localHomologyMap R ⟨c, hc.isOpenEmbedding.continuous⟩ hc.isOpenEmbedding
    (preimage_collarSegment hc z)
    ((isCompact_segment z).image hc.isOpenEmbedding.continuous).isClosed
    (image_subset_range _ _) k
  (isZero_localHomology_segment z R k).of_iso
    (asIso (localHomologyMap R ⟨c, hc.isOpenEmbedding.continuous⟩
      (preimage_collarSegment hc z).subset k)).symm

/-- The connecting morphism `Hₖ₊₁(X, X ∖ {c (z, 1 / 2)}) ⟶ Hₖ(X ∖ {c (z, 1 / 2)}, X ∖ σ)` of the
triple `TauCeti.IsCollar.collarSegmentTriple` is an isomorphism, since the local homology of `X`
along the segment `σ` vanishes. -/
theorem isIso_singularHomologyδ_collarSegmentTriple (k : ℕ) :
    IsIso ((collarSegmentTriple c z).singularHomologyδ R (k + 1) k) :=
  isIso_singularHomologyδ_ofSubset_compl R
    (singleton_subset_iff.2 (apply_half_mem_collarSegment c z)) k
    (isZero_localHomology_collarSegment hc z R _) (isZero_localHomology_collarSegment hc z R _)

private lemma isIso_singularHomologyMap_outerPair_collarTripleMap (k : ℕ) :
    IsIso (TopPair.singularHomologyMap (TopTriple.outerPair.map (collarTripleMap hc z)) R k) := by
  have h : c ⁻¹' {c (z, CollarModel.half)} = {(z, CollarModel.half)} := by
    rw [← image_singleton, hc.isOpenEmbedding.injective.preimage_image]
  have hiso := isIso_localHomologyMap R ⟨c, hc.isOpenEmbedding.continuous⟩ hc.isOpenEmbedding h
    isClosed_singleton (singleton_subset_iff.2 (mem_range_self _)) k
  rw [localHomologyMap_def] at hiso
  have e : TopTriple.outerPair.map (collarTripleMap hc z) =
      TopPair.ofSubsetMap (X := TopCat.of (D × Ico (0 : ℝ) 1)) (Y := TopCat.of X)
        (B := ({(z, CollarModel.half)}ᶜ : Set (D × Ico (0 : ℝ) 1)))
        (B' := {c (z, CollarModel.half)}ᶜ)
        (TopCat.ofHom ⟨c, hc.isOpenEmbedding.continuous⟩)
        ((mapsTo_preimage _ _).mono_left (compl_subset_compl.2 h.subset)) :=
    TopPair.hom_ext_of_fst _ (TopPair.ofSubsetMap_fst _ _).symm
  rw [e]
  exact hiso

/-- The collar induces isomorphisms from the homology of the inner pair of the model triple to
that of `TauCeti.IsCollar.collarSegmentTriple`: in the square of connecting morphisms, the other
three maps are isomorphisms. -/
private lemma isIso_singularHomologyMap_innerPair_collarTripleMap (k : ℕ) :
    IsIso (TopPair.singularHomologyMap (TopTriple.innerPair.map (collarTripleMap hc z)) R k) := by
  have := isIso_singularHomologyδ_triple z R k
  have := isIso_singularHomologyMap_outerPair_collarTripleMap hc z R (k + 1)
  have := isIso_singularHomologyδ_collarSegmentTriple hc z R k
  have : IsIso ((triple z).singularHomologyδ R (k + 1) k rfl ≫
      TopPair.singularHomologyMap (TopTriple.innerPair.map (collarTripleMap hc z)) R k) := by
    rw [TopTriple.singularHomologyδ_naturality (collarTripleMap hc z) R (k + 1) k rfl]
    infer_instance
  exact IsIso.of_isIso_comp_left ((triple z).singularHomologyδ R (k + 1) k rfl) _

/-- The inclusion `TauCeti.IsCollar.collarSegmentTripleInnerMap` of `(D, D ∖ {z})` into
`(X ∖ {c (z, 1 / 2)}, X ∖ c ({z} × [0, 1 / 2]))` induces isomorphisms on singular homology in
every degree. -/
instance isIso_singularHomologyMap_collarSegmentTripleInnerMap (k : ℕ) :
    IsIso (TopPair.singularHomologyMap (collarSegmentTripleInnerMap hc z) R k) := by
  have := isIso_singularHomologyMap_boundaryMap z R k
  have := isIso_singularHomologyMap_innerPair_collarTripleMap hc z R k
  rw [collarSegmentTripleInnerMap_eq, TopPair.singularHomologyMap_comp]
  infer_instance

end Collar

section Complement

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {X : Type w} [TopologicalSpace X] {S : Set X} {c : ↥Sᶜ × Ico (0 : ℝ) 1 → X}
  (hc : IsCollar (Subtype.val : ↥Sᶜ → X) c) (z : ↥Sᶜ)
include hc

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
  have houter : TopPair.singularHomologyMap
      (TopTriple.outerPair.map (boundaryTripleMap hc z)) R (k + 1) =
      localHomologyRestriction R
        (singleton_subset_iff.2 (notMem_compl_iff.1 (hc.apply_half_notMem z))) (k + 1) := by
    rw [localHomologyRestriction_def]
    exact congrArg (TopPair.singularHomologyMap · _ _)
      (TopPair.hom_ext_of_fst _ (TopPair.ofSubsetMap_fst _ _).symm)
  have hδ := TopTriple.singularHomologyδ_naturality (boundaryTripleMap hc z) R (k + 1) k rfl
  rw [innerPair_map_boundaryTripleMap, houter] at hδ
  refine .trans ?_ hδ
  rw [TopTriple.singularHomologyδ_eq_comp_singularHomologyπ (boundaryTriple z) R (k + 1) k rfl]
  -- The outer and inner pairs of `boundaryTriple z` unfold, by the `abbrev`s
  -- `TopTriple.outerPair`, `TopTriple.innerPair` and `TopTriple.of`, to `TopPair.ofSubset Sᶜ` and
  -- `TopPair.ofSubset ({z}ᶜ : Set ↥Sᶜ)`.
  exact (Category.assoc _ _ _).symm

end Complement

end IsCollar

end TauCeti

end
