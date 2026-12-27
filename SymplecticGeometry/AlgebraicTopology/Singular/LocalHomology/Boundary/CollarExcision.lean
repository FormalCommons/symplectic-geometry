/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.DepthContraction
import TauCeti.Geometry.Manifold.Boundary.Collar.Deformation

/-!
# Excising a collar: the boundary pair and the pair of a collared compact set

Let `X` be a Hausdorff space, `B ⊆ X` and `D ⊆ B`, with a collar `c : D × [0, 1) → X` of the
inclusion of `D` (Tau Ceti's `TauCeti.IsCollar`) that meets `B` only at depth `0`. For a compact
`L ⊆ D` whose points have `D` as a neighbourhood in `B`, put `K = c (L × [0, 1 / 2])`. This file
shows that the inclusion of pairs

`(B, B ∖ K) ⟶ (Kᶜ ∪ B, Kᶜ)`

induces isomorphisms on singular homology in every degree, with coefficients in any abelian
category with coproducts
(`TauCeti.IsCollar.isIso_singularHomologyMap_ofSubsetInnerPairMap_compl_image_segments`).

Write `U = c (D × [0, 1 / 2))`, which is open (Tau Ceti's `TauCeti.IsCollar.isOpen_collarPart`).
Three maps of pairs start at `(D, D ∖ L)`:

* `(D, D ∖ L) ⟶ (B, B ∖ K)` is an excision, since the interior of `D` in `B` and `B ∖ K` cover
  `B` (`B ∩ K` is `L`);
* `(D, D ∖ L) ⟶ (U ∩ (Kᶜ ∪ D), U ∩ Kᶜ)` is an isomorphism on homology by contracting the depth
  of the collar (`TauCeti.IsCollar.isIso_singularHomologyMap_toLowerOutsideImage`);
* `(U ∩ (Kᶜ ∪ D), U ∩ Kᶜ) ⟶ (Kᶜ ∪ B, Kᶜ)` is an excision, since `U ∩ (Kᶜ ∪ B)` and `Kᶜ` are
  open in `Kᶜ ∪ B` and cover it, and `U ∩ B = U ∩ D`.

Both composites `(D, D ∖ L) ⟶ (Kᶜ ∪ B, Kᶜ)` agree, so the claim follows by two out of three.

## Main results

* `TauCeti.IsCollar.isCompact_image_segments`: `K` is compact when `L` is.
* `TauCeti.IsCollar.image_segments_mem_nhds`: `K` is a neighbourhood of each point of `D` of
  which `L` is a neighbourhood in `D`.
* `TauCeti.IsCollar.isIso_singularHomologyMap_ofSubsetInnerPairMap_compl_image_segments`: the
  inclusion `(B, B ∖ K) ⟶ (Kᶜ ∪ B, Kᶜ)` induces isomorphisms on singular homology.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.1: excision
  (Theorem 2.20).
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology

universe w v u

namespace TauCeti

namespace IsCollar

open CollarModel (lower segments isCompact_segments mem_lower_iff)

variable {X : Type w} [TopologicalSpace X] {B D : Set X} {c : D × Ico (0 : ℝ) 1 → X}
  (hc : IsCollar (Subtype.val : D → X) c) (hcB : ∀ q, c q ∈ B → (q.2 : ℝ) = 0) {L : Set D}

include hc

/-- A point `m` of `D` lies in `c (L × [0, 1 / 2])` exactly when it lies in `L`. -/
lemma coe_mem_image_segments_iff (m : D) : (m : X) ∈ c '' segments L ↔ m ∈ L := by
  rw [← hc.apply_zero m, hc.isOpenEmbedding.injective.mem_set_image,
    CollarModel.mem_segments_iff]
  exact ⟨And.left, fun h ↦ ⟨h, by norm_num⟩⟩

/-- The image `c (L × [0, 1 / 2])` is compact when `L` is. -/
lemma isCompact_image_segments (hL : IsCompact L) : IsCompact (c '' segments L) :=
  (isCompact_segments hL).image hc.isOpenEmbedding.continuous

/-- The image `c (L × [0, 1 / 2])` is a neighbourhood of a point `m` of `D` in `X` when `L` is a
neighbourhood of `m` in `D`. -/
lemma image_segments_mem_nhds {m : D} (hL : L ∈ 𝓝 m) : c '' segments L ∈ 𝓝 (m : X) := by
  rw [← hc.apply_zero m]
  -- `c (L × [0, 1 / 2))` is open, contains `c (m, 0)` and lies in `c (L × [0, 1 / 2])`.
  refine Filter.mem_of_superset (hc.isOpenEmbedding.isOpenMap.image_mem_nhds
    (prod_mem_nhds hL ((isOpen_lt continuous_subtypeVal
      (continuous_const (y := (1 / 2 : ℝ)))).mem_nhds (by norm_num)))) ?_
  exact image_mono fun q hq ↦ (CollarModel.mem_segments_iff _).2 ⟨hq.1, le_of_lt hq.2⟩

include hcB

/-- A point of `B` in `c (L × [0, 1 / 2])` is a point of `L`. -/
lemma exists_mem_eq_of_mem_image_segments {x : X} (hxB : x ∈ B) (hxK : x ∈ c '' segments L) :
    ∃ m ∈ L, (m : X) = x := by
  obtain ⟨q, hq, rfl⟩ := hxK
  obtain ⟨m, hm⟩ := (hc.apply_mem_range_iff (p := q)).2 (hcB q hxB)
  refine ⟨m, ?_, hm⟩
  rw [← hc.coe_mem_image_segments_iff, hm]
  exact mem_image_of_mem c hq

omit [TopologicalSpace X] hc in
/-- The points of `B` in `c (L × [0, 1 / 2])` lie in the lower half `c (D × [0, 1 / 2))`. -/
private lemma mem_image_lower_of_mem_image_segments {x : X} (hxB : x ∈ B)
    (hxK : x ∈ c '' segments L) : x ∈ c '' lower D := by
  obtain ⟨q, -, rfl⟩ := hxK
  exact mem_image_of_mem c (mem_lower_iff.2 (by rw [hcB q hxB]; norm_num))

/-- The points of `B` in the range of `c` lie in `D`. -/
lemma mem_range_val_of_mem_range {x : X} (hxB : x ∈ B) (hxU : x ∈ range c) :
    x ∈ range (Subtype.val : D → X) := by
  obtain ⟨q, rfl⟩ := hxU
  exact hc.apply_mem_range_iff.2 (hcB q hxB)

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

omit hcB in
/-- The inclusion of `(U ∩ (Kᶜ ∪ D), U ∩ Kᶜ)` into `(Kᶜ ∪ B, Kᶜ)`, for `U = c (D × [0, 1 / 2))`
and `K = c (L × [0, 1 / 2])`, is an excision when `L` is compact and `c` meets `B` only at
depth `0`. -/
private lemma isIso_singularHomologyMap_lowerOutsideImagePair_inclusion [T2Space X]
    (hcB : ∀ q, c q ∈ B → (q.2 : ℝ) = 0) (hL : IsCompact L)
    (hsub : c '' lower D ∩ ((c '' segments L)ᶜ ∪ range (Subtype.val : D → X)) ⊆
      (c '' segments L)ᶜ ∪ B) (k : ℕ) :
    IsIso (TopPair.singularHomologyMap (TopPair.ofInclusionMap (X := TopCat.of X)
      (Y := TopCat.of X) (image_lower_inter_compl_subset (f := (Subtype.val : D → X)) (c := c) L)
      (subset_union_left : (c '' segments L)ᶜ ⊆ (c '' segments L)ᶜ ∪ B)
      (ContinuousMap.inclusion hsub)
      fun _ (hx : _ ∈ c '' lower D ∩ (c '' segments L)ᶜ) ↦ inter_subset_right hx) R k) := by
  have hK : IsClosed (c '' segments L) := (hc.isCompact_image_segments hL).isClosed
  refine TopPair.isIso_singularHomologyMap_of_open_cover R _
    (by rw [TopPair.ofInclusionMap_fst]; exact IsEmbedding.inclusion hsub) ?_
    (fun b : Bool ↦ bif b then Subtype.val ⁻¹' collarPart c (1 / 2)
      else (Subtype.val ⁻¹' (c '' segments L))ᶜ)
    (fun b ↦ by
      cases b
      · exact (hK.preimage continuous_subtypeVal).isOpen_compl
      · exact (hc.isOpen_collarPart (1 / 2)).preimage continuous_subtypeVal) ?_ (fun b ↦ ?_) k
  · -- A point of `U ∩ (Kᶜ ∪ D)` that lies in `Kᶜ` lies in `U ∩ Kᶜ`.
    rintro (x : ↥(c '' lower D ∩ ((c '' segments L)ᶜ ∪ range (Subtype.val : D → X))))
      ⟨(y : ↥(c '' segments L)ᶜ), hy⟩
    have hyx : (y : X) = x := by
      have hv := congrArg Subtype.val hy
      rw [TopPair.ofInclusionMap_fst_apply] at hv
      exact hv
    exact ⟨⟨x, x.property.1, hyx ▸ y.property⟩, rfl⟩
  · refine eq_univ_of_forall fun (x : ↥((c '' segments L)ᶜ ∪ B)) ↦ mem_iUnion.2 ?_
    by_cases hx : (x : X) ∈ c '' segments L
    · exact ⟨true, mem_collarPart_iff.2 (mem_image_lower_of_mem_image_segments hcB
        (x.property.resolve_left (notMem_compl_iff.2 hx)) hx)⟩
    · exact ⟨false, hx⟩
  · cases b
    · -- A point of `Kᶜ ∪ B` outside `K` lies in the subspace `Kᶜ`.
      exact Or.inl fun (x : ↥((c '' segments L)ᶜ ∪ B)) hx ↦ ⟨⟨x, hx⟩, rfl⟩
    · -- A point of `Kᶜ ∪ B` in `U` lies in `U ∩ (Kᶜ ∪ D)`, the image of the inclusion.
      refine Or.inr fun (x : ↥((c '' segments L)ᶜ ∪ B)) hx ↦ ?_
      have hxU : (x : X) ∈ c '' lower D := mem_collarPart_iff.1 hx
      refine ⟨⟨x, hxU, ?_⟩, TopPair.ofInclusionMap_fst_apply _ _ _⟩
      exact x.property.imp id fun hxB ↦
        hc.mem_range_val_of_mem_range hcB hxB (mem_range_of_mem_image _ _ hxU)

omit hcB in
/-- The inclusion of `(D, D ∖ L)` into `(B, B ∖ K)`, for `K = c (L × [0, 1 / 2])`, is an excision
when `L` is compact and its points have `D` as a neighbourhood in `B`. -/
private lemma isIso_singularHomologyMap_ofSubsetMap_inclusion [T2Space X]
    (hcB : ∀ q, c q ∈ B → (q.2 : ℝ) = 0) (hDB : D ⊆ B) (hL : IsCompact L)
    (hLB : ∀ m ∈ L, D ∈ 𝓝[B] (m : X))
    (hLK : MapsTo (TopCat.ofHom (ContinuousMap.inclusion hDB) : TopCat.of D ⟶ TopCat.of B)
      (Lᶜ : Set D) (((↑) : B → X) ⁻¹' (c '' segments L))ᶜ) (k : ℕ) :
    IsIso (TopPair.singularHomologyMap (TopPair.ofSubsetMap _ hLK) R k) := by
  have hK : IsClosed (c '' segments L) := (hc.isCompact_image_segments hL).isClosed
  refine TopPair.isIso_singularHomologyMap_of_open_cover R _
    (by rw [TopPair.ofSubsetMap_fst]; exact IsEmbedding.inclusion hDB) ?_
    (fun b : Bool ↦ bif b then interior (Subtype.val ⁻¹' D)
      else (((↑) : B → X) ⁻¹' (c '' segments L))ᶜ)
    (fun b ↦ by
      cases b
      · exact (hK.preimage continuous_subtypeVal).isOpen_compl
      · exact isOpen_interior) ?_ (fun b ↦ ?_) k
  · -- A point of `D` outside `K` lies outside `L`.
    rintro (m : D) ⟨(y : ↥(((↑) : B → X) ⁻¹' (c '' segments L))ᶜ), hy⟩
    refine ⟨⟨m, fun hm ↦ ?_⟩, rfl⟩
    have hyx : (y : B) = ⟨m, hDB m.property⟩ :=
      hy.trans (TopPair.ofSubsetMap_fst_apply _ hLK m)
    exact y.property (hyx ▸ (hc.coe_mem_image_segments_iff m).2 hm)
  · refine eq_univ_of_forall fun (x : B) ↦ mem_iUnion.2 ?_
    by_cases hx : (x : X) ∈ c '' segments L
    · obtain ⟨m, hm, hmx⟩ := hc.exists_mem_eq_of_mem_image_segments hcB x.property hx
      refine ⟨true, mem_interior_iff_mem_nhds.2 (preimage_coe_mem_nhds_subtype.2 ?_)⟩
      rw [← hmx]
      exact hLB m hm
    · exact ⟨false, hx⟩
  · cases b
    · -- A point of `B` outside `K` lies in the subspace `B ∖ K`.
      exact Or.inl fun (x : B) hx ↦ ⟨⟨x, hx⟩, rfl⟩
    · -- A point of `B` in the interior of `D` lies in `D`, the image of the inclusion.
      exact Or.inr fun (x : B) hx ↦ ⟨⟨x, interior_subset (s := ((↑) : B → X) ⁻¹' D) hx⟩,
        TopPair.ofSubsetMap_fst_apply _ _ _⟩

/-- **Excising a collar.** Let `X` be Hausdorff, `D ⊆ B ⊆ X`, and `c` a collar of the inclusion
of `D` whose points of positive depth lie outside `B`. Let `L ⊆ D` be compact, with `D` a
neighbourhood in `B` of each point of `L`, and `K = c (L × [0, 1 / 2])`. Then the inclusion of
pairs `(B, B ∖ K) ⟶ (Kᶜ ∪ B, Kᶜ)` induces isomorphisms on relative singular homology in every
degree. -/
theorem isIso_singularHomologyMap_ofSubsetInnerPairMap_compl_image_segments [T2Space X]
    (hDB : D ⊆ B) (hL : IsCompact L) (hLB : ∀ m ∈ L, D ∈ 𝓝[B] (m : X)) (k : ℕ) :
    IsIso (TopPair.singularHomologyMap
      (TopTriple.ofSubsetInnerPairMap (X := TopCat.of X)
        (subset_union_left : (c '' segments L)ᶜ ⊆ (c '' segments L)ᶜ ∪ B)
        (TopCat.ofHom (ContinuousMap.subtypeVal B)) (fun y ↦ mem_union_right _ y.property)
        (S := ((((↑) : B → X) ⁻¹' (c '' segments L))ᶜ : Set B)) fun _ hy ↦ hy) R k) := by
  have hsub : c '' lower D ∩ ((c '' segments L)ᶜ ∪ range (Subtype.val : D → X)) ⊆
      (c '' segments L)ᶜ ∪ B := fun x hx ↦
    hx.2.imp id fun ⟨m, hm⟩ ↦ hm ▸ hDB m.property
  have hLK : MapsTo (TopCat.ofHom (ContinuousMap.inclusion hDB) : TopCat.of D ⟶ TopCat.of B)
      (Lᶜ : Set D) (((↑) : B → X) ⁻¹' (c '' segments L))ᶜ := fun m hm hmK ↦
    hm ((hc.coe_mem_image_segments_iff m).1 hmK)
  have := hc.isIso_singularHomologyMap_lowerOutsideImagePair_inclusion R hcB hL hsub k
  have := hc.isIso_singularHomologyMap_ofSubsetMap_inclusion R hcB hDB hL hLB hLK k
  -- Both composites from `(D, D ∖ L)` to `(Kᶜ ∪ B, Kᶜ)` send `m` to `m`.
  have hw : TopPair.ofSubsetMap _ hLK ≫ TopTriple.ofSubsetInnerPairMap (X := TopCat.of X)
        (subset_union_left : (c '' segments L)ᶜ ⊆ (c '' segments L)ᶜ ∪ B)
        (TopCat.ofHom (ContinuousMap.subtypeVal B)) (fun y ↦ mem_union_right _ y.property)
        (S := ((((↑) : B → X) ⁻¹' (c '' segments L))ᶜ : Set B)) (fun _ hy ↦ hy) =
      hc.toLowerOutsideImage L ≫ TopPair.ofInclusionMap (X := TopCat.of X) (Y := TopCat.of X)
        (image_lower_inter_compl_subset (f := (Subtype.val : D → X)) (c := c) L)
        (subset_union_left : (c '' segments L)ᶜ ⊆ (c '' segments L)ᶜ ∪ B)
        (ContinuousMap.inclusion hsub)
        (fun _ (hx : _ ∈ c '' lower D ∩ (c '' segments L)ᶜ) ↦ inter_subset_right hx) := by
    refine TopPair.hom_ext_of_fst _ ?_
    ext m
    refine Subtype.ext ?_
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopCat.comp_app, TopCat.comp_app]
    refine (TopTriple.ofSubsetInnerPairMap_fst_apply _ _ _ _ _).trans ?_
    refine Eq.trans ?_ (congrArg Subtype.val (TopPair.ofInclusionMap_fst_apply _ _ _)).symm
    refine Eq.trans ?_ (hc.toLowerOutsideImage_fst_apply L m).symm
    simp [TopPair.ofSubsetMap_fst_apply]
  refine @IsIso.of_isIso_comp_left _ _ _ _ _
    (TopPair.singularHomologyMap (TopPair.ofSubsetMap _ hLK) R k) _ _ ?_
  rw [← TopPair.singularHomologyMap_comp, hw, TopPair.singularHomologyMap_comp]
  infer_instance

end IsCollar

end TauCeti

end
