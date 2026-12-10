/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Boundary.FundamentalClass
import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding

/-!
# The collar model of the boundary of the relative fundamental class

This file is a part of Tau Ceti's file
`TauCeti/AlgebraicTopology/Singular/LocalHomology/Boundary/FundamentalClass.lean`, copied from Tau
Ceti's commit `2843bb3f0450e701334fe1dddc734c847d207883`. Tau Ceti uses these declarations to build
the collar suspension `TauCeti.IsCollar.localHomologySuccIso`, but they are private there.
`SymplecticGeometry/AlgebraicTopology/Singular/LocalHomology/Boundary/Triple.lean` computes with
them.

For a space `B`, a point `b ∈ B` and the segment `{b} × [0, 1 / 2]` of `B × [0, 1)`:

* the local homology of `B × [0, 1)` along the segment vanishes
  (`TauCeti.CollarModel.isZero_localHomology_segment`), since pushing the depth coordinate up
  deforms the product into the complement of the segment; so the connecting morphism of the model
  triple `(B × [0, 1), B × [0, 1) ∖ {(b, 1 / 2)}, B × [0, 1) ∖ {b} × [0, 1 / 2])` is an isomorphism
  (`TauCeti.CollarModel.isIso_singularHomologyδ_triple`);
* excising the points of depth at least `1 / 2` and contracting the depth coordinate show that
  `m ↦ (m, 0)` induces isomorphisms from `Hₖ(B, B ∖ {b})` to the homology of the inner pair of the
  model triple (`TauCeti.CollarModel.isIso_singularHomologyMap_boundaryMap`).

For a collar `c : D × [0, 1) → X` of a subset `D` of `X` and `z ∈ D`, the collar is a map of triples
from the model triple to `(X, X ∖ {c (z, 1 / 2)}, X ∖ c ({z} × [0, 1 / 2]))`
(`TauCeti.CollarModel.collarTripleMap`), an isomorphism on the homology of the outer pairs when `X`
is Hausdorff, and the identity of `X` is a map of triples from `(X, D, D ∖ {z})` to the same triple
(`TauCeti.CollarModel.boundaryTripleMap`).

## Changes from Tau Ceti's file

* Only what `Triple.lean` needs is copied: Tau Ceti's sections `ModelSet`, `ModelTop` and
  `ModelHomology`, and part of its section `Collar`. The declarations that Tau Ceti's file has
  publicly at the pinned commit (`TauCeti.CollarModel.half`, `TauCeti.CollarModel.coe_half`,
  `TauCeti.CollarModel.mk_ne_mk_half`, `TauCeti.IsCollar.apply_half_notMem`,
  `TauCeti.IsCollar.apply_ne_apply_half`) are used from there and not copied.
* Every copied declaration is public instead of `private` (a `private instance` is now an
  `instance`), so that `Triple.lean` can use it.
* `TauCeti.CollarModel.segment`, `TauCeti.CollarModel.lower`,
  `TauCeti.CollarModel.lowerContraction`, `TauCeti.CollarModel.boundaryTripleInnerMap` and
  `TauCeti.CollarModel.boundaryTripleMap` are `@[expose]`: the public statements of this file and
  of `Triple.lean` use their bodies, which Tau Ceti's private declarations see without it.
* `TauCeti.CollarModel.half` is not `@[expose]` at the pinned commit, so its value is not visible
  from this file: the proofs of `TauCeti.CollarModel.mem_segment_half`,
  `TauCeti.CollarModel.lower_subset`, `TauCeti.CollarModel.isCompact_segment` and the cover in
  `TauCeti.CollarModel.isIso_singularHomologyMap_lowerPairMap` rewrite with
  `TauCeti.CollarModel.coe_half` where Tau Ceti's proofs unfold `half`.
* Tau Ceti's private lemma `apply_mem_iff` is not copied: the proof of
  `TauCeti.CollarModel.notMem_image_segment` uses the public `TauCeti.IsCollar.apply_mem_range_iff`
  instead.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.3: fundamental
  classes of compact manifolds with boundary and Lefschetz duality.
* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Annals of
  Mathematics 166 (2007), Lemma 2.2 and Appendix A, where fundamental chains relative to the
  boundary, with boundary the fundamental cycle of the boundary, form the representing chain
  systems.
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology

universe w v u

namespace TauCeti

namespace CollarModel

section ModelSet

/-- The depth `0` of the collar coordinate. -/
def bottom : Ico (0 : ℝ) 1 := ⟨0, le_rfl, by norm_num⟩

lemma bottom_lt_half : ((bottom : Ico (0 : ℝ) 1) : ℝ) < 1 / 2 := by
  norm_num [bottom]

variable {B : Type w} (b : B)

/-- The segment `{b} × [0, 1 / 2]` of `B × [0, 1)`. -/
@[expose] def segment : Set (B × Ico (0 : ℝ) 1) := {q | q.1 = b ∧ (q.2 : ℝ) ≤ 1 / 2}

/-- Pushing the depth coordinate up to at least `3τ / 4` at time `τ`. -/
def pushUp (τ : unitInterval) (q : B × Ico (0 : ℝ) 1) : B × Ico (0 : ℝ) 1 :=
  (q.1, ⟨max q.2 (τ * (3 / 4)), le_max_of_le_left q.2.property.1,
    max_lt q.2.property.2 (by nlinarith [τ.property.1, τ.property.2])⟩)

lemma pushUp_zero (q : B × Ico (0 : ℝ) 1) : pushUp 0 q = q :=
  Prod.ext rfl (Subtype.ext (by simp [pushUp, q.2.property.1]))

lemma pushUp_one_notMem (q : B × Ico (0 : ℝ) 1) : pushUp 1 q ∉ segment b := fun h ↦ by
  have := h.2
  simp only [pushUp, Set.Icc.coe_one, one_mul] at this
  exact absurd ((le_max_right _ _).trans this) (by norm_num)

lemma pushUp_notMem {τ : unitInterval} {q : B × Ico (0 : ℝ) 1} (hq : q ∉ segment b) :
    pushUp τ q ∉ segment b :=
  fun h ↦ hq ⟨h.1, (le_max_left _ _).trans h.2⟩

lemma mem_segment_half : (b, half) ∈ segment b :=
  ⟨rfl, le_of_eq coe_half⟩

lemma compl_segment_subset :
    (segment b)ᶜ ⊆ ({(b, half)}ᶜ : Set (B × Ico (0 : ℝ) 1)) :=
  compl_subset_compl.2 (singleton_subset_iff.2 (mem_segment_half b))

variable (B) in
/-- The points of `B × [0, 1)` of depth less than `1 / 2`. -/
@[expose] def lower : Set (B × Ico (0 : ℝ) 1) := {q | (q.2 : ℝ) < 1 / 2}

lemma lower_subset : lower B ⊆ ({(b, half)}ᶜ : Set (B × Ico (0 : ℝ) 1)) := by
  rintro q hq rfl
  have h : ((half : Ico (0 : ℝ) 1) : ℝ) < 1 / 2 := hq
  rw [coe_half] at h
  exact lt_irrefl _ h

lemma bottom_notMem_singleton (m : B) :
    (m, bottom) ∈ ({(b, half)}ᶜ : Set (B × Ico (0 : ℝ) 1)) :=
  lower_subset b bottom_lt_half

end ModelSet

section ModelTop

variable {B : Type w} [TopologicalSpace B] (b : B)

lemma isClosed_segment [T1Space B] : IsClosed (segment b) :=
  (isClosed_singleton.preimage continuous_fst).inter
    (isClosed_le (continuous_subtypeVal.comp continuous_snd) continuous_const)

lemma isCompact_segment : IsCompact (segment b) := by
  have hI : IsCompact (Iic half) := by
    rw [IsEmbedding.subtypeVal.isCompact_iff, Set.image_subtype_val_Ico_Iic half]
    exact isCompact_Icc (α := ℝ)
  have hs : segment b = {b} ×ˢ Iic half := by
    ext q
    simp [segment, ← Subtype.coe_le_coe, coe_half]
  rw [hs]
  exact isCompact_singleton.prod hI

lemma continuous_pushUp : Continuous fun x : unitInterval × (B × Ico (0 : ℝ) 1) ↦
    pushUp x.1 x.2 := by
  unfold pushUp; fun_prop

/-- The triple `(B × [0, 1), B × [0, 1) ∖ {(b, 1 / 2)}, B × [0, 1) ∖ {b} × [0, 1 / 2])`. -/
abbrev triple : TopTriple.{w} :=
  TopTriple.ofSubset (X := TopCat.of (B × Ico (0 : ℝ) 1)) (compl_segment_subset b)

/-- The pair `(B × [0, 1 / 2), (B ∖ {b}) × [0, 1 / 2))`. -/
abbrev lowerPair : TopPair.{w} :=
  TopPair.ofInclusion (X := TopCat.of (B × Ico (0 : ℝ) 1))
    (inter_subset_left : lower B ∩ (segment b)ᶜ ⊆ lower B)

/-- The inclusion of `lowerPair b` into the inner pair of the triple. -/
def lowerPairMap : lowerPair b ⟶ TopTriple.innerPair.obj (triple b) :=
  TopPair.ofInclusionMap _ (compl_segment_subset b) (ContinuousMap.inclusion (lower_subset b))
    -- The ascription unfolds the coercion of `ContinuousMap.inclusion` to `Subtype.val`, where
    -- `hx.2` applies.
    fun x hx ↦ show ((ContinuousMap.inclusion (lower_subset b) x : B × Ico (0 : ℝ) 1)) ∈
      (segment b)ᶜ from hx.2

lemma lowerPairMap_fst :
    TopPair.Hom.fst (lowerPairMap b) = TopCat.ofHom (ContinuousMap.inclusion (lower_subset b)) :=
  TopPair.ofInclusionMap_fst _ _

/-- The inclusion `m ↦ (m, 0)` of `(B, B ∖ {b})` into `lowerPair b`. -/
def toLower : TopPair.ofSubset ({b}ᶜ : Set (TopCat.of B)) ⟶ lowerPair b :=
  TopPair.ofHom
    (TopCat.ofHom ⟨fun m ↦ ⟨(m, bottom), bottom_lt_half⟩,
      (continuous_id.prodMk continuous_const).subtype_mk _⟩)
    (TopCat.ofHom ⟨fun m ↦ ⟨(m.val, bottom), bottom_lt_half, fun h ↦ m.property h.1⟩,
      (continuous_subtypeVal.prodMk continuous_const).subtype_mk _⟩) rfl

/-- The projection `(m, t) ↦ m` of `lowerPair b` onto `(B, B ∖ {b})`. -/
def fromLower : lowerPair b ⟶ TopPair.ofSubset ({b}ᶜ : Set (TopCat.of B)) :=
  TopPair.ofHom
    (TopCat.ofHom ⟨fun q : lower B ↦ (q : B × Ico (0 : ℝ) 1).1, by fun_prop⟩)
    (TopCat.ofHom ⟨fun q : ↥(lower B ∩ (segment b)ᶜ) ↦
      ⟨(q : B × Ico (0 : ℝ) 1).1, fun h ↦ q.property.2 ⟨h, q.property.1.le⟩⟩,
      (continuous_fst.comp continuous_subtypeVal).subtype_mk _⟩) rfl

lemma toLower_comp_fromLower : toLower b ≫ fromLower b = 𝟙 _ :=
  TopPair.hom_ext_of_fst _ rfl

variable (B) in
/-- Contracting the depth coordinate of `B × [0, 1 / 2)` to `0`. -/
@[expose] def lowerContraction : C(lower B, lower B) :=
  ⟨fun q ↦ ⟨((q : B × Ico (0 : ℝ) 1).1, bottom), bottom_lt_half⟩,
    ((continuous_fst.comp continuous_subtypeVal).prodMk continuous_const).subtype_mk _⟩

variable (B) in
/-- Scaling the depth coordinate deforms `lowerContraction B` into the identity of `lower B`. -/
def lowerHomotopy :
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

lemma fromLower_comp_toLower :
    fromLower b ≫ toLower b =
      TopPair.ofInclusionMap inter_subset_left inter_subset_left (lowerContraction B)
        -- The ascription unfolds the point `lowerContraction B q` to its underlying pair, whose
        -- first coordinate is that of `q`.
        fun q (hq : (q : B × Ico (0 : ℝ) 1) ∈ lower B ∩ (segment b)ᶜ) ↦
          show ((lowerContraction B q : lower B) : B × Ico (0 : ℝ) 1) ∈ lower B ∩ (segment b)ᶜ
            from ⟨(lowerContraction B q).property, fun h ↦ hq.2 ⟨h.1, hq.1.le⟩⟩ :=
  TopPair.hom_ext_of_fst _ (by rw [TopPair.ofInclusionMap_fst]; rfl)

/-- The inclusion `m ↦ (m, 0)` of `(B, B ∖ {b})` into the inner pair of the model triple. -/
def boundaryMap :
    TopPair.ofSubset ({b}ᶜ : Set (TopCat.of B)) ⟶ TopTriple.innerPair.obj (triple b) :=
  toLower b ≫ lowerPairMap b

lemma boundaryMap_fst :
    TopPair.Hom.fst (boundaryMap b) =
      TopCat.ofHom ⟨fun m ↦ ⟨(m, bottom), bottom_notMem_singleton b m⟩,
        (continuous_id.prodMk continuous_const).subtype_mk _⟩ := by
  rw [boundaryMap, TopPair.Hom.fst_comp, lowerPairMap_fst]
  rfl

end ModelTop

section ModelHomology

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {B : Type w} [TopologicalSpace B] (b : B)

/-- **The local homology of `B × [0, 1)` along the segment `{b} × [0, 1 / 2]` vanishes**: pushing
the depth coordinate up deforms the whole product into the complement of the segment, keeping that
complement in place. -/
lemma isZero_localHomology_segment (k : ℕ) :
    IsZero (localHomology R (segment b) k) :=
  TopPair.isZero_singularHomology_ofSubset_of_homotopy (ρ := TopCat.ofHom
      ⟨pushUp 1, continuous_pushUp.comp (Continuous.prodMk_right 1)⟩)
    { toFun := fun x ↦ pushUp x.1 x.2
      continuous_toFun := continuous_pushUp
      map_zero_left := pushUp_zero
      map_one_left := fun _ ↦ rfl }
    (fun _ _ hq ↦ pushUp_notMem b hq) (pushUp_one_notMem b) R k

/-- The connecting morphism of the triple is an isomorphism, since the local homology along the
segment vanishes. -/
instance isIso_singularHomologyδ_triple (k : ℕ) :
    IsIso ((triple b).singularHomologyδ R (k + 1) k) :=
  isIso_singularHomologyδ_ofSubset_compl R (singleton_subset_iff.2 (mem_segment_half b)) k
    (isZero_localHomology_segment R b _)
    (isZero_localHomology_segment R b _)

/-- The inclusion `lowerPairMap b` induces an isomorphism on relative singular homology in every
degree, by excising the closed subset of points of depth at least `1 / 2` in
`B × [0, 1) ∖ {(b, 1 / 2)}`, which lies inside the open complement of the segment. -/
instance isIso_singularHomologyMap_lowerPairMap [T1Space B] (k : ℕ) :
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
  · refine eq_univ_of_forall fun (w : ({(b, half)}ᶜ : Set (B × Ico (0 : ℝ) 1))) ↦
      mem_iUnion.2 ?_
    by_cases hw : ((w : B × Ico (0 : ℝ) 1).2 : ℝ) < 1 / 2
    · exact ⟨true, hw⟩
    · refine ⟨false, fun hs ↦ w.property (Prod.ext hs.1 (Subtype.ext ?_))⟩
      exact (le_antisymm hs.2 (not_lt.1 hw)).trans coe_half.symm
  · rintro (_ | _)
    · exact Or.inl fun (w : ({(b, half)}ᶜ : Set (B × Ico (0 : ℝ) 1))) hw ↦ ⟨⟨w, hw⟩, rfl⟩
    · refine Or.inr fun (w : ({(b, half)}ᶜ : Set (B × Ico (0 : ℝ) 1))) hw ↦ ⟨⟨w, hw⟩, ?_⟩
      rw [lowerPairMap_fst]
      rfl

/-- `(B, B ∖ {b}) ⟶ lowerPair b` induces isomorphisms on relative homology: the projection is a
homotopy inverse. -/
instance isIso_singularHomologyMap_toLower (k : ℕ) :
    IsIso (TopPair.singularHomologyMap (toLower b) R k) := by
  refine TopPair.isIso_singularHomologyMap _ (fromLower b)
    (toLower_comp_fromLower b ▸ TopPair.Homotopy.refl _) ?_ R k
  rw [fromLower_comp_toLower, ← TopPair.ofInclusionMap_id]
  exact TopPair.ofInclusionHomotopy (hst := inter_subset_left) (hst' := inter_subset_left)
    -- As in `fromLower_comp_toLower`, the ascription unfolds the point to its underlying pair.
    (lowerHomotopy B) fun τ q (hq : (q : B × Ico (0 : ℝ) 1) ∈ lower B ∩ (segment b)ᶜ) ↦
      (⟨(lowerHomotopy B (τ, q)).property, fun h ↦ hq.2 ⟨h.1, hq.1.le⟩⟩ :
        ((lowerHomotopy B (τ, q) : lower B) : B × Ico (0 : ℝ) 1) ∈ lower B ∩ (segment b)ᶜ)

instance isIso_singularHomologyMap_boundaryMap [T1Space B] (k : ℕ) :
    IsIso (TopPair.singularHomologyMap (boundaryMap b) R k) := by
  rw [boundaryMap, TopPair.singularHomologyMap_comp]
  infer_instance

end ModelHomology

/-! ### The comparison in a space with a collared subset -/

section Collar

lemma compl_image_segment_subset {X : Type w} {D : Set X} {c : D × Ico (0 : ℝ) 1 → X}
    (z : D) : (c '' segment z)ᶜ ⊆ {c (z, half)}ᶜ :=
  compl_subset_compl.2 (singleton_subset_iff.2 (mem_image_of_mem c (mem_segment_half z)))

section CollarTriples

variable {X : Type w} [TopologicalSpace X] {D : Set X} {c : D × Ico (0 : ℝ) 1 → X} (z : D)

/-- The triple `(X, X ∖ {p}, X ∖ σ)` for the point `p = c (z, 1 / 2)` and the segment
`σ = c ({z} × [0, 1 / 2])` from `z` to `p`. -/
abbrev spaceTriple : TopTriple.{w} :=
  TopTriple.ofSubset (X := TopCat.of X) (compl_image_segment_subset (c := c) z)

/-- The triple `(X, D, D ∖ {z})`. -/
abbrev boundaryTriple : TopTriple.{w} :=
  TopTriple.of (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ :
      TopCat.of ↥({z}ᶜ : Set D) ⟶ TopCat.of D)
    (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ : TopCat.of D ⟶ TopCat.of X)
    IsEmbedding.subtypeVal IsEmbedding.subtypeVal

/-- The inclusion `m ↦ (m, 0)` of the model, as a map out of the inner pair of
`boundaryTriple z`. -/
-- `boundaryMap z` has this type because `TopTriple.innerPair.obj (boundaryTriple z)` unfolds, by
-- the `abbrev`s `TopTriple.innerPair` and `TopTriple.of`, to the pair of the inclusion
-- `Subtype.val : D ∖ {z} → D`, which is `TopPair.ofSubset ({z}ᶜ : Set D)` by definition.
@[expose] def boundaryTripleInnerMap :
    TopTriple.innerPair.obj (boundaryTriple z) ⟶ TopTriple.innerPair.obj (triple z) :=
  boundaryMap z

instance isIso_singularHomologyMap_boundaryTripleInnerMap {A : Type u} [Category.{v} A]
    [HasCoproducts.{w} A] [Abelian A] (R : A) [T1Space X] (k : ℕ) :
    IsIso (TopPair.singularHomologyMap (boundaryTripleInnerMap z) R k) :=
  isIso_singularHomologyMap_boundaryMap R z k

end CollarTriples

section CollarMaps

variable {X : Type w} [TopologicalSpace X] {D : Set X} {c : D × Ico (0 : ℝ) 1 → X}
  (hc : IsCollar (Subtype.val : D → X) c) (z : D)
include hc

lemma notMem_image_segment {w : D} (hw : w ≠ z) : (w : X) ∉ c '' segment z := by
  rintro ⟨q, hq, hqw⟩
  have h0 : q.2 = ⟨0, by norm_num⟩ := Subtype.ext (hc.apply_mem_range_iff.1 ⟨w, hqw.symm⟩)
  refine hw (Subtype.ext ?_)
  rw [← hqw, ← hc.apply_zero z, ← hq.1, ← h0]

/-- The collar as a map of triples from the model triple to `spaceTriple z`. -/
def collarTripleMap : triple z ⟶ spaceTriple (c := c) z :=
  ⟨ComposableArrows.homMk₂
    (TopCat.ofHom ⟨fun q : ↥(segment z)ᶜ ↦ ⟨c q, fun h ↦
      q.property (hc.isOpenEmbedding.injective.mem_set_image.1 h)⟩, by
        have := hc.isOpenEmbedding.continuous; fun_prop⟩)
    (TopCat.ofHom ⟨fun q : ↥({(z, half)}ᶜ : Set (D × Ico (0 : ℝ) 1)) ↦ ⟨c q, fun h ↦
      q.property (hc.isOpenEmbedding.injective h)⟩, by
        have := hc.isOpenEmbedding.continuous; fun_prop⟩)
    (TopCat.ofHom ⟨c, hc.isOpenEmbedding.continuous⟩) rfl rfl⟩

/-- The identity of `X` as a map of triples `(X, D, D ∖ {z}) ⟶ (X, X ∖ {p}, X ∖ σ)`. -/
@[expose] def boundaryTripleMap : boundaryTriple z ⟶ spaceTriple (c := c) z :=
  ⟨ComposableArrows.homMk₂
    (TopCat.ofHom ⟨fun w : ↥({z}ᶜ : Set D) ↦ ⟨(w : D), notMem_image_segment hc z w.property⟩, by
      fun_prop⟩)
    (TopCat.ofHom ⟨fun w : D ↦ ⟨w, fun h ↦ hc.apply_half_notMem z (h ▸ w.property)⟩, by fun_prop⟩)
    (𝟙 _) rfl rfl⟩

lemma innerPair_map_boundaryTripleMap :
    TopTriple.innerPair.map (boundaryTripleMap hc z) =
      boundaryTripleInnerMap z ≫ TopTriple.innerPair.map (collarTripleMap hc z) := by
  refine TopPair.hom_ext_of_fst _ ?_
  rw [TopPair.Hom.fst_comp, boundaryTripleInnerMap, boundaryMap_fst]
  ext w
  exact Subtype.ext (hc.apply_zero w).symm

end CollarMaps

section CollarHomology

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X}
  {c : D × Ico (0 : ℝ) 1 → X} (hc : IsCollar (Subtype.val : D → X) c) (z : D)
include hc

instance isIso_singularHomologyMap_outerPair_collarTripleMap (k : ℕ) :
    IsIso (TopPair.singularHomologyMap (TopTriple.outerPair.map (collarTripleMap hc z)) R k) := by
  have h : c ⁻¹' {c (z, half)} = {(z, half)} := by
    rw [← image_singleton, hc.isOpenEmbedding.injective.preimage_image]
  have hiso := isIso_localHomologyMap R ⟨c, hc.isOpenEmbedding.continuous⟩ hc.isOpenEmbedding h
    isClosed_singleton (singleton_subset_iff.2 (mem_range_self _)) k
  rw [localHomologyMap_def] at hiso
  have e : TopTriple.outerPair.map (collarTripleMap hc z) =
      TopPair.ofSubsetMap (X := TopCat.of (D × Ico (0 : ℝ) 1)) (Y := TopCat.of X)
        (B := ({(z, half)}ᶜ : Set (D × Ico (0 : ℝ) 1))) (B' := {c (z, half)}ᶜ)
        (TopCat.ofHom ⟨c, hc.isOpenEmbedding.continuous⟩)
        ((mapsTo_preimage _ _).mono_left (compl_subset_compl.2 h.subset)) :=
    TopPair.hom_ext_of_fst _ (TopPair.ofSubsetMap_fst _ _).symm
  rw [e]
  exact hiso

end CollarHomology

end Collar

end CollarModel

end TauCeti

end
