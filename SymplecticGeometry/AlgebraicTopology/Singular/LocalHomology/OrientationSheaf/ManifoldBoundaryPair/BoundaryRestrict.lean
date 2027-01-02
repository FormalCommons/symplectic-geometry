/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ManifoldBoundaryPair.BoundaryStalk
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ManifoldBoundaryPair.RestrictMapInclusion
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.PairExcision
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.CornerBoundaryClass
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.BoundaryTriple
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ManifoldBoundaryPair.BoundaryExcision
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ManifoldBoundaryPair.RelativeClass

/-!
# Boundary germs of a section and of its restriction to a face that fills the manifold

Let `(B, bB)` and `(F, bF)` be Hausdorff manifolds with boundary of the same dimension `d` inside
a space `X` (`TauCeti.IsManifoldBoundaryPair`), with `F ⊆ B` and `F ∖ bF` open in `B`, so that
the restriction map `TauCeti.IsManifoldBoundaryPair.orientationSheafRestrictMap` of orientation
sheaves from `B` to `F` is defined. Let `W` be an open set of `X` with `W ∩ B ⊆ F`. Then
`V = W ∩ bF` is also `W ∩ bB` (`TauCeti.IsManifoldBoundaryPair.inter_eq_inter_of_isOpen`), and at
every point `y ∈ V` the inclusions of `V` into `bF` and `bB` induce isomorphisms of local homology
in degree `d - 1` (`isIso_localHomologyMap_inclusion_inter`,
`isIso_localHomologyMap_inclusion_inter_of_inter_subset`). This file shows that, through these
isomorphisms, the boundary germ at `y` of a section `s` of the orientation sheaf of `B` and the
boundary germ at `y` of its restriction to `F`, both read by
`TauCeti.IsManifoldBoundaryPair.orientationSheafGermBoundaryLocalHomology`, are the same class of
`H_(d-1)(V, V ∖ {y}; k)`. There is no sign: both boundary isomorphisms are read through the
connecting map of a triple in the same way.

## Main definitions

* `TauCeti.IsManifoldBoundaryPair.orientationSheafRestrictSection`: the section of the orientation
  sheaf of `F` that a section of the orientation sheaf of `B` restricts to, through
  `TopCat.Sheaf.pullbackPushforwardUnit` and `orientationSheafRestrictMap`.

## Main results

In the namespace `TauCeti.IsManifoldBoundaryPair`:

* `localHomologyMap_orientationSheafGermLocalHomology_orientationSheafRestrictSection`: at a point
  `x` of the manifold interior of `F`, the germ of the restricted section read in
  `H_d(F, F ∖ {x}; k)`, followed by the map of local homology of the inclusion `F → B`, is the germ
  of `s` read in `H_d(B, B ∖ {x}; k)`.
* `exists_localHomologyMap_eq_orientationSheafGermBoundaryLocalHomology`: a class of
  `H_(d-1)(V, V ∖ {y}; k)` whose images in `bB` and `bF` are the two boundary germs.
* `localHomologyMap_eq_orientationSheafGermBoundaryLocalHomology_orientationSheafRestrictSection`:
  every class of `H_(d-1)(V, V ∖ {y}; k)` whose image in `bB` is the boundary germ of `s` has the
  boundary germ of the restricted section as its image in `bF`.

The proof follows that of `orientationSheafCornerMap_germ_eq_of_singularHomologyδOfSubset`: take
a compact neighbourhood `K ⊆ W` of `y` on which `(F, bF)` excises
(`exists_isCompact_isIso_singularHomologyMap_ofInclusionMap`), a class of
`H_d(F, (F ∖ K) ∪ bF; k)` carrying the germs of the restricted section
(`exists_singularHomology_eq_germ_orientationSheaf`), the class of `(bF, bF ∖ K)` with its
connecting image, and by excision a class `c` of `(V, V ∖ K)`. The image of the first class in
`H_d(B, (B ∖ K) ∪ bB; k)` carries the germs of `s`, by the stalks of the restriction map read
through the inclusion, and the connecting maps of the two triples agree under `F → B`
(`TauCeti.TopTriple.singularHomologyδOfSubset_naturality`), so
`orientationSheafBoundaryIso_germ_eq_of_singularHomologyδOfSubset` applies to both pairs with the
images of `c`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Appendix A.6 (the
  boundary map of orientation sheaves).
-/

public section

open CategoryTheory Filter Module Opposite Set SymplecticGeometry Topology TopologicalSpace

universe w

namespace TauCeti.IsManifoldBoundaryPair

variable (k : Type w) [Ring k] {X : Type w} [TopologicalSpace X] {B bB F bF W : Set X}
  [T2Space B] [T2Space F] {d : ℤ}

/-- **The restriction of a section of the orientation sheaf to a face.** Let `(B, bB)` and
`(F, bF)` be Hausdorff manifolds with boundary of the same dimension with `F ⊆ B` and `F ∖ bF` open
in `B`. A section `s` of `hB.orientationSheaf k` over an open `U` of `B` gives a section of
`hF.orientationSheaf k` over the preimage of `U` in `F`: pass to the library's orientation sheaf
of `B` by `orientationSheaf_def`, to the inverse image along `F → B` by the unit
`TopCat.Sheaf.pullbackPushforwardUnit`, and apply `orientationSheafRestrictMap` for the charts
`hB.chartedSpace`. -/
noncomputable def orientationSheafRestrictSection (hB : IsManifoldBoundaryPair B bB d)
    (hF : IsManifoldBoundaryPair F bF d) (hFB : F ⊆ B)
    (hFopen : IsOpen ((↑) ⁻¹' (F \ bF) : Set B)) {U : Opens B}
    (s : (hB.orientationSheaf k).presheaf.obj (op U)) :
    (hF.orientationSheaf k).presheaf.obj
      (op ((Opens.map (TopCat.ofHom (ContinuousMap.inclusion hFB))).obj U)) :=
  letI := hB.chartedSpace
  (hF.orientationSheafRestrictMap k (modelWithCornersHalfSpaceOrSelf.{w} d.toNat) hFB hFopen
      finrank_ulift_euclideanSpace_fin).hom.app
      (op ((Opens.map (TopCat.ofHom (ContinuousMap.inclusion hFB))).obj U))
    ((TopCat.Sheaf.pullbackPushforwardUnit (TopCat.ofHom (ContinuousMap.inclusion hFB))
      (SymplecticGeometry.orientationSheaf k B (modelWithCornersHalfSpaceOrSelf.{w} d.toNat))).app
      (op U) ((eqToHom (hB.orientationSheaf_def k)).hom.app (op U) s))

/-- `orientationSheafRestrictSection` is `orientationSheafRestrictMap` applied to the image of the
section under `orientationSheaf_def` and the unit of the inverse image along `F → B`. -/
theorem orientationSheafRestrictSection_def (hB : IsManifoldBoundaryPair B bB d)
    (hF : IsManifoldBoundaryPair F bF d) (hFB : F ⊆ B)
    (hFopen : IsOpen ((↑) ⁻¹' (F \ bF) : Set B)) {U : Opens B}
    (s : (hB.orientationSheaf k).presheaf.obj (op U)) :
    orientationSheafRestrictSection k hB hF hFB hFopen s =
      letI := hB.chartedSpace
      (hF.orientationSheafRestrictMap k (modelWithCornersHalfSpaceOrSelf.{w} d.toNat) hFB hFopen
          finrank_ulift_euclideanSpace_fin).hom.app
          (op ((Opens.map (TopCat.ofHom (ContinuousMap.inclusion hFB))).obj U))
        ((TopCat.Sheaf.pullbackPushforwardUnit (TopCat.ofHom (ContinuousMap.inclusion hFB))
          (SymplecticGeometry.orientationSheaf k B
            (modelWithCornersHalfSpaceOrSelf.{w} d.toNat))).app
          (op U) ((eqToHom (hB.orientationSheaf_def k)).hom.app (op U) s)) :=
  (rfl)

/-- **The restricted section at an interior point of the face, through the inclusion.** Let `x`
be a point of the manifold interior of `F` (for the charts `hF.chartedSpace`) that lies in `U`.
The germ at `x` of `orientationSheafRestrictSection k hB hF hFB hFopen s`, read in
`H_m(F, F ∖ {x}; k)` by `orientationSheafGermLocalHomology`, followed by the map
`H_m(F, F ∖ {x}; k) ⟶ H_m(B, B ∖ {x}; k)` of local homology of the inclusion, is the germ of `s`
at `x`, read in `H_m(B, B ∖ {x}; k)` by `orientationSheafGermLocalHomology` of `hB`. -/
theorem localHomologyMap_orientationSheafGermLocalHomology_orientationSheafRestrictSection
    (hB : IsManifoldBoundaryPair B bB d)
    (hF : IsManifoldBoundaryPair F bF d) (hFB : F ⊆ B)
    (hFopen : IsOpen ((↑) ⁻¹' (F \ bF) : Set B)) {U : Opens B}
    (s : (hB.orientationSheaf k).presheaf.obj (op U))
    (x : letI := hF.chartedSpace; (modelWithCornersHalfSpaceOrSelf.{w} d.toNat).interior F)
    (hxU : x.val ∈ (Opens.map (TopCat.ofHom (ContinuousMap.inclusion hFB))).obj U) {m : ℕ}
    (hm : d.toNat = m) :
    letI := hB.chartedSpace
    localHomologyMap (ModuleCat.of k k) (ContinuousMap.inclusion hFB)
        (ContinuousMap.preimage_inclusion_singleton hFB x.val).subset m
        (hF.orientationSheafGermLocalHomology k hm _ x hxU
          (orientationSheafRestrictSection k hB hF hFB hFopen s)) =
      hB.orientationSheafGermLocalHomology k hm U
        ⟨_, inclusion_mem_interior _ hF hFB hFopen finrank_ulift_euclideanSpace_fin x⟩ hxU s := by
  subst hm
  rw [orientationSheafGermLocalHomology_def k hF]
  -- `erw`: the membership proof `hxU` is stated for the preimage of `U` under `F → B`, and the
  -- germ of `s` asks for it at the image point, which agree only by unfolding
  erw [orientationSheafGermLocalHomology_eq k hB]
  rw [ConcreteCategory.comp_apply, orientationSheafRestrictSection_def,
    ← TopCat.Presheaf.stalkFunctor_map_germ_apply, ← TopCat.Sheaf.germ_stalkPullbackIso_hom_apply]
  on_goal 2 => exact hxU
  let := hB.chartedSpace
  have key :=
  stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafRestrictMap_hom_comp_localHomologyMap
    k (modelWithCornersHalfSpaceOrSelf.{w} d.toNat) hF hFB hFopen finrank_ulift_euclideanSpace_fin
    x rfl
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply, key]
  -- `rfl`: the germ of `s` is taken at `x` as a point of `B` written through `TopCat.ofHom` of the
  -- inclusion on one side and as the point of the interior of `B` on the other
  rfl

/-- **The boundary germs of a section and of its restriction to a face come from one class.** Let
`(B, bB)` and `(F, bF)` be Hausdorff manifolds with boundary of the same dimension `d` with
`F ⊆ B` and `F ∖ bF` open in `B`, and let `W` be an open set of `X` with `W ∩ B ⊆ F`, so that
`V = W ∩ bF` lies in `bB`. Let `s` be a section of `hB.orientationSheaf k` over an open `U` of `B`
and `y` a point of `V` in `U`. Then some class `c ∈ H_(d-1)(V, V ∖ {y}; k)` has as its image in
`H_(d-1)(bB, bB ∖ {y}; k)` the germ of `s` at `y` read by
`orientationSheafGermBoundaryLocalHomology`, and as its image in `H_(d-1)(bF, bF ∖ {y}; k)` the
germ at `y` of the restricted section `orientationSheafRestrictSection k hB hF hFB hFopen s` read
in the same way. -/
theorem exists_localHomologyMap_eq_orientationSheafGermBoundaryLocalHomology
    (hB : IsManifoldBoundaryPair B bB d)
    (hF : IsManifoldBoundaryPair F bF d) (hFB : F ⊆ B)
    (hFopen : IsOpen ((↑) ⁻¹' (F \ bF) : Set B)) (hW : IsOpen W) (hWB : W ∩ B ⊆ F) {m : ℕ}
    (hm : (d - 1).toNat = m) {U : Opens B} (s : (hB.orientationSheaf k).presheaf.obj (op U))
    (y : ↥(W ∩ bF))
    (hyU : TopCat.ofHom (ContinuousMap.inclusion hB.subset) (Set.inclusion
      ((hB.inter_eq_inter_of_isOpen hF hFB hW hWB).trans_subset inter_subset_right) y) ∈ U) :
    ∃ c : ↑(localHomology (ModuleCat.of k k) ({y} : Set ↥(W ∩ bF)) m),
      localHomologyMap (ModuleCat.of k k) (ContinuousMap.inclusion
          ((hB.inter_eq_inter_of_isOpen hF hFB hW hWB).trans_subset inter_subset_right))
          (ContinuousMap.preimage_inclusion_singleton _ y).le m c =
        hB.orientationSheafGermBoundaryLocalHomology k hm U _ hyU s ∧
      localHomologyMap (ModuleCat.of k k) (ContinuousMap.inclusion inter_subset_right)
          (ContinuousMap.preimage_inclusion_singleton inter_subset_right y).le m c =
        hF.orientationSheafGermBoundaryLocalHomology k hm _ (Set.inclusion inter_subset_right y)
          hyU (orientationSheafRestrictSection k hB hF hFB hFopen s) := by
  have := hF.t2Space_boundary
  have := hB.t2Space_boundary
  set hVbB := (hB.inter_eq_inter_of_isOpen hF hFB hW hWB).trans_subset inter_subset_right
  have hWbB := hB.inter_eq_inter_of_isOpen hF hFB hW hWB
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, d = n + 1 :=
    ⟨(d - 1).toNat, by have := hF.one_le_of_mem y.property.2; omega⟩
  obtain rfl : n = m := by omega
  -- an open set of `X` that cuts out `U`
  obtain ⟨t, ht, hUt⟩ := isOpen_induced_iff.1 U.isOpen
  have hyt : (y : X) ∈ t := by
    have : (⟨(y : X), hB.subset (hVbB y.property)⟩ : B) ∈ (U : Set B) := hyU
    rw [← hUt] at this
    exact this
  obtain ⟨K, hKc, hKF, hKy, hKN, hiso⟩ :=
    hF.exists_isCompact_isIso_singularHomologyMap_ofInclusionMap
      y.property.2 (inter_mem (hW.mem_nhds y.property.1) (ht.mem_nhds hyt))
  replace hiso := hiso (ModuleCat.{w} k) (ModuleCat.of k k) n
  have hKW : K ⊆ W := fun x hx ↦ (hKN hx).1
  have hKU : ∀ x : B, (x : X) ∈ K → x ∈ U := fun x hx ↦ by
    rw [← SetLike.mem_coe, ← hUt]; exact (hKN hx).2
  -- the triple `(F, (F ∖ K) ∪ bF, F ∖ K)` and the class `αF` of the restricted section
  set PF : Set F := {x | (x : X) ∉ K ∨ (x : X) ∈ bF}
  set QF : Set F := {x | (x : X) ∉ K}
  have hQPF : QF ⊆ PF := fun _ hx ↦ Or.inl hx
  set sF := orientationSheafRestrictSection k hB hF hFB hFopen s
  obtain ⟨αF, hαF⟩ := exists_singularHomology_eq_germ_orientationSheaf k hF rfl sF hKc hKF
    (fun x hx ↦ hKU _ hx) (P := PF) fun _ ↦ Iff.rfl
  -- the class `βF` of `(bF, bF ∖ K)` with the connecting image of `αF`
  have hisoF := (TopTriple.isIso_singularHomologyMap_ofSubsetInnerPairMap_inclusion_iff
    (ModuleCat.of k k) hF.subset hQPF (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)
    (B' := {b : bF | (b : X) ∉ K}) (fun _ ↦ Iff.rfl)).2 hiso
  obtain ⟨βF, hβF⟩ := (ModuleCat.epi_iff_surjective _).1 (@IsIso.epi_of_iso _ _ _ _ _ hisoF)
    (TopTriple.singularHomologyδOfSubset (ModuleCat.of k k) (X := TopCat.of F) hQPF (n + 1) n rfl
      αF)
  -- excision from `(bF, bF ∖ K)` to `(V, V ∖ K)`, `V = W ∩ bF`
  have hVo : IsOpenEmbedding (Set.inclusion (inter_subset_right : W ∩ bF ⊆ bF)) := by
    refine ⟨IsEmbedding.inclusion inter_subset_right, ?_⟩
    rw [range_inclusion]
    convert hW.preimage continuous_subtypeVal using 1
    ext x
    simp
  have hKbF : IsOpen {b : bF | (b : X) ∉ K} := by
    have : IsClosed ((↑) ⁻¹' K : Set F) := (Subtype.isCompact_iff.2 (by
      rwa [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.2 hKF])).isClosed
    exact (this.preimage (continuous_inclusion hF.subset)).isOpen_compl
  have := TopPair.isIso_singularHomologyMap_ofSubsetMap_of_isOpenEmbedding (ModuleCat.of k k)
    (f := TopCat.ofHom (ContinuousMap.inclusion inter_subset_right)) hVo
    (S := {v : ↥(W ∩ bF) | (v : X) ∉ K}) (T := {b : bF | (b : X) ∉ K}) (fun _ h ↦ h)
    (fun _ h ↦ h) hKbF (fun b hb ↦ ⟨⟨b, hKW (not_not.1 hb), b.property⟩, rfl⟩) n
  obtain ⟨cK, hcK⟩ := (ModuleCat.epi_iff_surjective (TopPair.singularHomologyMap
    (TopPair.ofSubsetMap (X := TopCat.of ↥(W ∩ bF)) (Y := TopCat.of bF)
      (B := {v : ↥(W ∩ bF) | (v : X) ∉ K}) (B' := {b : bF | (b : X) ∉ K})
      (TopCat.ofHom (ContinuousMap.inclusion inter_subset_right)) (fun _ h ↦ h))
    (ModuleCat.of k k) n)).1 (@IsIso.epi_of_iso _ _ _ _ _ this) βF
  have hyK : (y : X) ∈ K := mem_of_mem_nhdsWithin (hF.subset y.property.2) hKy
  have hSy : {v : ↥(W ∩ bF) | (v : X) ∉ K} ⊆ ({y} : Set ↥(W ∩ bF))ᶜ := fun v hv hvy ↦
    hv ((mem_singleton_iff.1 hvy) ▸ hyK)
  refine ⟨TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of ↥(W ∩ bF))) hSy)
    (ModuleCat.of k k) n cK, ?_, ?_⟩
  · -- the ambient pair: the triple `(B, (B ∖ K) ∪ bB, B ∖ K)` and the images of the classes
    set PB : Set B := {x | (x : X) ∉ K ∨ (x : X) ∈ bB}
    set QB : Set B := {x | (x : X) ∉ K}
    have hQPB : QB ⊆ PB := fun _ hx ↦ Or.inl hx
    have hPFB : MapsTo (TopCat.ofHom (ContinuousMap.inclusion hFB)) PF PB := fun x hx ↦ by
      by_cases hxK : (x : X) ∈ K
      · exact Or.inr (hWbB.subset ⟨hKW hxK, hx.resolve_left (not_not.2 hxK)⟩).2
      · exact Or.inl hxK
    have hQFB : MapsTo (TopCat.ofHom (ContinuousMap.inclusion hFB)) QF QB := fun _ hx ↦ hx
    have hKyB : ∀ᶠ x : B in 𝓝 (Set.inclusion hB.subset (Set.inclusion hVbB y)), (x : X) ∈ K := by
      refine (eventually_nhds_subtype_iff B _ (· ∈ K)).2 ?_
      obtain ⟨O, hO, hyO, hOK⟩ := mem_nhdsWithin.1 hKy
      exact mem_nhdsWithin.2 ⟨O ∩ W, hO.inter hW, ⟨hyO, y.property.1⟩,
        fun x hx ↦ hOK ⟨hx.1.1, hWB ⟨hx.1.2, hx.2⟩⟩⟩
    have keyB := orientationSheafBoundaryIso_germ_eq_of_singularHomologyδOfSubset k hB (d := n) rfl
      s hQPB (TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (TopCat.ofHom (ContinuousMap.inclusion hFB)) hPFB)
        (ModuleCat.of k k) (n + 1) αF)
      (TopPair.singularHomologyMap (TopPair.ofSubsetMap (X := TopCat.of ↥(W ∩ bF))
        (Y := TopCat.of bB) (B := {v : ↥(W ∩ bF) | (v : X) ∉ K}) (B' := {b : bB | (b : X) ∉ K})
        (TopCat.ofHom (ContinuousMap.inclusion hVbB)) (fun _ h ↦ h)) (ModuleCat.of k k) n cK)
      (fun z hz ↦ Or.inr hz) (fun b hb ↦ hb) ?_ ?_ (Set.inclusion hVbB y) hyU (fun h ↦ h hyK)
      (hKyB.mono fun x hx hxP ↦ hxP.resolve_left (not_not.2 hx))
      (hKyB.mono fun x hx hxQ ↦ absurd hx hxQ)
    · rw [keyB, localHomologyMap_def, ← ConcreteCategory.comp_apply,
        ← ConcreteCategory.comp_apply, ← TopPair.singularHomologyMap_comp,
        ← TopPair.singularHomologyMap_comp]
      refine ConcreteCategory.congr_hom
        (congrArg (TopPair.singularHomologyMap · (ModuleCat.of k k) n) ?_) cK
      refine (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ ?_ (Category.id_comp _)).trans
        (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (Category.comp_id _)).symm
      intro v hv hvy
      rw [mem_singleton_iff, Subtype.ext_iff] at hvy
      exact hv (hvy ▸ hyK)
    · -- the connecting maps of the two triples agree under the inclusion `F → B`
      rw [← TopTriple.singularHomologyδOfSubset_naturality_apply (ModuleCat.of k k) hQPF hQPB _ hPFB
          hQFB, ← hβF, ← hcK]
      simp only [← ConcreteCategory.comp_apply, ← TopPair.singularHomologyMap_comp]
      refine ConcreteCategory.congr_hom
        (congrArg (TopPair.singularHomologyMap · (ModuleCat.of k k) n) ?_) cK
      refine TopPair.hom_ext_of_fst _ ?_
      ext z
      apply Subtype.ext
      simp only [TopPair.Hom.fst_comp, TopCat.comp_app]
      erw [TopTriple.ofSubsetInnerPairMap_fst_apply, TopTriple.innerPair_map_ofSubsetMap_fst_apply,
        TopTriple.ofSubsetInnerPairMap_fst_apply, TopPair.ofSubsetMap_fst_apply,
        TopPair.ofSubsetMap_fst_apply]
      rfl
    · -- at interior points of `B` in `K`, which are interior points of `F`, the class of `s`
      intro x hxU hxP
      have hxK : (x.val : X) ∈ K := by_contra fun h ↦ hxP (Or.inl h)
      have hxbB : (x.val : X) ∉ bB := fun h ↦ hxP (Or.inr h)
      have hxbF : (x.val : X) ∉ bF := fun h ↦
        hxbB (hWbB.subset ⟨hKW hxK, h⟩).2
      let := hF.chartedSpace
      let xF : (modelWithCornersHalfSpaceOrSelf.{w} ((n : ℤ) + 1).toNat).interior F :=
        ⟨⟨x.val, hKF hxK⟩, by rw [hF.interior_chartedSpace]; exact hxbF⟩
      have hxPF : xF.val ∉ PF := fun h ↦ h.elim (· hxK) hxbF
      refine (localHomologyMap_orientationSheafGermLocalHomology_orientationSheafRestrictSection k
        hB hF hFB hFopen s xF hxU (by omega)).symm.trans ?_
      rw [hαF xF hxU hxPF, localHomologyMap_def, ← ConcreteCategory.comp_apply,
        ← ConcreteCategory.comp_apply, ← TopPair.singularHomologyMap_comp,
        ← TopPair.singularHomologyMap_comp]
      refine ConcreteCategory.congr_hom
        (congrArg (TopPair.singularHomologyMap · (ModuleCat.of k k) (n + 1)) ?_) αF
      refine (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ ?_ (Category.id_comp _)).trans
        (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (Category.comp_id _)).symm
      intro v hv hvx
      exact hxPF (Set.inclusion_injective hFB (mem_singleton_iff.1 hvx) ▸ hv)
  -- the face: the boundary isomorphism of `(F, bF)` read through the triple
  have hKyF : ∀ᶠ x : F in 𝓝 (Set.inclusion hF.subset (Set.inclusion inter_subset_right y)),
      (x : X) ∈ K := (eventually_nhds_subtype_iff F _ (· ∈ K)).2 hKy
  have keyF := orientationSheafBoundaryIso_germ_eq_of_singularHomologyδOfSubset k hF (d := n) rfl
    sF hQPF αF βF (fun z hz ↦ Or.inr hz) (fun b hb ↦ hb) hβF hαF
    (Set.inclusion inter_subset_right y) hyU (fun h ↦ h hyK)
    (hKyF.mono fun x hx hxP ↦ hxP.resolve_left (not_not.2 hx))
    (hKyF.mono fun x hx hxQ ↦ absurd hx hxQ)
  rw [keyF, ← hcK, localHomologyMap_def, ← ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply, ← TopPair.singularHomologyMap_comp,
    ← TopPair.singularHomologyMap_comp]
  refine ConcreteCategory.congr_hom
    (congrArg (TopPair.singularHomologyMap · (ModuleCat.of k k) n) ?_) cK
  refine (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ ?_ (Category.id_comp _)).trans
    (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (Category.comp_id _)).symm
  intro v hv hvy
  rw [mem_singleton_iff, Subtype.ext_iff] at hvy
  exact hv (hvy ▸ hyK)

/-- **The boundary germ of the restriction of a section to a face, through the boundary germ of the
section.** Let `(B, bB)`, `(F, bF)`, `W`, `V = W ∩ bF`, `s` and `y ∈ V` be as for
`exists_localHomologyMap_eq_orientationSheafGermBoundaryLocalHomology`. Every class
`c ∈ H_(d-1)(V, V ∖ {y}; k)` whose image in `H_(d-1)(bB, bB ∖ {y}; k)` is the germ of `s` at `y`,
read by `orientationSheafGermBoundaryLocalHomology`, has as its image in
`H_(d-1)(bF, bF ∖ {y}; k)` the germ at `y` of the restricted section
`orientationSheafRestrictSection k hB hF hFB hFopen s`,
read in the same way. There is no sign. The class is unique, since the map to `bB` is an
isomorphism (`isIso_localHomologyMap_inclusion_inter_of_inter_subset`). -/
theorem
localHomologyMap_eq_orientationSheafGermBoundaryLocalHomology_orientationSheafRestrictSection
    (hB : IsManifoldBoundaryPair B bB d)
    (hF : IsManifoldBoundaryPair F bF d) (hFB : F ⊆ B)
    (hFopen : IsOpen ((↑) ⁻¹' (F \ bF) : Set B)) (hW : IsOpen W) (hWB : W ∩ B ⊆ F) {m : ℕ}
    (hm : (d - 1).toNat = m) {U : Opens B} (s : (hB.orientationSheaf k).presheaf.obj (op U))
    (y : ↥(W ∩ bF))
    (hyU : TopCat.ofHom (ContinuousMap.inclusion hB.subset) (Set.inclusion
      ((hB.inter_eq_inter_of_isOpen hF hFB hW hWB).trans_subset inter_subset_right) y) ∈ U)
    (c : ↑(localHomology (ModuleCat.of k k) ({y} : Set ↥(W ∩ bF)) m))
    (hc : localHomologyMap (ModuleCat.of k k) (ContinuousMap.inclusion
          ((hB.inter_eq_inter_of_isOpen hF hFB hW hWB).trans_subset inter_subset_right))
          (ContinuousMap.preimage_inclusion_singleton _ y).le m c =
        hB.orientationSheafGermBoundaryLocalHomology k hm U _ hyU s) :
    localHomologyMap (ModuleCat.of k k) (ContinuousMap.inclusion inter_subset_right)
        (ContinuousMap.preimage_inclusion_singleton inter_subset_right y).le m c =
      hF.orientationSheafGermBoundaryLocalHomology k hm _ (Set.inclusion inter_subset_right y)
        hyU (orientationSheafRestrictSection k hB hF hFB hFopen s) := by
  obtain ⟨c', hB', hF'⟩ :=
    exists_localHomologyMap_eq_orientationSheafGermBoundaryLocalHomology k hB hF hFB hFopen hW hWB
      hm s y hyU
  have := isIso_localHomologyMap_inclusion_inter_of_inter_subset (ModuleCat.of k k) hB hF hFB hW
    hWB y m
  obtain rfl : c = c' := (ModuleCat.mono_iff_injective _).1 inferInstance (hc.trans hB'.symm)
  exact hF'

end TauCeti.IsManifoldBoundaryPair

end
