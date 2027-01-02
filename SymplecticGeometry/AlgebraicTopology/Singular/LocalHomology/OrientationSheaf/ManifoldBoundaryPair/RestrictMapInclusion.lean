/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ManifoldBoundaryPair.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ManifoldBoundaryPair.InteriorStalk
public import TauCeti.Topology.ContinuousMap.Basic
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ManifoldBoundaryPair.RestrictMapStalk

/-!
# The restriction map of orientation sheaves through the inclusion, at interior points

Let `(Y, B)` be a Hausdorff manifold with boundary of dimension `n` inside a Hausdorff space `N`
charted with corners on a model of dimension `n.toNat`, with `Y ∖ B` open in `N`, and let `y` be a
point of the manifold interior `Y°` of `Y`. The stalk at `y` of
`TauCeti.IsManifoldBoundaryPair.orientationSheafRestrictMap` goes from `Hₙ(N, N ∖ {y}; k)` to
`Hₙ(Y, Y ∖ {y}; k)`. The stalk of the orientation sheaf of `N` is read in local homology through
`SymplecticGeometry.orientationSheafStalkIsoOfMemInterior`, and the stalk of `h.orientationSheaf k`
through `TauCeti.IsManifoldBoundaryPair.orientationSheafStalkLocalHomologyIso`. The library's
`stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafRestrictMap_hom` identifies it through
the isomorphisms of local homology of the open embeddings `Y° → N` and `Y° → Y`. This file reads it
instead through the map of local homology of the inclusion `Y → N`: the stalk map is the inverse
of that map, an excision isomorphism.

For two Hausdorff manifolds with boundary `(B, bB)` and `(F, bF)` of the same dimension, with
`F ⊆ B` and `F ∖ bF` open in `B`, the file also names the section of the orientation sheaf of
`F` that a section of the orientation sheaf of `B` restricts to, and reads its germs at interior
points of `F` through the inclusion.

## Main definitions

* `TauCeti.IsManifoldBoundaryPair.orientationSheafRestrictSection`: the section of the orientation
  sheaf of `F` that a section of the orientation sheaf of `B` restricts to, through
  `TopCat.Sheaf.pullbackPushforwardUnit` and `orientationSheafRestrictMap`.

## Main results

In the namespace `TauCeti.IsManifoldBoundaryPair`:

* `stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafRestrictMap_hom_comp_localHomologyMap`
  says that the stalk map of `orientationSheafRestrictMap` at `y`, read in local homology and
  followed by the map `Hₙ(Y, Y ∖ {y}; k) ⟶ Hₙ(N, N ∖ {y}; k)` of the inclusion, is the reading
  of the stalk of the orientation sheaf of `N` in local homology.
* `isIso_localHomologyMap_inclusion`: that map of the inclusion is an isomorphism, a case of Tau
  Ceti's `TauCeti.isIso_localHomologyMap_singleton_of_isOpenEmbedding_comp`.
* `orientationSheafRestrictMap_germ_eq_of_singularHomologyMap`: if the germ at `y` of a section
  `s` of the orientation sheaf of `N`, read in `Hₙ(N, N ∖ {y}; k)`, is the image of a class
  `α ∈ Hₙ(Y, P; k)` with `y ∉ P`, then the stalk at `y` of the image of `s` under the restriction
  map, read in `Hₙ(Y, Y ∖ {y}; k)`, is the image of `α`.
* `orientationSheafRestrictMap_app_germ_eq_of_singularHomologyMap`: the same at every point of
  `Y°` off `P`, for the section of the orientation sheaf of `Y` that the restriction map gives.
* `localHomologyMap_orientationSheafGermLocalHomology_orientationSheafRestrictSection`: at a point
  `x` of the manifold interior of `F`, the germ of `orientationSheafRestrictSection` read in
  `H_d(F, F ∖ {x}; k)`, followed by the map of local homology of the inclusion `F → B`, is the germ
  of the section of `B` read in `H_d(B, B ∖ {x}; k)`.

The proof composes the stalk lemma above with the isomorphism of local homology of the open
embedding `Y° → Y` and the map of the inclusion, whose composite is the isomorphism of local
homology of the open embedding `Y° → N`
(`TauCeti.localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyMap_of_comp`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Appendix A.6.
-/

public section

open CategoryTheory Manifold Module Opposite SymplecticGeometry Topology TopologicalSpace

universe w

namespace TauCeti.IsManifoldBoundaryPair

variable (k : Type w) [Ring k] {X : Type w} [TopologicalSpace X] {Y B : Set X} [T2Space Y]
  {n : ℤ} {N : Set X} [T2Space N] {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [ChartedSpace H N]

/-- At a point `y` of the manifold interior `Y°` of `Y`, the map
`H_d(Y, Y ∖ {y}; k) ⟶ H_d(N, N ∖ {y}; k)` of local homology induced by the inclusion `Y → N` is an
isomorphism, by excision: `Y ∖ B` is an open neighbourhood of `y` in both. -/
theorem isIso_localHomologyMap_inclusion (h : IsManifoldBoundaryPair Y B n)
    (hYN : Y ⊆ N) (hopen : IsOpen ((↑) ⁻¹' (Y \ B) : Set N))
    (y : letI := h.chartedSpace; (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y)
    (d : ℕ) :
    IsIso (TauCeti.localHomologyMap (ModuleCat.of k k) (ContinuousMap.inclusion hYN)
      (ContinuousMap.preimage_inclusion_singleton hYN y.val).subset d) :=
  letI := h.chartedSpace
  isIso_localHomologyMap_singleton_of_isOpenEmbedding_comp _ (ContinuousMap.subtypeVal _)
    ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpenEmbedding_subtypeVal_interior Y)
    (ContinuousMap.inclusion hYN) (isOpenEmbedding_inclusion_comp_subtypeVal h hYN hopen) y _ d

/-- **The restriction map of orientation sheaves on the stalk at an interior point, through the
inclusion.** Let `y` be a point of the manifold interior `Y°` of `(Y, B)`. Read the stalk at `y` of
the inverse image of the orientation sheaf of `N` as its stalk at `y`
(`TopCat.Sheaf.stalkPullbackIso`), and the stalk at `y` of `h.orientationSheaf k` in
`H_d(Y, Y ∖ {y}; k)`, `d = n.toNat`, through `orientationSheafStalkLocalHomologyIso`. Then the
stalk map of `orientationSheafRestrictMap` at `y`, followed by the map
`H_d(Y, Y ∖ {y}; k) ⟶ H_d(N, N ∖ {y}; k)` of local homology induced by the inclusion, is
the reading of the stalk of the orientation sheaf of `N` in `H_d(N, N ∖ {y}; k)`
(`orientationSheafStalkIsoOfMemInterior`, with the change of degree from `dim E` to `d`). So the
stalk map is the inverse of the excision isomorphism given by the inclusion
(`isIso_localHomologyMap_inclusion`). -/
theorem
stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafRestrictMap_hom_comp_localHomologyMap
    (h : IsManifoldBoundaryPair Y B n) (hYN : Y ⊆ N) (hopen : IsOpen ((↑) ⁻¹' (Y \ B) : Set N))
    (hE : finrank ℝ E = n.toNat)
    (y : letI := h.chartedSpace; (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y)
    {d : ℕ} (hd : n.toNat = d) :
    letI := h.chartedSpace
    (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom (ContinuousMap.inclusion hYN))
        (SymplecticGeometry.orientationSheaf k N I) y.val).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y.val).map
        (h.orientationSheafRestrictMap k I hYN hopen hE).hom ≫
      (h.orientationSheafStalkLocalHomologyIso k hd y).hom ≫
      TauCeti.localHomologyMap (ModuleCat.of k k) (ContinuousMap.inclusion hYN)
        (ContinuousMap.preimage_inclusion_singleton hYN y.val).subset d =
    (orientationSheafStalkIsoOfMemInterior k N I
        ⟨_, inclusion_mem_interior I h hYN hopen hE y⟩).hom ≫
      eqToHom (congrArg (TauCeti.localHomology (ModuleCat.of k k)
        ({ContinuousMap.inclusion hYN y.val} : Set N)) (hE.trans hd)) := by
  let := h.chartedSpace
  have hd' := hE.trans hd
  subst hd'
  have hj := (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpenEmbedding_subtypeVal_interior Y
  have key := stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafRestrictMap_hom_assoc k I
    h hYN hopen hE y
    ((TauCeti.localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k) hj y (finrank ℝ E)).hom ≫
      TauCeti.localHomologyMap (ModuleCat.of k k) (ContinuousMap.inclusion hYN)
        (ContinuousMap.preimage_inclusion_singleton hYN y.val).subset (finrank ℝ E))
  rw [Iso.inv_hom_id_assoc] at key
  refine key.trans ?_
  congr 1
  rw [localHomologyIsoOfIsLocalHomeomorph_eq_localHomologyIsoOfIsOpenEmbedding _ _
    (isOpenEmbedding_inclusion_comp_subtypeVal h hYN hopen)]
  refine (Iso.inv_comp_eq _).2 ?_
  -- `exact`: the map of the inclusion lands at the point `ContinuousMap.inclusion hYN y`, which is
  -- the point `(inclusion ∘ val) y` of the isomorphism of `Y° → N` only by unfolding, and the
  -- `eqToHom` between the two is then the identity
  exact (localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyMap_of_comp _
    (j := ContinuousMap.subtypeVal _) hj (ContinuousMap.inclusion hYN)
    (isOpenEmbedding_inclusion_comp_subtypeVal h hYN hopen) y _ _).trans
    (Category.comp_id _).symm

/-- **The restriction map of orientation sheaves on a germ that comes from a class of `Y`.** Let
`y` be a point of the manifold interior `Y°` of `(Y, B)`, `P` a subset of `Y` that does not
contain `y`, and `α ∈ Hₙ(Y, P; k)`, `n = dim E`. Let `s` be a section of the orientation sheaf of
`N` over an open set containing `y` whose germ at `y`, read in `Hₙ(N, N ∖ {y}; k)` through
`orientationSheafStalkIsoOfMemInterior`, is the image of `α` under the inclusion
`(Y, P) ⟶ (N, N ∖ {y})`. Then the germ of `s` at `y`, sent to the stalk at `y` of the inverse
image along `Y → N` (`TopCat.Sheaf.stalkPullbackIso`), then by the stalk map of
`orientationSheafRestrictMap`, and read in `Hₙ(Y, Y ∖ {y}; k)` through
`orientationSheafStalkLocalHomologyIso`, is the image of `α` under the inclusion
`(Y, P) ⟶ (Y, Y ∖ {y})`. -/
theorem orientationSheafRestrictMap_germ_eq_of_singularHomologyMap
    (h : IsManifoldBoundaryPair Y B n) (hYN : Y ⊆ N) (hopen : IsOpen ((↑) ⁻¹' (Y \ B) : Set N))
    (hE : finrank ℝ E = n.toNat) {U : Opens N}
    (s : (SymplecticGeometry.orientationSheaf k N I).presheaf.obj (op U)) {P : Set Y}
    (α : ↑((TopPair.ofSubset (X := TopCat.of Y) P).singularHomology (ModuleCat.of k k) n.toNat))
    (y : letI := h.chartedSpace; (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y)
    (hyU : TopCat.ofHom (ContinuousMap.inclusion hYN) y.val ∈ U) (hyP : y.val ∉ P)
    (hs : ((SymplecticGeometry.orientationSheaf k N I).presheaf.germ U _ hyU ≫
        (orientationSheafStalkIsoOfMemInterior k N I
          ⟨_, inclusion_mem_interior I h hYN hopen hE y⟩).hom ≫
        eqToHom (congrArg (TauCeti.localHomology (ModuleCat.of k k)
          ({ContinuousMap.inclusion hYN y.val} : Set N)) hE)) s =
      TopPair.singularHomologyMap (TopPair.ofSubsetMap
        (TopCat.ofHom (ContinuousMap.inclusion hYN))
        (B' := ({ContinuousMap.inclusion hYN y.val} : Set N)ᶜ)
        (fun _ hz hzy ↦ hyP (Set.inclusion_injective hYN hzy ▸ hz)))
        (ModuleCat.of k k) n.toNat α) :
    letI := h.chartedSpace
    ((SymplecticGeometry.orientationSheaf k N I).presheaf.germ U _ hyU ≫
      (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom (ContinuousMap.inclusion hYN))
        (SymplecticGeometry.orientationSheaf k N I) y.val).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y.val).map
        (h.orientationSheafRestrictMap k I hYN hopen hE).hom ≫
      (h.orientationSheafStalkLocalHomologyIso k rfl y).hom) s =
      TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (𝟙 (TopCat.of Y)) (Set.subset_compl_singleton_iff.2 hyP))
        (ModuleCat.of k k) n.toNat α := by
  let := h.chartedSpace
  have := isIso_localHomologyMap_inclusion k h hYN hopen y n.toNat
  refine (ModuleCat.mono_iff_injective (TauCeti.localHomologyMap (ModuleCat.of k k)
    (ContinuousMap.inclusion hYN) (ContinuousMap.preimage_inclusion_singleton hYN y.val).subset
    n.toNat)).1 inferInstance ?_
  rw [← ConcreteCategory.comp_apply]
  simp only [Category.assoc]
  rw [
    stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafRestrictMap_hom_comp_localHomologyMap
    k I h hYN hopen hE y rfl]
  refine hs.trans ?_
  rw [TauCeti.localHomologyMap_def, ← ConcreteCategory.comp_apply,
    ← TopPair.singularHomologyMap_comp]
  refine ConcreteCategory.congr_hom
    (congrArg (TopPair.singularHomologyMap · (ModuleCat.of k k) n.toNat) ?_) α
  exact (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (Category.id_comp _)).symm

/-- **Restricting a section whose germs off `P` come from a class of `Y`.** Let `P` be a subset
of `Y`, `α ∈ Hₙ(Y, P; k)`, `n = dim E`, and `s` a section of the orientation sheaf of `N` over
`U` whose germ at every point `x ∈ U` of the manifold interior `Y°` with `x ∉ P`, read in
`Hₙ(N, N ∖ {x}; k)` through `orientationSheafStalkIsoOfMemInterior`, is the image of `α` under
the inclusion `(Y, P) ⟶ (N, N ∖ {x})`. Send `s` to a section of `h.orientationSheaf k` over the
preimage of `U` in `Y`, by the unit `TopCat.Sheaf.pullbackPushforwardUnit` of the inclusion
`Y → N` followed by `orientationSheafRestrictMap`. Then the germ of that section at every such
point `x`, read in `Hₙ(Y, Y ∖ {x}; k)` by `orientationSheafGermLocalHomology` for the charts
`h.chartedSpace`, is the image of `α` under `(Y, P) ⟶ (Y, Y ∖ {x})`. This is
`orientationSheafRestrictMap_germ_eq_of_singularHomologyMap` at every such point, written for the
restricted section. -/
theorem orientationSheafRestrictMap_app_germ_eq_of_singularHomologyMap
    (h : IsManifoldBoundaryPair Y B n) (hYN : Y ⊆ N) (hopen : IsOpen ((↑) ⁻¹' (Y \ B) : Set N))
    (hE : finrank ℝ E = n.toNat) {U : Opens N}
    (s : (SymplecticGeometry.orientationSheaf k N I).presheaf.obj (op U)) {P : Set Y}
    (α : ↑((TopPair.ofSubset (X := TopCat.of Y) P).singularHomology (ModuleCat.of k k) n.toNat))
    (hs : letI := h.chartedSpace
      ∀ (x : (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y)
        (hxU : TopCat.ofHom (ContinuousMap.inclusion hYN) x.val ∈ U) (hxP : x.val ∉ P),
        ((SymplecticGeometry.orientationSheaf k N I).presheaf.germ U _ hxU ≫
          (orientationSheafStalkIsoOfMemInterior k N I
            ⟨_, inclusion_mem_interior I h hYN hopen hE x⟩).hom ≫
          eqToHom (congrArg (TauCeti.localHomology (ModuleCat.of k k)
            ({ContinuousMap.inclusion hYN x.val} : Set N)) hE)) s =
        TopPair.singularHomologyMap (TopPair.ofSubsetMap
          (TopCat.ofHom (ContinuousMap.inclusion hYN))
          (B' := ({ContinuousMap.inclusion hYN x.val} : Set N)ᶜ)
          (fun _ hz hzx ↦ hxP (Set.inclusion_injective hYN hzx ▸ hz)))
          (ModuleCat.of k k) n.toNat α) :
    letI := h.chartedSpace
    ∀ (x : (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y)
      (hxU : x.val ∈ (Opens.map (TopCat.ofHom (ContinuousMap.inclusion hYN))).obj U)
      (hxP : x.val ∉ P),
      h.orientationSheafGermLocalHomology k rfl _ x hxU
        ((h.orientationSheafRestrictMap k I hYN hopen hE).hom.app _
          ((TopCat.Sheaf.pullbackPushforwardUnit (TopCat.ofHom (ContinuousMap.inclusion hYN))
            (SymplecticGeometry.orientationSheaf k N I)).app (op U) s)) =
        TopPair.singularHomologyMap
          (TopPair.ofSubsetMap (𝟙 (TopCat.of Y)) (Set.subset_compl_singleton_iff.2 hxP))
          (ModuleCat.of k k) n.toNat α := by
  intro x hxU hxP
  rw [orientationSheafGermLocalHomology_def]
  have hx := orientationSheafRestrictMap_germ_eq_of_singularHomologyMap k I h hYN hopen hE s α x
    hxU hxP (hs x hxU hxP)
  simp only [ConcreteCategory.comp_apply] at hx ⊢
  rw [← TopCat.Presheaf.stalkFunctor_map_germ_apply,
    ← TopCat.Sheaf.germ_stalkPullbackIso_hom_apply]
  exact hx

section RestrictSection

variable {B bB F bF : Set X} [T2Space B] [T2Space F] {d : ℤ}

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

end RestrictSection

end TauCeti.IsManifoldBoundaryPair

end
