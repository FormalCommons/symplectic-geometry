/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ManifoldBoundaryPair.Basic
public import TauCeti.Topology.ContinuousMap.Basic

/-!
# The restriction map of orientation sheaves through the inclusion, at interior points

Let `(Y, B)` be a Hausdorff manifold with boundary of dimension `n` inside a Hausdorff space `N`
charted with corners on a model of dimension `n.toNat`, with `Y ∖ B` open in `N`, and let `y` be a
point of the manifold interior `Y°` of `Y`. The stalk at `y` of
`TauCeti.IsManifoldBoundaryPair.orientationSheafRestrictMap` goes from `Hₙ(N, N ∖ {y}; k)` to
`Hₙ(Y, Y ∖ {y}; k)`, both stalks being read in local homology through
`SymplecticGeometry.orientationSheafStalkIsoOfMemInterior`. The library's
`stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafRestrictMap_hom` identifies it through
the isomorphisms of local homology of the open embeddings `Y° → N` and `Y° → Y`. This file reads it
instead through the map of local homology of the inclusion `Y → N`: the stalk map is the inverse
of that map, an excision isomorphism.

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
`H_d(Y, Y ∖ {y}; k)` (`orientationSheafStalkIsoOfMemInterior`, with the change of degree from
`dim (ULift ℝⁿ)` to `d`). Then the stalk map of `orientationSheafRestrictMap` at `y`, followed by
the map `H_d(Y, Y ∖ {y}; k) ⟶ H_d(N, N ∖ {y}; k)` of local homology induced by the inclusion, is
the reading of the stalk of the orientation sheaf of `N` in `H_d(N, N ∖ {y}; k)`
(`orientationSheafStalkIsoOfMemInterior`, with the change of degree from `dim E` to `d`). So the
stalk map is the inverse of the excision isomorphism given by the inclusion
(`isIso_localHomologyMap_inclusion`). -/
theorem
stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafRestrictMap_hom_comp_localHomologyMap
    (h : IsManifoldBoundaryPair Y B n) (hYN : Y ⊆ N) (hopen : IsOpen ((↑) ⁻¹' (Y \ B) : Set N))
    (hE : finrank ℝ E = n.toNat)
    (y : letI := h.chartedSpace; (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y)
    {d : ℕ} (hd : finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin n.toNat))) = d)
    (hd' : finrank ℝ E = d) :
    letI := h.chartedSpace
    (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom (ContinuousMap.inclusion hYN))
        (SymplecticGeometry.orientationSheaf k N I) y.val).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y.val).map
        (h.orientationSheafRestrictMap k I hYN hopen hE).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y.val).map
        (eqToHom (h.orientationSheaf_def k)).hom ≫
      (orientationSheafStalkIsoOfMemInterior k Y (modelWithCornersHalfSpaceOrSelf.{w} n.toNat)
        y).hom ≫
      eqToHom (congrArg (TauCeti.localHomology (ModuleCat.of k k) ({y.val} : Set Y)) hd) ≫
      TauCeti.localHomologyMap (ModuleCat.of k k) (ContinuousMap.inclusion hYN)
        (ContinuousMap.preimage_inclusion_singleton hYN y.val).subset d =
    (orientationSheafStalkIsoOfMemInterior k N I
        ⟨_, inclusion_mem_interior I h hYN hopen hE y⟩).hom ≫
      eqToHom (congrArg (TauCeti.localHomology (ModuleCat.of k k)
        ({ContinuousMap.inclusion hYN y.val} : Set N)) hd') := by
  let := h.chartedSpace
  subst hd'
  have hj := (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpenEmbedding_subtypeVal_interior Y
  have key := stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafRestrictMap_hom_assoc k I
    h hYN hopen hE y
    ((TauCeti.localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k) hj y (finrank ℝ E)).hom ≫
      TauCeti.localHomologyMap (ModuleCat.of k k) (ContinuousMap.inclusion hYN)
        (ContinuousMap.preimage_inclusion_singleton hYN y.val).subset (finrank ℝ E))
  rw [← eqToHom_naturality_assoc (fun d ↦ (TauCeti.localHomologyIsoOfIsOpenEmbedding
    (ModuleCat.of k k) hj y d).hom) hd, Iso.inv_hom_id_assoc] at key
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
`orientationSheafStalkIsoOfMemInterior` for the charts `h.chartedSpace`, is the image of `α`
under the inclusion `(Y, P) ⟶ (Y, Y ∖ {y})`. -/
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
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y.val).map
        (eqToHom (h.orientationSheaf_def k)).hom ≫
      (orientationSheafStalkIsoOfMemInterior k Y (modelWithCornersHalfSpaceOrSelf.{w} n.toNat)
        y).hom ≫
      eqToHom (congrArg (TauCeti.localHomology (ModuleCat.of k k) ({y.val} : Set Y))
        finrank_ulift_euclideanSpace_fin)) s =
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
    k I h hYN hopen hE y finrank_ulift_euclideanSpace_fin hE]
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
point `x`, read in `Hₙ(Y, Y ∖ {x}; k)` through `orientationSheafStalkIsoOfMemInterior` for the
charts `h.chartedSpace`, is the image of `α` under `(Y, P) ⟶ (Y, Y ∖ {x})`. This is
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
      ((h.orientationSheaf k).presheaf.germ _ x.val hxU ≫
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) x.val).map
          (eqToHom (h.orientationSheaf_def k)).hom ≫
        (orientationSheafStalkIsoOfMemInterior k Y (modelWithCornersHalfSpaceOrSelf.{w} n.toNat)
          x).hom ≫
        eqToHom (congrArg (TauCeti.localHomology (ModuleCat.of k k) ({x.val} : Set Y))
          finrank_ulift_euclideanSpace_fin))
        ((h.orientationSheafRestrictMap k I hYN hopen hE).hom.app _
          ((TopCat.Sheaf.pullbackPushforwardUnit (TopCat.ofHom (ContinuousMap.inclusion hYN))
            (SymplecticGeometry.orientationSheaf k N I)).app (op U) s)) =
        TopPair.singularHomologyMap
          (TopPair.ofSubsetMap (𝟙 (TopCat.of Y)) (Set.subset_compl_singleton_iff.2 hxP))
          (ModuleCat.of k k) n.toNat α := by
  intro x hxU hxP
  have hx := orientationSheafRestrictMap_germ_eq_of_singularHomologyMap k I h hYN hopen hE s α x
    hxU hxP (hs x hxU hxP)
  simp only [ConcreteCategory.comp_apply] at hx ⊢
  rw [← TopCat.Presheaf.stalkFunctor_map_germ_apply,
    ← TopCat.Sheaf.germ_stalkPullbackIso_hom_apply]
  exact hx

end TauCeti.IsManifoldBoundaryPair

end
