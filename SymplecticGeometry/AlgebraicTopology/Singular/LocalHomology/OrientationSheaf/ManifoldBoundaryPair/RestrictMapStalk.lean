/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ManifoldBoundaryPair.InteriorStalk
import SymplecticGeometry.Topology.Sheaves.Pullback.Comp

/-!
# The restriction map of orientation sheaves on stalks at interior points

Let `(Y, B)` be a Hausdorff manifold with boundary of dimension `n` inside a Hausdorff space `N`
charted with corners on a model `I` whose vector space `E` has dimension `n.toNat`, with `Y ⊆ N`
and `Y ∖ B` open in `N`, and let `Y°` be the points of `Y` outside `B`, the manifold interior of
`h.chartedSpace`. This file computes the stalk maps at the points of `Y°` of
`TauCeti.IsManifoldBoundaryPair.orientationSheafRestrictMap`, with the stalk of
`h.orientationSheaf k` read in local homology through
`TauCeti.IsManifoldBoundaryPair.orientationSheafStalkLocalHomologyIso`, and deduces the form of
the restriction map on `Y°` as a morphism of sheaves.

## Main results

In the namespace `TauCeti.IsManifoldBoundaryPair`:

* `stalkFunctor_map_orientationSheafRestrictMap_comp_orientationSheafStalkLocalHomologyIso_hom`:
  at a point `y` of `Y°`, the stalk map of the restriction map, read in `H_m(Y, Y ∖ {y}; k)`, is
  the stalk map of `orientationSheafRestrictInteriorIso` read in `Hₙ(Y°, Y° ∖ {y}; k)`, followed
  by the isomorphism of local homology of the open embedding `Y° → Y`.
* `stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafRestrictMap_hom`: with both stalks
  read in local homology and carried to `Hₙ(Y°, Y° ∖ {y}; k)` along the open embeddings `Y° → N`
  and `Y° → Y`, the stalk map of the restriction map is the identity, so that it is the excision
  isomorphism `Hₙ(N, N ∖ {y}) ≅ Hₙ(Y, Y ∖ {y})`. The point `y` lies in the manifold interior of
  `N` by `TauCeti.IsManifoldBoundaryPair.inclusion_mem_interior`.
* `pullback_map_orientationSheafRestrictMap_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph`:
  the restriction map on `Y°` as a morphism of sheaves: its inverse image along the inclusion
  `j : Y° → Y`, followed by `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph`
  along `j`, is `TopCat.Sheaf.pullbackCompIsoOfEq` followed by
  `orientationSheafPullbackIsoOfIsLocalHomeomorph` along the open embedding `Y° → N`, up to the
  equality of the orientation sheaves of `Y°` for two charted structures. It is proved on stalks,
  from the previous result.
* `pullback_map_orientationSheafRestrictMap_comp_pullbackIsoOfIsLocalHomeomorph_of_notMem`: the
  same for any local homeomorphism `g : Z → Y` from a boundaryless manifold `Z` of dimension `n`
  whose image misses `B`: the inverse image along `g` of the restriction map, followed by the
  comparison along `g`, is the comparison along the local homeomorphism `Z → Y → N`. The proof
  factors `g` through `Y°`, applies the previous result, and composes the comparisons by
  `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph_comp_of_eq`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Appendix A.6.
-/

public section

open CategoryTheory Manifold Module SymplecticGeometry Topology

universe w

namespace TauCeti.IsManifoldBoundaryPair

variable (k : Type w) [Ring k] {X : Type w} [TopologicalSpace X] {Y B : Set X} [T2Space Y]
  {n : ℤ} {N : Set X} [T2Space N] {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [ChartedSpace H N]

/-- The stalk map of `orientationSheafRestrictMap` at a point `y` of the manifold interior `Y°`,
read in `H_m(Y, Y ∖ {y}; k)` through `orientationSheafStalkLocalHomologyIso`, for
`hm : n.toNat = m`. Through `TopologicalSpace.Opens.sheafRestrictStalkIso`, it is the stalk map at
`y` of `orientationSheafRestrictInteriorIso`, read in `Hₙ(Y°, Y° ∖ {y}; k)` through
`orientationKSheafStalkIso`, followed by the isomorphism of local homology induced by the open
embedding `Y° → Y` and by the identification of the degree `dim (ULift ℝⁿ)` with `m`. -/
theorem stalkFunctor_map_orientationSheafRestrictMap_comp_orientationSheafStalkLocalHomologyIso_hom
    (h : IsManifoldBoundaryPair Y B n) (hYN : Y ⊆ N) (hopen : IsOpen ((↑) ⁻¹' (Y \ B) : Set N))
    (hE : finrank ℝ E = n.toNat) {m : ℕ} (hm : n.toNat = m)
    (y : letI := h.chartedSpace; (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y) :
    letI := h.chartedSpace
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y.val).map
        (h.orientationSheafRestrictMap k I hYN hopen hE).hom ≫
      (h.orientationSheafStalkLocalHomologyIso k hm y).hom =
      (TopologicalSpace.Opens.sheafRestrictStalkIso (X := TopCat.of Y)
        ⟨_, (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpen_interior_of_finiteDimensional Y⟩
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.inclusion hYN))).obj
            (SymplecticGeometry.orientationSheaf k N I)) y).inv ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map
        (orientationSheafRestrictInteriorIso k I h hYN hopen hE).hom.hom ≫
      (orientationKSheafStalkIso k _ y).hom ≫
      (TauCeti.localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
        ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpenEmbedding_subtypeVal_interior Y) y
        _).hom ≫
      eqToHom (congrArg (TauCeti.localHomology (ModuleCat.of k k) ({y.val} : Set Y))
        (Module.finrank_ulift_euclideanSpace_fin.trans hm)) := by
  let := h.chartedSpace
  have hs := (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpen_interior_of_finiteDimensional Y
  have hpush := stalkFunctor_map_pushforward_map_comp_orientationSheafInteriorStalkIso_hom_assoc k
    Y (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) y
    (orientationSheafRestrictInteriorIso k I h hYN hopen hE).hom
    ((TauCeti.localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
      ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpenEmbedding_subtypeVal_interior Y) y
      _).hom ≫
      eqToHom (congrArg (TauCeti.localHomology (ModuleCat.of k k) ({y.val} : Set Y))
        (Module.finrank_ulift_euclideanSpace_fin.trans hm)))
  rw [orientationSheafStalkLocalHomologyIso_hom_def, orientationSheafRestrictMap_def,
    Adjunction.homEquiv_unit, ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, Functor.map_comp,
    TopCat.Sheaf.stalkFunctor_map_eqToHom_hom, TopCat.Sheaf.stalkFunctor_map_eqToHom_hom]
  rw [TopCat.Sheaf.stalkFunctor_map_eqToHom_hom] at hpush
  simp only [Category.assoc, eqToHom_trans_assoc]
  refine (whisker_eq _ ((whisker_eq _ ?_).trans hpush)).trans ?_
  · rw [orientationSheafStalkIsoOfMemInterior_hom, TauCeti.localHomologyIsoOfIsOpenEmbedding_hom]
    -- `rfl`: Tau Ceti writes the inclusion `Y° → Y` as the structure `⟨Subtype.val, _⟩`, which is
    -- `ContinuousMap.subtypeVal` by unfolding, and the `eqToHom`s have the same types
    rfl
  · refine Eq.trans ?_
      (hs.stalkFunctor_map_unit_comp_stalkPushforward_comp_sheafRestrictStalkIso_hom_assoc
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.inclusion hYN))).obj
          (SymplecticGeometry.orientationSheaf k N I)) y _)
    refine whisker_eq _ (Eq.trans ?_ (whisker_eq _ (Iso.hom_inv_id_assoc _ _)).symm)
    -- `rfl`: the two sides differ only in how the stalk of the restriction is written, as `.obj`
    -- of a sheaf of the slice site or as `.presheaf`
    rfl

/-- `stalkFunctor_map_orientationSheafRestrictMap_comp_orientationSheafStalkLocalHomologyIso_hom`
composed on the right with a morphism `ψ`. -/
-- Written out, not generated by `@[reassoc]`: an object at which two of the composites meet is
-- spelled differently on the two sides of the junction, and the spellings agree only by
-- unfolding, so the generated form keeps a nested composite `(_ ≫ _) ≫ _`.
theorem
stalkFunctor_map_orientationSheafRestrictMap_comp_orientationSheafStalkLocalHomologyIso_hom_assoc
    (h : IsManifoldBoundaryPair Y B n) (hYN : Y ⊆ N) (hopen : IsOpen ((↑) ⁻¹' (Y \ B) : Set N))
    (hE : finrank ℝ E = n.toNat) {m : ℕ} (hm : n.toNat = m)
    (y : letI := h.chartedSpace; (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y)
    {Z : ModuleCat.{w} k}
    (ψ : TauCeti.localHomology (ModuleCat.of k k) ({y.val} : Set Y) m ⟶ Z) :
    letI := h.chartedSpace
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y.val).map
        (h.orientationSheafRestrictMap k I hYN hopen hE).hom ≫
      (h.orientationSheafStalkLocalHomologyIso k hm y).hom ≫ ψ =
      (TopologicalSpace.Opens.sheafRestrictStalkIso (X := TopCat.of Y)
        ⟨_, (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpen_interior_of_finiteDimensional Y⟩
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.inclusion hYN))).obj
            (SymplecticGeometry.orientationSheaf k N I)) y).inv ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map
        (orientationSheafRestrictInteriorIso k I h hYN hopen hE).hom.hom ≫
      (orientationKSheafStalkIso k _ y).hom ≫
      (TauCeti.localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
        ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpenEmbedding_subtypeVal_interior Y) y
        _).hom ≫
      eqToHom (congrArg (TauCeti.localHomology (ModuleCat.of k k) ({y.val} : Set Y))
        (Module.finrank_ulift_euclideanSpace_fin.trans hm)) ≫ ψ :=
  ((reassoc_of%
    stalkFunctor_map_orientationSheafRestrictMap_comp_orientationSheafStalkLocalHomologyIso_hom
      k I h hYN hopen hE hm y) ψ).trans
    (whisker_eq _ ((Category.assoc _ _ _).trans
      (whisker_eq _ ((Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _))))))

/-- **The restriction map of orientation sheaves on the stalk at an interior point, in local
homology.** Let `y` be a point of the manifold interior `Y°` of `(Y, B)`, the points of `Y` outside
`B`. Read the stalk at `y` of the inverse image of the orientation sheaf of `N` as its stalk at
`y`, in `Hₙ(N, N ∖ {y}; k)` with `n = dim E` (`TopCat.Sheaf.stalkPullbackIso`,
`orientationSheafStalkIsoOfMemInterior`), and the stalk at `y` of `h.orientationSheaf k` in
`Hₙ(Y, Y ∖ {y}; k)` (`orientationSheafStalkLocalHomologyIso`, in the degree `dim E`), and both in
`Hₙ(Y°, Y° ∖ {y}; k)`, through the isomorphisms of local homology induced by the open embeddings
`Y° → N` and `Y° → Y`. Then the stalk map of `orientationSheafRestrictMap` at `y` is the identity:
on stalks at interior points, the restriction map is the excision isomorphism
`Hₙ(N, N ∖ {y}) ≅ Hₙ(Y, Y ∖ {y})`. -/
theorem stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafRestrictMap_hom
    (h : IsManifoldBoundaryPair Y B n) (hYN : Y ⊆ N) (hopen : IsOpen ((↑) ⁻¹' (Y \ B) : Set N))
    (hE : finrank ℝ E = n.toNat)
    (y : letI := h.chartedSpace; (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y) :
    letI := h.chartedSpace
    (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom (ContinuousMap.inclusion hYN))
        (SymplecticGeometry.orientationSheaf k N I) y.val).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y.val).map
        (h.orientationSheafRestrictMap k I hYN hopen hE).hom ≫
      (h.orientationSheafStalkLocalHomologyIso k hE.symm y).hom ≫
      (TauCeti.localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
        ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpenEmbedding_subtypeVal_interior Y) y
        (finrank ℝ E)).inv =
    (orientationSheafStalkIsoOfMemInterior k N I
        ⟨_, inclusion_mem_interior I h hYN hopen hE y⟩).hom ≫
      (TauCeti.localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k)
        (isOpenEmbedding_inclusion_comp_subtypeVal h hYN hopen).isLocalHomeomorph y
        (finrank ℝ E)).inv := by
  let := h.chartedSpace
  have hf := (isOpenEmbedding_inclusion_comp_subtypeVal h hYN hopen).isLocalHomeomorph
  have hfr : finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin n.toNat))) = finrank ℝ E :=
    Module.finrank_ulift_euclideanSpace_fin_eq hE
  -- `Y°` charted on `E`, as in `orientationSheafRestrictInteriorIso`
  let := h.interiorChartedSpace hE
  have hyE : y ∈ 𝓘(ℝ, E).interior ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y) :=
    Set.eq_univ_iff_forall.1 ModelWithCorners.interior_eq_univ y
  have hyU : y ∈ 𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat))).interior
      ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y) :=
    Set.eq_univ_iff_forall.1 ModelWithCorners.interior_eq_univ y
  have hint : 𝓘(ℝ, E).interior ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y) =
      𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat))).interior
        ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y) := by
    simp only [ModelWithCorners.interior_eq_univ]
  -- the local homology isomorphism of `Y° → Y` cancels
  have hcancel : ∀ {Z : ModuleCat.{w} k} (g : Z ⟶ _),
      g ≫ (orientationKSheafStalkIso k _ y).hom ≫
        (TauCeti.localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
          ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpenEmbedding_subtypeVal_interior Y) y
          (finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin n.toNat))))).hom ≫
        eqToHom (congrArg (TauCeti.localHomology (ModuleCat.of k k) ({y.val} : Set Y))
          (Module.finrank_ulift_euclideanSpace_fin.trans hE.symm)) ≫
        (TauCeti.localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
          ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpenEmbedding_subtypeVal_interior Y) y
          (finrank ℝ E)).inv =
      g ≫ (orientationKSheafStalkIso k _ y).hom ≫
        eqToHom (congrArg (TauCeti.localHomology (ModuleCat.of k k) ({y} : Set _)) hfr) := by
    intros
    rw [← eqToHom_naturality (fun d ↦ (TauCeti.localHomologyIsoOfIsOpenEmbedding
      (ModuleCat.of k k)
      ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpenEmbedding_subtypeVal_interior Y) y
      d).inv) hfr, Iso.hom_inv_id_assoc]
  -- the last two steps of `orientationSheafRestrictInteriorIso`, on stalks: the stalk isomorphism
  -- of `Y°` charted on `E`
  have hchart : (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map
        (eqToHom (SymplecticGeometry.orientationSheaf_eq_of_finrank_eq_of_interior_eq k 𝓘(ℝ, E)
          𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))
          (M := (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y) hfr.symm hint)).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map
        (orientationSheafIsoOfBoundarylessManifold k
          ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y)
          𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))).hom.hom ≫
      (orientationKSheafStalkIso k _ y).hom ≫
      eqToHom (congrArg (TauCeti.localHomology (ModuleCat.of k k) ({y} : Set _)) hfr) =
      (orientationSheafStalkIsoOfMemInterior k _ 𝓘(ℝ, E) ⟨y, hyE⟩).hom := by
    have := eqToHom_comp_orientationSheafStalkIsoOfMemInterior_hom_of_finrank_eq k 𝓘(ℝ, E)
      𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat))) hfr.symm hint y hyE hyU
    rw [orientationSheafStalkIsoOfMemInterior_eq_orientationSheafStalkLocalHomologyIso] at this
    rw [TopCat.Sheaf.stalkFunctor_map_eqToHom_hom]
    -- `rfl`: `orientationSheafStalkLocalHomologyIso` is the stalk map of
    -- `orientationSheafIsoOfBoundarylessManifold` followed by `orientationKSheafStalkIso`
    calc _ = (eqToHom _ ≫ (SymplecticGeometry.orientationSheafStalkLocalHomologyIso k _
          𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat))) y).hom) ≫
          eqToHom (congrArg (TauCeti.localHomology (ModuleCat.of k k) ({y} : Set _)) hfr) := by
          rw [SymplecticGeometry.orientationSheafStalkLocalHomologyIso_def]
          rfl
      _ = _ := by rw [this]; simp
  have hpull :=
    TopologicalSpace.Opens.stalkPullbackIso_hom_comp_sheafRestrictStalkIso_inv_comp_stalkFunctor_map
      (ContinuousMap.inclusion hYN)
      ⟨_, (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpen_interior_of_finiteDimensional Y⟩
      (SymplecticGeometry.orientationSheaf k N I) y
  have hcorners := (Iso.eq_comp_inv (TauCeti.localHomologyIsoOfIsLocalHomeomorph
    (ModuleCat.of k k) hf y (finrank ℝ E))).2 (((Category.assoc _ _ _).trans
      (whisker_eq _ (Category.assoc _ _ _))).trans
    (orientationSheafPullbackIsoOfIsLocalHomeomorph_stalk_orientationSheafStalkIsoOfMemInterior
      k 𝓘(ℝ, E) I _ hf ⟨y, hyE⟩))
  -- the composites below are combined with `Eq.trans` and whiskering rather than `rw`: their
  -- objects are written in several ways that agree only by unfolding (`h.orientationSheaf k`, the
  -- open sets of `TopCat.of Y`, the points of `N`), so that `rw` sees ill-typed terms
  have hstalk :=
   stalkFunctor_map_orientationSheafRestrictMap_comp_orientationSheafStalkLocalHomologyIso_hom_assoc
      k I h hYN hopen hE hE.symm y
      (TauCeti.localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
        ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpenEmbedding_subtypeVal_interior Y) y
        (finrank ℝ E)).inv
  refine (whisker_eq _ hstalk).trans ?_
  refine (whisker_eq _ (whisker_eq _ (hcancel _))).trans ?_
  refine Eq.trans ?_ hcorners
  refine Eq.trans ?_ (whisker_eq _ (whisker_eq _ hchart))
  refine Eq.trans ?_ (eq_whisker hpull _)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine whisker_eq _ ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine whisker_eq _ ?_
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
    orientationSheafRestrictInteriorIso_def]
  -- `rfl`: the stalk map of that composite unfolds to the composite of the stalk maps
  rfl

/-- `stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafRestrictMap_hom`
composed on the right with a morphism `ψ`. -/
-- Written out, not generated by `@[reassoc]`: an object at which two of the composites meet is
-- spelled differently on the two sides of the junction, and the spellings agree only by
-- unfolding, so the generated form keeps a nested composite `(_ ≫ _) ≫ _`.
theorem stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafRestrictMap_hom_assoc
    (h : IsManifoldBoundaryPair Y B n) (hYN : Y ⊆ N) (hopen : IsOpen ((↑) ⁻¹' (Y \ B) : Set N))
    (hE : finrank ℝ E = n.toNat)
    (y : letI := h.chartedSpace; (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y)
    {Z : ModuleCat.{w} k}
    (ψ : TauCeti.localHomology (ModuleCat.of k k) ({y} : Set _) (finrank ℝ E) ⟶ Z) :
    letI := h.chartedSpace
    (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom (ContinuousMap.inclusion hYN))
        (SymplecticGeometry.orientationSheaf k N I) y.val).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y.val).map
        (h.orientationSheafRestrictMap k I hYN hopen hE).hom ≫
      (h.orientationSheafStalkLocalHomologyIso k hE.symm y).hom ≫
      (TauCeti.localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
        ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpenEmbedding_subtypeVal_interior Y) y
        (finrank ℝ E)).inv ≫ ψ =
    (orientationSheafStalkIsoOfMemInterior k N I
        ⟨_, inclusion_mem_interior I h hYN hopen hE y⟩).hom ≫
      (TauCeti.localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k)
        (isOpenEmbedding_inclusion_comp_subtypeVal h hYN hopen).isLocalHomeomorph y
        (finrank ℝ E)).inv ≫ ψ :=
  ((reassoc_of% stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafRestrictMap_hom
    k I h hYN hopen hE y) ψ).trans (Category.assoc _ _ _)

/-- **On the manifold interior, the restriction map of orientation sheaves is the comparison along
an open embedding.** Let `j : Y° → Y` be the inclusion of the manifold interior `Y°` of `(Y, B)`,
the points of `Y` outside `B`. Chart `Y°` on `ULift ℝⁿ` by the charts of `h.chartedSpace`, as the
interior of `Y` (`ModelWithCorners.instChartedSpaceInterior`), and, for the open embedding
`incl ∘ j : Y° → N`, on `E` by `h.interiorChartedSpace hE`. Then the inverse image along
`j` of `orientationSheafRestrictMap`, read in the library's orientation sheaf of `Y` through
`orientationSheaf_def`, followed by the comparison
`orientationSheafPullbackIsoOfIsLocalHomeomorph` along `j`, is the identification
`j^* incl^* ≅ (incl ∘ j)^*` of `TopCat.Sheaf.pullbackCompIsoOfEq`, followed by the comparison
`orientationSheafPullbackIsoOfIsLocalHomeomorph` along the open embedding `incl ∘ j : Y° → N` and
by the equality of the orientation sheaves of `Y°` for its two charted structures. -/
@[reassoc]
theorem pullback_map_orientationSheafRestrictMap_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph
    (h : IsManifoldBoundaryPair Y B n) (hYN : Y ⊆ N) (hopen : IsOpen ((↑) ⁻¹' (Y \ B) : Set N))
    (hE : finrank ℝ E = n.toNat) :
    letI := h.chartedSpace
    letI := h.interiorChartedSpace hE
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal
        ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y)))).map
        (h.orientationSheafRestrictMap k I hYN hopen hE ≫ eqToHom (h.orientationSheaf_def k)) ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k
        𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))
        (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) (ContinuousMap.subtypeVal _)
        ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpenEmbedding_subtypeVal_interior
          Y).isLocalHomeomorph).hom =
    (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
        (f := TopCat.ofHom (ContinuousMap.subtypeVal _))
        (g := TopCat.ofHom (ContinuousMap.inclusion hYN))
        (h := TopCat.ofHom ((ContinuousMap.inclusion hYN).comp (ContinuousMap.subtypeVal _)))
        rfl).hom.app
        (SymplecticGeometry.orientationSheaf k N I) ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k 𝓘(ℝ, E) I _
        (isOpenEmbedding_inclusion_comp_subtypeVal h hYN hopen).isLocalHomeomorph).hom ≫
      eqToHom (SymplecticGeometry.orientationSheaf_eq_of_finrank_eq_of_interior_eq k 𝓘(ℝ, E)
        𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))
        (Module.finrank_ulift_euclideanSpace_fin_eq hE).symm
        ModelWithCorners.interior_eq_interior_of_boundaryless) := by
  let := h.chartedSpace
  have hfr : finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin n.toNat))) = finrank ℝ E :=
    Module.finrank_ulift_euclideanSpace_fin_eq hE
  let := h.interiorChartedSpace hE
  have hj' := (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpenEmbedding_subtypeVal_interior Y
  have hf := (isOpenEmbedding_inclusion_comp_subtypeVal h hYN hopen).isLocalHomeomorph
  refine SymplecticGeometry.orientationSheaf_hom_ext k _
    𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat))) fun x ↦ ?_
  have hxE : x.val ∈ 𝓘(ℝ, E).interior ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y) :=
    Set.eq_univ_iff_forall.1 ModelWithCorners.interior_eq_univ x.val
  refine (cancel_epi
    (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom (ContinuousMap.subtypeVal _)) _ x.val).hom).1 ?_
  refine (cancel_epi (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom (ContinuousMap.inclusion hYN))
    (SymplecticGeometry.orientationSheaf k N I) _).hom).1 ?_
  refine (cancel_mono ((orientationSheafStalkIsoOfMemInterior k _ _ x).hom ≫
    eqToHom (congrArg (TauCeti.localHomology (ModuleCat.of k k) ({x.val} : Set _)) hfr))).1 ?_
  simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, Category.assoc]
  rw [← TopCat.Sheaf.stalkPullbackIso_hom_naturality_assoc,
    ← TopCat.Sheaf.stalkPullbackIso_hom_naturality_assoc]
  -- the comparison along `Y° → Y`, on stalks
  have hcj :=
    orientationSheafPullbackIsoOfIsLocalHomeomorph_stalk_orientationSheafStalkIsoOfMemInterior k
      𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))
      (modelWithCornersHalfSpaceOrSelf.{w} n.toNat)
      (ContinuousMap.subtypeVal _) hj'.isLocalHomeomorph x
  rw [← Category.assoc, ← Category.assoc] at hcj
  replace hcj := (Iso.eq_comp_inv _).2 hcj
  simp only [Category.assoc] at hcj
  have hprev := stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafRestrictMap_hom k I h hYN
    hopen hE x.val
  rw [orientationSheafStalkLocalHomologyIso_hom_def] at hprev
  simp only [Category.assoc] at hprev
  rw [← eqToHom_naturality (fun d ↦ (TauCeti.localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
    hj' x.val d).inv) hfr] at hprev
  rw [← TauCeti.localHomologyIsoOfIsLocalHomeomorph_eq_localHomologyIsoOfIsOpenEmbedding _
    hj'.isLocalHomeomorph hj'] at hprev
  rw [reassoc_of% hcj]
  refine Eq.trans (whisker_eq _ (whisker_eq _ (whisker_eq _ (Category.assoc _ _ _))))
    (hprev.trans ?_)
  -- the identification `j^* incl^* ≅ (incl ∘ j)^*`, on stalks
  have hcomp :=
    TopCat.Sheaf.stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_inv_app_of_comp_eq
      (TopCat.ofHom (ContinuousMap.subtypeVal _)) (TopCat.ofHom (ContinuousMap.inclusion hYN))
      (h := TopCat.ofHom ((ContinuousMap.inclusion hYN).comp (ContinuousMap.subtypeVal _))) rfl
      (SymplecticGeometry.orientationSheaf k N I) x.val
  rw [eqToHom_refl, Category.id_comp] at hcomp
  rw [← reassoc_of% hcomp, ← Functor.map_comp_assoc, ← ObjectProperty.FullSubcategory.comp_hom,
    Iso.inv_hom_id_app, ObjectProperty.FullSubcategory.id_hom, CategoryTheory.Functor.map_id,
    Category.id_comp]
  -- the change of charts on `Y°`, on stalks
  have hch := eqToHom_comp_orientationSheafStalkIsoOfMemInterior_hom_of_finrank_eq k 𝓘(ℝ, E)
    𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat))) hfr.symm
    ModelWithCorners.interior_eq_interior_of_boundaryless x.val hxE x.property
  rw [TopCat.Sheaf.stalkFunctor_map_eqToHom_hom, reassoc_of% hch, eqToHom_trans, eqToHom_refl,
    Category.comp_id]
  -- the comparison along `Y° → N`, on stalks
  have hcf :=
    orientationSheafPullbackIsoOfIsLocalHomeomorph_stalk_orientationSheafStalkIsoOfMemInterior k
      𝓘(ℝ, E) I _ hf ⟨x.val, hxE⟩
  rw [← Category.assoc, ← Category.assoc] at hcf
  -- `exact`: `hcf` names the point of `N` as the image of `⟨x, hxE⟩` under
  -- `IsLocalHomeomorph.restrictModelWithCornersInterior`, the goal as `⟨inclusion hYN x, _⟩`;
  -- these agree by definition
  exact ((Iso.eq_comp_inv _).2 hcf).symm.trans (Category.assoc _ _ _)

/-- **The restriction map of orientation sheaves pulled back along a local homeomorphism into the
manifold interior.** Let `Z` be a Hausdorff space charted on `E` and on `ULift ℝⁿ`, both without
boundary, and let `g : Z → Y` be a local homeomorphism whose image misses `B`. Then the inverse
image along `g` of `orientationSheafRestrictMap`, read in the library's orientation sheaf of `Y`
through `orientationSheaf_def`, followed by the comparison
`orientationSheafPullbackIsoOfIsLocalHomeomorph` along `g`, is the identification
`g^* incl^* ≅ f^*` of `TopCat.Sheaf.pullbackCompIsoOfEq` for a map `f : Z → N` equal to
`incl ∘ g`, followed by the comparison along `f` and by the equality of the orientation sheaves of
`Z` for its two charted structures. -/
@[reassoc]
theorem pullback_map_orientationSheafRestrictMap_comp_pullbackIsoOfIsLocalHomeomorph_of_notMem
    (h : IsManifoldBoundaryPair Y B n) (hYN : Y ⊆ N) (hopen : IsOpen ((↑) ⁻¹' (Y \ B) : Set N))
    (hE : finrank ℝ E = n.toNat) {Z : Type w} [TopologicalSpace Z] [T2Space Z]
    [ChartedSpace E Z] [ChartedSpace (ULift.{w} (EuclideanSpace ℝ (Fin n.toNat))) Z]
    (g : C(Z, Y)) (hg : IsLocalHomeomorph g) (hgB : ∀ z, (g z : X) ∉ B) (f : C(Z, N))
    (hf : IsLocalHomeomorph f) (e : (ContinuousMap.inclusion hYN).comp g = f) :
    letI := h.chartedSpace
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom g)).map
        (h.orientationSheafRestrictMap k I hYN hopen hE ≫ eqToHom (h.orientationSheaf_def k)) ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k
        𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))
        (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) g hg).hom =
    (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom g)
        (g := TopCat.ofHom (ContinuousMap.inclusion hYN)) (h := TopCat.ofHom f)
        (by rw [← e]; rfl)).hom.app (SymplecticGeometry.orientationSheaf k N I) ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k 𝓘(ℝ, E) I f hf).hom ≫
      eqToHom (SymplecticGeometry.orientationSheaf_eq_of_finrank_eq_of_interior_eq k 𝓘(ℝ, E)
        𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))
        (Module.finrank_ulift_euclideanSpace_fin_eq hE).symm
        ModelWithCorners.interior_eq_interior_of_boundaryless) := by
  let := h.chartedSpace
  have hfr : finrank ℝ E = finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin n.toNat))) :=
    (Module.finrank_ulift_euclideanSpace_fin_eq hE).symm
  have hj := (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpenEmbedding_subtypeVal_interior Y
  have hij := (isOpenEmbedding_inclusion_comp_subtypeVal h hYN hopen).isLocalHomeomorph
  -- `g` factors through the manifold interior `Y°`
  have hgY (z : Z) : g z ∈ (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y := by
    rw [h.interior_chartedSpace]
    exact hgB z
  let g' : C(Z, (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y) :=
    ⟨fun z ↦ ⟨g z, hgY z⟩, g.continuous.subtype_mk hgY⟩
  have hg' : IsLocalHomeomorph g' :=
    IsLocalHomeomorph.of_comp (g := Subtype.val) hg hj.isLocalHomeomorph g'.continuous
  have e₁ : TopCat.ofHom g' ≫ TopCat.ofHom (ContinuousMap.subtypeVal _) = TopCat.ofHom g :=
    rfl
  -- the comparison along `g` through the one along `Y° → Y`
  have hc₁ := orientationSheafPullbackIsoOfIsLocalHomeomorph_comp_of_eq k
    𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))
    𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))
    (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) g' (ContinuousMap.subtypeVal _) g hg'
    hj.isLocalHomeomorph hg rfl
  -- the comparison along `f` through the one along `Y° → N`, with `Y°` charted on `E`
  let := h.interiorChartedSpace hE
  have hc₂ := orientationSheafPullbackIsoOfIsLocalHomeomorph_comp_of_eq k 𝓘(ℝ, E) 𝓘(ℝ, E) I g'
    ((ContinuousMap.inclusion hYN).comp (ContinuousMap.subtypeVal _)) f hg' hij hf e
  -- the change of charts on `Y°` and on `Z`
  have hch :=
    pullback_map_eqToHom_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_of_finrank_eq
    k 𝓘(ℝ, E) 𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat))) 𝓘(ℝ, E)
    𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat))) hfr
    ModelWithCorners.interior_eq_interior_of_boundaryless
    ModelWithCorners.interior_eq_interior_of_boundaryless g' hg'
  have hY :=
    pullback_map_orientationSheafRestrictMap_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph
    k I h hYN hopen hE
  have hcomp₁ := congrArg (fun t ↦ (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom g')).map
    (orientationSheafPullbackIsoOfIsLocalHomeomorph k
      𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))
      (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) (ContinuousMap.subtypeVal _)
      hj.isLocalHomeomorph).hom ≫ t ≫
    (orientationSheafPullbackIsoOfIsLocalHomeomorph k
        𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))
        (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) g hg).hom) hc₁
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_map_assoc] at hcomp₁
  have hcomp₂ := congrArg (fun t ↦ (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom g')).map
    (orientationSheafPullbackIsoOfIsLocalHomeomorph k 𝓘(ℝ, E) I _ hij).hom ≫ t ≫
    (orientationSheafPullbackIsoOfIsLocalHomeomorph k 𝓘(ℝ, E) I f hf).hom) hc₂
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_map_assoc] at hcomp₂
  rw [TopCat.Sheaf.pullback_map_eq_inv_app_comp_pullback_map_pullback_map e₁, Category.assoc,
    Category.assoc, ← hcomp₁, ← Functor.map_comp_assoc, hY, Functor.map_comp, Functor.map_comp,
    Category.assoc, Category.assoc]
  -- `refine` rather than `rw`: the charts of `Y°` in `hch` and in the goal agree only by
  -- unfolding
  refine (whisker_eq _ (whisker_eq _ (whisker_eq _ hch))).trans ?_
  rw [reassoc_of% hcomp₂]
  rw [TopCat.Sheaf.pullback_map_pullbackCompIsoOfEq_hom_app_comp_hom_app_assoc,
    TopCat.Sheaf.pullbackCompIsoOfEq_inv_app_comp_pullbackCompCompIsoOfEq_hom_app_assoc]


end TauCeti.IsManifoldBoundaryPair

end
