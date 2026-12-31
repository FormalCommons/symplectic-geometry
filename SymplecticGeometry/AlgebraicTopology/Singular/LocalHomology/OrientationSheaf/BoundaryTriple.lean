/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ManifoldBoundaryPair.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.OrientationSheaf

/-!
# The boundary isomorphism of a manifold with boundary through the connecting map of a triple

For a Hausdorff manifold with boundary `(Y, B)` of dimension `n = d + 1` inside a space `X`
(Tau Ceti's `TauCeti.IsManifoldBoundaryPair`), this file reads the stalks of the isomorphism
`TauCeti.IsManifoldBoundaryPair.orientationSheafBoundaryIso` from the inverse image of the
orientation sheaf of `Y` along `B → Y` to the orientation sheaf of `B` through the connecting
map `H_(d+1)(Y, P) ⟶ H_d(P, Q)` of a triple `Q ⊆ P ⊆ Y` with `B ⊆ P`, both stalks being read in
local homology through `SymplecticGeometry.orientationSheafStalkIsoOfMemInterior`. This is the
form in which the boundary map of orientation sheaves is defined by Pardon
[Pardon2016, Definition A.6.2], here for the library's definition through the relative cone.

## Main results

* `TauCeti.IsManifoldBoundaryPair.orientationSheafBoundaryIso_germ_eq_of_singularHomologyδOfSubset`:
  let `s` be a section of `h.orientationSheaf k` whose germs at the points off `P` are the images
  of a class `α ∈ H_(d+1)(Y, P; k)`, and let `β ∈ H_d(B, B'; k)` have the image of `α` under the
  connecting map of `(Y, P, Q)` as its image in `H_d(P, Q; k)`. Then at a point `y ∈ B` off `B'`
  near which `P` lies in `B` and `Q` in `B ∖ {y}`, the stalk at `y` of the image of `s` under
  `orientationSheafBoundaryIso` is the image of `β` in `H_d(B, B ∖ {y}; k)`.

Steps of the proof that are facts of their own, in the namespace `TauCeti.IsManifoldBoundaryPair`:

* `germ_orientationSheafBoundaryIso_hom_eq_localHomologyMap`: at the
  image `y` of a point `z` of the manifold boundary `∂Y` of the charts, the stalk of
  `orientationSheafBoundaryIso`, read in local homology, is the half-space boundary map
  `SymplecticGeometry.orientationSheafBoundaryMap` read at `z`, followed by the map of local
  homology of `boundaryHomeomorph`.
* `eqToHom_app_comp_germ_comp_orientationSheafStalkIsoOfMemInterior_hom`:
  at interior points, the germs of `h.orientationSheaf k` read through the half-space model of
  `halfSpaceFunctionalOrZero` and through the model of the charts agree.
* `singularHomologyMap_ofSubsetInnerPairMap_ofSubsetMap_boundaryHomeomorph_symm`:
  the inclusion of `(B, B')` in `(P, Q)` factors through `(boundaryHomeomorph hf).symm`.

The proof carries the half-space statement
`SymplecticGeometry.orientationSheafBoundaryMap_germ_eq_of_singularHomologyδOfSubset`,
along the homeomorphism
`TauCeti.IsManifoldBoundaryPair.boundaryHomeomorph` from the manifold boundary of the charts
`h.chartedSpace` to `B`, through the stalk maps
`stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafBoundaryIso_hom` and the naturality of
local homology under that homeomorphism.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition A.6.2.
-/

public section

open CategoryTheory Manifold Module Opposite SymplecticGeometry Topology TopologicalSpace

universe w

namespace TauCeti.IsManifoldBoundaryPair

variable (k : Type w) [Ring k] {X : Type w} [TopologicalSpace X] {Y B : Set X} [T2Space Y]
  {n : ℤ}

/-- At a point `x` of the interior of `Y`, two readings of the germs of the orientation sheaf of
`(Y, B)` in local homology agree: through `h.orientationSheaf_eq_halfSpaceModelWithCorners`, as
germs of the orientation sheaf of `Y` for the half-space model of the nonzero functional
`halfSpaceFunctionalOrZero n.toNat`, and through `h.orientationSheaf_def`, as germs of the
orientation sheaf of `Y` for the model `modelWithCornersHalfSpaceOrSelf n.toNat` of the charts
`h.chartedSpace`. Both are read by `orientationSheafStalkIsoOfMemInterior`, followed by the same
change of degree. -/
theorem eqToHom_app_comp_germ_comp_orientationSheafStalkIsoOfMemInterior_hom
    (h : IsManifoldBoundaryPair Y B n) (hf : halfSpaceFunctionalOrZero.{w} n.toNat ≠ 0)
    {m : ℕ} (hm : finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin n.toNat))) = m) {U : Opens Y}
    (x : letI := h.chartedSpace
      ((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf).interior Y)
    (hxU : x.val ∈ U) :
    letI := h.chartedSpace
    (eqToHom (h.orientationSheaf_eq_halfSpaceModelWithCorners k hf)).hom.app (op U) ≫
      (SymplecticGeometry.orientationSheaf k Y
        ((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf)).presheaf.germ U
        x.val hxU ≫
      (orientationSheafStalkIsoOfMemInterior k Y _ x).hom ≫
      eqToHom (congrArg (localHomology (ModuleCat.of k k) ({x.val} : Set Y)) hm) =
    (h.orientationSheaf k).presheaf.germ U x.val hxU ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) x.val).map
        (eqToHom (h.orientationSheaf_def k)).hom ≫
      (orientationSheafStalkIsoOfMemInterior k Y (modelWithCornersHalfSpaceOrSelf.{w} n.toNat)
        ⟨x.val, by
          rw [← halfSpaceModelWithCorners_halfSpaceFunctionalOrZero hf]; exact x.property⟩).hom ≫
      eqToHom (congrArg (localHomology (ModuleCat.of k k) ({x.val} : Set Y)) hm) := by
  let := h.chartedSpace
  have hint : (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y =
      ((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf).interior Y := by
    rw [halfSpaceModelWithCorners_halfSpaceFunctionalOrZero]
  have e1 := eqToHom_comp_orientationSheafStalkIsoOfMemInterior_hom_of_finrank_eq k
    (M := Y) (modelWithCornersHalfSpaceOrSelf.{w} n.toNat)
    ((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf) rfl hint x.val
    (by rw [hint]; exact x.property) x.property
  rw [eqToHom_refl, Category.comp_id] at e1
  rw [← TopCat.Presheaf.stalkFunctor_map_germ_assoc, TopCat.Sheaf.stalkFunctor_map_eqToHom_hom,
    TopCat.Sheaf.stalkFunctor_map_eqToHom_hom, ← e1]
  simp only [Category.assoc, eqToHom_trans_assoc]

omit [T2Space Y] in
/-- On singular homology, the map of pairs `(B, B') ⟶ (P, Q)` given by the inclusion `B → Y` is the
map of `(boundaryHomeomorph hf).symm : (B, B') ⟶ (∂Y, boundaryHomeomorph hf ⁻¹' B')`, for the
manifold boundary `∂Y` of the charts `h.chartedSpace`, followed by the map of pairs
`(∂Y, boundaryHomeomorph hf ⁻¹' B') ⟶ (P, Q)` given by the inclusion `∂Y → Y`. -/
theorem singularHomologyMap_ofSubsetInnerPairMap_ofSubsetMap_boundaryHomeomorph_symm
    (h : IsManifoldBoundaryPair Y B n) (hf : halfSpaceFunctionalOrZero.{w} n.toNat ≠ 0)
    {P Q : Set Y} (hQP : Q ⊆ P) {B' : Set B} (hBP : ∀ b : B, Set.inclusion h.subset b ∈ P)
    (hB'Q : ∀ b ∈ B', Set.inclusion h.subset b ∈ Q)
    (hBP' : letI := h.chartedSpace
      ∀ y : ((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf).boundary Y,
        y.val ∈ P)
    (hB''Q : Set.MapsTo Subtype.val ((h.boundaryHomeomorph hf) ⁻¹' B') Q) (m : ℕ)
    (β : ↑((TopPair.ofSubset (X := TopCat.of B) B').singularHomology (ModuleCat.of k k) m)) :
    TopPair.singularHomologyMap (TopTriple.ofSubsetInnerPairMap hQP
        (TopCat.ofHom (ContinuousMap.subtypeVal _)) hBP' hB''Q) (ModuleCat.of k k) m
      (TopPair.singularHomologyMap (TopPair.ofSubsetMap
        (TopCat.ofHom (h.boundaryHomeomorph hf).symm.toContinuousMap)
        (B' := (h.boundaryHomeomorph hf) ⁻¹' B') (fun b hb ↦ by simpa using hb))
        (ModuleCat.of k k) m β) =
    TopPair.singularHomologyMap (TopTriple.ofSubsetInnerPairMap hQP
        (TopCat.ofHom (ContinuousMap.inclusion h.subset)) hBP hB'Q) (ModuleCat.of k k) m β := by
  rw [← ConcreteCategory.comp_apply, ← TopPair.singularHomologyMap_comp]
  refine ConcreteCategory.congr_hom
    (congrArg (TopPair.singularHomologyMap · (ModuleCat.of k k) m) ?_) β
  refine (TopTriple.ofSubsetMap_comp_ofSubsetInnerPairMap hQP _ _ _ _ _).trans ?_
  congr 1
  ext x
  simp

/-- **The stalks of `orientationSheafBoundaryIso` through the half-space boundary map.** Let
`z` be a point of the manifold boundary `∂Y` of the charts `h.chartedSpace`, and `y` its image
under `boundaryHomeomorph hf : ∂Y ≃ₜ B`. The germ at `y` of a section `s` of
`h.orientationSheaf k`, sent to the stalk at `y` of the inverse image along `B → Y`, then by
`orientationSheafBoundaryIso` to the stalk of the orientation sheaf of `B`, and read in
`H_(n-1)(B, B ∖ {y}; k)` through `orientationSheafStalkIsoOfMemInterior` for the charts
`h.boundary.chartedSpace`, is the image of `s` under the half-space boundary map
`SymplecticGeometry.orientationSheafBoundaryMap`, read at `z` in `H_(n-1)(∂Y, ∂Y ∖ {z}; k)`,
followed by the map of local homology of `boundaryHomeomorph hf`. -/
theorem germ_orientationSheafBoundaryIso_hom_eq_localHomologyMap
    (h : IsManifoldBoundaryPair Y B n) (hf : halfSpaceFunctionalOrZero.{w} n.toNat ≠ 0)
    {U : Opens Y} (s : (h.orientationSheaf k).presheaf.obj (op U))
    (z : letI := h.chartedSpace
      ((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf).boundary Y)
    (hzU : z.val ∈ U) :
    haveI := h.t2Space_boundary
    letI := h.chartedSpace
    letI := h.boundary.chartedSpace
    ((h.orientationSheaf k).presheaf.germ U
        (TopCat.ofHom (ContinuousMap.inclusion h.subset) (h.boundaryHomeomorph hf z))
        ((congrArg (· ∈ U) (Subtype.ext (h.coe_boundaryHomeomorph_apply hf z))).mpr hzU) ≫
      (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom (ContinuousMap.inclusion h.subset))
        (h.orientationSheaf k) (h.boundaryHomeomorph hf z)).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (h.boundaryHomeomorph hf z)).map
        (h.orientationSheafBoundaryIso k).hom.hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (h.boundaryHomeomorph hf z)).map
        (eqToHom (h.boundary.orientationSheaf_def k)).hom ≫
      (orientationSheafStalkIsoOfMemInterior k B (modelWithCornersHalfSpaceOrSelf.{w} (n - 1).toNat)
        ⟨h.boundaryHomeomorph hf z, by
          rw [h.boundary.interior_chartedSpace]; exact Set.notMem_empty _⟩).hom ≫
      eqToHom (congrArg (localHomology (ModuleCat.of k k) ({h.boundaryHomeomorph hf z} : Set B))
        (show finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin (n - 1).toNat))) = n.toNat - 1 by
          rw [finrank_ulift_euclideanSpace_fin]; omega))) s =
      localHomologyMap (ModuleCat.of k k) (h.boundaryHomeomorph hf).toContinuousMap
        (fun _ hx ↦ (h.boundaryHomeomorph hf).injective (Set.mem_singleton_iff.1 hx))
        (n.toNat - 1)
        (((orientationSheafBoundaryMap k Y hf
            (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf)).hom.app (op U) ≫
          (orientationSheafIsoOfBoundarylessManifold k
            (((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf).boundary Y)
            𝓘(ℝ, LinearMap.ker (halfSpaceFunctionalOrZero.{w} n.toNat :
              ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)) →ₗ[ℝ] ℝ))).hom.hom.app
            (op ((Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal _))).obj U)) ≫
          orientationKSheafKRestrictSingleton k
            (((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf).boundary Y)
            (E := LinearMap.ker (halfSpaceFunctionalOrZero.{w} n.toNat :
              ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)) →ₗ[ℝ] ℝ)) z _ (Opens.mem_map.2 hzU) ≫
          eqToHom (congrArg (localHomology (ModuleCat.of k k) {z})
            (Module.Dual.finrank_ker_eq_of_ne_zero
              (fun h ↦ hf (ContinuousLinearMap.coe_injective h))
              (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf))))
          ((eqToHom (h.orientationSheaf_eq_halfSpaceModelWithCorners k hf)).hom.app (op U) s)) := by
  have := h.t2Space_boundary
  let := h.chartedSpace
  let := h.boundary.chartedSpace
  rw [stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafBoundaryIso_hom_assoc k h hf z]
  -- `erw`: the germ is taken at the inclusion of `B → Y` applied as a morphism of `TopCat`, the
  -- specialization at the same point applied as a function
  erw [TopCat.Presheaf.germ_stalkSpecializes_assoc]
  rw [TopCat.Presheaf.stalkFunctor_map_germ_assoc,
    germ_orientationSheafStalkIso_hom_assoc, ← Functor.map_comp_assoc,
    ← ObjectProperty.FullSubcategory.comp_hom, eqToHom_trans, eqToHom_refl,
    ObjectProperty.FullSubcategory.id_hom, CategoryTheory.Functor.map_id, Category.id_comp]
  have hzI : z ∈ (𝓘(ℝ, LinearMap.ker (halfSpaceFunctionalOrZero.{w} n.toNat :
      ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)) →ₗ[ℝ] ℝ))).interior
      (((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf).boundary Y) :=
    Set.eq_univ_iff_forall.1 ModelWithCorners.interior_eq_univ z
  have hT :=
  orientationSheafStalkIsoOfFinrankEqOfHomeomorph_hom_comp_orientationSheafStalkIsoOfMemInterior_hom
      k _ (modelWithCornersHalfSpaceOrSelf.{w} (n - 1).toNat)
      (finrank_ker_halfSpaceFunctionalOrZero_toNat n) (h.boundaryHomeomorph hf) ⟨z, hzI⟩ _ rfl
      (by rw [h.boundary.interior_chartedSpace]; exact Set.notMem_empty _)
  rw [eqToHom_refl, Category.id_comp,
    orientationSheafStalkIsoOfMemInterior_eq_orientationSheafStalkLocalHomologyIso k _ ⟨z, hzI⟩]
    at hT
  dsimp only at hT
  rw [reassoc_of% hT]
  refine (ConcreteCategory.congr_hom (whisker_eq _ (whisker_eq _
    (germ_orientationSheafStalkLocalHomologyIso_hom_assoc k
      (I := 𝓘(ℝ, LinearMap.ker (halfSpaceFunctionalOrZero.{w} n.toNat :
        ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)) →ₗ[ℝ] ℝ))) _ z _ _ _))) s).trans ?_
  -- the change of degree commutes with the map of local homology of `boundaryHomeomorph`
  rw [eqToHom_naturality (localHomologyMap (ModuleCat.of k k)
      (h.boundaryHomeomorph hf).toContinuousMap
      (fun _ hx ↦ (h.boundaryHomeomorph hf).injective (Set.mem_singleton_iff.1 hx)))
      (j := finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin (n - 1).toNat)))) (j' := n.toNat - 1)
      (by rw [finrank_ulift_euclideanSpace_fin]; omega), eqToHom_trans_assoc]
  -- `rfl`: a composite of linear maps applied to `s` is the maps applied in turn
  rfl

/-- **The boundary isomorphism of orientation sheaves through the connecting map of a triple.**
Let `(Y, B)` be a Hausdorff manifold with boundary of dimension `n = d + 1`, `Q ⊆ P` subsets of
`Y` with `B ⊆ P`, `α ∈ H_(d+1)(Y, P; k)`, and `β ∈ H_d(B, B'; k)`, for a subset `B'` of `B` that
lies in `Q`, whose image in `H_d(P, Q; k)` is the image of `α` under the connecting map of the
triple `(Y, P, Q)`. Let `s` be a section of `h.orientationSheaf k` over an open `U` whose germ at
every point `x ∈ U ∖ P` of the interior, read in `H_(d+1)(Y, Y ∖ {x}; k)` through
`orientationSheafStalkIsoOfMemInterior` for the charts `h.chartedSpace`, is the image of `α`. Let
`y ∈ U ∩ B`, `y ∉ B'`, be a point near which every point of `P` lies in `B` and every point of
`Q` lies in `B ∖ {y}`. Then the germ of `s` at `y`, sent to the stalk at `y` of the inverse image
along `B → Y` (`TopCat.Sheaf.stalkPullbackIso`), then by `orientationSheafBoundaryIso` to the
stalk of the orientation sheaf of `B`, and read in `H_d(B, B ∖ {y}; k)` through
`orientationSheafStalkIsoOfMemInterior` for the charts `h.boundary.chartedSpace`, is the image of
`β`. No sign enters.

This is `SymplecticGeometry.orientationSheafBoundaryMap_germ_eq_of_singularHomologyδOfSubset`
carried to `(Y, B)`. For a compact neighbourhood `K` of `y`, the triple
`(Y, (Y ∖ K) ∪ B, Y ∖ K)` with `B'` the points of `B` off `K` is one to which it applies. -/
theorem orientationSheafBoundaryIso_germ_eq_of_singularHomologyδOfSubset
    (h : IsManifoldBoundaryPair Y B n) {d : ℕ} (hd : n = d + 1) {U : Opens Y}
    (s : (h.orientationSheaf k).presheaf.obj (op U)) {P Q : Set Y} (hQP : Q ⊆ P)
    (α : ↑((TopPair.ofSubset (X := TopCat.of Y) P).singularHomology (ModuleCat.of k k) (d + 1)))
    {B' : Set B}
    (β : ↑((TopPair.ofSubset (X := TopCat.of B) B').singularHomology (ModuleCat.of k k) d))
    (hBP : ∀ y : Y, (y : X) ∈ B → y ∈ P) (hB'Q : ∀ b ∈ B', Set.inclusion h.subset b ∈ Q)
    (hβ : TopPair.singularHomologyMap (TopTriple.ofSubsetInnerPairMap hQP
        (TopCat.ofHom (ContinuousMap.inclusion h.subset)) (fun b ↦ hBP _ b.property) hB'Q)
        (ModuleCat.of k k) d β =
      TopTriple.singularHomologyδOfSubset (ModuleCat.of k k) (X := TopCat.of Y) hQP (d + 1) d rfl α)
    (hs : letI := h.chartedSpace
      ∀ (x : (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y) (hxU : x.val ∈ U)
        (hxP : x.val ∉ P),
        ((h.orientationSheaf k).presheaf.germ U x.val hxU ≫
          (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) x.val).map
            (eqToHom (h.orientationSheaf_def k)).hom ≫
          (orientationSheafStalkIsoOfMemInterior k Y _ x).hom ≫
          eqToHom (congrArg (localHomology (ModuleCat.of k k) ({x.val} : Set Y))
            (show finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin n.toNat))) = d + 1 by
              rw [finrank_ulift_euclideanSpace_fin]; omega))) s =
          TopPair.singularHomologyMap
            (TopPair.ofSubsetMap (𝟙 (TopCat.of Y)) (Set.subset_compl_singleton_iff.2 hxP))
            (ModuleCat.of k k) (d + 1) α)
    (y : B) (hyU : Set.inclusion h.subset y ∈ U) (hyB' : y ∉ B')
    (hP : ∀ᶠ x in 𝓝 (Set.inclusion h.subset y), x ∈ P → (x : X) ∈ B)
    (hQ : ∀ᶠ x in 𝓝 (Set.inclusion h.subset y), x ∈ Q →
      (x : X) ∈ B ∧ x ≠ Set.inclusion h.subset y) :
    haveI := h.t2Space_boundary
    letI := h.boundary.chartedSpace
    ((h.orientationSheaf k).presheaf.germ U (TopCat.ofHom (ContinuousMap.inclusion h.subset) y)
        hyU ≫
      (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom (ContinuousMap.inclusion h.subset))
        (h.orientationSheaf k) y).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map
        (h.orientationSheafBoundaryIso k).hom.hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map
        (eqToHom (h.boundary.orientationSheaf_def k)).hom ≫
      (orientationSheafStalkIsoOfMemInterior k B (modelWithCornersHalfSpaceOrSelf.{w} (n - 1).toNat)
        ⟨y, by rw [h.boundary.interior_chartedSpace]; exact Set.notMem_empty _⟩).hom ≫
      eqToHom (congrArg (localHomology (ModuleCat.of k k) ({y} : Set B))
        (show finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin (n - 1).toNat))) = d by
          rw [finrank_ulift_euclideanSpace_fin]; omega))) s =
      TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (𝟙 (TopCat.of B)) (Set.subset_compl_singleton_iff.2 hyB'))
        (ModuleCat.of k k) d β := by
  have := h.t2Space_boundary
  let := h.chartedSpace
  have hnd : n.toNat = d + 1 := by omega
  -- the half-space statement is in degree `n.toNat - 1 + 1`, the degree of the stalk maps of
  -- `orientationSheafBoundaryIso`
  obtain rfl : d = n.toNat - 1 := by omega
  have hf : halfSpaceFunctionalOrZero.{w} n.toNat ≠ 0 := by
    rw [hnd]
    exact halfSpaceFunctionalOrZero_succ_ne_zero (n.toNat - 1)
  have hE : finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin n.toNat))) = n.toNat - 1 + 1 := by
    rw [finrank_ulift_euclideanSpace_fin]; omega
  have hval : ∀ w, Set.inclusion h.subset (h.boundaryHomeomorph hf w) = (w : Y) := fun w ↦
    Subtype.ext (h.coe_boundaryHomeomorph_apply hf w)
  obtain ⟨z, rfl⟩ := (h.boundaryHomeomorph hf).surjective y
  have hzU : (z : Y) ∈ U := hval z ▸ hyU
  -- the hypotheses of the half-space statement for the manifold boundary `∂Y` of the charts
  have hmemB : ∀ x : Y,
      x ∈ ((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf).boundary Y ↔
      (x : X) ∈ B := fun x ↦ by
    rw [halfSpaceModelWithCorners_halfSpaceFunctionalOrZero, h.boundary_chartedSpace]; rfl
  have hBP' : ((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf).boundary Y ⊆ P :=
    fun x hx ↦ hBP x ((hmemB x).1 hx)
  have hB''Q : Set.MapsTo Subtype.val ((h.boundaryHomeomorph hf) ⁻¹' B') Q := fun w hw ↦
    hval w ▸ hB'Q _ hw
  have hP' : ∀ᶠ x in 𝓝 (z : Y), x ∈ P →
      x ∈ ((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf).boundary Y := by
    rw [← hval z]
    filter_upwards [hP] with x hx hxP using (hmemB x).2 (hx hxP)
  have hQ' : ∀ᶠ x in 𝓝 (z : Y), x ∈ Q →
      x ∈ ((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf).boundary Y ∧
        x ≠ z := by
    rw [← hval z]
    filter_upwards [hQ] with x hx hxQ using ⟨(hmemB x).2 (hx hxQ).1, (hx hxQ).2⟩
  obtain ⟨β'', hβ''⟩ : ∃ β'', β'' = TopPair.singularHomologyMap (TopPair.ofSubsetMap
      (TopCat.ofHom (h.boundaryHomeomorph hf).symm.toContinuousMap)
      (B' := (h.boundaryHomeomorph hf) ⁻¹' B') (fun b hb ↦ by simpa using hb))
      (ModuleCat.of k k) (n.toNat - 1) β := ⟨_, rfl⟩
  have hH := orientationSheafBoundaryMap_germ_eq_of_singularHomologyδOfSubset k Y hf hE
    ((eqToHom (h.orientationSheaf_eq_halfSpaceModelWithCorners k hf)).hom.app (op U) s) hQP α β''
    hBP' hB''Q
    (by
      rw [hβ'']
      exact (h.singularHomologyMap_ofSubsetInnerPairMap_ofSubsetMap_boundaryHomeomorph_symm k hf
        hQP _ hB'Q _ hB''Q _ β).trans hβ)
    (fun x hxU hxP ↦ by
      rw [← ConcreteCategory.comp_apply]
      exact (ConcreteCategory.congr_hom
        (h.eqToHom_app_comp_germ_comp_orientationSheafStalkIsoOfMemInterior_hom k hf hE x hxU)
        s).trans (hs _ hxU hxP))
    z hzU (fun hz ↦ hyB' (Set.mem_preimage.1 hz)) hP' hQ'
  refine (h.germ_orientationSheafBoundaryIso_hom_eq_localHomologyMap k hf s z hzU).trans ?_
  rw [hH, hβ'']
  -- `erw`: the implicit arguments of `localHomologyMap` that the lemma above gives agree with
  -- those of `localHomologyMap_def` only up to unfolding, which `rw` does not do
  erw [TauCeti.localHomologyMap_def]
  rw [← ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply,
    ← TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMap_comp]
  refine ConcreteCategory.congr_hom
    (congrArg (TopPair.singularHomologyMap · (ModuleCat.of k k) (n.toNat - 1)) ?_) β
  refine TopPair.hom_ext_of_fst _ ?_
  rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp]
  -- `erw`: the inclusions of the maps of pairs are written with `Set.MapsTo` of the identity in
  -- one place and with `⊆` in another, which agree only by unfolding
  erw [TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst,
    TopPair.ofSubsetMap_fst]
  ext x
  exact (h.boundaryHomeomorph hf).apply_symm_apply x

end TauCeti.IsManifoldBoundaryPair

end
