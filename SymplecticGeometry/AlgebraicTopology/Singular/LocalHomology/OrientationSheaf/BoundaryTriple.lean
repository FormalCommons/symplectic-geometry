/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ManifoldBoundaryPair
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

The proof carries `SymplecticGeometry.orientationSheafBoundaryMap_germ_eq_of_singularHomologyδOfSubset`,
the same statement for a space charted on a half-space, along the homeomorphism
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
  let := h.boundary.chartedSpace
  have hnd : n.toNat = d + 1 := by omega
  have hf : halfSpaceFunctionalOrZero.{w} n.toNat ≠ 0 := by
    rw [hnd]
    exact halfSpaceFunctionalOrZero_succ_ne_zero d
  have hE : finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin n.toNat))) = d + 1 := by
    rw [finrank_ulift_euclideanSpace_fin, hnd]
  obtain ⟨z, rfl⟩ := (h.boundaryHomeomorph hf).surjective y
  have hzY : Set.inclusion h.subset (h.boundaryHomeomorph hf z) = (z : Y) :=
    Subtype.ext (h.coe_boundaryHomeomorph_apply hf z)
  have hzU : (z : Y) ∈ U := hzY ▸ hyU
  rw [stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafBoundaryIso_hom_assoc k h hf z]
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
    orientationSheafStalkIsoOfMemInterior_eq_orientationSheafStalkLocalHomologyIso k _ ⟨z, hzI⟩] at hT
  dsimp only at hT
  rw [reassoc_of% hT]
  refine (ConcreteCategory.congr_hom (whisker_eq _ (whisker_eq _
    (germ_orientationSheafStalkLocalHomologyIso_hom_assoc k
      (I := 𝓘(ℝ, LinearMap.ker (halfSpaceFunctionalOrZero.{w} n.toNat :
        ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)) →ₗ[ℝ] ℝ))) _ z _ _ _))) s).trans ?_
  trace_state
  sorry

end TauCeti.IsManifoldBoundaryPair

end
