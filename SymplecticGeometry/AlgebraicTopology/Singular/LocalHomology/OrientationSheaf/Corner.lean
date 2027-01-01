/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.CornerBoundaryClass
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.BoundaryMap
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.CornerFaces
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ManifoldBoundaryPair.InteriorStalk
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.BoundaryTriple
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ManifoldBoundaryPair.RelativeClass
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ManifoldBoundaryPair.RestrictMapInclusion
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.RestrictMapIso
import SymplecticGeometry.Topology.Sheaves.Pullback.Comp
import SymplecticGeometry.Topology.Sheaves.Stalks.Basic

/-!
# Orientation sheaves at a corner: the maps through the faces

Let `(B, bB)` be a Hausdorff manifold with boundary of dimension `d` inside a space `X` (at a
corner `B` has no boundary, `bB = ∅`, but the construction does not use this), let `(F, bF)` be
a manifold with boundary of the same dimension with `F ⊆ B` and `F ∖ bF` open in `B` (a face
of `B`), and let `(C, bC)` be a manifold with boundary of dimension `d - 1` with
`C ⊆ bF` and `C ∖ bC` open in `bF` (a stratum of the boundary of that face). All are
`TauCeti.IsManifoldBoundaryPair`s. This file defines the morphism of orientation sheaves from
`B` to `C` that passes through the face `F`: restrict from `B` to `F`, pass to the boundary
`bF` by the boundary isomorphism, and restrict from `bF` to `C`. Such maps enter the
orientations of implicit atlases with cell-like stratification [Pardon2016, Definition 6.1.6];
the boundary isomorphism is that of [Pardon2016, Definition A.6.2]. At a corner of codimension
two, where `C` lies in the boundaries of two faces, there are two of them, one for each face;
this is why the face is an argument. Each factor of the map is an isomorphism, so the map is one.
The file then compares the two maps at such a corner: at each point of `C ∖ bC` near which the
two faces cover `B` and meet only in `C`, their stalk maps differ by the sign `-1`, and when
every point of `C ∖ bC` is such a point the two maps differ by `-1`. When `B` is the boundary
of a manifold with boundary `(Y, B)`, the same holds for the two composites of boundary maps from
`Y` to `C`, one through each face.

## Main definitions

* `TauCeti.IsManifoldBoundaryPair.orientationSheafCornerMap k hB hF hC`: the morphism from the
  inverse image along `C → B` of `hB.orientationSheaf k` to `hC.orientationSheaf k` made of
  the inverse image to `C` of `hF.orientationSheafRestrictMap` (for the charts
  `hB.chartedSpace` of `B`) and the boundary map
  `TauCeti.IsManifoldBoundaryPair.orientationSheafBoundaryMap` from `F` to `C`, with
  `TopCat.Sheaf.pullbackCompIsoOfEq` between the iterated inverse images. Its unfolding is
  `orientationSheafCornerMap_def`.
* `TauCeti.IsManifoldBoundaryPair.orientationSheafBoundaryMapComp k hY hF hC hnF hnC`: for a
  manifold with boundary `(Y, B)`, a face `F` of `B` and `C` as above, the morphism from the
  inverse image along `C → Y` of `hY.orientationSheaf k` to `hC.orientationSheaf k` made of the
  inverse image along `C → F` of `orientationSheafBoundaryMap` from `Y` to `F` and
  `orientationSheafBoundaryMap` from `F` to `C`, with `TopCat.Sheaf.pullbackCompIsoOfEq` between.
  Its unfolding is `orientationSheafBoundaryMapComp_def`.

## Main results

* `TauCeti.IsManifoldBoundaryPair.isIso_orientationSheafCornerMap`: the map is an isomorphism,
  by `TauCeti.IsManifoldBoundaryPair.isIso_orientationSheafRestrictMap` for its restriction
  map from `B` to `F` and `TauCeti.IsManifoldBoundaryPair.isIso_orientationSheafBoundaryMap`.
* `stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafCornerMap`:
  read through `TopCat.Sheaf.stalkPullbackIso`, the stalk map of the map at a point of `C` is
  made of the stalk maps of the restriction map from `B` to `F` and of the boundary map.
* `TauCeti.IsManifoldBoundaryPair.orientationSheafCornerMap_germ_eq_of_singularHomologyδOfSubset`:
  at a point `y` of `C ∖ bC`, with `K` a neighbourhood of `y` within `F`, `P = (F ∖ K) ∪ bF`
  and `Q = F ∖ K`, such that the inclusion `(bF, bF ∖ K) ⟶ (P, Q)` is an isomorphism on
  `H_(d-1)`, let `s` be a section of the orientation sheaf of `B` read near `F ∖ bF` as a
  class `α ∈ H_d(F, P; k)`, and `γ ∈ H_(d-1)(C, C ∖ {y}; k)` with the same image in
  `H_(d-1)(P, P ∖ {y}; k)` as the connecting image `δ α ∈ H_(d-1)(P, Q; k)`. Then the map sends
  the germ of `s` at `y` to `γ`, with no sign. The proof passes to the face by
  `TauCeti.IsManifoldBoundaryPair.orientationSheafRestrictMap_app_germ_eq_of_singularHomologyMap`,
  takes a class of `(bF, bF ∖ K)` from
  `TauCeti.TopTriple.exists_singularHomologyMap_ofSubsetInnerPairMap_eq_singularHomologyδOfSubset`,
  reads the boundary isomorphism by
  `TauCeti.IsManifoldBoundaryPair.orientationSheafBoundaryIso_germ_eq_of_singularHomologyδOfSubset`,
  and restricts from `bF` to `C`, where the map of local homology of the inclusion is injective.
* `TauCeti.IsManifoldBoundaryPair.isIso_localHomologyMap_inclusion_comp_codRestrict`: with
  `C ⊆ bF ⊆ F`, `y ∈ C ∖ bC`, `K` and `P` as in the previous theorem, the map
  `H_n(C, C ∖ {y}; k) ⟶ H_n(P, P ∖ {y}; k)` of the inclusions `C → bF → P` is an isomorphism,
  for every `n`, by `isIso_localHomologyMap_inclusion` and
  `TauCeti.isIso_localHomologyMap_codRestrict_inclusion`.
* `TauCeti.IsManifoldBoundaryPair.exists_localHomologyMap_eq_singularHomologyδOfSubset`: in the
  setting of `orientationSheafCornerMap_germ_eq_of_singularHomologyδOfSubset`, every
  `α ∈ H_(n+1)(F, P; k)` has a class `γ ∈ H_n(C, C ∖ {y}; k)` as that theorem asks for, since
  the map of the previous lemma is an isomorphism.
* `TauCeti.IsManifoldBoundaryPair.germ_eq_singularHomologyMap_of_add_eq`: near a corner `Cr` of
  two faces `F` and `F'` of `B`, let `β ∈ H_d(B, P; k)`, with `P` outside `K`, have the germs of
  a section `s` at the interior points of `B` outside `P`, and let `α` and `α'` be classes of
  the two faces whose images add up to that of `β` in `H_d(B, (B ∖ K) ∪ (Cr ∩ K); k)`, such as
  the components that `exists_isIso_biprodDesc_singularHomologyMap` gives. Then `α` satisfies
  the hypothesis on `s` of `orientationSheafCornerMap_germ_eq_of_singularHomologyδOfSubset`
  for the face `F`, by
  `TopPair.singularHomologyMap_ofSubsetMap_eq_of_add_eq`.
* `TauCeti.IsManifoldBoundaryPair.stalkFunctor_map_orientationSheafCornerMap_eq_neg`: at a corner
  `C` of two faces `F` and `F'` of a manifold `B` without boundary, at a point `y ∈ C ∖ bC` near
  which `F` and `F'` cover `B` and meet only in `C`, the stalk maps at `y` of the maps through `F`
  and through `F'` differ by the sign `-1`. Take a compact neighbourhood `K` of `y` from
  `exists_isIso_biprodDesc_singularHomologyMap`, read a section of the orientation sheaf of `B`
  near `K` as one class `β` (`exists_singularHomology_eq_germ_orientationSheaf`), split its image
  into face components `α` and `α'`, compute both stalk maps by
  `orientationSheafCornerMap_germ_eq_of_singularHomologyδOfSubset`, and compare the two classes
  of `C` by `TopPair.eq_neg_of_singularHomologyδOfSubset_of_add_eq`. The sign holds for the
  connecting-map convention of the boundary isomorphism [Pardon2016, Definition A.6.2], which both
  faces share.
* `TauCeti.IsManifoldBoundaryPair.orientationSheafCornerMap_eq_neg`: if every point of `C ∖ bC`
  has such a neighbourhood, the two maps themselves differ by `-1`, by `orientationSheaf_hom_ext`.
* `TauCeti.IsManifoldBoundaryPair.orientationSheafBoundaryMapComp_eq`: the composite
  `orientationSheafBoundaryMapComp` through `F` is the comparison of the inverse images along
  `C → Y` and `C → B → Y`, the inverse image along `C → B` of the boundary isomorphism
  `orientationSheafBoundaryIso` of `(Y, B)`, and `orientationSheafCornerMap` through `F`, by the
  associativity and naturality of `TopCat.Sheaf.pullbackCompIsoOfEq`.
* `TauCeti.IsManifoldBoundaryPair.stalkFunctor_map_orientationSheafBoundaryMapComp_eq_neg` and
  `TauCeti.IsManifoldBoundaryPair.orientationSheafBoundaryMapComp_eq_neg`: the two composites
  `orientationSheafBoundaryMapComp` from `Y` to `C`, through `F` and through `F'`, which enter
  [Pardon2016, Definition 6.1.6], differ by `-1`, on stalks and as morphisms, by the previous
  lemma and the two statements before it.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 6.1.6
  and Appendix A.6.
-/

public section

open CategoryTheory SymplecticGeometry

universe w

namespace TauCeti.IsManifoldBoundaryPair

variable (k : Type w) [Ring k] {X : Type w} [TopologicalSpace X] {B bB F bF C bC : Set X}
  [T2Space B] [T2Space F] [T2Space C] {d : ℤ}

/-- **The map of orientation sheaves through a face at a corner.** Let `(B, bB)` be a
Hausdorff manifold with boundary of dimension `d` (at a corner, `bB = ∅`), `(F, bF)` a
Hausdorff manifold with boundary of dimension `d` with `F ⊆ B` and `F ∖ bF` open in `B`, and
`(C, bC)` a Hausdorff manifold with boundary of dimension `d - 1` with `C ⊆ bF` and `C ∖ bC`
open in `bF`. This is the morphism of sheaves of `k`-modules on `C` from the inverse image
of `hB.orientationSheaf k` along `C → B` to `hC.orientationSheaf k` that goes through `F`:
the inverse image to `C` of the restriction map `orientationSheafRestrictMap` from `B` to `F`,
then the boundary map `orientationSheafBoundaryMap` from `F` to `C`, which passes through the
boundary isomorphism of `F` and the restriction map from `bF` to `C`. The inverse images along
`C → B` and `C → F → B` are identified by `TopCat.Sheaf.pullbackCompIsoOfEq`. -/
noncomputable def orientationSheafCornerMap (hB : IsManifoldBoundaryPair B bB d)
    (hF : IsManifoldBoundaryPair F bF d) (hC : IsManifoldBoundaryPair C bC (d - 1))
    (hFB : F ⊆ B) (hFopen : IsOpen ((↑) ⁻¹' (F \ bF) : Set B)) (hCbF : C ⊆ bF)
    (hCopen : IsOpen ((↑) ⁻¹' (C \ bC) : Set bF)) :
    (TopCat.Sheaf.pullback (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.inclusion (hCbF.trans (hF.subset.trans hFB))))).obj
        (hB.orientationSheaf k) ⟶ hC.orientationSheaf k :=
  letI := hB.chartedSpace
  ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
      (TopCat.ofHom_inclusion_comp_ofHom_inclusion (hCbF.trans hF.subset) hFB)).app _).inv ≫
    (TopCat.Sheaf.pullback (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.inclusion (hCbF.trans hF.subset)))).map
      ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.inclusion hFB))).map
          (eqToHom (hB.orientationSheaf_def k)) ≫
        hF.orientationSheafRestrictMap k (modelWithCornersHalfSpaceOrSelf.{w} d.toNat) hFB
          hFopen Module.finrank_ulift_euclideanSpace_fin) ≫
    orientationSheafBoundaryMap k hF hC rfl hCbF hCopen

/-- The map `orientationSheafCornerMap` through the face `F` is the comparison of the inverse
images along `C → B` and `C → F → B`, then the inverse image along `C → F` of
`orientationSheafRestrictMap` from `B`, with charts `hB.chartedSpace`, to `F`, the orientation
sheaf of `B` being read through `orientationSheaf_def`, then `orientationSheafBoundaryMap` from
`F` to `C`. -/
theorem orientationSheafCornerMap_def (hB : IsManifoldBoundaryPair B bB d)
    (hF : IsManifoldBoundaryPair F bF d) (hC : IsManifoldBoundaryPair C bC (d - 1))
    (hFB : F ⊆ B) (hFopen : IsOpen ((↑) ⁻¹' (F \ bF) : Set B)) (hCbF : C ⊆ bF)
    (hCopen : IsOpen ((↑) ⁻¹' (C \ bC) : Set bF)) :
    orientationSheafCornerMap k hB hF hC hFB hFopen hCbF hCopen =
      letI := hB.chartedSpace
      ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
          (TopCat.ofHom_inclusion_comp_ofHom_inclusion (hCbF.trans hF.subset) hFB)).app _).inv ≫
        (TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.inclusion (hCbF.trans hF.subset)))).map
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
              (TopCat.ofHom (ContinuousMap.inclusion hFB))).map
              (eqToHom (hB.orientationSheaf_def k)) ≫
            hF.orientationSheafRestrictMap k (modelWithCornersHalfSpaceOrSelf.{w} d.toNat) hFB
              hFopen Module.finrank_ulift_euclideanSpace_fin) ≫
        orientationSheafBoundaryMap k hF hC rfl hCbF hCopen :=
  (rfl)

/-- **The map of orientation sheaves through a face at a corner is an isomorphism.** Its
restriction map from `B` to `F` is one by `isIso_orientationSheafRestrictMap`, its boundary map
by `isIso_orientationSheafBoundaryMap`, and its other factor is a comparison of inverse
images. -/
instance isIso_orientationSheafCornerMap (hB : IsManifoldBoundaryPair B bB d)
    (hF : IsManifoldBoundaryPair F bF d) (hC : IsManifoldBoundaryPair C bC (d - 1))
    (hFB : F ⊆ B) (hFopen : IsOpen ((↑) ⁻¹' (F \ bF) : Set B)) (hCbF : C ⊆ bF)
    (hCopen : IsOpen ((↑) ⁻¹' (C \ bC) : Set bF)) :
    IsIso (orientationSheafCornerMap k hB hF hC hFB hFopen hCbF hCopen) := by
  let := hB.chartedSpace
  have := hF.isIso_orientationSheafRestrictMap k (modelWithCornersHalfSpaceOrSelf.{w} d.toNat)
    hFB hFopen Module.finrank_ulift_euclideanSpace_fin
  rw [orientationSheafCornerMap_def]
  infer_instance

open _root_.TopCat.Sheaf in
/-- **The map through a face at a corner on stalks.** At a point `y` of `C`, read through the
stalk `TopCat.Sheaf.stalkPullbackIso` of the inverse image along `C → B`, the stalk map of
`orientationSheafCornerMap` is the identification of the stalks of the orientation sheaf of `B`
at the equal points `y` and `y ∈ F`, the stalk of the inverse image along `F → B`, the stalk map
at `y ∈ F` of the restriction map from `B` to `F` (the orientation sheaf of `B` read in its
charts), the stalk of the inverse image along `C → F`, and the stalk map of
`orientationSheafBoundaryMap` at `y`. -/
@[reassoc]
theorem stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafCornerMap
    (hB : IsManifoldBoundaryPair B bB d) (hF : IsManifoldBoundaryPair F bF d)
    (hC : IsManifoldBoundaryPair C bC (d - 1)) (hFB : F ⊆ B)
    (hFopen : IsOpen ((↑) ⁻¹' (F \ bF) : Set B)) (hCbF : C ⊆ bF)
    (hCopen : IsOpen ((↑) ⁻¹' (C \ bC) : Set bF)) (y : C) :
    letI := hB.chartedSpace
    (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.inclusion (hCbF.trans (hF.subset.trans hFB))))
        (hB.orientationSheaf k) y).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map
        (orientationSheafCornerMap k hB hF hC hFB hFopen hCbF hCopen).hom =
    eqToHom (congrArg (hB.orientationSheaf k).presheaf.stalk
      ((ConcreteCategory.congr_hom
        (TopCat.ofHom_inclusion_comp_ofHom_inclusion (hCbF.trans hF.subset) hFB) y).symm.trans
        (TopCat.comp_app (TopCat.ofHom (ContinuousMap.inclusion (hCbF.trans hF.subset)))
          (TopCat.ofHom (ContinuousMap.inclusion hFB)) y))) ≫
      (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.inclusion hFB)) (hB.orientationSheaf k)
        (TopCat.ofHom (ContinuousMap.inclusion (hCbF.trans hF.subset)) y)).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.inclusion (hCbF.trans hF.subset)) y)).map
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.inclusion hFB))).map
            (eqToHom (hB.orientationSheaf_def k)) ≫
          hF.orientationSheafRestrictMap k (modelWithCornersHalfSpaceOrSelf.{w} d.toNat) hFB
            hFopen Module.finrank_ulift_euclideanSpace_fin).hom ≫
      (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.inclusion (hCbF.trans hF.subset))) (hF.orientationSheaf k)
        y).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map
        (orientationSheafBoundaryMap k hF hC rfl hCbF hCopen).hom := by
  let := hB.chartedSpace
  rw [orientationSheafCornerMap_def, Iso.app_inv, ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, Functor.map_comp,
    stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfEq_inv_app_of_comp_eq_assoc,
    ← TopCat.Sheaf.stalkPullbackIso_hom_naturality_assoc]

open _root_.TopCat.Sheaf Filter Module Opposite _root_.Topology TopologicalSpace in
/-- **The map through a face at a corner on a germ that comes from a class of the face.** Let
`(B, bB)`, `(F, bF)` and `(C, bC)` be as for `orientationSheafCornerMap`, with `d = n + 1`, inside
a `T₁` space `X`. Let `y` be a point of `C ∖ bC`, let `K` be a neighbourhood of `y` within `F`,
and let `P = (F ∖ K) ∪ bF` and `Q = F ∖ K`, read in `F`, and `B' = bF ∖ K`, read in `bF`; suppose
that the inclusion `(bF, bF ∖ K) ⟶ ((F ∖ K) ∪ bF, F ∖ K)` induces an isomorphism on `H_n` (as
`exists_isIso_biprodDesc_singularHomologyMap` provides). Let `s` be a section of the orientation
sheaf of `B` over an open set `U` containing `y`, and `α ∈ H_(n+1)(F, P; k)` such that at each
point `x` of the manifold interior of `F` that lies in `U` and not in `P`, the germ of `s` at `x`,
read in `H_(n+1)(B, B ∖ {x}; k)` through `orientationSheafStalkIsoOfMemInterior`, is the image
of `α` under the inclusion `(F, P) ⟶ (B, B ∖ {x})`. Let `γ ∈ H_n(C, C ∖ {y}; k)` have, in
`H_n(P, P ∖ {y}; k)`, the image of the connecting image `δ α ∈ H_n(P, Q; k)` of the triple
`(F, P, Q)`. Then the germ of `s` at `y`, sent to the stalk of the inverse image along `C → B`
(`TopCat.Sheaf.stalkPullbackIso`), then by the stalk map at `y` of `orientationSheafCornerMap`,
and read in `H_n(C, C ∖ {y}; k)` through `orientationSheafStalkIsoOfMemInterior` for the charts of
`hC`, is `γ`, with no sign. -/
theorem orientationSheafCornerMap_germ_eq_of_singularHomologyδOfSubset [T1Space X]
    (hB : IsManifoldBoundaryPair B bB d) (hF : IsManifoldBoundaryPair F bF d)
    (hC : IsManifoldBoundaryPair C bC (d - 1)) (hFB : F ⊆ B)
    (hFopen : IsOpen ((↑) ⁻¹' (F \ bF) : Set B)) (hCbF : C ⊆ bF)
    (hCopen : IsOpen ((↑) ⁻¹' (C \ bC) : Set bF)) {n : ℕ} (hd : d = n + 1) {K : Set X}
    {P Q : Set F} (hQP : Q ⊆ P) {B' : Set bF}
    (hP : ∀ x : F, x ∈ P ↔ (x : X) ∉ K ∨ (x : X) ∈ bF) (hQ : ∀ x : F, x ∈ Q ↔ (x : X) ∉ K)
    (hB' : ∀ b : bF, b ∈ B' ↔ (b : X) ∉ K)
    (hiso : IsIso (TopPair.singularHomologyMap (TopPair.ofInclusionMap (X := TopCat.of X)
      (Y := TopCat.of X) (s := bF \ K) (t := bF) (s' := F \ K) (t' := (F \ K) ∪ bF)
      Set.sdiff_subset Set.subset_union_left (ContinuousMap.inclusion Set.subset_union_right)
      fun _ hx ↦ ⟨hF.subset hx.1, hx.2⟩) (ModuleCat.of k k) n))
    (y : C) (hy : (y : X) ∉ bC) (hK : K ∈ 𝓝[F] (y : X)) {U : Opens B}
    (s : (hB.orientationSheaf k).presheaf.obj (op U))
    (hyU : TopCat.ofHom (ContinuousMap.inclusion (hCbF.trans (hF.subset.trans hFB))) y ∈ U)
    (α : ↑((TopPair.ofSubset (X := TopCat.of F) P).singularHomology (ModuleCat.of k k) (n + 1)))
    (γ : ↑(localHomology (ModuleCat.of k k) ({y} : Set C) n))
    (hs : letI := hB.chartedSpace
      letI := hF.chartedSpace
      ∀ (x : (modelWithCornersHalfSpaceOrSelf.{w} d.toNat).interior F)
        (hxU : TopCat.ofHom (ContinuousMap.inclusion hFB) x.val ∈ U) (hxP : x.val ∉ P),
        hB.orientationSheafGermLocalHomology k (m := n + 1) (by omega) U
            ⟨_, inclusion_mem_interior _ hF hFB hFopen finrank_ulift_euclideanSpace_fin x⟩ hxU s =
          TopPair.singularHomologyMap (TopPair.ofSubsetMap
            (TopCat.ofHom (ContinuousMap.inclusion hFB))
            (B' := ({ContinuousMap.inclusion hFB x.val} : Set B)ᶜ)
            (fun _ hz hzx ↦ hxP (Set.inclusion_injective hFB hzx ▸ hz)))
            (ModuleCat.of k k) (n + 1) α)
    (hγ : localHomologyMap (ModuleCat.of k k) ((ContinuousMap.inclusion hF.subset).codRestrict P
          fun b ↦ (hP _).2 (Or.inr b.property)) (S := {Set.inclusion hCbF y})
        (T := {((ContinuousMap.inclusion hF.subset).codRestrict P
          (fun b ↦ (hP _).2 (Or.inr b.property)) (Set.inclusion hCbF y))})
        (((ContinuousMap.inclusion hF.subset).preimage_codRestrict_singleton _ _ _).subset.trans
          (ContinuousMap.preimage_inclusion_singleton hF.subset _).le) n
        (localHomologyMap (ModuleCat.of k k) (ContinuousMap.inclusion hCbF)
          (ContinuousMap.preimage_inclusion_singleton hCbF y).le n γ) =
      TopPair.singularHomologyMap ((TopPair.ofSubsetPreimageValIso hQP).inv ≫
        TopPair.ofSubsetMap (X := TopCat.of P) (B := Subtype.val ⁻¹' Q)
          (B' := ({((ContinuousMap.inclusion hF.subset).codRestrict P
            (fun b ↦ (hP _).2 (Or.inr b.property)) (Set.inclusion hCbF y))}ᶜ : Set P)) (𝟙 _)
          fun x hx h ↦ (hQ _).1 hx (by
            rw [Set.mem_singleton_iff] at h; subst h; rw [ContinuousMap.coe_codRestrict_apply]
            exact mem_of_mem_nhdsWithin (hF.subset (hCbF y.property)) hK))
        (ModuleCat.of k k) n
        (TopTriple.singularHomologyδOfSubset (ModuleCat.of k k) (X := TopCat.of F) hQP (n + 1) n
          rfl α)) :
    letI := hC.chartedSpace
    ((hB.orientationSheaf k).presheaf.germ U _ hyU ≫
      (TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.inclusion (hCbF.trans (hF.subset.trans hFB))))
        (hB.orientationSheaf k) y).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map
        (orientationSheafCornerMap k hB hF hC hFB hFopen hCbF hCopen).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map
        (eqToHom (hC.orientationSheaf_def k)).hom ≫
      (orientationSheafStalkIsoOfMemInterior k C
        (modelWithCornersHalfSpaceOrSelf.{w} (d - 1).toNat)
        ⟨y, by rw [hC.interior_chartedSpace]; exact hy⟩).hom ≫
      eqToHom (congrArg (localHomology (ModuleCat.of k k) ({y} : Set C))
        (show finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin (d - 1).toNat))) = n by
          rw [finrank_ulift_euclideanSpace_fin]; omega))) s = γ := by
  subst hd
  let := hB.chartedSpace
  have := hF.t2Space_boundary
  have hyK : (y : X) ∈ K := mem_of_mem_nhdsWithin (hF.subset (hCbF y.property)) hK
  obtain ⟨β, hβ, hβγ⟩ :=
    TopTriple.exists_singularHomologyMap_ofSubsetInnerPairMap_eq_singularHomologyδOfSubset
      (ModuleCat.of k k) hF.subset hCbF hQP hP hQ hB' hiso y hK α γ hγ
  -- the section of the orientation sheaf of `F` given by `s`
  let sB := (eqToHom (hB.orientationSheaf_def k)).hom.app (op U) s
  let ιFB := TopCat.ofHom (ContinuousMap.inclusion hFB)
  let sF := (hF.orientationSheafRestrictMap k
      (modelWithCornersHalfSpaceOrSelf.{w} (n + 1 : ℤ).toNat) hFB hFopen
      finrank_ulift_euclideanSpace_fin).hom.app (op ((Opens.map ιFB).obj U))
    ((pullbackPushforwardUnit ιFB (SymplecticGeometry.orientationSheaf k B
      (modelWithCornersHalfSpaceOrSelf.{w} (n + 1 : ℤ).toNat))).app (op U) sB)
  have hgerm : ∀ (z : F) (hz : ιFB z ∈ U),
      (hF.orientationSheaf k).presheaf.germ ((Opens.map ιFB).obj U) z hz sF =
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) z).map
          (hF.orientationSheafRestrictMap k
            (modelWithCornersHalfSpaceOrSelf.{w} (n + 1 : ℤ).toNat) hFB hFopen
            finrank_ulift_euclideanSpace_fin).hom
          ((stalkPullbackIso (ModuleCat.{w} k) ιFB (SymplecticGeometry.orientationSheaf k B
              (modelWithCornersHalfSpaceOrSelf.{w} (n + 1 : ℤ).toNat)) z).hom
            ((SymplecticGeometry.orientationSheaf k B
              (modelWithCornersHalfSpaceOrSelf.{w} (n + 1 : ℤ).toNat)).presheaf.germ U _ hz
              sB)) := by
    intro z hz
    rw [germ_stalkPullbackIso_hom_apply, TopCat.Presheaf.stalkFunctor_map_germ_apply]
  have hgerm' : ∀ (z : F) (hz : ιFB z ∈ U),
      (hF.orientationSheaf k).presheaf.germ ((Opens.map ιFB).obj U) z hz sF =
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) z).map
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k) ιFB).map
              (eqToHom (hB.orientationSheaf_def k)) ≫
            hF.orientationSheafRestrictMap k
              (modelWithCornersHalfSpaceOrSelf.{w} (n + 1 : ℤ).toNat) hFB hFopen
              finrank_ulift_euclideanSpace_fin).hom
          ((stalkPullbackIso (ModuleCat.{w} k) ιFB (hB.orientationSheaf k) z).hom
            ((hB.orientationSheaf k).presheaf.germ U _ hz s)) := by
    intro z hz
    rw [hgerm, ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp,
      ConcreteCategory.comp_apply]
    congr 1
    rw [← ConcreteCategory.comp_apply
      ((stalkPullbackIso (ModuleCat.{w} k) ιFB (hB.orientationSheaf k) z).hom),
      ← TopCat.Sheaf.stalkPullbackIso_hom_naturality, ConcreteCategory.comp_apply]
    congr 1
    exact (TopCat.Presheaf.stalkFunctor_map_germ_apply _ _ _ _ _).symm
  -- near `y`, every point of `F` lies in `K`
  have hKy : ∀ᶠ x : F in 𝓝 (Set.inclusion hF.subset (Set.inclusion hCbF y)), (x : X) ∈ K :=
    (eventually_nhds_subtype_iff F _ (· ∈ K)).2 hK
  have key := orientationSheafBoundaryIso_germ_eq_of_singularHomologyδOfSubset k hF (d := n) rfl
    sF hQP α β (fun z hz ↦ (hP z).2 (Or.inr hz)) (fun b hb ↦ (hQ _).2 ((hB' b).1 hb)) hβ ?_
    (Set.inclusion hCbF y) hyU (fun h ↦ (hB' _).1 h hyK)
    (hKy.mono fun x hx hxP ↦ ((hP x).1 hxP).resolve_left (not_not.2 hx))
    (hKy.mono fun x hx hxQ ↦ absurd hx ((hQ x).1 hxQ))
  · let := hC.chartedSpace
    let := hF.boundary.chartedSpace
    let yC : (modelWithCornersHalfSpaceOrSelf.{w} ((n + 1 : ℤ) - 1).toNat).interior C :=
      ⟨y, by rw [hC.interior_chartedSpace]; exact hy⟩
    have hd : finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin ((n + 1 : ℤ) - 1).toNat))) = n := by
      rw [finrank_ulift_euclideanSpace_fin]; omega
    have := isIso_localHomologyMap_inclusion k hC hCbF hCopen yC n
    refine (ModuleCat.mono_iff_injective (localHomologyMap (ModuleCat.of k k)
      (ContinuousMap.inclusion hCbF) (ContinuousMap.preimage_inclusion_singleton hCbF y).subset
      n)).1 inferInstance ?_
    rw [← hβγ, ← key, ← ConcreteCategory.comp_apply]
    simp only [Category.assoc]
    rw [stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafCornerMap_assoc,
      stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafBoundaryMap_assoc]
    rw [
    stalkPullbackIso_hom_comp_stalkFunctor_map_orientationSheafRestrictMap_hom_comp_localHomologyMap
      k _ hC hCbF hCopen _ yC hd hd, ConcreteCategory.comp_apply _ _ sF, hgerm' _ hyU]
    -- `rfl`: the two sides differ only in how they write the points `y ∈ F` and `y ∈ bF`
    -- (through `TopCat.ofHom` of an inclusion or through `Set.inclusion`), which are equal by
    -- unfolding, and in the `eqToHom`s between the stalks at these equal points
    rfl
  · intro x hxU hxP
    refine orientationSheafRestrictMap_app_germ_eq_of_singularHomologyMap k
      (modelWithCornersHalfSpaceOrSelf.{w} (n + 1 : ℤ).toNat) hF hFB hFopen
      finrank_ulift_euclideanSpace_fin sB α fun x hxU hxP ↦ by
        refine Eq.trans ?_ (hs x hxU hxP)
        simp only [orientationSheafGermLocalHomology_eq, ConcreteCategory.comp_apply, sB,
          TopCat.hom_ofHom]
      x hxU hxP

omit [T2Space B] [T2Space F] in
open _root_.Topology in
/-- **Local homology of a stratum and of `(F ∖ K) ∪ bF` at an interior point.** Let `bF ⊆ F` be
subsets of a `T₁` space `X`, with `bF` Hausdorff, and `(C, bC)` a Hausdorff manifold with
boundary with `C ⊆ bF` and `C ∖ bC` open in `bF`. Let `y` be a point of `C ∖ bC`, `K` a
neighbourhood of `y` within `F`, and `P = (F ∖ K) ∪ bF`, read in `F`. Then the map
`H_n(C, C ∖ {y}; k) ⟶ H_n(P, P ∖ {y}; k)` of the inclusion `C → bF` followed by the inclusion
`bF → P` is an isomorphism: it is the composite of `isIso_localHomologyMap_inclusion`
(excision in `bF` around the interior point `y` of `C`) and
`isIso_localHomologyMap_codRestrict_inclusion` (near `y` the points of `P` lie in `bF`). -/
theorem isIso_localHomologyMap_inclusion_comp_codRestrict [T1Space X] [T2Space bF]
    (hbF : bF ⊆ F) (hC : IsManifoldBoundaryPair C bC d) (hCbF : C ⊆ bF)
    (hCopen : IsOpen ((↑) ⁻¹' (C \ bC) : Set bF)) {K : Set X} {P : Set F}
    (hP : ∀ x : F, x ∈ P ↔ (x : X) ∉ K ∨ (x : X) ∈ bF) (y : C) (hy : (y : X) ∉ bC)
    (hK : K ∈ 𝓝[F] (y : X)) (n : ℕ) :
    IsIso (localHomologyMap (ModuleCat.of k k) (ContinuousMap.inclusion hCbF)
        (ContinuousMap.preimage_inclusion_singleton hCbF y).le n ≫
      localHomologyMap (ModuleCat.of k k) ((ContinuousMap.inclusion hbF).codRestrict P
          fun b ↦ (hP _).2 (Or.inr b.property)) (S := {Set.inclusion hCbF y})
        (T := {((ContinuousMap.inclusion hbF).codRestrict P
          (fun b ↦ (hP _).2 (Or.inr b.property)) (Set.inclusion hCbF y))})
        (((ContinuousMap.inclusion hbF).preimage_codRestrict_singleton _ _ _).subset.trans
          (ContinuousMap.preimage_inclusion_singleton hbF _).le) n) := by
  have := isIso_localHomologyMap_inclusion k hC hCbF hCopen
    (letI := hC.chartedSpace; ⟨y, by rw [hC.interior_chartedSpace]; exact hy⟩) n
  have := isIso_localHomologyMap_codRestrict_inclusion (ModuleCat.of k k) hbF hP
    (Set.inclusion hCbF y) hK n
  infer_instance

omit [T2Space B] in
open Filter _root_.Topology in
/-- **A class of the stratum for the connecting image of a class of the face.** Let `(F, bF)` be
a Hausdorff manifold with boundary in a `T₁` space `X`, and `(C, bC)` a Hausdorff manifold with
boundary of dimension `d - 1` with `C ⊆ bF` and `C ∖ bC` open in `bF`. Let `y` be a point of
`C ∖ bC`, `K` a neighbourhood of `y` within `F`, and `P = (F ∖ K) ∪ bF` and `Q = F ∖ K`, read in
`F`. Since the map `H_n(C, C ∖ {y}; k) ⟶ H_n(P, P ∖ {y}; k)` of the inclusions `C → bF → P`
is an isomorphism (`isIso_localHomologyMap_inclusion_comp_codRestrict`), every
`α ∈ H_(n+1)(F, P; k)` has a class `γ ∈ H_n(C, C ∖ {y}; k)` whose image in
`H_n(P, P ∖ {y}; k)` is that of the connecting image `δ α ∈ H_n(P, Q; k)` of the triple
`(F, P, Q)`: the hypothesis `hγ` of
`orientationSheafCornerMap_germ_eq_of_singularHomologyδOfSubset`, in the same form. -/
theorem exists_localHomologyMap_eq_singularHomologyδOfSubset [T1Space X]
    (hF : IsManifoldBoundaryPair F bF d) (hC : IsManifoldBoundaryPair C bC (d - 1))
    (hCbF : C ⊆ bF) (hCopen : IsOpen ((↑) ⁻¹' (C \ bC) : Set bF)) {n : ℕ} {K : Set X}
    {P Q : Set F} (hQP : Q ⊆ P) (hP : ∀ x : F, x ∈ P ↔ (x : X) ∉ K ∨ (x : X) ∈ bF)
    (hQ : ∀ x : F, x ∈ Q ↔ (x : X) ∉ K) (y : C) (hy : (y : X) ∉ bC) (hK : K ∈ 𝓝[F] (y : X))
    (α : ↑((TopPair.ofSubset (X := TopCat.of F) P).singularHomology (ModuleCat.of k k) (n + 1))) :
    ∃ γ : ↑(localHomology (ModuleCat.of k k) ({y} : Set C) n),
      localHomologyMap (ModuleCat.of k k) ((ContinuousMap.inclusion hF.subset).codRestrict P
          fun b ↦ (hP _).2 (Or.inr b.property)) (S := {Set.inclusion hCbF y})
        (T := {((ContinuousMap.inclusion hF.subset).codRestrict P
          (fun b ↦ (hP _).2 (Or.inr b.property)) (Set.inclusion hCbF y))})
        (((ContinuousMap.inclusion hF.subset).preimage_codRestrict_singleton _ _ _).subset.trans
          (ContinuousMap.preimage_inclusion_singleton hF.subset _).le) n
        (localHomologyMap (ModuleCat.of k k) (ContinuousMap.inclusion hCbF)
          (ContinuousMap.preimage_inclusion_singleton hCbF y).le n γ) =
      TopPair.singularHomologyMap ((TopPair.ofSubsetPreimageValIso hQP).inv ≫
        TopPair.ofSubsetMap (X := TopCat.of P) (B := Subtype.val ⁻¹' Q)
          (B' := ({((ContinuousMap.inclusion hF.subset).codRestrict P
            (fun b ↦ (hP _).2 (Or.inr b.property)) (Set.inclusion hCbF y))}ᶜ : Set P)) (𝟙 _)
          fun x hx h ↦ (hQ _).1 hx (by
            rw [Set.mem_singleton_iff] at h; subst h; rw [ContinuousMap.coe_codRestrict_apply]
            exact mem_of_mem_nhdsWithin (hF.subset (hCbF y.property)) hK))
        (ModuleCat.of k k) n
        (TopTriple.singularHomologyδOfSubset (ModuleCat.of k k) (X := TopCat.of F) hQP (n + 1) n
          rfl α) := by
  have := hF.t2Space_boundary
  have := isIso_localHomologyMap_inclusion_comp_codRestrict k hF.subset hC hCbF hCopen hP y hy hK n
  simp_rw [← ConcreteCategory.comp_apply]
  exact (ConcreteCategory.bijective_of_isIso _).2 _

omit [T2Space F] in
open _root_.TopCat.Sheaf Module Opposite TopologicalSpace in
/-- **Near a corner, a face component of a class of the base has the germs of the section.**
Let `(B, bB)` be a Hausdorff manifold with boundary of dimension `d = n + 1` in `X`, and
`(F, bF)` a manifold with boundary of the same dimension with `F ⊆ B` and `F ∖ bF` open
in `B`. Let `F' ⊆ B` with `bF' ⊆ F'`, and `Cr ⊆ bF` with `bF ∩ K ⊆ Cr`, `bF' ∩ K ⊆ Cr` and
`K ∩ F ∩ F' ⊆ Cr` (at a corner `Cr` of two faces `F` and `F'`, with `K` as
`exists_isIso_biprodDesc_singularHomologyMap` gives it inside a neighbourhood `W` of a point
of `Cr` with `W ∩ F ∩ F' ⊆ Cr`). Let `s` be a section of the orientation sheaf of `B` over an
open set `U`, `P` a subset of `B` that misses `K`, and `β ∈ H_(n+1)(B, P; k)` whose image in
`H_(n+1)(B, B ∖ {x}; k)` is the germ of `s` at each point `x` of the manifold interior of `B`
that lies in `U` and not in `P`. Let
`α ∈ H_(n+1)(F, (F ∖ K) ∪ bF; k)` and `α' ∈ H_(n+1)(F', (F' ∖ K) ∪ bF'; k)` have images in
`H_(n+1)(B, (B ∖ K) ∪ (Cr ∩ K); k)` that add up to the image of `β`; the components of the image
of `β` under the inverse of the isomorphism of `exists_isIso_biprodDesc_singularHomologyMap` are
such classes. Then `α`, read on the pair `(F, (F ∖ K) ∪ bF)` of subsets of `F`, has the germs of
`s`: at each point `x` of the manifold interior of `F` that lies in `U`, in `K` and not in `bF`,
the germ of `s` at `x` is the image of `α` under `(F, (F ∖ K) ∪ bF) ⟶ (B, B ∖ {x})`. This is the
hypothesis `hs` of `orientationSheafCornerMap_germ_eq_of_singularHomologyδOfSubset` for the face
`F`, with its `P` the preimage of `(F ∖ K) ∪ bF` in `F`; the same statement with the faces
exchanged gives it for `F'` and `α'`. -/
theorem germ_eq_singularHomologyMap_of_add_eq (hB : IsManifoldBoundaryPair B bB d)
    (hF : IsManifoldBoundaryPair F bF d) (hFB : F ⊆ B)
    (hFopen : IsOpen ((↑) ⁻¹' (F \ bF) : Set B)) {F' bF' Cr K : Set X} (hF'B : F' ⊆ B)
    (hbF'F' : bF' ⊆ F') (hCbF : Cr ⊆ bF) (hbFK : bF ∩ K ⊆ Cr) (hbF'K : bF' ∩ K ⊆ Cr)
    (hKC : K ∩ F ∩ F' ⊆ Cr) {n : ℕ} (hd : d = n + 1) {U : Opens B}
    (s : (hB.orientationSheaf k).presheaf.obj (op U))
    (α : ↑((TopPair.ofInclusion (X := TopCat.of X)
      (Set.union_subset Set.sdiff_subset hF.subset : (F \ K) ∪ bF ⊆ F)).singularHomology
        (ModuleCat.of k k) (n + 1)))
    (α' : ↑((TopPair.ofInclusion (X := TopCat.of X)
      (Set.union_subset Set.sdiff_subset hbF'F' : (F' \ K) ∪ bF' ⊆ F')).singularHomology
        (ModuleCat.of k k) (n + 1)))
    {P : Set B} (hPK : ∀ y : B, y ∈ P → (y : X) ∉ K)
    (β : ↑((TopPair.ofSubset (X := TopCat.of B) P).singularHomology (ModuleCat.of k k) (n + 1)))
    (hαβ : TopPair.singularHomologyMap (TopPair.cornerFaceInclusion hFB hF.subset
          (hCbF.trans (hF.subset.trans hFB)) hbFK) (ModuleCat.of k k) (n + 1) α +
        TopPair.singularHomologyMap (TopPair.cornerFaceInclusion hF'B hbF'F'
          (hCbF.trans (hF.subset.trans hFB)) hbF'K) (ModuleCat.of k k) (n + 1) α' =
      TopPair.singularHomologyMap ((TopPair.ofSubsetMap (𝟙 (TopCat.of B))
          (B' := Subtype.val ⁻¹' ((B \ K) ∪ (Cr ∩ K))) fun y hy ↦ Or.inl ⟨y.property, hPK y hy⟩) ≫
        (TopPair.ofSubsetPreimageValIso (X := TopCat.of X)
          (Set.union_subset Set.sdiff_subset (Set.inter_subset_left.trans
            (hCbF.trans (hF.subset.trans hFB))))).hom) (ModuleCat.of k k) (n + 1) β)
    (hβ : letI := hB.chartedSpace
      ∀ (x : (modelWithCornersHalfSpaceOrSelf.{w} d.toNat).interior B) (hxU : x.val ∈ U)
        (hxP : x.val ∉ P),
        hB.orientationSheafGermLocalHomology k (m := n + 1) (by omega) U x hxU s =
          TopPair.singularHomologyMap
            (TopPair.ofSubsetMap (𝟙 (TopCat.of B)) (Set.subset_compl_singleton_iff.2 hxP))
            (ModuleCat.of k k) (n + 1) β) :
    letI := hB.chartedSpace
    letI := hF.chartedSpace
    ∀ (x : (modelWithCornersHalfSpaceOrSelf.{w} d.toNat).interior F)
      (hxU : TopCat.ofHom (ContinuousMap.inclusion hFB) x.val ∈ U)
      (hxP : x.val ∉ (Subtype.val ⁻¹' ((F \ K) ∪ bF) : Set F)),
      hB.orientationSheafGermLocalHomology k (m := n + 1) (by omega) U
          ⟨_, inclusion_mem_interior _ hF hFB hFopen finrank_ulift_euclideanSpace_fin x⟩ hxU s =
        TopPair.singularHomologyMap (TopPair.ofSubsetMap
          (TopCat.ofHom (ContinuousMap.inclusion hFB))
          (B' := ({ContinuousMap.inclusion hFB x.val} : Set B)ᶜ)
          (fun _ hz hzx ↦ hxP (Set.inclusion_injective hFB hzx ▸ hz)))
          (ModuleCat.of k k) (n + 1)
          (TopPair.singularHomologyMap (TopPair.ofSubsetPreimageValIso (X := TopCat.of X)
            (Set.union_subset Set.sdiff_subset hF.subset : (F \ K) ∪ bF ⊆ F)).inv
            (ModuleCat.of k k) (n + 1) α) := by
  let := hB.chartedSpace
  let := hF.chartedSpace
  intro x hxU hxP
  have hxK : (x.val : X) ∈ K := by
    by_contra h
    exact hxP (Or.inl ⟨x.val.property, h⟩)
  have hxbF : (x.val : X) ∉ bF := fun h ↦ hxP (Or.inr h)
  exact (hβ ⟨_, inclusion_mem_interior _ hF hFB hFopen finrank_ulift_euclideanSpace_fin x⟩ hxU
    fun h ↦ hPK _ h hxK).trans (TopPair.singularHomologyMap_ofSubsetMap_eq_of_add_eq
      (ModuleCat.of k k) hFB hF'B hF.subset hbF'F' (hCbF.trans (hF.subset.trans hFB)) hbFK hbF'K
      α α' hPK β hαβ _ hxK
      (fun h ↦ hxbF (hCbF h))
      (fun h ↦ hxbF (hCbF (hKC ⟨⟨hxK, x.val.property⟩, h⟩)))).symm

open _root_.TopCat.Sheaf _root_.Topology in
/-- **At a corner of codimension two, the maps through the two faces differ by a sign.** In a
Hausdorff space `X`, let `B` be a manifold of dimension `d` without boundary, `(F, bF)` and
`(F', bF')` manifolds with boundary of dimension `d` with `F, F' ⊆ B` and `F ∖ bF`, `F' ∖ bF'`
open in `B`, and `(C, bC)` a manifold with boundary of dimension `d - 1` with `C ⊆ bF ∩ bF'`,
and with `C ∖ bC` open in `bF` and in `bF'`. Let `y` be a point of `C ∖ bC` with a neighbourhood
`W` in `X` such that `W ∩ B ⊆ F ∪ F'` and `W ∩ F ∩ F' ⊆ C`. Then at `y` the stalk map of
`orientationSheafCornerMap` through `F'` is minus that through `F`, for the convention of the
boundary isomorphism [Pardon2016, Definition A.6.2]. -/
theorem stalkFunctor_map_orientationSheafCornerMap_eq_neg [T2Space X]
    (hB : IsManifoldBoundaryPair B ∅ d) (hF : IsManifoldBoundaryPair F bF d)
    {F' bF' : Set X} (hF' : IsManifoldBoundaryPair F' bF' d)
    (hC : IsManifoldBoundaryPair C bC (d - 1)) (hFB : F ⊆ B)
    (hFopen : IsOpen ((↑) ⁻¹' (F \ bF) : Set B)) (hF'B : F' ⊆ B)
    (hF'open : IsOpen ((↑) ⁻¹' (F' \ bF') : Set B)) (hCbF : C ⊆ bF)
    (hCopen : IsOpen ((↑) ⁻¹' (C \ bC) : Set bF)) (hCbF' : C ⊆ bF')
    (hCopen' : IsOpen ((↑) ⁻¹' (C \ bC) : Set bF')) (y : C) (hy : (y : X) ∉ bC) {W : Set X}
    (hW : W ∈ 𝓝 (y : X)) (hWB : W ∩ B ⊆ F ∪ F') (hWC : W ∩ F ∩ F' ⊆ C) :
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map
        (orientationSheafCornerMap k hB hF' hC hF'B hF'open hCbF' hCopen').hom =
      -(TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map
        (orientationSheafCornerMap k hB hF hC hFB hFopen hCbF hCopen).hom := by
  obtain ⟨n, hd⟩ : ∃ n : ℕ, d = n + 1 :=
    ⟨(d - 1).toNat, by have := hF.one_le_of_mem (hCbF y.property); omega⟩
  have hCB : C ⊆ B := hCbF.trans (hF.subset.trans hFB)
  -- the germs at `y` are read in `H_n(C, C ∖ {y}; k)` by an isomorphism
  let e : (hC.orientationSheaf k).presheaf.stalk y ⟶
      localHomology (ModuleCat.of k k) ({y} : Set C) n :=
    letI := hC.chartedSpace
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map
        (eqToHom (hC.orientationSheaf_def k)).hom ≫
      (orientationSheafStalkIsoOfMemInterior k C
        (modelWithCornersHalfSpaceOrSelf.{w} (d - 1).toNat)
        ⟨y, by rw [hC.interior_chartedSpace]; exact hy⟩).hom ≫
      eqToHom (congrArg (localHomology (ModuleCat.of k k) ({y} : Set C))
        (show Module.finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin (d - 1).toNat))) = n by
          rw [Module.finrank_ulift_euclideanSpace_fin]; omega))
  have : Mono e := by dsimp only [e]; infer_instance
  rw [← cancel_mono e, ← cancel_epi (stalkPullbackIso (ModuleCat.{w} k)
    (TopCat.ofHom (ContinuousMap.inclusion hCB)) (hB.orientationSheaf k) y).hom]
  refine TopCat.Presheaf.stalk_hom_ext_of_isInducing
    (f := TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩) Topology.IsInducing.subtypeVal _
    fun V hyV ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  -- a compact neighbourhood `K` of `y` inside `V ∩ W` on which the classes split along the faces
  obtain ⟨K, hK, hK', hKc, hKB, hKy, hKN, hsplit, hiso, hiso'⟩ :=
    hB.exists_isIso_biprodDesc_singularHomologyMap (ModuleCat.of k k) hF hF' hFB hF'B hCbF hCbF'
      y.property hW hWB hWC (N := V ∩ W) (Filter.inter_mem (V.isOpen.mem_nhds hyV) hW)
  have hKC : K ∩ F ∩ F' ⊆ C := fun x hx ↦ hWC ⟨⟨(hKN hx.1.1).2, hx.1.2⟩, hx.2⟩
  -- a class `β` of `B` with the germs of `s` on `K`, and its two face components `α`, `α'`
  obtain ⟨β, hβ⟩ := hB.exists_singularHomology_eq_germ_orientationSheaf k hd s hKc hKB
    (fun x hx ↦ (hKN hx).1)
    (P := {x | (x : X) ∉ K}) fun x ↦ by simp
  have hPK : ∀ x : B, x ∈ {x : B | (x : X) ∉ K} → (x : X) ∉ K := fun _ h ↦ h
  have hsplit := hsplit (n + 1)
  set f := TopPair.singularHomologyMap (TopPair.cornerFaceInclusion hFB hF.subset hCB
    (hK.subset.trans Set.inter_subset_left)) (ModuleCat.of k k) (n + 1)
  set f' := TopPair.singularHomologyMap (TopPair.cornerFaceInclusion hF'B hF'.subset hCB
    (hK'.subset.trans Set.inter_subset_left)) (ModuleCat.of k k) (n + 1)
  set z := TopPair.singularHomologyMap ((TopPair.ofSubsetMap (𝟙 (TopCat.of B))
      (B' := Subtype.val ⁻¹' ((B \ K) ∪ (C ∩ K))) fun y hy ↦ Or.inl ⟨y.property, hPK y hy⟩) ≫
    (TopPair.ofSubsetPreimageValIso (X := TopCat.of X)
      (Set.union_subset Set.sdiff_subset (Set.inter_subset_left.trans hCB))).hom)
    (ModuleCat.of k k) (n + 1) β
  obtain ⟨α, α', hαβ⟩ : ∃ α α', f α + f' α' = z := by
    obtain ⟨p, hp⟩ := (ConcreteCategory.bijective_of_isIso (Limits.biprod.desc f f')).2 z
    rw [← hp, Limits.biprod.desc_eq]
    simp only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply, LinearMap.comp_apply]
    -- `rfl`: `ConcreteCategory.hom` of a morphism of modules is its `ModuleCat.Hom.hom`
    exact ⟨_, _, rfl⟩
  have hKF : K ∈ 𝓝[F] (y : X) := nhdsWithin_mono _ hFB hKy
  have hKF' : K ∈ 𝓝[F'] (y : X) := nhdsWithin_mono _ hF'B hKy
  -- the face `F`
  have hs := germ_eq_singularHomologyMap_of_add_eq k hB hF hFB hFopen hF'B hF'.subset hCbF
    (hK.subset.trans Set.inter_subset_left) (hK'.subset.trans Set.inter_subset_left) hKC hd s
    α α' hPK β hαβ hβ
  obtain ⟨γ, hγ⟩ := exists_localHomologyMap_eq_singularHomologyδOfSubset k hF hC hCbF hCopen
    (P := Subtype.val ⁻¹' ((F \ K) ∪ bF)) (Q := Subtype.val ⁻¹' (F \ K))
    (Set.preimage_mono Set.subset_union_left) (fun _ ↦ by simp)
    (fun _ ↦ by simp) y hy hKF (TopPair.singularHomologyMap
      (TopPair.ofSubsetPreimageValIso (X := TopCat.of X)
        (Set.union_subset Set.sdiff_subset hF.subset : (F \ K) ∪ bF ⊆ F)).inv
      (ModuleCat.of k k) (n + 1) α)
  have h := orientationSheafCornerMap_germ_eq_of_singularHomologyδOfSubset k hB hF hC hFB hFopen
    hCbF hCopen hd (Set.preimage_mono Set.subset_union_left) (fun _ ↦ by simp)
    (fun _ ↦ by simp) (B' := {b | (b : X) ∉ K}) (fun _ ↦ Iff.rfl) (hiso n) y hy hKF
    s hyV _ γ hs hγ
  -- the face `F'`
  have hs' := germ_eq_singularHomologyMap_of_add_eq k hB hF' hF'B hF'open hFB hF.subset hCbF'
    (hK'.subset.trans Set.inter_subset_left) (hK.subset.trans Set.inter_subset_left)
    (fun x hx ↦ hKC ⟨⟨hx.1.1, hx.2⟩, hx.1.2⟩) hd s α' α hPK β ((add_comm _ _).trans hαβ) hβ
  obtain ⟨γ', hγ'⟩ := exists_localHomologyMap_eq_singularHomologyδOfSubset k hF' hC hCbF'
    hCopen' (P := Subtype.val ⁻¹' ((F' \ K) ∪ bF')) (Q := Subtype.val ⁻¹' (F' \ K))
    (Set.preimage_mono Set.subset_union_left) (fun _ ↦ by simp)
    (fun _ ↦ by simp) y hy hKF' (TopPair.singularHomologyMap
      (TopPair.ofSubsetPreimageValIso (X := TopCat.of X)
        (Set.union_subset Set.sdiff_subset hF'.subset : (F' \ K) ∪ bF' ⊆ F')).inv
      (ModuleCat.of k k) (n + 1) α')
  have h' := orientationSheafCornerMap_germ_eq_of_singularHomologyδOfSubset k hB hF' hC hF'B
    hF'open hCbF' hCopen' hd (Set.preimage_mono Set.subset_union_left)
    (fun _ ↦ by simp) (fun _ ↦ by simp) (B' := {b | (b : X) ∉ K})
    (fun _ ↦ Iff.rfl) (hiso' n) y hy hKF' s hyV _ γ' hs' hγ'
  -- the two classes of `C` are opposite
  have hneg := TopPair.eq_neg_of_singularHomologyδOfSubset_of_add_eq (ModuleCat.of k k) hFB hF'B
    hF.subset hF'.subset hCbF hCbF' (hK.subset.trans Set.inter_subset_left)
    (hK'.subset.trans Set.inter_subset_left) α α' hPK β hαβ y hKy γ γ' hγ hγ'
  simp only [Preadditive.neg_comp, Preadditive.comp_neg, ModuleCat.hom_neg, LinearMap.neg_apply]
  exact h'.trans (hneg.trans (congrArg Neg.neg h.symm))

open _root_.Topology in
/-- **At a corner of codimension two, the maps through the two faces differ by a sign.** In the
setting of `stalkFunctor_map_orientationSheafCornerMap_eq_neg`, suppose that every point `y` of
`C ∖ bC` has a neighbourhood `W` in `X` with `W ∩ B ⊆ F ∪ F'` and `W ∩ F ∩ F' ⊆ C`. Then the
morphism `orientationSheafCornerMap` through `F'` is minus that through `F`. Both are morphisms
into the orientation sheaf of `C`, so it is enough to compare their stalk maps at the points of
`C ∖ bC` (`orientationSheaf_hom_ext`). -/
theorem orientationSheafCornerMap_eq_neg [T2Space X]
    (hB : IsManifoldBoundaryPair B ∅ d) (hF : IsManifoldBoundaryPair F bF d)
    {F' bF' : Set X} (hF' : IsManifoldBoundaryPair F' bF' d)
    (hC : IsManifoldBoundaryPair C bC (d - 1)) (hFB : F ⊆ B)
    (hFopen : IsOpen ((↑) ⁻¹' (F \ bF) : Set B)) (hF'B : F' ⊆ B)
    (hF'open : IsOpen ((↑) ⁻¹' (F' \ bF') : Set B)) (hCbF : C ⊆ bF)
    (hCopen : IsOpen ((↑) ⁻¹' (C \ bC) : Set bF)) (hCbF' : C ⊆ bF')
    (hCopen' : IsOpen ((↑) ⁻¹' (C \ bC) : Set bF'))
    (hW : ∀ y ∈ C \ bC, ∃ W ∈ 𝓝 y, W ∩ B ⊆ F ∪ F' ∧ W ∩ F ∩ F' ⊆ C) :
    orientationSheafCornerMap k hB hF' hC hF'B hF'open hCbF' hCopen' =
      -orientationSheafCornerMap k hB hF hC hFB hFopen hCbF hCopen := by
  refine hC.orientationSheaf_hom_ext k fun y hy ↦ ?_
  obtain ⟨W, hWy, hWB, hWC⟩ := hW y ⟨y.property, hy⟩
  rw [stalkFunctor_map_orientationSheafCornerMap_eq_neg k hB hF hF' hC hFB hFopen hF'B hF'open
    hCbF hCopen hCbF' hCopen' y hy hWy hWB hWC]
  -- instance search does not find Mathlib's `Additive` instance for the stalk functor here
  have := TopCat.instAdditivePresheafStalkFunctor (C := ModuleCat.{w} k) (X := TopCat.of C) y
  rw [← ObjectProperty.ι_map (f := -_), Functor.map_neg, Functor.map_neg, ObjectProperty.ι_map]

open _root_.TopCat.Sheaf in
/-- **The composite of two boundary maps through a face.** In a Hausdorff space `X`, let `(Y, B)`
be a manifold with boundary of dimension `n`, `(F, bF)` a manifold with boundary of dimension
`nF = n - 1` with `F ⊆ B` and `F ∖ bF` open in `B`, and `(C, bC)` a manifold with boundary of
dimension `nC = nF - 1` with `C ⊆ bF` and `C ∖ bC` open in `bF`. The dimensions are variables with
equations `hnF` and `hnC`, as for `orientationSheafBoundaryMap`, so that they may be given by
other terms. This is the morphism of sheaves of `k`-modules on
`C` from the inverse image of `hY.orientationSheaf k` along `C → Y` to `hC.orientationSheaf k`
made of the inverse image along `C → F` of the boundary map `orientationSheafBoundaryMap` from `Y`
to `F`, followed by the boundary map from `F` to `C`; the inverse images along `C → Y` and
`C → F → Y` are identified by `TopCat.Sheaf.pullbackCompIsoOfEq`. At a corner of codimension two
there is one such composite for each face containing `C`. -/
noncomputable def orientationSheafBoundaryMapComp [T2Space X] {Y : Set X} {n nF nC : ℤ}
    (hY : IsManifoldBoundaryPair Y B n) (hF : IsManifoldBoundaryPair F bF nF)
    (hC : IsManifoldBoundaryPair C bC nC) (hnF : nF = n - 1) (hnC : nC = nF - 1) (hFB : F ⊆ B)
    (hFopen : IsOpen ((↑) ⁻¹' (F \ bF) : Set B)) (hCbF : C ⊆ bF)
    (hCopen : IsOpen ((↑) ⁻¹' (C \ bC) : Set bF)) :
    (pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.inclusion
        ((hCbF.trans hF.subset).trans (hFB.trans hY.subset))))).obj (hY.orientationSheaf k) ⟶
      hC.orientationSheaf k :=
  ((pullbackCompIsoOfEq (ModuleCat.{w} k) (TopCat.ofHom_inclusion_comp_ofHom_inclusion
      (hCbF.trans hF.subset) (hFB.trans hY.subset))).app _).inv ≫
    (pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.inclusion
      (hCbF.trans hF.subset)))).map (orientationSheafBoundaryMap k hY hF hnF hFB hFopen) ≫
    orientationSheafBoundaryMap k hF hC hnC hCbF hCopen

omit [T2Space B] in
open _root_.TopCat.Sheaf in
/-- The composite `orientationSheafBoundaryMapComp` is the comparison of the inverse images along
`C → Y` and `C → F → Y`, then the inverse image along `C → F` of `orientationSheafBoundaryMap`
from `Y` to `F`, then `orientationSheafBoundaryMap` from `F` to `C`. -/
theorem orientationSheafBoundaryMapComp_def [T2Space X] {Y : Set X} {n nF nC : ℤ}
    (hY : IsManifoldBoundaryPair Y B n) (hF : IsManifoldBoundaryPair F bF nF)
    (hC : IsManifoldBoundaryPair C bC nC) (hnF : nF = n - 1) (hnC : nC = nF - 1) (hFB : F ⊆ B)
    (hFopen : IsOpen ((↑) ⁻¹' (F \ bF) : Set B)) (hCbF : C ⊆ bF)
    (hCopen : IsOpen ((↑) ⁻¹' (C \ bC) : Set bF)) :
    orientationSheafBoundaryMapComp k hY hF hC hnF hnC hFB hFopen hCbF hCopen =
      ((pullbackCompIsoOfEq (ModuleCat.{w} k) (TopCat.ofHom_inclusion_comp_ofHom_inclusion
          (hCbF.trans hF.subset) (hFB.trans hY.subset))).app _).inv ≫
        (pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.inclusion
          (hCbF.trans hF.subset)))).map (orientationSheafBoundaryMap k hY hF hnF hFB hFopen) ≫
        orientationSheafBoundaryMap k hF hC hnC hCbF hCopen :=
  (rfl)

open _root_.TopCat.Sheaf in
/-- **The composite of two boundary maps through a face as a map through the corner.** The
composite `orientationSheafBoundaryMapComp` through `F` is the comparison of the inverse images
along `C → Y` and `C → B → Y`, the inverse image along `C → B` of the boundary isomorphism
`orientationSheafBoundaryIso` of `(Y, B)`, and `orientationSheafCornerMap` through `F` for the
manifold `B` without boundary (`IsManifoldBoundaryPair.boundary`), for the dimensions `n - 1`
and `n - 1 - 1` of `F` and `C`, which that map needs. Both unfold to the same three
factors, up to the associativity of the comparisons of inverse images
(`TopCat.Sheaf.pullbackCompIsoOfEq_hom_app_comp`) and their naturality
(`TopCat.Sheaf.pullbackCompIsoOfEq_inv_naturality`). -/
theorem orientationSheafBoundaryMapComp_eq [T2Space X] {Y : Set X} {n : ℤ}
    (hY : IsManifoldBoundaryPair Y B n) (hF : IsManifoldBoundaryPair F bF (n - 1))
    (hC : IsManifoldBoundaryPair C bC (n - 1 - 1)) (hFB : F ⊆ B)
    (hFopen : IsOpen ((↑) ⁻¹' (F \ bF) : Set B)) (hCbF : C ⊆ bF)
    (hCopen : IsOpen ((↑) ⁻¹' (C \ bC) : Set bF)) :
    orientationSheafBoundaryMapComp k hY hF hC rfl rfl hFB hFopen hCbF hCopen =
      ((pullbackCompIsoOfEq (ModuleCat.{w} k) (TopCat.ofHom_inclusion_comp_ofHom_inclusion
          (hCbF.trans (hF.subset.trans hFB)) hY.subset)).app _).inv ≫
        (pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.inclusion
          (hCbF.trans (hF.subset.trans hFB))))).map (hY.orientationSheafBoundaryIso k).hom ≫
        orientationSheafCornerMap k hY.boundary hF hC hFB hFopen hCbF hCopen := by
  have hassoc := pullbackCompIsoOfEq_hom_app_comp (A := ModuleCat.{w} k)
    (TopCat.ofHom_inclusion_comp_ofHom_inclusion hFB hY.subset)
    (TopCat.ofHom_inclusion_comp_ofHom_inclusion (hCbF.trans hF.subset) (hFB.trans hY.subset))
    (TopCat.ofHom_inclusion_comp_ofHom_inclusion (hCbF.trans hF.subset) hFB)
    (TopCat.ofHom_inclusion_comp_ofHom_inclusion (hCbF.trans (hF.subset.trans hFB)) hY.subset)
    (hY.orientationSheaf k)
  -- the same associativity for the inverses of the comparisons
  have hassoc' := congrArg Iso.inv (Iso.ext (α := (pullback (ModuleCat.{w} k) _).mapIso
    ((pullbackCompIsoOfEq _ _).app _) ≪≫ (pullbackCompIsoOfEq _ _).app _)
    (β := (pullbackCompIsoOfEq _ _).app _ ≪≫ (pullbackCompIsoOfEq _ _).app _) hassoc)
  simp only [Iso.trans_inv, Functor.mapIso_inv, Iso.app_inv] at hassoc'
  rw [orientationSheafBoundaryMapComp_def, orientationSheafCornerMap_def,
    orientationSheafBoundaryMap_def k hY]
  simp only [Iso.app_inv, Functor.map_comp, Category.assoc,
    pullbackCompIsoOfEq_inv_naturality_assoc]
  rw [reassoc_of% hassoc']

open _root_.TopCat.Sheaf _root_.Topology in
/-- **At a corner of codimension two, the two composites of boundary maps differ by a sign, on
stalks.** In a Hausdorff space `X`, let `(Y, B)` be a manifold with boundary of dimension `n`,
`(F, bF)` and `(F', bF')` manifolds with boundary of dimensions `nF = nF' = n - 1` with
`F, F' ⊆ B` and `F ∖ bF`, `F' ∖ bF'` open in `B`, and `(C, bC)` a manifold with boundary of
dimension `nC = nF - 1 = nF' - 1` with
`C ⊆ bF ∩ bF'` and `C ∖ bC` open in `bF` and in `bF'`. At a point `y` of `C ∖ bC` with a
neighbourhood `W` in `X` such that `W ∩ B ⊆ F ∪ F'` and `W ∩ F ∩ F' ⊆ C`, the stalk map at `y` of
the composite `orientationSheafBoundaryMapComp` of the two boundary maps through `F'` is minus
that through `F`. By `orientationSheafBoundaryMapComp_eq` both composites start with the same two
factors and end with `orientationSheafCornerMap`, so this is
`stalkFunctor_map_orientationSheafCornerMap_eq_neg`. -/
theorem stalkFunctor_map_orientationSheafBoundaryMapComp_eq_neg [T2Space X] {Y : Set X}
    {n nF nF' nC : ℤ} (hY : IsManifoldBoundaryPair Y B n) (hF : IsManifoldBoundaryPair F bF nF)
    {F' bF' : Set X} (hF' : IsManifoldBoundaryPair F' bF' nF')
    (hC : IsManifoldBoundaryPair C bC nC) (hnF : nF = n - 1) (hnF' : nF' = n - 1)
    (hnC : nC = nF - 1) (hnC' : nC = nF' - 1) (hFB : F ⊆ B)
    (hFopen : IsOpen ((↑) ⁻¹' (F \ bF) : Set B)) (hF'B : F' ⊆ B)
    (hF'open : IsOpen ((↑) ⁻¹' (F' \ bF') : Set B)) (hCbF : C ⊆ bF)
    (hCopen : IsOpen ((↑) ⁻¹' (C \ bC) : Set bF)) (hCbF' : C ⊆ bF')
    (hCopen' : IsOpen ((↑) ⁻¹' (C \ bC) : Set bF')) (y : C) (hy : (y : X) ∉ bC) {W : Set X}
    (hW : W ∈ 𝓝 (y : X)) (hWB : W ∩ B ⊆ F ∪ F') (hWC : W ∩ F ∩ F' ⊆ C) :
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map
        (orientationSheafBoundaryMapComp k hY hF' hC hnF' hnC' hF'B hF'open hCbF' hCopen').hom =
      -(TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map
        (orientationSheafBoundaryMapComp k hY hF hC hnF hnC hFB hFopen hCbF hCopen).hom := by
  subst hnF hnF' hnC
  rw [orientationSheafBoundaryMapComp_eq, orientationSheafBoundaryMapComp_eq]
  simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp]
  rw [stalkFunctor_map_orientationSheafCornerMap_eq_neg k hY.boundary hF hF' hC hFB hFopen hF'B
    hF'open hCbF hCopen hCbF' hCopen' y hy hW hWB hWC, Preadditive.comp_neg,
    Preadditive.comp_neg]

open _root_.TopCat.Sheaf _root_.Topology in
/-- **At a corner of codimension two, the two composites of boundary maps differ by a sign.** In
the setting of `stalkFunctor_map_orientationSheafBoundaryMapComp_eq_neg`, suppose that every
point `y` of `C ∖ bC` has a neighbourhood `W` in `X` with `W ∩ B ⊆ F ∪ F'` and
`W ∩ F ∩ F' ⊆ C`. Then the composite `orientationSheafBoundaryMapComp` of the two boundary maps
through `F'` is minus that through `F`. By `orientationSheafBoundaryMapComp_eq` this is
`orientationSheafCornerMap_eq_neg` for the manifold `B` without boundary. -/
theorem orientationSheafBoundaryMapComp_eq_neg [T2Space X] {Y : Set X}
    {n nF nF' nC : ℤ} (hY : IsManifoldBoundaryPair Y B n) (hF : IsManifoldBoundaryPair F bF nF)
    {F' bF' : Set X} (hF' : IsManifoldBoundaryPair F' bF' nF')
    (hC : IsManifoldBoundaryPair C bC nC) (hnF : nF = n - 1) (hnF' : nF' = n - 1)
    (hnC : nC = nF - 1) (hnC' : nC = nF' - 1) (hFB : F ⊆ B)
    (hFopen : IsOpen ((↑) ⁻¹' (F \ bF) : Set B)) (hF'B : F' ⊆ B)
    (hF'open : IsOpen ((↑) ⁻¹' (F' \ bF') : Set B)) (hCbF : C ⊆ bF)
    (hCopen : IsOpen ((↑) ⁻¹' (C \ bC) : Set bF)) (hCbF' : C ⊆ bF')
    (hCopen' : IsOpen ((↑) ⁻¹' (C \ bC) : Set bF'))
    (hW : ∀ y ∈ C \ bC, ∃ W ∈ 𝓝 y, W ∩ B ⊆ F ∪ F' ∧ W ∩ F ∩ F' ⊆ C) :
    orientationSheafBoundaryMapComp k hY hF' hC hnF' hnC' hF'B hF'open hCbF' hCopen' =
      -orientationSheafBoundaryMapComp k hY hF hC hnF hnC hFB hFopen hCbF hCopen := by
  subst hnF hnF' hnC
  rw [orientationSheafBoundaryMapComp_eq, orientationSheafBoundaryMapComp_eq,
    orientationSheafCornerMap_eq_neg k hY.boundary hF hF' hC hFB hFopen hF'B hF'open hCbF
    hCopen hCbF' hCopen' hW, Preadditive.comp_neg, Preadditive.comp_neg]

end TauCeti.IsManifoldBoundaryPair

end
