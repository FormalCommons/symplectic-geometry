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
  -- the half-space statement is in degree `n.toNat - 1 + 1`, the degree of the stalk maps of
  -- `orientationSheafBoundaryIso`
  obtain rfl : d = n.toNat - 1 := by omega
  have hf : halfSpaceFunctionalOrZero.{w} n.toNat ≠ 0 := by
    rw [hnd]
    exact halfSpaceFunctionalOrZero_succ_ne_zero (n.toNat - 1)
  have hE : finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin n.toNat))) = n.toNat - 1 + 1 := by
    rw [finrank_ulift_euclideanSpace_fin]; omega
  obtain ⟨z, rfl⟩ := (h.boundaryHomeomorph hf).surjective y
  have hzY : Set.inclusion h.subset (h.boundaryHomeomorph hf z) = (z : Y) :=
    Subtype.ext (h.coe_boundaryHomeomorph_apply hf z)
  have hzU : (z : Y) ∈ U := hzY ▸ hyU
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
  -- the hypotheses of the half-space statement for the manifold boundary `∂Y` of the charts
  have heq := h.orientationSheaf_eq_halfSpaceModelWithCorners k hf
  have hint : (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y =
      ((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf).interior Y := by
    rw [halfSpaceModelWithCorners_halfSpaceFunctionalOrZero]
  have hmemB : ∀ x : Y,
      x ∈ ((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf).boundary Y ↔
      (x : X) ∈ B := fun x ↦ by
    rw [h.boundary_halfSpaceModelWithCorners hf]
    exact ⟨fun ⟨b, hb⟩ ↦ hb ▸ b.property, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  have hBP' : ((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf).boundary Y ⊆ P :=
    fun x hx ↦ hBP x ((hmemB x).1 hx)
  have hval : ∀ w, Set.inclusion h.subset (h.boundaryHomeomorph hf w) = (w : Y) := fun w ↦
    Subtype.ext (h.coe_boundaryHomeomorph_apply hf w)
  have hB''Q : Set.MapsTo Subtype.val ((h.boundaryHomeomorph hf) ⁻¹' B') Q := fun w hw ↦
    by have := hB'Q _ hw; rwa [hval] at this
  have hP' : ∀ᶠ x in 𝓝 (z : Y), x ∈ P →
      x ∈ ((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf).boundary Y := by
    rw [← hzY]
    filter_upwards [hP] with x hx hxP using (hmemB x).2 (hx hxP)
  have hQ' : ∀ᶠ x in 𝓝 (z : Y), x ∈ Q →
      x ∈ ((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf).boundary Y ∧
        x ≠ z := by
    rw [← hzY]
    filter_upwards [hQ] with x hx hxQ using ⟨(hmemB x).2 (hx hxQ).1, (hx hxQ).2⟩
  have hs' : ∀ (x : ((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf).interior Y)
      (hxU : x.val ∈ U) (hxP : x.val ∉ P),
      ((SymplecticGeometry.orientationSheaf k Y
          ((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf)).presheaf.germ U
          x.val hxU ≫
        (orientationSheafStalkIsoOfMemInterior k Y _ x).hom ≫
        eqToHom (congrArg (localHomology (ModuleCat.of k k) ({x.val} : Set Y)) hE))
        ((eqToHom heq).hom.app (op U) s) =
        TopPair.singularHomologyMap
          (TopPair.ofSubsetMap (𝟙 (TopCat.of Y)) (Set.subset_compl_singleton_iff.2 hxP))
          (ModuleCat.of k k) (n.toNat - 1 + 1) α := by
    intro x hxU hxP
    have hx0 : x.val ∈ (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y := by
      rw [hint]; exact x.property
    have e1 := eqToHom_comp_orientationSheafStalkIsoOfMemInterior_hom_of_finrank_eq k
      (M := Y) (modelWithCornersHalfSpaceOrSelf.{w} n.toNat)
      ((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf) rfl hint x.val hx0
      x.property
    rw [eqToHom_refl, Category.comp_id] at e1
    refine Eq.trans ?_ (hs ⟨x.val, hx0⟩ hxU hxP)
    rw [← ConcreteCategory.comp_apply, ← TopCat.Presheaf.stalkFunctor_map_germ_assoc,
      TopCat.Sheaf.stalkFunctor_map_eqToHom_hom, TopCat.Sheaf.stalkFunctor_map_eqToHom_hom, ← e1,
      Category.assoc]
    simp only [eqToHom_trans_assoc]
  obtain ⟨β'', hβ''⟩ : ∃ β'', β'' = TopPair.singularHomologyMap (TopPair.ofSubsetMap
      (X := TopCat.of B) (Y := TopCat.of
        (((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf).boundary Y))
      (TopCat.ofHom (h.boundaryHomeomorph hf).symm.toContinuousMap)
      (B' := (h.boundaryHomeomorph hf) ⁻¹' B')
      -- `show`: membership in the preimage, written as membership of the image in `B'`
      (fun b hb ↦ show _ ∈ B' by
        rw [ConcreteCategory.hom_ofHom, Homeomorph.coe_toContinuousMap, Homeomorph.apply_symm_apply]
        exact hb))
      (ModuleCat.of k k) (n.toNat - 1) β := ⟨_, rfl⟩
  have hβ' : TopPair.singularHomologyMap (TopTriple.ofSubsetInnerPairMap hQP
        (TopCat.ofHom (ContinuousMap.subtypeVal _)) (fun y ↦ hBP' y.property) hB''Q)
        (ModuleCat.of k k) (n.toNat - 1) β'' =
      TopTriple.singularHomologyδOfSubset (ModuleCat.of k k) (X := TopCat.of Y) hQP
        (n.toNat - 1 + 1) (n.toNat - 1) rfl α := by
    rw [hβ'', ← ConcreteCategory.comp_apply, ← TopPair.singularHomologyMap_comp]
    refine Eq.trans ?_ hβ
    refine ConcreteCategory.congr_hom
      (congrArg (TopPair.singularHomologyMap · (ModuleCat.of k k) (n.toNat - 1)) ?_) β
    refine TopPair.ofInclusion_hom_ext fun x ↦ ?_
    rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
    refine (TopTriple.ofSubsetInnerPairMap_fst_apply hQP _ _ hB''Q _).trans
      (Eq.trans ?_ (TopTriple.ofSubsetInnerPairMap_fst_apply hQP _ _ _ x).symm)
    exact (hval _).symm.trans (congrArg (Set.inclusion h.subset)
      ((congrArg (h.boundaryHomeomorph hf) (TopPair.ofSubsetMap_fst_apply _ _ x)).trans
        ((h.boundaryHomeomorph hf).apply_symm_apply x)))
  have hH := orientationSheafBoundaryMap_germ_eq_of_singularHomologyδOfSubset k Y hf hE
    ((eqToHom heq).hom.app (op U) s) hQP α β'' hBP' hB''Q hβ' hs' z hzU
    (fun hz ↦ hyB' (Set.mem_preimage.1 hz)) hP' hQ'
  -- the change of degree commutes with the map of local homology of `boundaryHomeomorph`
  have hzz : (h.boundaryHomeomorph hf).toContinuousMap ⁻¹' {h.boundaryHomeomorph hf z} ⊆ {z} :=
    fun _ hx ↦
    (h.boundaryHomeomorph hf).injective (Set.mem_singleton_iff.1 hx)
  have hdeg : ∀ {a b c : ℕ} (p : a = b) (q : b = c),
      eqToHom (congrArg (localHomology (ModuleCat.of k k) {z}) p) ≫
        localHomologyMap (ModuleCat.of k k) (h.boundaryHomeomorph hf).toContinuousMap hzz b ≫
        eqToHom (congrArg (localHomology (ModuleCat.of k k) {h.boundaryHomeomorph hf z}) q) =
      eqToHom (congrArg (localHomology (ModuleCat.of k k) {z}) (p.trans q)) ≫
        localHomologyMap (ModuleCat.of k k) (h.boundaryHomeomorph hf).toContinuousMap hzz c := by
    rintro a _ _ rfl rfl
    simp
  have hH' := congrArg (ConcreteCategory.hom (localHomologyMap (ModuleCat.of k k)
    (h.boundaryHomeomorph hf).toContinuousMap hzz (n.toNat - 1))) hH
  refine Eq.trans ?_ (hH'.trans ?_)
  · rw [hdeg (finrank_ker_halfSpaceFunctionalOrZero_toNat n)
      (by rw [finrank_ulift_euclideanSpace_fin]; omega)]
    -- `rfl`: a composite of linear maps applied to `s` is the maps applied in turn
    rfl
  rw [hβ'', TauCeti.localHomologyMap_def, ← ConcreteCategory.comp_apply,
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
