/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
-- the comparison of the stalk maps unfolds the two orientation sheaves of `Basic`
import all SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Basic

/-!
# The stalk of the orientation sheaf at an interior point

Let `M` be a Hausdorff space charted on `H` with a model with corners `I` on a finite-dimensional
real normed space `E`, and `n = dim E`. At a point `x` of the manifold interior `M°` of `M`, this
file reads the stalk of the orientation sheaf of `M` as the local homology `Hₙ(M, M ∖ {x}; k)` of
`M` itself (`SymplecticGeometry.orientationSheafStalkIsoOfMemInterior`): the isomorphism
`SymplecticGeometry.orientationSheafInteriorStalkIso` to `Hₙ(M°, M° ∖ {x}; k)`, followed by
excision along the open set `M° ⊆ M` (`TauCeti.localHomologyIsoOfIsOpenEmbedding`).
`SymplecticGeometry.germ_orientationSheafStalkIsoOfMemInterior_hom` says what it does to the germ
at `x` of a section over an open `U ∋ x`.

When `M` is charted on a half-space `{x : E | 0 ≤ f x}`, the stalk at `x ∈ M°` of the orientation
sheaf relative to the boundary is `Hₙ(M, M ∖ {x}; k)` too
(`SymplecticGeometry.orientationRelBoundarySheafStalkIso`), and
`SymplecticGeometry.orientationSheafRelBoundaryStalkIso` composes the two isomorphisms, so that
it compares the stalks of the two sheaves through the excision map
`Hₙ(M°, M° ∖ {x}; k) → Hₙ(M, M ∖ {x}; k)`.

For the half-space model `f.halfSpaceModelWithCorners hf`, this is the same comparison as the
morphism `SymplecticGeometry.orientationRelBoundarySheafToOrientationSheaf` from the relative
orientation sheaf to the orientation sheaf: its stalk map at `x` is the inverse of
`SymplecticGeometry.orientationSheafRelBoundaryStalkIso`
(`SymplecticGeometry.orientationSheafRelBoundaryStalkIso_inv`). The proof compares the two on germs
over open subsets of `M°`, where that morphism restricts to
`SymplecticGeometry.orientationRelBoundarySheafRestrictIso`, built on the excision isomorphism
`TauCeti.localHomologyKPresheafPullbackIso`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition A.6.2
  (the orientation sheaf).
-/

public section

noncomputable section

open CategoryTheory Topology TopologicalSpace Module TauCeti

universe w

namespace SymplecticGeometry

variable (k : Type w) [Ring k] (M : Type w) [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]

/-- At a point `x` of the manifold interior `M°` of `M`, the stalk of the orientation sheaf of `M`
is the local homology `Hₙ(M, M ∖ {x}; k)` of `M` itself, `n = dim E`: the isomorphism
`SymplecticGeometry.orientationSheafInteriorStalkIso` to `Hₙ(M°, M° ∖ {x}; k)`, followed by the
excision isomorphism `TauCeti.localHomologyIsoOfIsOpenEmbedding` of the inclusion of the open set
`M° ⊆ M`. -/
def orientationSheafStalkIsoOfMemInterior (x : I.interior M) :
    (orientationSheaf k M I).presheaf.stalk x.val ≅
      localHomology (ModuleCat.of k k) ({x.val} : Set M) (finrank ℝ E) :=
  orientationSheafInteriorStalkIso k M I x ≪≫
    localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k) (I.isOpenEmbedding_subtypeVal_interior M)
      x _

/-- The forward map of `orientationSheafStalkIsoOfMemInterior` is that of
`orientationSheafInteriorStalkIso` followed by the map of local homology induced by the inclusion
`M° → M`. -/
theorem orientationSheafStalkIsoOfMemInterior_hom (x : I.interior M) :
    (orientationSheafStalkIsoOfMemInterior k M I x).hom =
      (orientationSheafInteriorStalkIso k M I x).hom ≫
        localHomologyMap (ModuleCat.of k k) (ContinuousMap.subtypeVal _)
          (S := {x}) (T := {x.val}) (Subtype.val_injective.preimage_singleton x).subset
          (finrank ℝ E) := by
  rw [orientationSheafStalkIsoOfMemInterior, Iso.trans_hom,
    localHomologyIsoOfIsOpenEmbedding_hom_subtypeVal]

/-- `orientationSheafStalkIsoOfMemInterior_hom` in a degree `d` equal to `dim E`: the forward
map of `orientationSheafStalkIsoOfMemInterior`, followed by the identification of degree `dim E`
with `d`, is that of `orientationSheafInteriorStalkIso`, followed by the identification of degrees
and the map of local homology in degree `d` induced by the inclusion `M° → M`. -/
theorem orientationSheafStalkIsoOfMemInterior_hom_comp_eqToHom (x : I.interior M) {d : ℕ}
    (h : finrank ℝ E = d) :
    (orientationSheafStalkIsoOfMemInterior k M I x).hom ≫
        eqToHom (congrArg (localHomology (ModuleCat.of k k) ({x.val} : Set M)) h) =
      (orientationSheafInteriorStalkIso k M I x).hom ≫
        eqToHom (congrArg (localHomology (ModuleCat.of k k) ({x} : Set (I.interior M))) h) ≫
        localHomologyMap (ModuleCat.of k k) (ContinuousMap.subtypeVal _)
          (S := {x}) (T := {x.val}) (Subtype.val_injective.preimage_singleton x).subset d := by
  subst h
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp,
    orientationSheafStalkIsoOfMemInterior_hom]

/-- **`orientationSheafStalkIsoOfMemInterior` on germs.** For a section `s` of the orientation
sheaf of `M` over an open `U` containing the interior point `x`, the image of its germ at `x` in
`Hₙ(M, M ∖ {x}; k)` is the image, under the map of local homology induced by the inclusion
`M° → M`, of the component of `s` at `x` in `Hₙ(M°, M° ∖ {x}; k)`: its restriction to `{x}` as a
section of the orientation K-sheaf of `M°`. -/
@[reassoc]
theorem germ_orientationSheafStalkIsoOfMemInterior_hom (x : I.interior M) (U : Opens M)
    (hx : x.val ∈ U) :
    (orientationSheaf k M I).presheaf.germ U x.val hx ≫
        (orientationSheafStalkIsoOfMemInterior k M I x).hom =
      eqToHom (congrArg (fun P ↦ P.obj (Opposite.op U)) (orientationSheaf_presheaf k M I)) ≫
      (orientationKSheaf (ModuleCat.of k k) (I.interior M) E).obj.kRestrict
        ((Opens.map (Opens.inclusion' (X := TopCat.of M) (I.interiorOpens M))).obj U) {x}
        (Set.singleton_subset_iff.2 hx) ≫
      eqToHom (congrArg (fun P ↦ P.obj (Opposite.op ({x} : Compacts (TopCat.of (I.interior M)))))
        (orientationKSheaf_obj (ModuleCat.of k k) (I.interior M) E)) ≫
      localHomologyMap (ModuleCat.of k k) (ContinuousMap.subtypeVal _)
        (S := {x}) (T := {x.val}) (Subtype.val_injective.preimage_singleton x).subset
        (finrank ℝ E) := by
  rw [orientationSheafStalkIsoOfMemInterior_hom, germ_orientationSheafInteriorStalkIso_hom_assoc]
  -- `rw [Category.assoc]` fails here: the K-sheaf restriction and the `eqToHom`s meet only up to
  -- unfolding the pushforward presheaf, which the motive of `rw` does not do
  exact (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))

section RelBoundary

variable {f : StrongDual ℝ E} [ChartedSpace {x : E | 0 ≤ f x} M]
  (I : ModelWithCorners ℝ E {x : E | 0 ≤ f x})

/-- At a point `x` of the interior `M°` of `M`, the stalks of the orientation sheaf of `M` and of
the orientation sheaf relative to the boundary are isomorphic: both are `Hₙ(M, M ∖ {x}; k)`, by
`orientationSheafStalkIsoOfMemInterior` and `orientationRelBoundarySheafStalkIso`. -/
def orientationSheafRelBoundaryStalkIso (hf : f ≠ 0) (x : I.interior M) :
    (orientationSheaf k M I).presheaf.stalk x.val ≅
      (orientationRelBoundarySheaf k M hf).presheaf.stalk x.val :=
  orientationSheafStalkIsoOfMemInterior k M I x ≪≫
    (orientationRelBoundarySheafStalkIso k M hf x.val).symm

/-- The isomorphism `orientationSheafRelBoundaryStalkIso` is
`orientationSheafStalkIsoOfMemInterior` followed by the inverse of
`orientationRelBoundarySheafStalkIso`. -/
theorem orientationSheafRelBoundaryStalkIso_def (hf : f ≠ 0) (x : I.interior M) :
    orientationSheafRelBoundaryStalkIso k M I hf x =
      orientationSheafStalkIsoOfMemInterior k M I x ≪≫
        (orientationRelBoundarySheafStalkIso k M hf x.val).symm :=
  (rfl)

/-- The forward map of `orientationSheafRelBoundaryStalkIso` is the map of local homology at `x`
that the inclusion of the interior induces, read through the two stalk isomorphisms. -/
theorem orientationSheafRelBoundaryStalkIso_hom (hf : f ≠ 0) (x : I.interior M) :
    (orientationSheafRelBoundaryStalkIso k M I hf x).hom =
      (orientationSheafInteriorStalkIso k M I x).hom ≫
        localHomologyMap (ModuleCat.of k k) (ContinuousMap.subtypeVal _)
          (S := {x}) (T := {x.val}) (Subtype.val_injective.preimage_singleton x).subset
          (finrank ℝ E) ≫
        (orientationRelBoundarySheafStalkIso k M hf x.val).inv := by
  rw [orientationSheafRelBoundaryStalkIso_def, Iso.trans_hom,
    orientationSheafStalkIsoOfMemInterior_hom, Iso.symm_hom, Category.assoc]

/-- `orientationSheafRelBoundaryStalkIso` followed by `orientationRelBoundarySheafStalkIso` is
`orientationSheafStalkIsoOfMemInterior`. -/
@[reassoc (attr := simp)]
theorem orientationSheafRelBoundaryStalkIso_hom_comp (hf : f ≠ 0) (x : I.interior M) :
    (orientationSheafRelBoundaryStalkIso k M I hf x).hom ≫
        (orientationRelBoundarySheafStalkIso k M hf x.val).hom =
      (orientationSheafStalkIsoOfMemInterior k M I x).hom := by
  rw [orientationSheafRelBoundaryStalkIso_def, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- At a point `x` of the interior `M°`, for the half-space model
`I = f.halfSpaceModelWithCorners hf`, the stalk map at `x` of the morphism
`orientationRelBoundarySheafToOrientationSheaf : 𝔬_rel ⟶ 𝔬_M`, followed by
`orientationSheafStalkIsoOfMemInterior`, is `orientationRelBoundarySheafStalkIso`: read in
`Hₙ(M, M ∖ {x}; k)` through the two stalk isomorphisms, the stalk map is the identity. -/
@[reassoc]
theorem stalkFunctor_map_orientationRelBoundarySheafToOrientationSheaf_comp_hom (hf : f ≠ 0)
    (x : (f.halfSpaceModelWithCorners hf).interior M) :
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) x.val).map
        (orientationRelBoundarySheafToOrientationSheaf k M hf).hom ≫
      (orientationSheafStalkIsoOfMemInterior k M (f.halfSpaceModelWithCorners hf) x).hom =
      (orientationRelBoundarySheafStalkIso k M hf x.val).hom := by
  have := ChartedSpace.locallyCompactSpace {x : E | 0 ≤ f x} M
  have := ChartedSpace.locallyCompactSpace E ((f.halfSpaceModelWithCorners hf).interior M)
  let V : Opens (TopCat.of M) := (f.halfSpaceModelWithCorners hf).interiorOpens M
  let y : V := x
  -- the K-sheaf and the excision isomorphism of `orientationRelBoundarySheafRestrictIso_def`
  let F : TopCat.KSheaf (ModuleCat.{w} k) (TopCat.of M) :=
    ⟨localHomologyKPresheaf (ModuleCat.of k k) M (finrank ℝ E),
      isKSheaf_localHomologyKPresheaf_halfSpace (ModuleCat.of k k) hf rfl⟩
  let φ : (TopCat.KSheaf.pullback (TopCat.ofHom
      ((f.halfSpaceModelWithCorners hf).interiorOpens M).subtypeVal) Subtype.val_injective).obj F ≅
      orientationKSheaf (ModuleCat.of k k) ((f.halfSpaceModelWithCorners hf).interior M) E :=
    ObjectProperty.isoMk _ (localHomologyKPresheafPullbackIso (ModuleCat.of k k)
      (j := ContinuousMap.subtypeVal _)
      ((f.halfSpaceModelWithCorners hf).interiorOpens M : Opens M).isOpenEmbedding' (finrank ℝ E) ≪≫
      eqToIso (orientationKSheaf_obj (ModuleCat.of k k)
        ((f.halfSpaceModelWithCorners hf).interior M) E).symm)
  have hT : ContinuousMap.subtypeVal ((f.halfSpaceModelWithCorners hf).interior M) ''
      {x} = {x.val} :=
    Set.image_singleton
  -- at `{x}`, excision followed by the map that the inclusion induces is the identity
  have hφ : φ.hom.hom.app (Opposite.op ({x} : Compacts (TopCat.of
        ((f.halfSpaceModelWithCorners hf).interior M)))) ≫
      eqToHom (congrArg (fun P ↦ P.obj (Opposite.op ({x} : Compacts (TopCat.of
          ((f.halfSpaceModelWithCorners hf).interior M)))))
        (orientationKSheaf_obj (ModuleCat.of k k)
          ((f.halfSpaceModelWithCorners hf).interior M) E)) ≫
      localHomologyMap (ModuleCat.of k k) (ContinuousMap.subtypeVal _)
        (S := {x}) (T := {x.val}) (Subtype.val_injective.preimage_singleton x).subset
        (finrank ℝ E) =
      eqToHom (congrArg (localHomology (ModuleCat.of k k) · (finrank ℝ E)) hT) := by
    -- `orientationKSheaf` is not exposed: its identification with the local homology K-presheaf
    -- is cancelled for any presheaf equal to it
    have aux : ∀ (P : (Compacts (TopCat.of ((f.halfSpaceModelWithCorners hf).interior M)))ᵒᵖ ⥤
        ModuleCat.{w} k) (h : P = localHomologyKPresheaf (ModuleCat.of k k)
          ((f.halfSpaceModelWithCorners hf).interior M) (finrank ℝ E)),
        (eqToHom h.symm).app (Opposite.op {x}) ≫
          eqToHom (congrArg (fun P ↦ P.obj (Opposite.op {x})) h) = 𝟙 _ := by
      rintro _ rfl
      rfl
    have h0 : φ.hom.hom.app (Opposite.op ({x} : Compacts (TopCat.of
          ((f.halfSpaceModelWithCorners hf).interior M)))) ≫
        eqToHom (congrArg (fun P ↦ P.obj (Opposite.op ({x} : Compacts (TopCat.of
          ((f.halfSpaceModelWithCorners hf).interior M)))))
          (orientationKSheaf_obj (ModuleCat.of k k)
            ((f.halfSpaceModelWithCorners hf).interior M) E)) =
        (localHomologyKPresheafPullbackIso (ModuleCat.of k k) (j := ContinuousMap.subtypeVal _)
          ((f.halfSpaceModelWithCorners hf).interiorOpens M : Opens M).isOpenEmbedding'
          (finrank ℝ E)).hom.app _ :=
      (Category.assoc _ _ _).trans ((congrArg _ (aux _
        (orientationKSheaf_obj (ModuleCat.of k k) _ E))).trans (Category.comp_id _))
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h0)).trans ?_
    rw [← localHomologyMap_comp_eqToHom (ModuleCat.of k k)
      (Subtype.val_injective.preimage_image ({x} : Set _)).subset hT]
    exact localHomologyKPresheafPullbackIso_hom_app_comp_localHomologyMap_assoc
      (ModuleCat.of k k)
      ((f.halfSpaceModelWithCorners hf).interiorOpens M : Opens M).isOpenEmbedding'
      _ _ _
  -- the stalk map is that of the restriction to `M°`, which is
  -- `orientationRelBoundarySheafRestrictIso`; compare the two sides on germs over opens of `M°`
  rw [← V.sheafRestrictStalkMap_sheafRestrict_map _ y,
    orientationRelBoundarySheafToOrientationSheaf_def,
    sheafRestrict_map_orientationRelBoundarySheafIso_hom_comp_counit,
    Opens.sheafRestrictStalkMap_def, Category.assoc, Iso.inv_comp_eq]
  refine TopCat.Presheaf.stalk_hom_ext _ fun W hx ↦ ?_
  simp only [Category.assoc]
  rw [TopCat.Presheaf.stalkFunctor_map_germ_assoc, Opens.germ_sheafRestrictStalkIso_hom_assoc,
    Opens.germ_sheafRestrictStalkIso_hom_assoc]
  -- `erw`: the opens of `M` in the germs are the images of `W` for the topology of `V` given in
  -- two ways, which agree only up to unfolding
  erw [germ_orientationRelBoundarySheafStalkIso_hom,
    germ_orientationSheafStalkIsoOfMemInterior_hom]
  have h := orientationSheafInteriorRestrictIsoOf_hom_app_kRestrict k M
    (f.halfSpaceModelWithCorners hf) F φ W {y} (Set.singleton_subset_iff.2 hx)
  rw [orientationRelBoundarySheafRestrictIso_def, Iso.trans_hom]
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Functor.mapIso_hom]
    at h ⊢
  -- `erw`: the `eqToHom`s below are between sheaves or sections that are equal by definition,
  -- and the restriction maps of a K-sheaf's sheaf are those of `TopCat.KPresheaf.toPresheaf`
  -- only up to unfolding
  erw [eqToHom_refl]
  erw [Opens.sheafRestrictPushforwardIso_hom_hom_app, TopCat.KPresheaf.toPresheaf_map_kRestrict,
    eqToHom_refl, CategoryTheory.Functor.map_id] at h
  simp only [ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app] at h
  erw [Category.id_comp, Category.id_comp]
  erw [reassoc_of% h]
  refine (Category.assoc _ _ _).trans ?_
  erw [hφ]
  -- `TopCat.KPresheaf.kRestrict_comp_eqToHom`, with the `eqToHom` between local homology
  -- groups, which the K-presheaf's values are only up to unfolding it
  have hK : ∀ (K : Compacts (TopCat.of M)) (hK : K = {x.val}) (hKU : (K : Set M) ⊆ _)
      (hU : ({x.val} : Set M) ⊆ _), F.obj.kRestrict (V.isOpenEmbedding_ofHom_val.functor.obj W)
        K hKU ≫ eqToHom (congrArg (localHomology (ModuleCat.of k k) · (finrank ℝ E))
          (congrArg SetLike.coe hK)) =
        F.obj.kRestrict (V.isOpenEmbedding_ofHom_val.functor.obj W) {x.val} hU := by
    rintro K rfl _ _
    exact Category.comp_id _
  exact (hK _ (Compacts.ext hT) _ _).trans (Category.id_comp _).symm

/-- **The two comparisons of stalks at an interior point agree.** For the half-space model
`I = f.halfSpaceModelWithCorners hf` and a point `x` of the interior `M°`, the inverse of
`orientationSheafRelBoundaryStalkIso` is the stalk map at `x` of the morphism
`orientationRelBoundarySheafToOrientationSheaf : 𝔬_rel ⟶ 𝔬_M`. -/
theorem orientationSheafRelBoundaryStalkIso_inv (hf : f ≠ 0)
    (x : (f.halfSpaceModelWithCorners hf).interior M) :
    (orientationSheafRelBoundaryStalkIso k M (f.halfSpaceModelWithCorners hf) hf x).inv =
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) x.val).map
        (orientationRelBoundarySheafToOrientationSheaf k M hf).hom := by
  rw [orientationSheafRelBoundaryStalkIso_def, Iso.trans_inv, Iso.symm_inv, Iso.comp_inv_eq,
    stalkFunctor_map_orientationRelBoundarySheafToOrientationSheaf_comp_hom]

end RelBoundary

end SymplecticGeometry

end
