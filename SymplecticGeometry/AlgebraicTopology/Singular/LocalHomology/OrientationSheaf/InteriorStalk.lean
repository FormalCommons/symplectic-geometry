/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ExtensionByZero
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
import TauCeti.Topology.Sheaves.Functors

/-!
# The stalk of the orientation sheaf at an interior point

Let `M` be a Hausdorff space charted on `H` with a model with corners `I` on a finite-dimensional
real normed space `E`, and `n = dim E`. At a point `x` of the manifold interior `M°` of `M`, this
file reads the stalk of the orientation sheaf of `M` as the local homology `Hₙ(M, M ∖ {x}; k)` of
`M` itself (`SymplecticGeometry.orientationSheafStalkIsoOfMemInterior`): the isomorphism
`SymplecticGeometry.orientationSheafInteriorStalkIso` to `Hₙ(M°, M° ∖ {x}; k)`, followed by
excision along the open set `M° ⊆ M` (`TauCeti.localHomologyIsoOfIsOpenEmbedding`).
`SymplecticGeometry.germ_orientationSheafStalkIsoOfMemInterior_hom` says what it does to the germ
at `x` of a section over an open `U ∋ x`. For a manifold without boundary for the model `I`,
also charted on `E`, this is the isomorphism
`SymplecticGeometry.orientationSheafStalkLocalHomologyIso` that reads the stalk through
`orientationSheafIsoOfBoundarylessManifold`
(`orientationSheafStalkIsoOfMemInterior_eq_orientationSheafStalkLocalHomologyIso`): both send a
germ to the image of its component on `{x}` under the map of the inclusion `M° → M`. So there
`orientationSheafInteriorStalkIso` is `orientationSheafStalkLocalHomologyIso` followed by the
inverse of the excision isomorphism
(`orientationSheafInteriorStalkIso_hom_eq_orientationSheafStalkLocalHomologyIso_hom_comp`).

Since the orientation sheaf is a pushforward from `M°`, two morphisms into it are equal once their
maps on the stalks at the points of `M°` are (`SymplecticGeometry.orientationSheaf_hom_ext`), and
so once their pullbacks along a map whose range contains `M°` are
(`SymplecticGeometry.orientationSheaf_hom_ext_of_pullback_map`).
For a morphism into it that is the pushforward of a morphism `φ` into the sheaf of the
orientation K-sheaf of `M°`, the stalk map at a point of `M°`, read through
`SymplecticGeometry.orientationSheafInteriorStalkIso`, is that of `φ`
(`SymplecticGeometry.stalkFunctor_map_pushforward_map_comp_orientationSheafInteriorStalkIso_hom`).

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
`SymplecticGeometry.orientationRelBoundarySheafRestrictIso`
(`SymplecticGeometry.orientationRelBoundarySheafRestrictIso_hom_app_kRestrict`), and cancels the
excision isomorphism at `{x}` against the map induced by the inclusion
(`SymplecticGeometry.orientationRelBoundaryKSheafPullbackIso_hom_hom_app_comp_localHomologyMap`).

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
section of the orientation K-sheaf of `M°`. The `eqToHom`s, identities by definition, are those
of `germ_orientationSheafInteriorStalkIso_hom`. -/
@[reassoc]
theorem germ_orientationSheafStalkIsoOfMemInterior_hom (x : I.interior M) (U : Opens M)
    (hx : x.val ∈ U) :
    (orientationSheaf k M I).presheaf.germ U x.val hx ≫
        (orientationSheafStalkIsoOfMemInterior k M I x).hom =
      haveI := ChartedSpace.locallyCompactSpace E (I.interior M)
      eqToHom (congrArg (fun F ↦ F.presheaf.obj (Opposite.op U)) (orientationSheaf_def k M I)) ≫
      eqToHom (TopCat.Sheaf.pushforward_obj_obj_obj
        (TopCat.ofHom (ContinuousMap.subtypeVal (I.interior M)))
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior M))).inverse.obj
          (orientationKSheaf (ModuleCat.of k k) (I.interior M) E)) U) ≫
      orientationKSheafKRestrictSingleton k (I.interior M) x
        ((Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal (I.interior M)))).obj U)
        (Opens.mem_map.2 hx) ≫
      localHomologyMap (ModuleCat.of k k) (ContinuousMap.subtypeVal _)
        (S := {x}) (T := {x.val}) (Subtype.val_injective.preimage_singleton x).subset
        (finrank ℝ E) := by
  rw [orientationSheafStalkIsoOfMemInterior_hom, germ_orientationSheafInteriorStalkIso_hom_assoc]

/-- Two morphisms of sheaves into the orientation sheaf of `M` are equal if their maps on the
stalks at the points of the interior `M°` are equal: the orientation sheaf is a pushforward from
`M°`, so the stalks at boundary points need not be compared. -/
theorem orientationSheaf_hom_ext {F : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of M)}
    {φ ψ : F ⟶ orientationSheaf k M I}
    (h : ∀ x : I.interior M, (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) x.val).map φ.hom =
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) x.val).map ψ.hom) :
    φ = ψ := by
  rw [← cancel_mono (eqToHom (orientationSheaf_def k M I))]
  refine TopCat.Sheaf.hom_ext_pushforward_of_stalkFunctor_map fun x ↦ ?_
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    Functor.map_comp, Functor.map_comp]
  exact congrArg (· ≫ _) (h x)

/-- Two morphisms of sheaves into the orientation sheaf of `M` are equal if their pullbacks along
a continuous map `j : Z ⟶ M` are, provided that the range of `j` contains the interior `M°`; for
instance, `j` can be the inclusion of an open set containing `M°`. -/
theorem orientationSheaf_hom_ext_of_pullback_map
    {F : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of M)} {Z : TopCat.{w}} (j : Z ⟶ TopCat.of M)
    (hj : I.interior M ⊆ Set.range j) {φ ψ : F ⟶ orientationSheaf k M I}
    (h : (TopCat.Sheaf.pullback (ModuleCat.{w} k) j).map φ =
      (TopCat.Sheaf.pullback (ModuleCat.{w} k) j).map ψ) :
    φ = ψ := by
  rw [← cancel_mono (eqToHom (orientationSheaf_def k M I))]
  refine TopCat.Sheaf.hom_ext_pushforward_of_pullback_map j ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact hj x.property
  · rw [Functor.map_comp, Functor.map_comp, h]

/-- **Naturality of `orientationSheafInteriorStalkIso`.** Let `G` be a sheaf on the interior
`M°`, and `φ` a morphism from `G` to the sheaf of the orientation K-sheaf of `M°`. At a point `x`
of `M°`, the stalk map of the morphism `j_* G ⟶ orientationSheaf k M I` that `φ` induces (`j_* φ`
followed by the identification `orientationSheaf_def`), read through
`orientationSheafInteriorStalkIso`, is the comparison map `TopCat.Presheaf.stalkPushforward` of
`G` along `j : M° → M`, followed by the stalk map of `φ` at `x`, read through
`orientationKSheafStalkIso`. -/
theorem stalkFunctor_map_pushforward_map_comp_orientationSheafInteriorStalkIso_hom
    (x : I.interior M) {G : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of (I.interior M))}
    (φ : haveI := ChartedSpace.locallyCompactSpace E (I.interior M)
      G ⟶ (TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior M))).inverse.obj
        (TauCeti.orientationKSheaf (ModuleCat.of k k) (I.interior M) E)) :
    haveI := ChartedSpace.locallyCompactSpace E (I.interior M)
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) x.val).map
        ((TopCat.Sheaf.pushforward (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal (I.interior M)))).map φ).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) x.val).map
        (eqToHom (orientationSheaf_def k M I).symm).hom ≫
      (orientationSheafInteriorStalkIso k M I x).hom =
    G.presheaf.stalkPushforward (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.subtypeVal (I.interior M))) x ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) x).map φ.hom ≫
      (orientationKSheafStalkIso k (I.interior M) x).hom := by
  have := ChartedSpace.locallyCompactSpace E (I.interior M)
  rw [TopCat.Sheaf.stalkFunctor_map_eqToHom_hom, orientationSheafInteriorStalkIso_def]
  simp only [Iso.trans_hom, eqToIso.hom, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [TopCat.Sheaf.pushforward_map,
    ← TopCat.Presheaf.stalkPushforwardIso_hom (TopCat.isInducing_ofHom_subtypeVal (I.interior M)),
    ← TopCat.Presheaf.stalkPushforwardIso_hom_naturality_assoc]
  -- the two sides differ only in how the point is written, `x.val` or `j x`, and `rw` cannot
  -- change the point that a stalk depends on
  rfl

/-- `stalkFunctor_map_pushforward_map_comp_orientationSheafInteriorStalkIso_hom`
composed on the right with a morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: an object at which two of the composites meet is
-- spelled differently on the two sides of the junction, and the spellings agree only by
-- unfolding, so the generated form keeps a composite `(_ ≫ _) ≫ h` on the right side.
theorem stalkFunctor_map_pushforward_map_comp_orientationSheafInteriorStalkIso_hom_assoc
    (x : I.interior M) {G : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of (I.interior M))}
    (φ : haveI := ChartedSpace.locallyCompactSpace E (I.interior M)
      G ⟶ (TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior M))).inverse.obj
        (TauCeti.orientationKSheaf (ModuleCat.of k k) (I.interior M) E))
    {Z : ModuleCat.{w} k} (h : TauCeti.localHomology (ModuleCat.of k k) ({x} : Set (I.interior M))
      (Module.finrank ℝ E) ⟶ Z) :
    haveI := ChartedSpace.locallyCompactSpace E (I.interior M)
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) x.val).map
        ((TopCat.Sheaf.pushforward (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal (I.interior M)))).map φ).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) x.val).map
        (eqToHom (orientationSheaf_def k M I).symm).hom ≫
      (orientationSheafInteriorStalkIso k M I x).hom ≫ h =
    G.presheaf.stalkPushforward (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.subtypeVal (I.interior M))) x ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) x).map φ.hom ≫
      (orientationKSheafStalkIso k (I.interior M) x).hom ≫ h := by
  apply reassoc_of% @stalkFunctor_map_pushforward_map_comp_orientationSheafInteriorStalkIso_hom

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
  have hT : ContinuousMap.subtypeVal ((f.halfSpaceModelWithCorners hf).interior M) ''
      {x} = {x.val} :=
    Set.image_singleton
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
  -- two ways, which agree only up to unfolding, and so do the proofs of membership in the
  -- component on `{x}`
  erw [germ_orientationRelBoundarySheafStalkIso_hom,
    germ_orientationSheafStalkIsoOfMemInterior_hom, orientationKSheafKRestrictSingleton_def]
  simp only [Category.assoc]
  -- `erw`: the statement of `orientationRelBoundarySheafRestrictIso_hom_app_kRestrict` has a
  -- single `eqToHom` before the component, so the identity `eqToHom`s of the pushforward and of
  -- the K-sheaf's sheaf go first
  erw [TopCat.eqToHom_sheafEquivKSheaf_inverse_obj_obj_obj_comp, eqToHom_refl, Category.id_comp,
    orientationRelBoundarySheafRestrictIso_hom_app_kRestrict_assoc k M hf W {y}
      (Set.singleton_subset_iff.2 hx)]
  refine congrArg _ ?_
  -- excision at `{x}` followed by the map that the inclusion induces is the identity
  refine (congrArg _ (orientationRelBoundaryKSheafPullbackIso_hom_hom_app_comp_localHomologyMap
    k M hf (Opposite.op {x}) hT)).trans ?_
  -- `TopCat.KPresheaf.kRestrict_comp_eqToHom`, with the `eqToHom` between local homology
  -- groups, which the K-presheaf's values are only up to unfolding it
  have hK : ∀ (K : Compacts (TopCat.of M)) (_ : K = {x.val})
      (hKU : (K : Set M) ⊆ V.isOpenEmbedding_ofHomVal.functor.obj W)
      (hU : ({x.val} : Set M) ⊆ V.isOpenEmbedding_ofHomVal.functor.obj W)
      (e : (localHomologyKPresheaf (ModuleCat.of k k) M (finrank ℝ E)).obj (Opposite.op K) =
        localHomology (ModuleCat.of k k) ({x.val} : Set M) (finrank ℝ E)),
      (localHomologyKPresheaf (ModuleCat.of k k) M (finrank ℝ E)).kRestrict _ K hKU ≫
          eqToHom e =
        (localHomologyKPresheaf (ModuleCat.of k k) M (finrank ℝ E)).kRestrict _ {x.val} hU := by
    rintro K rfl _ _ _
    exact Category.comp_id _
  exact hK _ (Compacts.ext hT) _ _ _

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

section Boundaryless

open Manifold

variable {M} [BoundarylessManifold I M] [ChartedSpace E M]

/-- For a manifold `M` without boundary for the model `I`, and also charted on `E` itself, the
two readings of the stalk of the orientation sheaf at `x` as `Hₙ(M, M ∖ {x}; k)`, `n = dim E`,
agree: `orientationSheafStalkIsoOfMemInterior`, through the interior `M°`, and
`orientationSheafStalkLocalHomologyIso`, through `orientationSheafIsoOfBoundarylessManifold`. The
charts of `M` on `E` need not be related to `I`, and neither need those of `M°` on `E`: the
orientation K-sheaves use charts only to be K-sheaves. -/
theorem orientationSheafStalkIsoOfMemInterior_eq_orientationSheafStalkLocalHomologyIso
    (x : I.interior M) :
    orientationSheafStalkIsoOfMemInterior k M I x =
      orientationSheafStalkLocalHomologyIso k M I x.val := by
  have := ChartedSpace.locallyCompactSpace E M
  have := ChartedSpace.locallyCompactSpace E (I.interior M)
  refine Iso.ext (TopCat.Presheaf.stalk_hom_ext _ fun U hx ↦ ?_)
  rw [germ_orientationSheafStalkIsoOfMemInterior_hom,
    germ_orientationSheafStalkLocalHomologyIso_hom, orientationKSheafKRestrictSingleton_def,
    orientationKSheafKRestrictSingleton_def, orientationSheafIsoOfBoundarylessManifold_def]
  simp only [Iso.trans_hom, eqToIso.hom]
  -- `erw`: a composite of morphisms of sheaves is the composite of the morphisms of presheaves
  -- only by unfolding the full subcategory of sheaves
  erw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]
  simp only [TopCat.Sheaf.eqToHom_hom_app, Category.assoc]
  erw [orientationSheafPushforwardIso_hom_app_kRestrict_assoc k (E := E) (L := {x})]
  case hL => exact Set.singleton_subset_iff.2 hx
  case hKL => exact (Subtype.val_injective.preimage_singleton x).subset
  -- `erw`: the `eqToHom`s are between two descriptions of the same values, which agree only by
  -- unfolding
  erw [eqToHom_trans, eqToHom_refl, Category.comp_id]
  -- the two sides differ only in how the inclusion `M° → M` is written and in the proofs of the
  -- equalities in `eqToHom`
  rfl

/-- For a manifold `M` without boundary for the model `I`, and also charted on `E` itself, the
forward map of `orientationSheafInteriorStalkIso` at `x` is that of
`orientationSheafStalkLocalHomologyIso`, to `Hₙ(M, M ∖ {x}; k)`, `n = dim E`, followed by the
inverse of the isomorphism `localHomologyIsoOfIsOpenEmbedding` of the inclusion `M° → M`. -/
theorem orientationSheafInteriorStalkIso_hom_eq_orientationSheafStalkLocalHomologyIso_hom_comp
    (x : I.interior M) :
    (orientationSheafInteriorStalkIso k M I x).hom =
      (orientationSheafStalkLocalHomologyIso k M I x.val).hom ≫
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k)
          (I.isOpenEmbedding_subtypeVal_interior M) x (finrank ℝ E)).inv := by
  rw [← orientationSheafStalkIsoOfMemInterior_eq_orientationSheafStalkLocalHomologyIso,
    orientationSheafStalkIsoOfMemInterior, Iso.trans_hom, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

end Boundaryless

end SymplecticGeometry

end
