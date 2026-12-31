/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Basic
public import TauCeti.Topology.Sheaves.ExtensionByZero
public import SymplecticGeometry.Topology.Sheaves.ExtensionByZero

/-!
# The relative orientation sheaf as an extension by zero

Let `M` be a Hausdorff space charted on the closed half-space `{x | 0 ≤ f x}` of a
finite-dimensional real normed space `E`, for a nonzero continuous linear functional `f`, and let
`k` be a ring. This file compares the two orientation sheaves of `M` of
`OrientationSheaf/Basic.lean`, the relative orientation sheaf
`SymplecticGeometry.orientationRelBoundarySheaf k M hf` and the orientation sheaf
`SymplecticGeometry.orientationSheaf k M I`.

`SymplecticGeometry.orientationSheafInteriorRestrictIsoOf` compares, on the interior `M°`, the
sheaf of any K-sheaf `F` on `M` with the orientation sheaf, given an isomorphism of the pullback
of `F` to `M°` with the orientation K-sheaf of `M°`: the restriction of the sheaf of `F` is the
sheaf of its pullback (`TopCat.Sheaf.sheafEquivKSheafInverseSheafRestrictIso`), and the sheaf of
the orientation K-sheaf of `M°` is the restriction of the orientation sheaf
(`IsOpen.sheafRestrictPushforwardIso`). The lemma
`SymplecticGeometry.orientationSheafInteriorRestrictIsoOf_hom_app_kRestrict` computes it on
sections along a compact set.

The second section shows that the relative orientation sheaf is an extension by zero. On the
interior `M°` the two sheaves agree: excision along the open inclusion `j : M° → M`
(`SymplecticGeometry.orientationRelBoundaryKSheafPullbackIso`) identifies the pullback of the
K-sheaf of the first with the orientation K-sheaf of `M°`, so
`orientationSheafInteriorRestrictIsoOf` identifies the restrictions of the two sheaves; this is
`SymplecticGeometry.orientationRelBoundarySheafRestrictIso`, which
`SymplecticGeometry.orientationRelBoundarySheafRestrictIso_hom_app_kRestrict` computes on sections
along a compact set of `M°`. Since the stalks of the relative
sheaf vanish at the boundary points, `TopologicalSpace.Opens.isoExtendByZeroObj` turns this
isomorphism into `SymplecticGeometry.orientationRelBoundarySheafIso`, which identifies the
relative sheaf with `j_! j^* 𝔬_M` (`TopCat.Sheaf.extendByZeroRestrictFunctor`), `𝔬_M` the
orientation sheaf, as Pardon does in Definition A.6.2; followed by the counit
`j_! j^* 𝔬_M → 𝔬_M` of `TopologicalSpace.Opens.extendByZeroAdjunction`, it
restricts on `M°` to the isomorphism of the restrictions
(`SymplecticGeometry.sheafRestrict_map_orientationRelBoundarySheafIso_hom_comp_counit`). Tau Ceti
states this comparison in the docstring of `TauCeti.isKSheaf_localHomologyKPresheaf_halfSpace`
without proving it. The composite is the morphism
`SymplecticGeometry.orientationRelBoundarySheafToOrientationSheaf` from the relative orientation
sheaf to the orientation sheaf, a monomorphism (an instance) and an isomorphism on the stalks at
the points of `M°`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition A.6.2.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Manifold

universe w

namespace SymplecticGeometry

variable (k : Type w) [Ring k] (M : Type w) [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

section InteriorRestrict

variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  [LocallyCompactSpace M]

/-- The restriction to the interior `M°` of the sheaf of a K-sheaf `F` on `M`, given an
isomorphism `φ` from the pullback of `F` to `M°` to the orientation K-sheaf
`K ↦ Hₙ(M°, M° ∖ K; k)` of `M°`, `n = dim E`, is isomorphic to the restriction to `M°` of the
orientation sheaf of `M`. The restriction of the sheaf of `F` is the sheaf of the pullback of `F`
(`TopCat.Sheaf.sheafEquivKSheafInverseSheafRestrictIso`), which `φ` identifies with the sheaf of
the orientation K-sheaf of `M°`, the restriction of the orientation sheaf
(`IsOpen.sheafRestrictPushforwardIso`). -/
def orientationSheafInteriorRestrictIsoOf
    (F : TopCat.KSheaf (ModuleCat.{w} k) (TopCat.of M))
    (φ : haveI := ChartedSpace.locallyCompactSpace E (I.interior M)
      (TopCat.KSheaf.pullback
        (TopCat.ofHom (ContinuousMap.subtypeVal (I.interior M)))
        Subtype.val_injective).obj F ≅
        TauCeti.orientationKSheaf (ModuleCat.of k k) (I.interior M) E) :
    (I.interiorOpens M : Opens (TopCat.of M)).sheafRestrict.obj
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of M)).inverse.obj F) ≅
      (I.interiorOpens M : Opens (TopCat.of M)).sheafRestrict.obj (orientationSheaf k M I) :=
  haveI := ChartedSpace.locallyCompactSpace E (I.interior M)
  let U : Opens (TopCat.of M) := I.interiorOpens M
  (TopCat.Sheaf.sheafEquivKSheafInverseSheafRestrictIso U).app F ≪≫
    (TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior M))).inverse.mapIso φ ≪≫
    ((I.isOpen_interior_of_finiteDimensional M).sheafRestrictPushforwardIso (X := TopCat.of M)
      _).symm ≪≫
    U.sheafRestrict.mapIso (eqToIso (orientationSheaf_def k M I)).symm

/-- The isomorphism `orientationSheafInteriorRestrictIsoOf` compares the restriction of the sheaf
of `F` with the sheaf of the pullback of `F`, applies `φ`, and identifies the restriction of the
orientation sheaf, unfolded by `orientationSheaf_def`, with the sheaf of the
orientation K-sheaf of the interior. -/
theorem orientationSheafInteriorRestrictIsoOf_def
    (F : TopCat.KSheaf (ModuleCat.{w} k) (TopCat.of M))
    (φ : haveI := ChartedSpace.locallyCompactSpace E (I.interior M)
      (TopCat.KSheaf.pullback
        (TopCat.ofHom (ContinuousMap.subtypeVal (I.interior M)))
        Subtype.val_injective).obj F ≅
        TauCeti.orientationKSheaf (ModuleCat.of k k) (I.interior M) E) :
    orientationSheafInteriorRestrictIsoOf k M I F φ =
      haveI := ChartedSpace.locallyCompactSpace E (I.interior M)
      let U : Opens (TopCat.of M) := I.interiorOpens M
      (TopCat.Sheaf.sheafEquivKSheafInverseSheafRestrictIso U).app F ≪≫
        (TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior M))).inverse.mapIso
          φ ≪≫
        ((I.isOpen_interior_of_finiteDimensional M).sheafRestrictPushforwardIso (X := TopCat.of M)
          _).symm ≪≫
        U.sheafRestrict.mapIso (eqToIso (orientationSheaf_def k M I)).symm :=
  (rfl)

/-- On sections over an open `V` of the interior `M°`: send a section of the restriction of the
sheaf of `F` over `V` by `orientationSheafInteriorRestrictIsoOf`, read the result, through
`orientationSheaf_def` and `IsOpen.sheafRestrictPushforwardIso`, as a section of the sheaf of
the orientation K-sheaf of `M°`, that is, by `TopCat.sheafEquivKSheaf_inverse_obj_obj_obj`, of the
presheaf of that K-sheaf, and take its component on a compact `L ⊆ V`. The result is the
component of the given section on `L`, seen as a compact subset of `M`, followed by `φ` at `L`. -/
theorem orientationSheafInteriorRestrictIsoOf_hom_app_kRestrict
    (F : TopCat.KSheaf (ModuleCat.{w} k) (TopCat.of M))
    (φ : haveI := ChartedSpace.locallyCompactSpace E (I.interior M)
      (TopCat.KSheaf.pullback
        (TopCat.ofHom (ContinuousMap.subtypeVal (I.interior M)))
        Subtype.val_injective).obj F ≅
        TauCeti.orientationKSheaf (ModuleCat.of k k) (I.interior M) E)
    (V : Opens (I.interior M))
    (L : Compacts (I.interior M))
    (hL : (L : Set (I.interior M)) ⊆ V) :
    haveI := ChartedSpace.locallyCompactSpace E (I.interior M)
    let U : Opens (TopCat.of M) := I.interiorOpens M
    (orientationSheafInteriorRestrictIsoOf k M I F φ).hom.hom.app (Opposite.op V) ≫
        (U.sheafRestrict.map (eqToHom (orientationSheaf_def k M I))).hom.app (Opposite.op V) ≫
        ((I.isOpen_interior_of_finiteDimensional M).sheafRestrictPushforwardIso (X := TopCat.of M)
          ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior M))).inverse.obj
            (TauCeti.orientationKSheaf (ModuleCat.of k k) (I.interior M) E))).hom.hom.app
          (Opposite.op V) ≫
        eqToHom (TopCat.sheafEquivKSheaf_inverse_obj_obj_obj _ _
          (TauCeti.orientationKSheaf (ModuleCat.of k k) (I.interior M) E) V) ≫
        (TauCeti.orientationKSheaf (ModuleCat.of k k) (I.interior M) E).obj.kRestrict V L hL =
      F.obj.kRestrict
          (U.isOpenEmbedding_ofHomVal.isOpenMap.functor.obj V)
          (L.map _ continuous_subtypeVal) (Set.image_mono hL) ≫
        φ.hom.hom.app (Opposite.op L) := by
  have := ChartedSpace.locallyCompactSpace E (I.interior M)
  intro U
  -- first as morphisms of sheaves: the last two factors of the isomorphism cancel against the
  -- two maps after it
  have key : (orientationSheafInteriorRestrictIsoOf k M I F φ).hom ≫
        U.sheafRestrict.map (eqToHom (orientationSheaf_def k M I)) ≫
        ((I.isOpen_interior_of_finiteDimensional M).sheafRestrictPushforwardIso (X := TopCat.of M)
          ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior M))).inverse.obj
            (TauCeti.orientationKSheaf (ModuleCat.of k k) (I.interior M) E))).hom =
      (TopCat.Sheaf.sheafEquivKSheafInverseSheafRestrictIso _).hom.app F ≫
        (TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior M))).inverse.map
          φ.hom := by
    rw [orientationSheafInteriorRestrictIsoOf_def]
    -- the factors are sheaves on `TopCat.of U` or on `TopCat.of (I.interior M)`, which `simp`
    -- does not identify, so the cancellation is used as a statement about any isomorphisms
    have cancel : ∀ {C : Type _} [Category C] {A B D G P : C} (a : A ≅ B) (b : B ≅ D)
        (c : G ≅ D) (d : G ≅ P), (a ≪≫ b ≪≫ c.symm ≪≫ d).hom ≫ d.inv ≫ c.hom = a.hom ≫ b.hom := by
      intros; simp
    exact cancel _ _ _ _
  -- the components of the composites of sheaf morphisms are taken apart by definition, as `simp`
  -- cannot split them for the same reason
  have h := congrArg (fun ψ ↦ ψ.hom.app (Opposite.op V) ≫
      eqToHom (TopCat.sheafEquivKSheaf_inverse_obj_obj_obj _ _
        (TauCeti.orientationKSheaf (ModuleCat.of k k) (I.interior M) E) V) ≫
      (TauCeti.orientationKSheaf (ModuleCat.of k k) (I.interior M) E).obj.kRestrict V L hL) key
  refine h.trans
    ((TopCat.Sheaf.sheafEquivKSheafInverseSheafRestrictIso_hom_app_comp_map_app_kRestrict U V L hL
      φ.hom).trans ?_)
  -- the lemma reads the section and its component through `eqToHom`s that are identities
  rw [Opens.eqToHom_sheafRestrict_obj_obj_obj'_comp,
    TopCat.eqToHom_sheafEquivKSheaf_inverse_obj_obj_obj_comp,
    TopCat.KSheaf.eqToHom_pullback_ofHom_subtypeVal_obj_obj_obj_symm_comp]
  -- the two sides differ only in implicit arguments that agree by definition: the inclusion of
  -- the interior is written through `U` in the lemma and through `I.interior M` in `φ`
  rfl

end InteriorRestrict

section ExtensionByZero

variable {f : StrongDual ℝ E} [ChartedSpace {x : E | 0 ≤ f x} M] (hf : f ≠ 0)

/-- For `M` charted on the half-space `{x | 0 ≤ f x}`, `f ≠ 0`, the restrictions of the two
orientation sheaves to the interior `M°` of `M` are isomorphic. The restriction of the relative
orientation sheaf is the sheaf of the K-sheaf `K ↦ Hₙ(M, M ∖ K; k)` of compact subsets `K ⊆ M°`,
`n = dim E`; excision along the open inclusion of `M°`
(`orientationRelBoundaryKSheafPullbackIso`) identifies it with the orientation K-sheaf
`K ↦ Hₙ(M°, M° ∖ K; k)` of `M°`, whose sheaf is the restriction of the orientation sheaf. -/
def orientationRelBoundarySheafRestrictIso :
    ((f.halfSpaceModelWithCorners hf).interiorOpens M : Opens (TopCat.of M)).sheafRestrict.obj
        (orientationRelBoundarySheaf k M hf) ≅
      ((f.halfSpaceModelWithCorners hf).interiorOpens M : Opens (TopCat.of M)).sheafRestrict.obj
        (orientationSheaf k M (f.halfSpaceModelWithCorners hf)) :=
  haveI := ChartedSpace.locallyCompactSpace {x : E | 0 ≤ f x} M
  ((f.halfSpaceModelWithCorners hf).interiorOpens M : Opens (TopCat.of M)).sheafRestrict.mapIso
      (eqToIso (orientationRelBoundarySheaf_def k M hf)) ≪≫
    orientationSheafInteriorRestrictIsoOf k M (f.halfSpaceModelWithCorners hf)
      (orientationRelBoundaryKSheaf k M hf) (orientationRelBoundaryKSheafPullbackIso k M hf)

/-- The isomorphism `orientationRelBoundarySheafRestrictIso` is
`orientationSheafInteriorRestrictIsoOf` for the K-sheaf `orientationRelBoundaryKSheaf`, whose
sheaf is the relative orientation sheaf, and for the excision isomorphism
`orientationRelBoundaryKSheafPullbackIso`. -/
theorem orientationRelBoundarySheafRestrictIso_def :
    orientationRelBoundarySheafRestrictIso k M hf =
      haveI := ChartedSpace.locallyCompactSpace {x : E | 0 ≤ f x} M
      ((f.halfSpaceModelWithCorners hf).interiorOpens M : Opens (TopCat.of M)).sheafRestrict.mapIso
          (eqToIso (orientationRelBoundarySheaf_def k M hf)) ≪≫
        orientationSheafInteriorRestrictIsoOf k M (f.halfSpaceModelWithCorners hf)
          (orientationRelBoundaryKSheaf k M hf) (orientationRelBoundaryKSheafPullbackIso k M hf) :=
  (rfl)

/-- On sections over an open `V` of the interior `M°`: send a section of the relative orientation
sheaf over `V ⊆ M` by `orientationRelBoundarySheafRestrictIso`, read the result as a section of
the orientation K-sheaf of `M°` (`orientationSheaf_def`), and take its component on a compact
`L ⊆ V`. The result is the component on `L ⊆ M` of the given section, read
as a section of the local homology K-presheaf of `M` (`orientationRelBoundarySheaf_presheaf`),
followed by the excision isomorphism `orientationRelBoundaryKSheafPullbackIso` at `L`. -/
theorem orientationRelBoundarySheafRestrictIso_hom_app_kRestrict
    (V : Opens ((f.halfSpaceModelWithCorners hf).interior M))
    (L : Compacts ((f.halfSpaceModelWithCorners hf).interior M))
    (hL : (L : Set ((f.halfSpaceModelWithCorners hf).interior M)) ⊆ V) :
    haveI := ChartedSpace.locallyCompactSpace E ((f.halfSpaceModelWithCorners hf).interior M)
    let U : Opens (TopCat.of M) := (f.halfSpaceModelWithCorners hf).interiorOpens M
    (orientationRelBoundarySheafRestrictIso k M hf).hom.hom.app (Opposite.op V) ≫
        eqToHom (congrArg
          (fun F ↦ F.presheaf.obj (Opposite.op (U.isOpenEmbedding_ofHomVal.functor.obj V)))
          (orientationSheaf_def k M (f.halfSpaceModelWithCorners hf))) ≫
        (TauCeti.orientationKSheaf (ModuleCat.of k k)
          ((f.halfSpaceModelWithCorners hf).interior M) E).obj.kRestrict
          ((Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal
            ((f.halfSpaceModelWithCorners hf).interior M)))).obj
            (U.isOpenEmbedding_ofHomVal.functor.obj V)) L
          (fun z hz ↦ ⟨z, hL hz, rfl⟩) =
      eqToHom (congrArg (fun P ↦ P.obj (Opposite.op (U.isOpenEmbedding_ofHomVal.functor.obj V)))
          (orientationRelBoundarySheaf_presheaf k M hf)) ≫
        (TauCeti.localHomologyKPresheaf (ModuleCat.of k k) M (Module.finrank ℝ E)).kRestrict
          (U.isOpenEmbedding_ofHomVal.functor.obj V) (L.map _ continuous_subtypeVal)
          (Set.image_mono hL) ≫
        (orientationRelBoundaryKSheafPullbackIso k M hf).hom.hom.app (Opposite.op L) := by
  have := ChartedSpace.locallyCompactSpace {x : E | 0 ≤ f x} M
  have h := orientationSheafInteriorRestrictIsoOf_hom_app_kRestrict k M
    (f.halfSpaceModelWithCorners hf) (orientationRelBoundaryKSheaf k M hf)
    (orientationRelBoundaryKSheafPullbackIso k M hf) V L hL
  rw [orientationRelBoundarySheafRestrictIso_def, Iso.trans_hom]
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Functor.mapIso_hom,
    eqToIso.hom] at h ⊢
  rw [IsOpen.sheafRestrictPushforwardIso_hom_hom_app] at h
  simp only [eqToHom_trans_assoc] at h
  erw [TopCat.KPresheaf.toPresheaf_map_kRestrict] at h
  simp only [eqToHom_map, ObjectProperty.eqToHom_hom, eqToHom_app] at h ⊢
  rw [Category.assoc]
  refine (eqToHom_comp_iff _ _ _).2 ?_
  refine h.trans ?_
  -- the two `eqToHom`s compose to an identity: their ends agree on unfolding
  -- `orientationRelBoundaryKSheaf`
  exact ((eqToHom_trans_assoc _ _ _).trans (Category.id_comp _)).symm

/-- `orientationRelBoundarySheafRestrictIso_hom_app_kRestrict`
composed on the right with a morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: an object at which two of the composites meet is
-- spelled differently on the two sides of the junction, and the spellings agree only by
-- unfolding, so the generated form keeps a composite `(_ ≫ _) ≫ h` on the right side.
theorem orientationRelBoundarySheafRestrictIso_hom_app_kRestrict_assoc
    (V : Opens ((f.halfSpaceModelWithCorners hf).interior M))
    (L : Compacts ((f.halfSpaceModelWithCorners hf).interior M))
    (hL : (L : Set ((f.halfSpaceModelWithCorners hf).interior M)) ⊆ V)
    {Z : ModuleCat.{w} k}
    (h : haveI := ChartedSpace.locallyCompactSpace E ((f.halfSpaceModelWithCorners hf).interior M)
      (TauCeti.orientationKSheaf (ModuleCat.of k k)
        ((f.halfSpaceModelWithCorners hf).interior M) E).obj.obj (Opposite.op L) ⟶ Z) :
    haveI := ChartedSpace.locallyCompactSpace E ((f.halfSpaceModelWithCorners hf).interior M)
    let U : Opens (TopCat.of M) := (f.halfSpaceModelWithCorners hf).interiorOpens M
    (orientationRelBoundarySheafRestrictIso k M hf).hom.hom.app (Opposite.op V) ≫
        eqToHom (congrArg
          (fun F ↦ F.presheaf.obj (Opposite.op (U.isOpenEmbedding_ofHomVal.functor.obj V)))
          (orientationSheaf_def k M (f.halfSpaceModelWithCorners hf))) ≫
        (TauCeti.orientationKSheaf (ModuleCat.of k k)
          ((f.halfSpaceModelWithCorners hf).interior M) E).obj.kRestrict
          ((Opens.map (TopCat.ofHom (ContinuousMap.subtypeVal
            ((f.halfSpaceModelWithCorners hf).interior M)))).obj
            (U.isOpenEmbedding_ofHomVal.functor.obj V)) L
          (fun z hz ↦ ⟨z, hL hz, rfl⟩) ≫ h =
      eqToHom (congrArg (fun P ↦ P.obj (Opposite.op (U.isOpenEmbedding_ofHomVal.functor.obj V)))
          (orientationRelBoundarySheaf_presheaf k M hf)) ≫
        (TauCeti.localHomologyKPresheaf (ModuleCat.of k k) M (Module.finrank ℝ E)).kRestrict
          (U.isOpenEmbedding_ofHomVal.functor.obj V) (L.map _ continuous_subtypeVal)
          (Set.image_mono hL) ≫
        (orientationRelBoundaryKSheafPullbackIso k M hf).hom.hom.app (Opposite.op L) ≫ h := by
  apply reassoc_of% @orientationRelBoundarySheafRestrictIso_hom_app_kRestrict
  exact hL

/-- For `M` charted on the half-space `{x | 0 ≤ f x}`, `f ≠ 0`, the orientation sheaf of `M`
relative to its boundary is the extension by zero
`(TopCat.Sheaf.extendByZeroRestrictFunctor 𝔬_M).obj U = j_! j^* 𝔬_M` of the restriction of the
orientation sheaf `𝔬_M = orientationSheaf k M I` to the interior `U` of `M`, `I` the model
`f.halfSpaceModelWithCorners hf` and `j : U → M` the inclusion. The stalks of the
relative orientation sheaf vanish at the boundary points, so this is
`TopologicalSpace.Opens.isoExtendByZeroObj` applied to
`orientationRelBoundarySheafRestrictIso`. -/
def orientationRelBoundarySheafIso :
    orientationRelBoundarySheaf k M hf ≅
      (TopCat.Sheaf.extendByZeroRestrictFunctor
        (orientationSheaf k M (f.halfSpaceModelWithCorners hf))).obj
        ((f.halfSpaceModelWithCorners hf).interiorOpens M) :=
  Opens.isoExtendByZeroObj _
    (fun _ hx ↦ isZero_stalk_orientationRelBoundarySheaf k hf
      (by rw [← ModelWithCorners.compl_interior]; exact hx))
    (orientationRelBoundarySheafRestrictIso k M hf)

/-- The isomorphism `orientationRelBoundarySheafIso` is
`TopologicalSpace.Opens.isoExtendByZeroObj` applied to
`orientationRelBoundarySheafRestrictIso`. -/
theorem orientationRelBoundarySheafIso_def :
    orientationRelBoundarySheafIso k M hf =
      Opens.isoExtendByZeroObj _
        (fun _ hx ↦ isZero_stalk_orientationRelBoundarySheaf k hf
          (by rw [← ModelWithCorners.compl_interior]; exact hx))
        (orientationRelBoundarySheafRestrictIso k M hf) :=
  (rfl)

/-- The isomorphism `orientationRelBoundarySheafIso`, followed by the counit `j_! j^* 𝔬_M ⟶ 𝔬_M`
of the adjunction between extension by zero and restriction along the inclusion `j` of the
interior, restricts on the interior to `orientationRelBoundarySheafRestrictIso`. -/
theorem sheafRestrict_map_orientationRelBoundarySheafIso_hom_comp_counit :
    ((f.halfSpaceModelWithCorners hf).interiorOpens M : Opens (TopCat.of M)).sheafRestrict.map
        ((orientationRelBoundarySheafIso k M hf).hom ≫
          (Opens.extendByZeroAdjunction _ (ModuleCat.{w} k)).counit.app
            (orientationSheaf k M (f.halfSpaceModelWithCorners hf))) =
      (orientationRelBoundarySheafRestrictIso k M hf).hom := by
  rw [orientationRelBoundarySheafIso_def,
    Opens.sheafRestrict_map_isoExtendByZeroObj_hom_comp_counit]

/-- A morphism `φ : 𝔬_rel → 𝔬_M` from the relative orientation sheaf to the orientation sheaf
whose restriction to the interior is `orientationRelBoundarySheafRestrictIso` is, after the
inverse of `orientationRelBoundarySheafIso`, the counit `j_! j^* 𝔬_M ⟶ 𝔬_M` of the adjunction
between extension by zero and restriction along the inclusion `j` of the interior. -/
@[reassoc]
theorem orientationRelBoundarySheafIso_inv_comp_eq_counit
    (φ : orientationRelBoundarySheaf k M hf ⟶
      orientationSheaf k M (f.halfSpaceModelWithCorners hf))
    (h : ((f.halfSpaceModelWithCorners hf).interiorOpens M : Opens (TopCat.of M)).sheafRestrict.map
        φ =
      (orientationRelBoundarySheafRestrictIso k M hf).hom) :
    (orientationRelBoundarySheafIso k M hf).inv ≫ φ =
      (Opens.extendByZeroAdjunction _ (ModuleCat.{w} k)).counit.app
        (orientationSheaf k M (f.halfSpaceModelWithCorners hf)) := by
  rw [orientationRelBoundarySheafIso_def, Opens.isoExtendByZeroObj_inv_comp_eq_counit _ _ _ φ h]

/-- The morphism `𝔬_rel ⟶ 𝔬_M` from the orientation sheaf of `M` relative to its boundary to the
orientation sheaf of `M`, for the half-space model `I = f.halfSpaceModelWithCorners hf`: the
isomorphism `orientationRelBoundarySheafIso` with `j_! j^* 𝔬_M`, followed by the counit
`j_! j^* 𝔬_M ⟶ 𝔬_M` of the adjunction between extension by zero and restriction along the
inclusion `j` of the interior. -/
def orientationRelBoundarySheafToOrientationSheaf :
    orientationRelBoundarySheaf k M hf ⟶ orientationSheaf k M (f.halfSpaceModelWithCorners hf) :=
  (orientationRelBoundarySheafIso k M hf).hom ≫
    (Opens.extendByZeroAdjunction _ (ModuleCat.{w} k)).counit.app
      (orientationSheaf k M (f.halfSpaceModelWithCorners hf))

lemma orientationRelBoundarySheafToOrientationSheaf_def :
    orientationRelBoundarySheafToOrientationSheaf k M hf =
      (orientationRelBoundarySheafIso k M hf).hom ≫
        (Opens.extendByZeroAdjunction _ (ModuleCat.{w} k)).counit.app
          (orientationSheaf k M (f.halfSpaceModelWithCorners hf)) :=
  (rfl)

/-- The morphism `𝔬_rel ⟶ 𝔬_M` is a monomorphism of sheaves: it is an isomorphism followed by the
counit of `j_! ⊣ j^*` at `𝔬_M`. -/
instance : Mono (orientationRelBoundarySheafToOrientationSheaf k M hf) := by
  rw [orientationRelBoundarySheafToOrientationSheaf_def]
  infer_instance

/-- The morphism `𝔬_rel ⟶ 𝔬_M` is a monomorphism of presheaves. -/
instance : Mono (orientationRelBoundarySheafToOrientationSheaf k M hf).hom := by
  rw [orientationRelBoundarySheafToOrientationSheaf_def, ObjectProperty.FullSubcategory.comp_hom]
  infer_instance

/-- At a point of the interior, `orientationRelBoundarySheafToOrientationSheaf` is an
isomorphism on stalks. -/
theorem isIso_stalkFunctor_map_orientationRelBoundarySheafToOrientationSheaf {x : M}
    (hx : x ∈ (f.halfSpaceModelWithCorners hf).interior M) :
    IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) x).map
      (orientationRelBoundarySheafToOrientationSheaf k M hf).hom) := by
  have : IsIso (((f.halfSpaceModelWithCorners hf).interiorOpens M :
        Opens (TopCat.of M)).sheafRestrict.map
          (orientationRelBoundarySheafToOrientationSheaf k M hf)) := by
    rw [orientationRelBoundarySheafToOrientationSheaf_def,
      sheafRestrict_map_orientationRelBoundarySheafIso_hom_comp_counit]
    infer_instance
  exact Opens.isIso_stalkFunctor_map_of_isIso_sheafRestrict_map _ _ (Opens.mem_mk.2 hx)

end ExtensionByZero

end SymplecticGeometry

end
