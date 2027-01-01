/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Compose.Basic
public import SymplecticGeometry.Topology.Sheaves.KSheaf.Pullback
public import SymplecticGeometry.Topology.Sheaves.KSheaf.Stalk

/-!
# Composing K-sheaves with a functor

Let `G : C ⥤ D` be a functor that preserves limits and filtered colimits. On a locally compact
Hausdorff space, composing a K-sheaf `F` with `G` gives a K-sheaf `F ⋙ G` (Tau Ceti's
`TopCat.KPresheaf.IsKSheaf.comp`), and composing a sheaf with `G` gives a sheaf (Mathlib's
`CategoryTheory.sheafCompose`). These two operations agree under Tau Ceti's equivalence
`TopCat.sheafEquivKSheaf` of sheaves and K-sheaves: the sheaf of `F`, composed with `G`, is the
sheaf of `F ⋙ G`, naturally in `F`. On sections over an open `U`, both are limits of the values of
`F ⋙ G` on the compact subsets of `U`, and the isomorphism is Tau Ceti's
`TopCat.KPresheaf.toPresheafCompIso`.

On stalks it is the identity of `G(F({x}))`, read through `TopCat.Presheaf.stalkCompIso` and
`TopCat.KSheaf.sheafStalkIso`
(`TopCat.KSheaf.stalkFunctor_map_sheafComposeIso_hom_app_comp_sheafStalkIso_hom`).

Combined with Tau Ceti's pullback of K-sheaves along an injective map, read on sheaves by
`TopCat.Sheaf.sheafEquivKSheafInversePullbackIso`, this identifies the twist of a sheaf pullback
of the sheaf of a K-sheaf with the sheaf of the twisted K-sheaf pullback
(`TopCat.KSheaf.sheafComposePullbackIso`), and, through the counit of the equivalence, the K-sheaf
of the twisted sheaf pullback of a sheaf isomorphic to the sheaf of a K-sheaf with the twisted
K-sheaf pullback (`TopCat.KSheaf.sheafComposePullbackKSheafIsoOfIso`).

The main example is the twist `Hom(L, -) = ihom L` of K-sheaves of modules by a finitely
presented module `L` (`ModuleCat.preservesFilteredColimits_ihom`).

## Main definitions

* `TopCat.KSheaf.compose`: the functor `F ↦ F ⋙ G` on K-sheaves.
* `TopCat.KSheaf.sheafComposeIso`: the sheaf of `F`, composed with `G`, is the sheaf of
  `F ⋙ G`.
* `TopCat.KSheaf.sheafComposePullbackIso`: for an injective continuous map `c`, the sheaf pullback
  along `c` of the sheaf of a K-sheaf `R`, composed with `G`, is the sheaf of `c^* R ⋙ G`.
* `TopCat.KSheaf.sheafComposePullbackKSheafIso`: the same, read on K-sheaves: the K-sheaf of that
  sheaf is `c^* R ⋙ G`.
* `TopCat.KSheaf.sheafComposePullbackKSheafIsoOfIso`: for an isomorphism `φ` from a sheaf `P`
  to the sheaf of `R`, the K-sheaf of the sheaf pullback of `P` along `c`, composed with `G`,
  is `c^* R ⋙ G`.

## Main results

* `TopCat.KSheaf.sheafComposeIso_hom_app_hom_app_kRestrict`: the isomorphism on sections.
* `TopCat.KSheaf.stalkFunctor_map_sheafComposeIso_hom_app_comp_sheafStalkIso_hom`: the
  isomorphism on stalks.
* `TopCat.KSheaf.sheafComposePullbackIso_hom_hom_app_kRestrict`: the isomorphism
  `sheafComposePullbackIso` on sections.
* `TopCat.KSheaf.kGerm_sheafEquivKSheaf_functor_map_comp_sheafComposePullbackKSheafIso_hom_app`:
  the isomorphism `sheafComposePullbackKSheafIso`, after the K-sheaf morphism of a morphism into its
  source, on germs.
* `TopCat.KSheaf.map_pullbackPushforwardUnit_app_kGerm_sheafComposePullbackKSheafIsoOfIso_hom_app`:
  the isomorphism `sheafComposePullbackKSheafIsoOfIso` on the germs of the pullbacks of sections.
* `TopCat.KSheaf.stalkFunctor_map_sheafComposePullbackIso_hom_comp_sheafStalkIso_hom`: the
  isomorphism `sheafComposePullbackIso` on stalks.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix A.1, Lemma A.1.8.
-/

public section

universe w u v

open CategoryTheory Limits Opposite TopologicalSpace

namespace TopCat.KSheaf

variable {C : Type u} [Category.{w} C] {D : Type v} [Category.{w} D] {X : TopCat.{w}}
  [T2Space X] [LocallyCompactSpace X] (G : C ⥤ D)
  [PreservesLimitsOfSize.{w, w} G] [PreservesFilteredColimitsOfSize.{w, w} G]

/-- Composing K-sheaves with a functor `G` that preserves limits and filtered colimits: the
K-sheaf `F ⋙ G` (`TopCat.KPresheaf.IsKSheaf.comp`). -/
@[expose] noncomputable def compose : KSheaf C X ⥤ KSheaf D X :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ (Functor.whiskeringRight _ _ _).obj G)
    fun F ↦ F.property.comp G

@[simp]
lemma compose_obj_obj (F : KSheaf C X) : ((compose G).obj F).obj = F.obj ⋙ G :=
  (rfl)

/-- The value of the composed K-sheaf `F ⋙ G` on a compact set `K` is `G(F(K))`. Through
`eqToHom` of this equality, composites that pass from the values of `F ⋙ G` to `G` applied to
those of `F` have the same middle objects on both sides, so that `rw` can reassociate them. -/
lemma compose_obj_obj_obj (F : KSheaf C X) (K : (Compacts X)ᵒᵖ) :
    ((compose G).obj F).obj.obj K = G.obj (F.obj.obj K) :=
  (rfl)

-- Not `@[simp]`: after this rewrite, the composites around the right side keep the folded
-- objects of the left side, which agree with those of the right side only after unfolding, so
-- `Category.comp_id`, `Category.id_comp` and the `cancelIso` simproc no longer match. `simp`
-- would then fail on `((compose G).map φ).hom ≫ 𝟙 _ = ((compose G).map φ).hom` and on
-- `((compose G).map e.hom).hom ≫ ((compose G).map e.inv).hom = 𝟙 _`,
-- which it proves while this lemma is untagged.
-- Stated in the type of the right side, which is that of the left side only up to unfolding, so
-- that `simp only` with this lemma proves its statement. A goal stated in the type of the left
-- side is left at `b = b` after the rewrite, since `simp` closes that only in the type of `b`;
-- `rw` closes it.
lemma compose_map_hom {F F' : KSheaf C X} (φ : F ⟶ F') :
    Eq (α := F.obj ⋙ G ⟶ F'.obj ⋙ G) ((compose G).map φ).hom
      (Functor.whiskerRight φ.hom G) :=
  (rfl)

variable [HasLimitsOfSize.{w, w} C] [HasColimitsOfSize.{w, w} C]
  {FC : C → C → Type*} {CC : C → Type w} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
  [ConcreteCategory C FC] [(forget C).ReflectsIsomorphisms]
  [PreservesLimitsOfSize.{w, w} (forget C)] [PreservesFilteredColimitsOfSize.{w, w} (forget C)]
  [HasLimitsOfSize.{w, w} D] [HasColimitsOfSize.{w, w} D]
  {FD : D → D → Type*} {CD : D → Type w} [∀ X Y, FunLike (FD X Y) (CD X) (CD Y)]
  [ConcreteCategory D FD] [(forget D).ReflectsIsomorphisms]
  [PreservesLimitsOfSize.{w, w} (forget D)] [PreservesFilteredColimitsOfSize.{w, w} (forget D)]

/-- **Composing with a functor commutes with taking sheaves of K-sheaves.** For a functor `G`
that preserves limits and filtered colimits, the sheaf of a K-sheaf `F`, composed with `G`, is the
sheaf of the K-sheaf `F ⋙ G`, naturally in `F`. On sections over `U` it sends the image under `G`
of a section to the section whose components on the compact subsets of `U` are the images under
`G` of its components (`sheafComposeIso_hom_app_hom_app_kRestrict`). -/
noncomputable def sheafComposeIso :
    (sheafEquivKSheaf C X).inverse ⋙ sheafCompose _ G ≅
      compose G ⋙ (sheafEquivKSheaf D X).inverse :=
  NatIso.ofComponents (fun F ↦ ObjectProperty.isoMk _ (F.obj.toPresheafCompIso G)) fun {F F'} φ ↦
    ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun ⟨U⟩ ↦
      KPresheaf.toPresheaf_hom_ext (F'.obj ⋙ G) fun K hK ↦ by
        -- The components of the four morphisms, through the definitions of `sheafCompose`, of
        -- the inverse of `sheafEquivKSheaf`, of `compose` and of `ObjectProperty.isoMk`.
        change (G.map ((KPresheaf.toPresheafFunctorMap φ.hom).app (op U)) ≫
            (F'.obj.toPresheafCompIso G).hom.app (op U)) ≫ KPresheaf.kRestrict (F'.obj ⋙ G) U K hK =
          ((F.obj.toPresheafCompIso G).hom.app (op U) ≫
            (KPresheaf.toPresheafFunctorMap (Functor.whiskerRight φ.hom G)).app (op U)) ≫
              KPresheaf.kRestrict (F'.obj ⋙ G) U K hK
        rw [Category.assoc, Category.assoc, KPresheaf.toPresheafCompIso_hom_app_kRestrict,
          ← G.map_comp, KPresheaf.toPresheafFunctorMap_app, KPresheaf.toPresheafFunctorMap_app,
          KPresheaf.toPresheafFunctorMap_app_kRestrict,
          KPresheaf.toPresheafFunctorMap_app_kRestrict,
          KPresheaf.toPresheafCompIso_hom_app_kRestrict_assoc, G.map_comp,
          Functor.whiskerRight_app]

/-- `sheafComposeIso` on sections: it sends the image under `G` of a section of the sheaf of `F`
over `U` to the section of the sheaf of `F ⋙ G` whose component on a compact `K ⊆ U` is the image
under `G` of the component of the given section. The component is read in `G(F(K))` through
`TopCat.KSheaf.compose_obj_obj_obj`, so that both sides end in the same object. -/
-- The composite `kRestrict ≫ eqToHom` is typed on `toPresheafObj U`, the source of `kRestrict`, as
-- in `TopCat.KSheaf.germ_sheafStalkIso_hom_assoc`, so that this lemma rewrites the goal that one
-- leaves. Its `_assoc` form is written out below, not generated by `@[reassoc]`, which would keep
-- this composite bracketed as a whole, a shape that no goal has.
theorem sheafComposeIso_hom_app_hom_app_kRestrict (F : KSheaf C X) (U : Opens X)
    (K : Compacts X) (h : (K : Set X) ⊆ U) :
    ((sheafComposeIso G).hom.app F).hom.app (op U) ≫
        CategoryStruct.comp (X := ((compose G).obj F).obj.toPresheafObj U)
          (((compose G).obj F).obj.kRestrict U K h) (eqToHom (compose_obj_obj_obj G F (op K))) =
      G.map (F.obj.kRestrict U K h) := by
  -- the values of `(compose G).obj F` are those of `F.obj ⋙ G` (`compose_obj_obj`)
  rw [← KPresheaf.toPresheafCompIso_hom_app_kRestrict G F.obj U K h]
  exact congrArg _ (Category.comp_id _)

/-- `sheafComposeIso_hom_app_hom_app_kRestrict` followed by a morphism `k` out of `G(F(K))`. -/
-- Written out, not generated, with `kRestrict ≫ eqToHom ≫ k` typed on `toPresheafObj U`, the
-- source of `kRestrict`, as in the lemma above.
theorem sheafComposeIso_hom_app_hom_app_kRestrict_assoc (F : KSheaf C X) (U : Opens X)
    (K : Compacts X) (h : (K : Set X) ⊆ U) {Z : D} (k : G.obj (F.obj.obj (op K)) ⟶ Z) :
    ((sheafComposeIso G).hom.app F).hom.app (op U) ≫
        CategoryStruct.comp (X := ((compose G).obj F).obj.toPresheafObj U)
          (((compose G).obj F).obj.kRestrict U K h)
          (eqToHom (compose_obj_obj_obj G F (op K)) ≫ k) =
      G.map (F.obj.kRestrict U K h) ≫ k :=
  (congrArg _ (Category.assoc _ _ _).symm).trans <| (Category.assoc _ _ _).symm.trans
    (eq_whisker (sheafComposeIso_hom_app_hom_app_kRestrict G F U K h) k)

/-- `sheafComposeIso` on stalks. At a point `x`, read the stalk of the sheaf of `F` composed with
`G` as `G` of the stalk of the sheaf of `F` (`TopCat.Presheaf.stalkCompIso`), then as `G(F({x}))`
(`TopCat.KSheaf.sheafStalkIso`), and the stalk of the sheaf of `F ⋙ G` as `(F ⋙ G)({x})`, which is
`G(F({x}))` (`TopCat.KSheaf.compose_obj_obj_obj`): the map that `sheafComposeIso` gives is the
identity. Both sides end in `G(F({x}))`, so that the `_assoc` form rewrites with `rw`. -/
@[reassoc]
theorem stalkFunctor_map_sheafComposeIso_hom_app_comp_sheafStalkIso_hom
    (F : KSheaf C X) (x : X) :
    (Presheaf.stalkFunctor D x).map ((sheafComposeIso G).hom.app F).hom ≫
        (sheafStalkIso ((compose G).obj F) x).hom ≫ eqToHom (compose_obj_obj_obj G F (op {x})) =
      (Presheaf.stalkCompIso G x ((sheafEquivKSheaf C X).inverse.obj F).presheaf).hom ≫
        G.map (sheafStalkIso F x).hom := by
  refine Presheaf.stalk_hom_ext _ fun U hx ↦ ?_
  dsimp only [Functor.comp_obj, sheafCompose_obj_obj]
  rw [Presheaf.stalkFunctor_map_germ_assoc, germ_sheafStalkIso_hom_assoc,
    Presheaf.germ_stalkCompIso_hom_assoc, ← G.map_comp, germ_sheafStalkIso_hom,
    sheafComposeIso_hom_app_hom_app_kRestrict]
  -- the two sides differ only in the source of `G.map`: the sections over `U` of the sheaf of
  -- `F`, and those of `F.obj.toPresheaf`, the same by `sheafEquivKSheaf_inverse_obj_obj`
  rfl

section Pullback

variable {Y : TopCat.{w}} [T2Space Y] [LocallyCompactSpace Y] {c : X ⟶ Y}
  (hc : Function.Injective c) (R : KSheaf C Y)

/-- **The twisted sheaf pullback of the sheaf of a K-sheaf.** Let `c : X ⟶ Y` be an injective
continuous map of locally compact Hausdorff spaces, `R` a K-sheaf on `Y` and `G` a functor that
preserves limits and filtered colimits. The sheaf pullback along `c` of the sheaf of `R`, composed
with `G`, is the sheaf of the K-sheaf `c^* R ⋙ G`, whose value on a compact `L ⊆ X` is
`G(R(c(L)))`: it is `TopCat.Sheaf.sheafEquivKSheafInversePullbackIso` inside `G`, followed by
`sheafComposeIso`. On sections it is described by
`sheafComposePullbackIso_hom_hom_app_kRestrict`, and on stalks by
`stalkFunctor_map_sheafComposePullbackIso_hom_comp_sheafStalkIso_hom`. -/
noncomputable def sheafComposePullbackIso :
    (sheafCompose _ G).obj ((Sheaf.pullback C c).obj ((sheafEquivKSheaf C Y).inverse.obj R)) ≅
      (sheafEquivKSheaf D X).inverse.obj ((compose G).obj ((pullback c hc).obj R)) :=
  (sheafCompose _ G).mapIso ((Sheaf.sheafEquivKSheafInversePullbackIso hc).app R) ≪≫
    (sheafComposeIso G).app _

lemma sheafComposePullbackIso_def :
    sheafComposePullbackIso G hc R =
      (sheafCompose _ G).mapIso ((Sheaf.sheafEquivKSheafInversePullbackIso hc).app R) ≪≫
        (sheafComposeIso G).app _ :=
  (rfl)

/-- `sheafComposePullbackIso` on sections. Let `P` be the sheaf of `R`. For a section `s` of `P`
over an open `U ⊆ Y`, take its image in `c^* P` over `c⁻¹(U)` under the unit `P ⟶ c_* c^* P` of
the adjunction, and apply `G`; the isomorphism sends this to the section of the sheaf of
`c^* R ⋙ G` whose component on a compact `L ⊆ c⁻¹(U)` is `G` applied to the component of `s` on
`c(L)`. The section `s` is read as a section of the presheaf of `R` by
`TopCat.sheafEquivKSheaf_inverse_obj_obj_obj`, its component on `c(L)` as a value of `c^* R` on
`L` by `TopCat.KSheaf.pullback_obj_obj_obj`, and the component of the image in `G((c^* R)(L))`
by `TopCat.KSheaf.compose_obj_obj_obj`. -/
-- The composite `kRestrict ≫ eqToHom` is typed on `toPresheafObj`, the source of `kRestrict`, as
-- in `sheafComposeIso_hom_app_hom_app_kRestrict`.
theorem sheafComposePullbackIso_hom_hom_app_kRestrict (U : Opens Y) (L : Compacts X)
    (hL : (L : Set X) ⊆ (Opens.map c).obj U) :
    G.map ((Sheaf.pullbackPushforwardUnit c ((sheafEquivKSheaf C Y).inverse.obj R)).app (op U)) ≫
        (sheafComposePullbackIso G hc R).hom.hom.app (op ((Opens.map c).obj U)) ≫
        CategoryStruct.comp (X := ((compose G).obj ((pullback c hc).obj R)).obj.toPresheafObj
            ((Opens.map c).obj U))
          (((compose G).obj ((pullback c hc).obj R)).obj.kRestrict ((Opens.map c).obj U) L hL)
          (eqToHom (compose_obj_obj_obj G _ (op L))) =
      G.map (eqToHom (sheafEquivKSheaf_inverse_obj_obj_obj C Y R U) ≫
        R.obj.kRestrict U (Compacts.map c c.hom.continuous L)
          (by rw [Compacts.coe_map]; exact Set.image_subset_iff.2 hL) ≫
        eqToHom (pullback_obj_obj_obj hc R L).symm) := by
  rw [sheafComposePullbackIso_def, Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app, Iso.app_hom, Functor.mapIso_hom, sheafCompose_map_hom,
    Functor.whiskerRight_app]
  -- `erw`: the target of the component of `sheafComposeIso` is the sheaf of the twisted K-sheaf,
  -- whose sections are those of its presheaf, the source of `kRestrict`, only by unfolding
  -- `TopCat.sheafEquivKSheaf_inverse_obj_obj_obj`
  erw [Category.assoc, sheafComposeIso_hom_app_hom_app_kRestrict, ← G.map_comp, ← G.map_comp]
  congr 1
  rw [← Sheaf.sheafEquivKSheafInversePullbackIso_hom_app_kRestrict hc R U L hL,
    eqToHom_sheafEquivKSheaf_inverse_obj_obj_obj_comp, Iso.app_hom]

/-- **The K-sheaf of the twisted sheaf pullback of the sheaf of a K-sheaf.** The isomorphism of
K-sheaves on `X` from the K-sheaf (`TopCat.sheafEquivKSheaf`) of the sheaf `G ∘ c^* P`, `P` the
sheaf of `R`, to the K-sheaf `c^* R ⋙ G`: the K-sheaf of `sheafComposePullbackIso`, followed by
the counit of `TopCat.sheafEquivKSheaf`. On germs it is described by
`kGerm_sheafEquivKSheaf_functor_map_comp_sheafComposePullbackKSheafIso_hom_app`. -/
noncomputable def sheafComposePullbackKSheafIso :
    (sheafEquivKSheaf D X).functor.obj ((sheafCompose _ G).obj
        ((Sheaf.pullback C c).obj ((sheafEquivKSheaf C Y).inverse.obj R))) ≅
      (compose G).obj ((pullback c hc).obj R) :=
  (sheafEquivKSheaf D X).functor.mapIso (sheafComposePullbackIso G hc R) ≪≫
    (sheafEquivKSheaf D X).counitIso.app _

lemma sheafComposePullbackKSheafIso_def :
    sheafComposePullbackKSheafIso G hc R =
      (sheafEquivKSheaf D X).functor.mapIso (sheafComposePullbackIso G hc R) ≪≫
        (sheafEquivKSheaf D X).counitIso.app _ :=
  (rfl)

lemma sheafComposePullbackKSheafIso_hom :
    (sheafComposePullbackKSheafIso G hc R).hom =
      (sheafEquivKSheaf D X).functor.map (sheafComposePullbackIso G hc R).hom ≫
        (sheafEquivKSheaf D X).counitIso.hom.app _ := by
  rw [sheafComposePullbackKSheafIso_def, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom]

/-- **`sheafComposePullbackKSheafIso` on germs.** Let `f` be a morphism from a sheaf `F` on `X`
to the twisted sheaf pullback `G ∘ c^* P`, `P` the sheaf of `R`. The K-sheaf morphism of `f`,
followed by `sheafComposePullbackKSheafIso`, sends the germ along a compact `K ⊆ U` of a section
of `F` over `U` to the component on `K` of the image of that section under `f` and
`sheafComposePullbackIso`, read as a section of the presheaf of `c^* R ⋙ G` by
`TopCat.sheafEquivKSheaf_inverse_obj_obj_obj`. -/
theorem kGerm_sheafEquivKSheaf_functor_map_comp_sheafComposePullbackKSheafIso_hom_app
    {F : TopCat.Sheaf D X}
    (f : F ⟶ (sheafCompose _ G).obj
      ((Sheaf.pullback C c).obj ((sheafEquivKSheaf C Y).inverse.obj R)))
    (K : Compacts X) (U : Opens X) (h : (K : Set X) ⊆ U) :
    Presheaf.kGerm F.obj K U h ≫ ((sheafEquivKSheaf D X).functor.map f ≫
        (sheafComposePullbackKSheafIso G hc R).hom).hom.app (op K) =
      f.hom.app (op U) ≫ (sheafComposePullbackIso G hc R).hom.hom.app (op U) ≫
        eqToHom (sheafEquivKSheaf_inverse_obj_obj_obj D X _ U) ≫
        ((compose G).obj ((pullback c hc).obj R)).obj.kRestrict U K h := by
  rw [sheafComposePullbackKSheafIso_hom, ← Category.assoc, ← Functor.map_comp,
    kGerm_sheafEquivKSheaf_functor_map_comp_counitIso_hom_app,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Category.assoc]

-- The target of the germ is the K-presheaf of the presheaf of `F`, the source of the component
-- of the morphism of K-sheaves only after unfolding `TopCat.sheafEquivKSheaf`, as in
-- `TopCat.kGerm_sheafEquivKSheaf_functor_map_comp_counitIso_hom_app_assoc`; so the `_assoc` form
-- is stated by hand.
theorem kGerm_sheafEquivKSheaf_functor_map_comp_sheafComposePullbackKSheafIso_hom_app_assoc
    {F : TopCat.Sheaf D X}
    (f : F ⟶ (sheafCompose _ G).obj
      ((Sheaf.pullback C c).obj ((sheafEquivKSheaf C Y).inverse.obj R)))
    (K : Compacts X) (U : Opens X) (h : (K : Set X) ⊆ U) {Z : D}
    (g : ((compose G).obj ((pullback c hc).obj R)).obj.obj (op K) ⟶ Z) :
    Presheaf.kGerm F.obj K U h ≫ ((sheafEquivKSheaf D X).functor.map f ≫
        (sheafComposePullbackKSheafIso G hc R).hom).hom.app (op K) ≫ g =
      f.hom.app (op U) ≫ (sheafComposePullbackIso G hc R).hom.hom.app (op U) ≫
        eqToHom (sheafEquivKSheaf_inverse_obj_obj_obj D X _ U) ≫
        ((compose G).obj ((pullback c hc).obj R)).obj.kRestrict U K h ≫ g :=
  ((Category.assoc _ _ _).symm.trans (eq_whisker
    (kGerm_sheafEquivKSheaf_functor_map_comp_sheafComposePullbackKSheafIso_hom_app G hc R f K U h)
    g)).trans (by simp only [Category.assoc])

variable {R} {P : TopCat.Sheaf C Y}

/-- **The K-sheaf of the twisted pullback of a sheaf isomorphic to the sheaf of a K-sheaf.** For
an isomorphism `φ : P ≅ (sheafEquivKSheaf C Y).inverse.obj R` from a sheaf `P` on `Y` to the sheaf
of `R`, the isomorphism of K-sheaves on `X` from the K-sheaf of the sheaf `G ∘ c^* P` to the
K-sheaf `c^* R ⋙ G`, whose value on a compact `K ⊆ X` is `G(R(c(K)))`: the K-sheaf of
`G ∘ c^* φ`, followed by `sheafComposePullbackKSheafIso`. On germs it is described by
`map_pullbackPushforwardUnit_app_kGerm_sheafComposePullbackKSheafIsoOfIso_hom_app`. -/
noncomputable def sheafComposePullbackKSheafIsoOfIso
    (φ : P ≅ (sheafEquivKSheaf C Y).inverse.obj R) :
    (sheafEquivKSheaf D X).functor.obj ((sheafCompose _ G).obj ((Sheaf.pullback C c).obj P)) ≅
      (compose G).obj ((pullback c hc).obj R) :=
  (sheafEquivKSheaf D X).functor.mapIso ((sheafCompose _ G).mapIso ((Sheaf.pullback C c).mapIso φ))
    ≪≫ sheafComposePullbackKSheafIso G hc R

lemma sheafComposePullbackKSheafIsoOfIso_def (φ : P ≅ (sheafEquivKSheaf C Y).inverse.obj R) :
    sheafComposePullbackKSheafIsoOfIso G hc φ =
      (sheafEquivKSheaf D X).functor.mapIso
          ((sheafCompose _ G).mapIso ((Sheaf.pullback C c).mapIso φ)) ≪≫
        sheafComposePullbackKSheafIso G hc R :=
  (rfl)

lemma sheafComposePullbackKSheafIsoOfIso_hom (φ : P ≅ (sheafEquivKSheaf C Y).inverse.obj R) :
    (sheafComposePullbackKSheafIsoOfIso G hc φ).hom =
      (sheafEquivKSheaf D X).functor.map ((sheafCompose _ G).map ((Sheaf.pullback C c).map φ.hom))
        ≫ (sheafComposePullbackKSheafIso G hc R).hom := by
  rw [sheafComposePullbackKSheafIsoOfIso_def, Iso.trans_hom, Functor.mapIso_hom,
    Functor.mapIso_hom, Functor.mapIso_hom]

/-- **`sheafComposePullbackKSheafIsoOfIso` on germs.** Take a section of `P` over an open
`V ⊆ Y`, send it by the unit `P ⟶ c_* c^* P` to a section of `c^* P` over `c⁻¹(V)`, apply `G`,
and take its germ along a compact `K ⊆ c⁻¹(V)`. Then `sheafComposePullbackKSheafIsoOfIso G hc φ`
at `K`, read in `G((c^* R)(K))` by `TopCat.KSheaf.compose_obj_obj_obj`, sends it to `G` of the
section read in `R` through `φ`, its component on `c(K)`, and this component read in
`(c^* R)(K)` by `TopCat.KSheaf.pullback_obj_obj_obj`. -/
theorem map_pullbackPushforwardUnit_app_kGerm_sheafComposePullbackKSheafIsoOfIso_hom_app
    (φ : P ≅ (sheafEquivKSheaf C Y).inverse.obj R) (V : Opens Y)
    (K : Compacts X) (hK : (K : Set X) ⊆ (Opens.map c).obj V) :
    G.map ((Sheaf.pullbackPushforwardUnit c P).app (op V)) ≫
        Presheaf.kGerm ((sheafCompose _ G).obj ((Sheaf.pullback C c).obj P)).obj K
          ((Opens.map c).obj V) hK ≫
        (sheafComposePullbackKSheafIsoOfIso G hc φ).hom.hom.app (op K) ≫
        eqToHom (compose_obj_obj_obj G _ (op K)) =
      G.map (φ.hom.hom.app (op V) ≫ eqToHom (sheafEquivKSheaf_inverse_obj_obj_obj C Y R V) ≫
        R.obj.kRestrict V (K.map c c.hom.continuous)
          (by rw [Compacts.coe_map]; exact Set.image_subset_iff.2 hK) ≫
        eqToHom (pullback_obj_obj_obj hc R K).symm) := by
  rw [sheafComposePullbackKSheafIsoOfIso_hom]
  -- the germ along `K` is sent to the component on `K`
  -- (`F` is given: it is not found by unifying the presheaf of the germ, which is its `obj`)
  refine (whisker_eq _
    (kGerm_sheafEquivKSheaf_functor_map_comp_sheafComposePullbackKSheafIso_hom_app_assoc
      (F := (sheafCompose _ G).obj ((Sheaf.pullback C c).obj P)) G hc R _ K _ hK _)).trans ?_
  -- `φ` passes through the unit by naturality, and the twisted pullback reads a section over
  -- `c⁻¹(V)` through its components on `c(K)`
  rw [sheafCompose_map_hom, Functor.whiskerRight_app, ← Functor.map_comp_assoc,
    ← Sheaf.pullbackPushforwardUnit_naturality_app, Functor.map_comp, Category.assoc,
    eqToHom_sheafEquivKSheaf_inverse_obj_obj_obj_comp,
    sheafComposePullbackIso_hom_hom_app_kRestrict, ← Functor.map_comp]

variable (R)

/-- `sheafComposePullbackIso` on stalks. At a point `x`, read the stalk of the twisted sheaf
pullback as `G` of the stalk of the sheaf pullback (`TopCat.Presheaf.stalkCompIso`), then as `G`
of the stalk at `c x` of the sheaf of `R` (`TopCat.Sheaf.stalkPullbackIso`), then as `G(R({c x}))`
(`TopCat.KSheaf.sheafStalkIso`); read the stalk of the sheaf of `c^* R ⋙ G` as its value on `{x}`,
which is `G(R({c x}))` (`TopCat.KSheaf.compose_obj_obj_obj`,
`TopCat.KSheaf.pullback_obj_obj_obj_singleton`). The map that `sheafComposePullbackIso` gives
between these is the identity. -/
@[reassoc]
theorem stalkFunctor_map_sheafComposePullbackIso_hom_comp_sheafStalkIso_hom (x : X) :
    (Presheaf.stalkFunctor D x).map (sheafComposePullbackIso G hc R).hom.hom ≫
        (sheafStalkIso ((compose G).obj ((pullback c hc).obj R)) x).hom ≫
        eqToHom (compose_obj_obj_obj G _ (op {x})) ≫
        G.map (eqToHom (pullback_obj_obj_obj_singleton hc R x)) =
      (Presheaf.stalkCompIso G x
          ((Sheaf.pullback C c).obj ((sheafEquivKSheaf C Y).inverse.obj R)).presheaf).hom ≫
        G.map ((Sheaf.stalkPullbackIso _ c _ x).inv ≫ (sheafStalkIso R (c x)).hom) := by
  -- the stalk map of each of the two isomorphisms is computed in turn, from the last
  rw [sheafComposePullbackIso_def]
  simp only [Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp,
    Category.assoc, Functor.mapIso_hom, Iso.app_hom]
  rw [stalkFunctor_map_sheafComposeIso_hom_app_comp_sheafStalkIso_hom_assoc]
  dsimp only [Functor.comp_obj]
  rw [Presheaf.stalkFunctor_map_sheafCompose_map_hom_comp_stalkCompIso_hom_assoc,
    ← Functor.map_comp, ← Functor.map_comp,
    Sheaf.stalkFunctor_map_sheafEquivKSheafInversePullbackIso_hom_app_comp_sheafStalkIso_hom,
    Functor.map_comp]

end Pullback

end TopCat.KSheaf

end
