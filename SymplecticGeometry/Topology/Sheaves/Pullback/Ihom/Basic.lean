/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Compose
import SymplecticGeometry.Algebra.Category.ModuleCat.Monoidal.Ihom

/-!
# Twists of pullbacks of sheaves of modules on stalks, and their sections given by linear maps

Let `f : X ⟶ Y` be a continuous map, `k` a commutative ring and `L` a `k`-module such that the
twist `Hom(L, -) = ihom L` preserves the colimits that define stalks, for instance a finitely
presented one. The first part of this file reads, on germs, the isomorphism
`Hom(L, f^* F) ≅ f^* Hom(L, F)` of `TopCat.Sheaf.pullbackSheafComposeIso` from
`SymplecticGeometry.Topology.Sheaves.Compose`, and the twist of a pulled back morphism. A germ of
`Hom(L, f^* F)` at `x` is read as a linear map `L → F_(f x)` through
`TopCat.Presheaf.stalkCompIso` and Tau Ceti's `TopCat.Sheaf.stalkPullbackIso`, and a germ of
`Hom(L, F)` at `f x` as a linear map `L → F_(f x)` through `stalkCompIso` alone. In these
readings the isomorphism is the identity, and the stalk map of `Hom(L, f^* α)` for a morphism `α`
of sheaves on `Y` is postcomposition with the stalk map of `α`. These follow from the forms on
stalks of `pullbackSheafComposeIso` in that file and from the naturality of `stalkPullbackIso`,
`TopCat.Sheaf.stalkPullbackIso_inv_naturality`.

For the second part, let `G` be a sheaf of `k`-modules on `Y`, and `L` any `k`-module. The
twist `Hom(L, f^* G)` of the pullback of `G` is the sheaf
`(sheafCompose _ (ihom L)).obj ((TopCat.Sheaf.pullback _ f).obj G)`, whose sections over an open
set `V` of `X` are the linear maps `L ⟶ (f^* G)(V)`. A linear map `t : L ⟶ G(U)` into the sections
of `G` over an open set `U` of `Y`, followed by the unit `G ⟶ f_* f^* G` of the adjunction
`f^* ⊣ f_*` over `U`, is then a section of `Hom(L, f^* G)` over `f⁻¹ U`.

Its germs are given by `t`. Read the stalk of `Hom(L, f^* G)` at a point `y` of `f⁻¹ U` as
`Hom(L, (f^* G)_y)` through `TopCat.Presheaf.stalkCompIso`, and `(f^* G)_y` as `G_(f y)` through
the inverse of Tau Ceti's `TopCat.Sheaf.stalkPullbackIso`; then the germ at `y` of this section
is `t` followed by the germ map of `G` at `f y`. Since both readings are isomorphisms, a germ at
`y` whose reading is `t` followed by the germ map is the germ of this section. This follows from
`TopCat.Presheaf.stalkCompIso_ihom_hom_germ_apply` and `TopCat.Sheaf.germ_stalkPullbackIso_inv`.
The point `y` may be any point of `f⁻¹ U`: the section is defined on all of `f⁻¹ U`, so it
gives at once a germ at every point near a given one.

The third part holds for sheaves with values in any closed monoidal concrete category `A`, not
only in modules. For an isomorphism `e : L ≅ 𝟙_ A`, the twist `Hom(L, -)` can be removed through
`CategoryTheory.Sheaf.sheafComposeIhomIsoOfIsoUnit e`, and this identification commutes with
pullback along `f`: with the comparison `TopCat.Sheaf.pullbackSheafComposeComparison`, and with
the inverse of `pullbackSheafComposeIso`.

## Main declarations

* `TopCat.Sheaf.stalkCompIso_ihom_stalkPullbackIso_inv_pullbackSheafComposeIso_inv_apply`: the
  inverse of `pullbackSheafComposeIso` on the germ of the twist of a morphism `Q ⟶ f^* F`, and
  the forward form for a morphism `f^* F ⟶ Q`,
  `TopCat.Sheaf.stalkCompIso_ihom_pullbackSheafComposeIso_hom_stalkPullbackIso_hom_apply`.
* `TopCat.Sheaf.stalkPullbackIso_inv_stalkCompIso_ihom_sheafCompose_pullback_map_apply`: the
  stalk map of `Hom(L, f^* α)` is postcomposition with the stalk map of `α`, with its form as an
  equality of linear maps,
  `TopCat.Sheaf.stalkCompIso_ihom_sheafCompose_pullback_map_comp_stalkPullbackIso_inv`.
* `TopCat.Sheaf.ihomPullbackSection`: the section of `Hom(L, f^* G)` over `f⁻¹ U` given by a
  linear map `t : L ⟶ G(U)`, with its value at an element of `L`,
  `TopCat.Sheaf.ihomPullbackSection_apply`.
* `TopCat.Sheaf.stalkCompIso_hom_germ_ihomPullbackSection_comp_stalkPullbackIso_inv`: its germ at
  a point `y` of `f⁻¹ U`, read as a linear map `L ⟶ G_(f y)`, is `t` followed by the germ map of
  `G` at `f y`; and its form on elements,
  `TopCat.Sheaf.stalkPullbackIso_inv_stalkCompIso_hom_germ_ihomPullbackSection_apply`.
* `TopCat.Sheaf.eq_germ_ihomPullbackSection_iff`: a germ of `Hom(L, f^* G)` at `y` is the germ of
  this section if and only if its reading is `t` followed by the germ map of `G` at `f y`.
* `TopCat.Sheaf.pullbackSheafComposeComparison_app_comp_sheafComposeIhomIsoOfIsoUnit_hom`: the
  comparison for a twist `Hom(L, -)` by `L ≅ 𝟙_ A` commutes with removing the twist
  (`CategoryTheory.Sheaf.sheafComposeIhomIsoOfIsoUnit`), with its form for the inverse of the
  isomorphism,
  `TopCat.Sheaf.pullbackSheafComposeIso_inv_app_comp_map_sheafComposeIhomIsoOfIsoUnit_hom`.
-/

public section

open CategoryTheory Limits TopologicalSpace Opposite

universe u v

namespace TopCat.Sheaf

section PullbackIhom

variable {k : Type u} [CommRing k] (L : ModuleCat.{u} k) {X Y : TopCat.{u}} (f : X ⟶ Y)
  [∀ x : X, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ (ihom L)]
  [∀ y : Y, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ (ihom L)]

/-- For the twist `Hom(L, -) = ihom L` by a module `L`, a morphism of sheaves `g : Q ⟶ f^* F` on
stalks at `x`. Push a germ `z` of `Hom(L, Q)` at `x` along `Hom(L, g)`, then along the inverse
`Hom(L, f^* F) ⟶ f^* Hom(L, F)` of `pullbackSheafComposeIso`, and read the result as a linear
map `L → F_(f x)` through `stalkPullbackIso` and `stalkCompIso`. Its value at `l` is the image
under `g` and the inverse of `stalkPullbackIso` of the value at `l` of `z`, read as a linear map
`L → Q_x`. -/
theorem stalkCompIso_ihom_stalkPullbackIso_inv_pullbackSheafComposeIso_inv_apply
    {F : Y.Sheaf (ModuleCat.{u} k)} {Q : X.Sheaf (ModuleCat.{u} k)}
    (g : Q ⟶ (pullback (ModuleCat.{u} k) f).obj F) (x : X)
    (z) (l : L) :
    ((Presheaf.stalkCompIso (ihom L) (f x) F.presheaf).hom
      ((stalkPullbackIso (ModuleCat.{u} k) f ((sheafCompose _ (ihom L)).obj F) x).inv
        ((Presheaf.stalkFunctor (ModuleCat.{u} k) x).map
          ((pullbackSheafComposeIso (ihom L) f).inv.app F).hom
          ((Presheaf.stalkFunctor (ModuleCat.{u} k) x).map
            ((sheafCompose _ (ihom L)).map g).hom z)))).hom l =
      (stalkPullbackIso (ModuleCat.{u} k) f F x).inv
        ((Presheaf.stalkFunctor (ModuleCat.{u} k) x).map g.hom
          (((Presheaf.stalkCompIso (ihom L) x Q.presheaf).hom z).hom l)) := by
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    stalkFunctor_map_pullbackSheafComposeIso_inv_app_hom_comp_stalkPullbackIso_inv,
    ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply (g := (Presheaf.stalkCompIso _ _ _).hom),
    Presheaf.stalkFunctor_map_sheafCompose_map_hom_comp_stalkCompIso_hom]
  simp only [ConcreteCategory.comp_apply, ModuleCat.ihom_map_hom_apply]

/-- The forward form of `stalkCompIso_ihom_stalkPullbackIso_inv_pullbackSheafComposeIso_inv_apply`,
for a morphism of sheaves `g : f^* F ⟶ Q`. Carry a germ `s` of `Hom(L, F)` at `f x` to a germ of
`f^* Hom(L, F)` at `x` through `stalkPullbackIso`, push it along `pullbackSheafComposeIso` to
`Hom(L, f^* F)` and then along `Hom(L, g)`, and read the result as a linear map `L → Q_x` through
`stalkCompIso`. Its value at `l` is the image under `stalkPullbackIso` and `g` of the value at `l`
of `s`, read as a linear map `L → F_(f x)`. -/
theorem stalkCompIso_ihom_pullbackSheafComposeIso_hom_stalkPullbackIso_hom_apply
    {F : Y.Sheaf (ModuleCat.{u} k)} {Q : X.Sheaf (ModuleCat.{u} k)}
    (g : (pullback (ModuleCat.{u} k) f).obj F ⟶ Q) (x : X) (s) (l : L) :
    ((Presheaf.stalkCompIso (ihom L) x Q.presheaf).hom
      ((Presheaf.stalkFunctor (ModuleCat.{u} k) x).map ((sheafCompose _ (ihom L)).map g).hom
        ((Presheaf.stalkFunctor (ModuleCat.{u} k) x).map
          ((pullbackSheafComposeIso (ihom L) f).hom.app F).hom
          ((stalkPullbackIso (ModuleCat.{u} k) f ((sheafCompose _ (ihom L)).obj F) x).hom
            s)))).hom l =
      (Presheaf.stalkFunctor (ModuleCat.{u} k) x).map g.hom
        ((stalkPullbackIso (ModuleCat.{u} k) f F x).hom
          (((Presheaf.stalkCompIso (ihom L) (f x) F.presheaf).hom s).hom l)) := by
  have h := ConcreteCategory.congr_hom
    (stalkFunctor_map_pullbackSheafComposeIso_hom_app_hom_comp_stalkCompIso_hom (ihom L) f F x)
    ((stalkPullbackIso (ModuleCat.{u} k) f ((sheafCompose _ (ihom L)).obj F) x).hom s)
  simp only [ConcreteCategory.comp_apply, Iso.hom_inv_id_apply] at h
  rw [← ConcreteCategory.comp_apply (g := (Presheaf.stalkCompIso _ _ _).hom),
    Presheaf.stalkFunctor_map_sheafCompose_map_hom_comp_stalkCompIso_hom,
    ConcreteCategory.comp_apply, ModuleCat.ihom_map_hom_apply, ← h, ModuleCat.ihom_map_hom_apply,
    Iso.inv_hom_id_apply]

omit [∀ y : Y, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ (ihom L)] in
/-- For the twist `Hom(L, -) = ihom L` by a module `L`, a morphism `α : F ⟶ F'` of sheaves on `Y`
pulled back along `f`, on stalks at `x`. Read a germ of `Hom(L, f^* F)` or `Hom(L, f^* F')` at `x`
as a linear map `L → F_(f x)` or `L → F'_(f x)` through `stalkCompIso` and the inverse of
`stalkPullbackIso`. Then the stalk map at `x` of `Hom(L, f^* α)` is postcomposition with the
stalk map of `α` at `f x`: the value at `l` of the image of a germ `s` is the image under that
stalk map of the value at `l` of `s`. -/
theorem stalkPullbackIso_inv_stalkCompIso_ihom_sheafCompose_pullback_map_apply
    {F F' : Y.Sheaf (ModuleCat.{u} k)} (α : F ⟶ F') (x : X) (s) (l : L) :
    (stalkPullbackIso (ModuleCat.{u} k) f F' x).inv
        (((Presheaf.stalkCompIso (ihom L) x ((pullback (ModuleCat.{u} k) f).obj F').presheaf).hom
          ((Presheaf.stalkFunctor (ModuleCat.{u} k) x).map
            ((sheafCompose _ (ihom L)).map ((pullback (ModuleCat.{u} k) f).map α)).hom s)).hom l) =
      (Presheaf.stalkFunctor (ModuleCat.{u} k) (f x)).map α.hom
        ((stalkPullbackIso (ModuleCat.{u} k) f F x).inv
          (((Presheaf.stalkCompIso (ihom L) x ((pullback (ModuleCat.{u} k) f).obj F).presheaf).hom
            s).hom l)) := by
  rw [← ConcreteCategory.comp_apply (g := (Presheaf.stalkCompIso _ _ _).hom),
    Presheaf.stalkFunctor_map_sheafCompose_map_hom_comp_stalkCompIso_hom,
    ConcreteCategory.comp_apply, ModuleCat.ihom_map_hom_apply, ← ConcreteCategory.comp_apply,
    stalkPullbackIso_inv_naturality, ConcreteCategory.comp_apply]

omit [∀ y : Y, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ (ihom L)] in
/-- The form of `stalkPullbackIso_inv_stalkCompIso_ihom_sheafCompose_pullback_map_apply` as an
equality of linear maps `L → F'_(f x)`: for a morphism `α : F ⟶ F'` of sheaves on `Y`, read a germ
of `Hom(L, f^* F)` or `Hom(L, f^* F')` at `x` as such a map by composing its image under
`stalkCompIso` with the inverse of `stalkPullbackIso`. Then the map of the image of a germ `s`
under the stalk map at `x` of `Hom(L, f^* α)` is the map of `s` followed by the stalk map of `α`
at `f x`. -/
theorem stalkCompIso_ihom_sheafCompose_pullback_map_comp_stalkPullbackIso_inv
    {F F' : Y.Sheaf (ModuleCat.{u} k)} (α : F ⟶ F') (x : X) (s) :
    ModuleCat.Hom.hom
        ((Presheaf.stalkCompIso (ihom L) x ((pullback (ModuleCat.{u} k) f).obj F').presheaf).hom
            ((Presheaf.stalkFunctor (ModuleCat.{u} k) x).map
              ((sheafCompose _ (ihom L)).map ((pullback (ModuleCat.{u} k) f).map α)).hom s) ≫
          (stalkPullbackIso (ModuleCat.{u} k) f F' x).inv) =
      ((Presheaf.stalkFunctor (ModuleCat.{u} k) (f x)).map α.hom).hom ∘ₗ
        ModuleCat.Hom.hom
          ((Presheaf.stalkCompIso (ihom L) x ((pullback (ModuleCat.{u} k) f).obj F).presheaf).hom
              s ≫
            (stalkPullbackIso (ModuleCat.{u} k) f F x).inv) :=
  -- the composites compose an element of an internal hom as a morphism, so they are applied to
  -- `l` by definition
  LinearMap.ext fun l ↦ stalkPullbackIso_inv_stalkCompIso_ihom_sheafCompose_pullback_map_apply
    L f α x s l

end PullbackIhom

variable {k : Type u} [CommRing k] {X Y : TopCat.{u}} (f : X ⟶ Y) (G : Y.Sheaf (ModuleCat.{u} k))
  {L : ModuleCat.{u} k} {U : Opens Y}

/-- The section of the twisted pullback `Hom(L, f^* G)` over `f⁻¹ U` given by a linear map
`t : L ⟶ G(U)`: the linear map `L ⟶ (f^* G)(f⁻¹ U)` that is `t` followed by the component over
`U` of the unit `G ⟶ f_* f^* G`. -/
noncomputable def ihomPullbackSection (t : L ⟶ G.presheaf.obj (op U)) :
    L ⟶ ((pullback (ModuleCat.{u} k) f).obj G).presheaf.obj (op ((Opens.map f).obj U)) :=
  t ≫ (pullbackPushforwardUnit f G).app (op U)

/-- The definition of `ihomPullbackSection`. -/
theorem ihomPullbackSection_def (t : L ⟶ G.presheaf.obj (op U)) :
    ihomPullbackSection f G t = t ≫ (pullbackPushforwardUnit f G).app (op U) :=
  (rfl)

/-- The section `ihomPullbackSection f G t` of `Hom(L, f^* G)` sends `l : L` to the image of
`t l` under the unit `G ⟶ f_* f^* G` over `U`. -/
@[simp]
theorem ihomPullbackSection_apply (t : L ⟶ G.presheaf.obj (op U)) (l : L) :
    ihomPullbackSection f G t l = (pullbackPushforwardUnit f G).app (op U) (t l) := by
  rw [ihomPullbackSection_def, ConcreteCategory.comp_apply]

variable (y : X) [PreservesColimitsOfShape (OpenNhds y)ᵒᵖ (ihom L)]

/-- The germ at a point `y` of `f⁻¹ U` of the section `ihomPullbackSection f G t` of
`Hom(L, f^* G)`, read as a linear map `L ⟶ (f^* G)_y` through `TopCat.Presheaf.stalkCompIso`, sends
`l : L`, through the inverse of `stalkPullbackIso`, to the germ at `f y` of `t l`. Its hypothesis on
`ihom L` holds for every finitely presented `L`, by `ModuleCat.preservesFilteredColimits_ihom`. -/
theorem stalkPullbackIso_inv_stalkCompIso_hom_germ_ihomPullbackSection_apply
    (t : L ⟶ G.presheaf.obj (op U)) (hy : y ∈ (Opens.map f).obj U) (l : L) :
    (stalkPullbackIso _ f G y).inv
        (((Presheaf.stalkCompIso (ihom L) y ((pullback (ModuleCat.{u} k) f).obj G).presheaf).hom
          (Presheaf.germ ((sheafCompose _ (ihom L)).obj
            ((pullback (ModuleCat.{u} k) f).obj G)).obj
            ((Opens.map f).obj U) y hy (ihomPullbackSection f G t))).hom l) =
      G.presheaf.germ U (f y) (Opens.mem_map.1 hy) (t l) := by
  -- the presheaf of `Hom(L, f^* G)` is `(f^* G).presheaf ⋙ ihom L` only after unfolding
  -- `sheafCompose_obj_obj`, so `stalkCompIso_ihom_hom_germ_apply` is used through `congrArg`
  refine (congrArg _ (Presheaf.stalkCompIso_ihom_hom_germ_apply (x := y) L
    ((pullback (ModuleCat.{u} k) f).obj G).presheaf
    ((Opens.map f).obj U) hy (ihomPullbackSection f G t) l)).trans ?_
  rw [ihomPullbackSection_apply, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    germ_stalkPullbackIso_inv]

/-- The germ at a point `y` of `f⁻¹ U` of the section `ihomPullbackSection f G t` of
`Hom(L, f^* G)`, read as a linear map `L ⟶ G_(f y)` through `TopCat.Presheaf.stalkCompIso` and the
inverse of `stalkPullbackIso`, is `t` followed by the germ map of `G` at `f y`. -/
theorem stalkCompIso_hom_germ_ihomPullbackSection_comp_stalkPullbackIso_inv
    (t : L ⟶ G.presheaf.obj (op U)) (hy : y ∈ (Opens.map f).obj U) :
    ((Presheaf.stalkCompIso (ihom L) y ((pullback (ModuleCat.{u} k) f).obj G).presheaf).hom
        (Presheaf.germ ((sheafCompose _ (ihom L)).obj
          ((pullback (ModuleCat.{u} k) f).obj G)).obj
          ((Opens.map f).obj U) y hy (ihomPullbackSection f G t)) :
        L ⟶ ((pullback (ModuleCat.{u} k) f).obj G).presheaf.stalk y) ≫
        (stalkPullbackIso _ f G y).inv =
      t ≫ G.presheaf.germ U (f y) (Opens.mem_map.1 hy) := by
  ext l
  exact stalkPullbackIso_inv_stalkCompIso_hom_germ_ihomPullbackSection_apply f G y t hy l

/-- A germ `s` at a point `y` of `f⁻¹ U` of the twisted pullback `Hom(L, f^* G)` is the germ of
the section `ihomPullbackSection f G t` if and only if, read as a linear map `L ⟶ G_(f y)` through
`TopCat.Presheaf.stalkCompIso` and the inverse of `stalkPullbackIso`, it is `t` followed by the
germ map of `G` at `f y`. -/
theorem eq_germ_ihomPullbackSection_iff (t : L ⟶ G.presheaf.obj (op U))
    (hy : y ∈ (Opens.map f).obj U)
    (s : ToType (Presheaf.stalk (((pullback (ModuleCat.{u} k) f).obj G).presheaf ⋙ ihom L) y)) :
    s = Presheaf.germ ((sheafCompose _ (ihom L)).obj
        ((pullback (ModuleCat.{u} k) f).obj G)).obj
        ((Opens.map f).obj U) y hy (ihomPullbackSection f G t) ↔
      ((Presheaf.stalkCompIso (ihom L) y ((pullback (ModuleCat.{u} k) f).obj G).presheaf).hom s :
          L ⟶ ((pullback (ModuleCat.{u} k) f).obj G).presheaf.stalk y) ≫
          (stalkPullbackIso _ f G y).inv =
        t ≫ G.presheaf.germ U (f y) (Opens.mem_map.1 hy) := by
  rw [← stalkCompIso_hom_germ_ihomPullbackSection_comp_stalkPullbackIso_inv f G y t hy]
  refine ⟨fun h ↦ h ▸ rfl, fun h ↦ ?_⟩
  refine (ConcreteCategory.bijective_of_isIso
    (Presheaf.stalkCompIso (ihom L) y ((pullback (ModuleCat.{u} k) f).obj G).presheaf).hom).1 ?_
  -- the reading of a germ is an element of `(ihom L).obj _`, that is, a morphism out of `L`
  exact (cancel_mono _).1 h

section PullbackIhomIsoUnit

open MonoidalCategory

variable {A : Type v} [Category.{u} A] [MonoidalCategory A] [MonoidalClosed A]
  {FA : A → A → Type*} {CA : A → Type u} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)]
  [ConcreteCategory.{u} A FA] [HasColimits A] [HasLimits A]
  [PreservesLimits (CategoryTheory.forget A)] [PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  {X Y : TopCat.{u}} (f : X ⟶ Y) {L : A} (e : L ≅ 𝟙_ A)
  [(Opens.grothendieckTopology X).HasSheafCompose (ihom L)]
  [(Opens.grothendieckTopology Y).HasSheafCompose (ihom L)]

/-- The comparison morphism `f^* Hom(L, F) ⟶ Hom(L, f^* F)` followed by the identification
`CategoryTheory.Sheaf.sheafComposeIhomIsoOfIsoUnit e` of `Hom(L, f^* F)` with `f^* F`, for
`e : L ≅ 𝟙_ A`, is the pullback of that identification at `F`. -/
@[reassoc]
theorem pullbackSheafComposeComparison_app_comp_sheafComposeIhomIsoOfIsoUnit_hom
    (F : Y.Sheaf A) :
    (pullbackSheafComposeComparison (ihom L) f).app F ≫
        (CategoryTheory.Sheaf.sheafComposeIhomIsoOfIsoUnit e).hom.app ((pullback A f).obj F) =
      (pullback A f).map ((CategoryTheory.Sheaf.sheafComposeIhomIsoOfIsoUnit e).hom.app F) := by
  refine pullback_hom_ext' (NatTrans.ext (funext fun ⟨U⟩ ↦ ?_))
  simp [← pullbackPushforwardUnit_naturality_app,
    pullbackPushforwardUnit_app_comp_pullbackSheafComposeComparison_app_hom_app_assoc]

/-- The form of `pullbackSheafComposeComparison_app_comp_sheafComposeIhomIsoOfIsoUnit_hom` for
the inverse `Hom(L, f^* F) ≅ f^* Hom(L, F)` of `pullbackSheafComposeIso`: followed by the pullback
of `CategoryTheory.Sheaf.sheafComposeIhomIsoOfIsoUnit e` at `F`, it is that identification at
`f^* F`. -/
@[reassoc]
theorem pullbackSheafComposeIso_inv_app_comp_map_sheafComposeIhomIsoOfIsoUnit_hom
    [∀ x : X, PreservesColimitsOfShape (OpenNhds x)ᵒᵖ (ihom L)]
    [∀ y : Y, PreservesColimitsOfShape (OpenNhds y)ᵒᵖ (ihom L)] (F : Y.Sheaf A) :
    (pullbackSheafComposeIso (ihom L) f).inv.app F ≫
        (pullback A f).map ((CategoryTheory.Sheaf.sheafComposeIhomIsoOfIsoUnit e).hom.app F) =
      (CategoryTheory.Sheaf.sheafComposeIhomIsoOfIsoUnit e).hom.app ((pullback A f).obj F) := by
  rw [← cancel_epi ((pullbackSheafComposeIso (ihom L) f).hom.app F), Iso.hom_inv_id_app_assoc,
    pullbackSheafComposeIso_hom,
    pullbackSheafComposeComparison_app_comp_sheafComposeIhomIsoOfIsoUnit_hom]

end PullbackIhomIsoUnit

end TopCat.Sheaf

end
