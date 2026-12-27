/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Compose
import SymplecticGeometry.Algebra.Category.ModuleCat.Monoidal.Ihom

/-!
# Sections of a twisted pullback given by linear maps into sections

Let `f : X ⟶ Y` be a continuous map, `G` a sheaf of modules over a commutative ring `k` on `Y`,
and `L` a `k`-module. The twist `Hom(L, f^* G)` of the pullback of `G` is the sheaf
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

## Main declarations

* `TopCat.Sheaf.ihomPullbackSection`: the section of `Hom(L, f^* G)` over `f⁻¹ U` given by a
  linear map `t : L ⟶ G(U)`, with its value at an element of `L`,
  `TopCat.Sheaf.ihomPullbackSection_apply`.
* `TopCat.Sheaf.stalkCompIso_hom_germ_ihomPullbackSection_comp_stalkPullbackIso_inv`: its germ at
  a point `y` of `f⁻¹ U`, read as a linear map `L ⟶ G_(f y)`, is `t` followed by the germ map of
  `G` at `f y`; and its form on elements,
  `TopCat.Sheaf.stalkPullbackIso_inv_stalkCompIso_hom_germ_ihomPullbackSection_apply`.
* `TopCat.Sheaf.eq_germ_ihomPullbackSection_iff`: a germ of `Hom(L, f^* G)` at `y` is the germ of
  this section if and only if its reading is `t` followed by the germ map of `G` at `f y`.
-/

public section

open CategoryTheory Limits TopologicalSpace Opposite

universe u

namespace TopCat.Sheaf

variable {k : Type u} [CommRing k] {X Y : TopCat.{u}} (f : X ⟶ Y) (G : Y.Sheaf (ModuleCat.{u} k))
  {L : ModuleCat.{u} k} {U : Opens Y}

/-- The section of the twisted pullback `Hom(L, f^* G)` over `f⁻¹ U` given by a linear map
`t : L ⟶ G(U)`: the linear map `L ⟶ (f^* G)(f⁻¹ U)` that is `t` followed by the component over
`U` of the unit `G ⟶ f_* f^* G`. -/
noncomputable def ihomPullbackSection (t : L ⟶ G.presheaf.obj (op U)) :
    ToType (((sheafCompose _ (ihom L)).obj ((pullback (ModuleCat.{u} k) f).obj G)).obj.obj
      (op ((Opens.map f).obj U))) :=
  t ≫ (pullbackPushforwardUnit f G).app (op U)

/-- The definition of `ihomPullbackSection`, as a morphism out of `L`. -/
theorem ihomPullbackSection_def (t : L ⟶ G.presheaf.obj (op U)) :
    (ihomPullbackSection f G t : L ⟶ ((pullback (ModuleCat.{u} k) f).obj G).presheaf.obj
      (op ((Opens.map f).obj U))) = t ≫ (pullbackPushforwardUnit f G).app (op U) :=
  (rfl)

/-- The section `ihomPullbackSection f G t` of `Hom(L, f^* G)` sends `l : L` to the image of
`t l` under the unit `G ⟶ f_* f^* G` over `U`. -/
theorem ihomPullbackSection_apply (t : L ⟶ G.presheaf.obj (op U)) (l : L) :
    (ihomPullbackSection f G t : L ⟶ ((pullback (ModuleCat.{u} k) f).obj G).presheaf.obj
      (op ((Opens.map f).obj U))).hom l = (pullbackPushforwardUnit f G).app (op U) (t l) := by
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

end TopCat.Sheaf

end
