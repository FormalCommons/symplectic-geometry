/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Module.FinitePresentation
public import SymplecticGeometry.Topology.Sheaves.ExtensionByZero
import SymplecticGeometry.Algebra.Category.ModuleCat.Monoidal.Closed
import SymplecticGeometry.Topology.Sheaves.Compose
import SymplecticGeometry.Topology.Sheaves.Restrict.Stalks

/-!
# The twist by a finitely presented module commutes with extension by zero

Let `k` be a commutative ring and `M` a finitely presented `k`-module, for instance a finite free
one such as `k ⊗ o(E)` for an orientation line `o(E)` (Mathlib's
`Module.finitePresentation_of_projective` gives the instance from `Module.Finite` and
`Module.Projective`, hence from `Module.Free`). The twist `Hom(M, -)` of sheaves of
`k`-modules, `CategoryTheory.sheafCompose _ (ihom M)`, is the one of
`SymplecticGeometry/Topology/Sheaves/Equivariant/Twist/Basic.lean`. For an open subset `U` of a
space `X`, with inclusion `j`, and a sheaf `F` on `X`, this file builds an isomorphism
`Hom(M, j_! j^* F) ≅ j_! j^* Hom(M, F)` between the twist of the extension by zero of the
restriction of `F` and the extension by zero of the restriction of the twist
(`TopologicalSpace.Opens.ihomExtendByZeroRestrictIso`). Here `j_! j^* F` is the value at `U` of
`TopCat.Sheaf.extendByZeroRestrictFunctor F` (`TopCat.Sheaf.extendByZeroRestrictFunctor_obj`).

Since `M` is finitely presented, `Hom(M, -)` preserves filtered colimits
(`ModuleCat.preservesFilteredColimits_ihom`), so the stalks of a twist are the twists of the
stalks (`TopCat.Presheaf.stalkCompIso`). Hence the stalks of `Hom(M, j_! j^* F)` vanish outside
`U`, and on `U` the twist of the counit `j_! j^* F → F` is an isomorphism on stalks, so it
restricts to an isomorphism on `U`. The library's `TopologicalSpace.Opens.isoExtendByZeroObj`
then gives the isomorphism, as it gives `SymplecticGeometry.orientationRelBoundarySheafIso`.

## Main declarations

* `TopologicalSpace.Opens.ihomExtendByZeroRestrictIso`: the isomorphism
  `Hom(M, j_! j^* F) ≅ j_! j^* Hom(M, F)`.
* `TopologicalSpace.Opens.ihomExtendByZeroRestrictIso_hom_comp_counit`: followed by the counit
  `j_! j^* Hom(M, F) → Hom(M, F)`, it is the twist of the counit `j_! j^* F → F`; this
  characterizes it, since that counit is a monomorphism. The same for its inverse:
  `TopologicalSpace.Opens.ihomExtendByZeroRestrictIso_inv_comp_sheafCompose_map_counit`.
* `sheafCompose_map_extendByZeroRestrictMap_comp_ihomExtendByZeroRestrictIso_hom`:
  for open subsets `V ≤ W`, the isomorphisms commute with the morphisms
  `j_{V!} j_V^* → j_{W!} j_W^*` of `TopologicalSpace.Opens.extendByZeroRestrictMap`.
-/

public section

open CategoryTheory Limits TopologicalSpace Opposite TopCat

universe u

namespace TopologicalSpace.Opens

variable {k : Type u} [CommRing k] {X : TopCat.{u}} (U : Opens X) (M : Type u) [AddCommGroup M]
  [Module k M] [Module.FinitePresentation k M] (F : X.Sheaf (ModuleCat.{u} k))

/-- The stalks of the twist `Hom(M, j_! j^* F)` vanish at the points outside `U`. -/
theorem isZero_stalk_sheafCompose_ihom_extendByZero_obj {x : X} (hx : x ∉ U) :
    IsZero ((Sheaf.presheaf ((sheafCompose _ (ihom (ModuleCat.of k M))).obj
      ((U.extendByZero (ModuleCat.{u} k)).obj (U.sheafRestrict.obj F)))).stalk x) :=
  ((ihom (ModuleCat.of k M)).map_isZero (U.isZero_stalk_extendByZero_obj _ hx)).of_iso
    (Presheaf.stalkCompIso _ x _)

/-- On `U`, the twist `Hom(M, j_! j^* F) → Hom(M, F)` of the counit of extension by zero is an
isomorphism. -/
instance isIso_sheafRestrict_map_sheafCompose_ihom_map_counit :
    IsIso (U.sheafRestrict.map ((sheafCompose _ (ihom (ModuleCat.of k M))).map
      ((U.extendByZeroAdjunction (ModuleCat.{u} k)).counit.app F))) :=
  U.isIso_sheafRestrict_map_of_isIso_stalkFunctor_map _ fun x hx ↦
    have := U.isIso_stalkFunctor_map_extendByZeroAdjunction_counit_app F hx
    Presheaf.isIso_stalkFunctor_map_sheafCompose_map _ x _

/-- **The twist by a finitely presented module commutes with extension by zero.** For a
finitely presented `k`-module `M`, an open subset `U` of `X` with inclusion `j`, and a sheaf `F`
of `k`-modules on `X`, the isomorphism `Hom(M, j_! j^* F) ≅ j_! j^* Hom(M, F)` between the twist
of the extension by zero of the restriction of `F` and the extension by zero of the restriction
of the twist: the unique morphism that, followed by the counit of `Hom(M, F)`, is the twist of
the counit of `F` (`ihomExtendByZeroRestrictIso_hom_comp_counit`). -/
noncomputable def ihomExtendByZeroRestrictIso :
    (sheafCompose _ (ihom (ModuleCat.of k M))).obj
        ((U.extendByZero (ModuleCat.{u} k)).obj (U.sheafRestrict.obj F)) ≅
      (U.extendByZero (ModuleCat.{u} k)).obj
        (U.sheafRestrict.obj ((sheafCompose _ (ihom (ModuleCat.of k M))).obj F)) :=
  U.isoExtendByZeroObj (fun _ hx ↦ U.isZero_stalk_sheafCompose_ihom_extendByZero_obj M F hx)
    (asIso (U.sheafRestrict.map ((sheafCompose _ (ihom (ModuleCat.of k M))).map
      ((U.extendByZeroAdjunction (ModuleCat.{u} k)).counit.app F))))

/-- The inverse of `ihomExtendByZeroRestrictIso`, followed by the twist of the counit
`j_! j^* F → F`, is the counit `j_! j^* Hom(M, F) → Hom(M, F)`. -/
@[reassoc (attr := simp)]
theorem ihomExtendByZeroRestrictIso_inv_comp_sheafCompose_map_counit :
    (U.ihomExtendByZeroRestrictIso M F).inv ≫
        (sheafCompose _ (ihom (ModuleCat.of k M))).map
          ((U.extendByZeroAdjunction (ModuleCat.{u} k)).counit.app F) =
      (U.extendByZeroAdjunction (ModuleCat.{u} k)).counit.app
        ((sheafCompose _ (ihom (ModuleCat.of k M))).obj F) :=
  U.isoExtendByZeroObj_inv_comp_eq_counit _ _ _ rfl

/-- The isomorphism `ihomExtendByZeroRestrictIso`, followed by the counit
`j_! j^* Hom(M, F) → Hom(M, F)`, is the twist of the counit `j_! j^* F → F`. -/
@[reassoc (attr := simp)]
theorem ihomExtendByZeroRestrictIso_hom_comp_counit :
    (U.ihomExtendByZeroRestrictIso M F).hom ≫
        (U.extendByZeroAdjunction (ModuleCat.{u} k)).counit.app
          ((sheafCompose _ (ihom (ModuleCat.of k M))).obj F) =
      (sheafCompose _ (ihom (ModuleCat.of k M))).map
        ((U.extendByZeroAdjunction (ModuleCat.{u} k)).counit.app F) := by
  rw [← ihomExtendByZeroRestrictIso_inv_comp_sheafCompose_map_counit, Iso.hom_inv_id_assoc]

/-- For open subsets `V ≤ W`, the isomorphisms `ihomExtendByZeroRestrictIso` of `V` and of `W`
commute with the twist of the morphism `j_{V!} j_V^* F → j_{W!} j_W^* F` and with the morphism
`j_{V!} j_V^* Hom(M, F) → j_{W!} j_W^* Hom(M, F)` of
`TopologicalSpace.Opens.extendByZeroRestrictMap`. -/
@[reassoc]
theorem sheafCompose_map_extendByZeroRestrictMap_comp_ihomExtendByZeroRestrictIso_hom
    {V W : Opens X} (h : V ≤ W) :
    (sheafCompose _ (ihom (ModuleCat.of k M))).map (extendByZeroRestrictMap h F) ≫
        (W.ihomExtendByZeroRestrictIso M F).hom =
      (V.ihomExtendByZeroRestrictIso M F).hom ≫
        extendByZeroRestrictMap h ((sheafCompose _ (ihom (ModuleCat.of k M))).obj F) := by
  rw [← cancel_mono ((W.extendByZeroAdjunction (ModuleCat.{u} k)).counit.app
    ((sheafCompose _ (ihom (ModuleCat.of k M))).obj F)), Category.assoc, Category.assoc,
    ihomExtendByZeroRestrictIso_hom_comp_counit, extendByZeroRestrictMap_comp_counit,
    ihomExtendByZeroRestrictIso_hom_comp_counit, ← Functor.map_comp,
    extendByZeroRestrictMap_comp_counit]

end TopologicalSpace.Opens

end
