/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import SymplecticGeometry.Topology.Sheaves.Equivariant.OfMono
public import SymplecticGeometry.Topology.Sheaves.ExtensionByZero

/-!
# The equivariant structure on extension by zero from an invariant open subset

Let a group `G` act on a space `Y` by homeomorphisms, through `ρ : G →* (Y ≃ₜ Y)`, let `U` be an
open subset of `Y` with `ρ g` mapping `U` into `U` for every `g`, and let `F` be a sheaf of
modules on `Y` with a `G`-equivariant structure `e`. The counit `j_! j^* F ⟶ F` of extension by
zero along the inclusion `j` of `U` is a monomorphism
(`TopologicalSpace.Opens.mono_extendByZeroAdjunction_counit_app`). The pushforward of `j_! j^* F`
along `ρ g` has zero stalks outside `U`
(`TopologicalSpace.Opens.isZero_stalk_pushforward_extendByZero_obj`), so every morphism from it to
`F` factors through the counit (`TopologicalSpace.Opens.isoExtendByZeroObj_inv_comp`). Inducing
`e` along the counit (`SymplecticGeometry.EquivariantStructure.ofMono`) then gives the
`G`-equivariant structure on `j_! j^* F`
(`SymplecticGeometry.EquivariantStructure.extendByZeroRestrict`) for which the counit is
equivariant (`SymplecticGeometry.EquivariantStructure.isHom_extendByZeroRestrict_counit`), and
which that property determines
(`SymplecticGeometry.EquivariantStructure.eq_extendByZeroRestrict_of_isHom_counit`).

The hypothesis that `G` is a group is needed: for the action of the monoid `ℕ` on `ℝ` by
translations `x ↦ x + n` and `U = (0, ∞)`, the pushforward of `j_! j^* F` along `x ↦ x + 1` has
zero stalks on `(0, 1]`, where those of `j_! j^* F` need not vanish.

## References

* [R. Hartshorne, *Algebraic Geometry*, Exercise II.1.19][Hartshorne1977]: extension by zero.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016]: equivariant sheaves for finite
  group actions, Appendix A.
-/

public section

open CategoryTheory TopologicalSpace Opposite TopCat

universe u

namespace SymplecticGeometry

namespace EquivariantStructure

section ExtendByZero

variable {G : Type*} [Group G] {Y : TopCat.{u}} {ρ : G →* (Y ≃ₜ Y)} {k : Type u} [Ring k]
  {F : Y.Sheaf (ModuleCat.{u} k)} (e : EquivariantStructure ρ F) (U : Opens Y)
  (hU : ∀ g, Set.MapsTo (ρ g) U U)

/-- The morphism `ρ(g)_* (j_! j^* F) ⟶ j_! j^* F` through which the pushforward of the counit
`j_! j^* F ⟶ F` along `ρ g`, followed by the isomorphism of `g` of `e`, factors. -/
private noncomputable def extendByZeroRestrictIsoHom (g : G) :
    (Presheaf.pushforward _ (actionHom ρ g)).obj
        ((U.extendByZero _).obj (U.sheafRestrict.obj F)).obj ⟶
      ((U.extendByZero _).obj (U.sheafRestrict.obj F)).obj :=
  (Sheaf.pushforwardObjIso _ _).inv ≫
    ((U.isoExtendByZeroObj
        (fun _ hy ↦ U.isZero_stalk_pushforward_extendByZero_obj (ρ g) (hU g) _ hy)
        (Iso.refl _)).hom ≫
      (U.extendByZero _).map (U.sheafRestrict.map (ObjectProperty.homMk
        ((Sheaf.pushforwardObjIso _ _).hom ≫ (Presheaf.pushforward _ (actionHom ρ g)).map
          ((U.extendByZeroAdjunction _).counit.app F).hom ≫ (e.iso g).hom)))).hom

private theorem extendByZeroRestrictIsoHom_comp (g : G) :
    extendByZeroRestrictIsoHom e U hU g ≫ ((U.extendByZeroAdjunction _).counit.app F).hom =
      (Presheaf.pushforward _ (actionHom ρ g)).map
        ((U.extendByZeroAdjunction _).counit.app F).hom ≫ (e.iso g).hom := by
  have := U.isoExtendByZeroObj_inv_comp
    (fun _ hy ↦ U.isZero_stalk_pushforward_extendByZero_obj (ρ g) (hU g) _ hy) (Iso.refl _)
    (ObjectProperty.homMk ((Sheaf.pushforwardObjIso _ _).hom ≫
      (Presheaf.pushforward _ (actionHom ρ g)).map
        ((U.extendByZeroAdjunction _).counit.app F).hom ≫ (e.iso g).hom))
    _ (Category.id_comp _).symm
  rw [Iso.inv_comp_eq] at this
  rw [extendByZeroRestrictIsoHom, Category.assoc, ← ObjectProperty.FullSubcategory.comp_hom,
    Category.assoc, ← this, ObjectProperty.homMk_hom, Iso.inv_hom_id_assoc]

/-- For an open subset `U` with `ρ g` mapping `U` into `U` for every `g`, the `G`-equivariant
structure on the extension by zero `j_! j^* F` of the restriction to `U` of a sheaf `F` of
modules, induced from a `G`-equivariant structure `e` on `F`: the one for which the counit
`j_! j^* F ⟶ F` is equivariant (`EquivariantStructure.isHom_extendByZeroRestrict_counit`). -/
noncomputable def extendByZeroRestrict :
    EquivariantStructure ρ ((U.extendByZero _).obj (U.sheafRestrict.obj F)) :=
  ofMono e ((U.extendByZeroAdjunction _).counit.app F) (hc := fun _ ↦ inferInstance)
    (extendByZeroRestrictIsoHom e U hU) (extendByZeroRestrictIsoHom_comp e U hU)

/-- The isomorphism of `g` of the structure on `j_! j^* F`, followed by the counit
`j_! j^* F ⟶ F`, is the pushforward of the counit along `ρ g` followed by the isomorphism of `g`
of `e`. -/
@[reassoc]
theorem extendByZeroRestrict_iso_hom_comp_counit (g : G) :
    ((e.extendByZeroRestrict U hU).iso g).hom ≫ ((U.extendByZeroAdjunction _).counit.app F).hom =
      (Presheaf.pushforward _ (actionHom ρ g)).map
        ((U.extendByZeroAdjunction _).counit.app F).hom ≫ (e.iso g).hom := by
  rw [extendByZeroRestrict, ofMono_iso_hom]
  exact extendByZeroRestrictIsoHom_comp e U hU g

/-- The counit `j_! j^* F ⟶ F` is equivariant from the structure on `j_! j^* F` to `e`. -/
theorem isHom_extendByZeroRestrict_counit :
    IsHom (e.extendByZeroRestrict U hU) e ((U.extendByZeroAdjunction _).counit.app F) :=
  isHom_ofMono _ _ (hc := fun _ ↦ inferInstance) _ _

/-- A `G`-equivariant structure on `j_! j^* F` for which the counit `j_! j^* F ⟶ F` is
equivariant is the structure `EquivariantStructure.extendByZeroRestrict`. -/
theorem eq_extendByZeroRestrict_of_isHom_counit
    {e' : EquivariantStructure ρ ((U.extendByZero _).obj (U.sheafRestrict.obj F))}
    (h : IsHom e' e ((U.extendByZeroAdjunction _).counit.app F)) :
    e' = e.extendByZeroRestrict U hU :=
  eq_ofMono_of_isHom _ _ (hc := fun _ ↦ inferInstance) _ _ h

end ExtendByZero

end EquivariantStructure

end SymplecticGeometry

end
