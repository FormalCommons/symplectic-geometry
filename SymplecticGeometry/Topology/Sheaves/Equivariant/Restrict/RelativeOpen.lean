/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Homeomorph.RelativeOpen
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Hom

/-!
# Restricting an equivariant sheaf to the preimage of a relative open

Let a group `G` act on a space `Y` through `ρ : G →* (Y ≃ₜ Y)`, let `F` be a `G`-equivariant
sheaf on `Y`, and let `q : Y ⟶ X` satisfy `q ∘ ρ g = q`. For opens `U' ≤ U` of `X`, write
`W = q⁻¹ U` and `W' = q⁻¹ U'`, both mapped into themselves by the action, and `W''` for the
preimage of Tau Ceti's `TopologicalSpace.Opens.relativeOpen h` under the restriction
`q_U : W → U` of `q`, an open of `W` mapped into itself by the restricted action
(`TopologicalSpace.Opens.mapsTo_relativeOpen_restrictAction`). The isomorphism
`TopologicalSpace.Opens.preimageRelativeOpenIso q h : W'' ≅ W'` keeps each point of `Y`, so the
inclusions of `W''` into `Y` through `W` and through `W'` form a commutative square
(`TopologicalSpace.Opens.preimageRelativeOpenIso_hom_comp_ofHom_subtypeVal`).

Since `EquivariantStructure.restrict` is the pullback along the inclusion
(`EquivariantStructure.restrict_def`), the identification `TopCat.Sheaf.pullbackCompIsoOfComm`
of that square identifies the restriction to `W''` of the restriction of `F` to `W` with the
pullback along `W'' ≅ W'` of the restriction of `F` to `W'`. This file shows that this
identification and its inverse are equivariant, for the restricted structures on one side and the
pullback structure along the equivariant isomorphism
(`TopologicalSpace.Opens.preimageRelativeOpenIso_hom_restrictAction`) on the other; this is
`EquivariantStructure.IsHom.pullbackCompIsoOfComm_hom_app` for that square, as
`EquivariantStructure.IsHom.restrict_pullbackCompIsoOfComm_hom_app` is for the square of a
restriction of a pullback.

## Main results

* `EquivariantStructure.IsHom.restrict_relativeOpen_pullbackCompIsoOfComm_hom_app` and
  `EquivariantStructure.IsHom.restrict_relativeOpen_pullbackCompIsoOfComm_inv_app`: the
  identification and its inverse are equivariant.
-/

public section

open CategoryTheory TopologicalSpace TopCat

universe u

namespace SymplecticGeometry

namespace EquivariantStructure

variable {G : Type*} [Group G] {Y X : TopCat.{u}} {ρ : G →* (Y ≃ₜ Y)} {A : Type*}
  [Category.{u} A] {FA : A → A → Type*} {CA : A → Type u} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)]
  [ConcreteCategory.{u} A FA] [Limits.HasColimits A] [Limits.HasLimits A]
  [Limits.PreservesLimits (CategoryTheory.forget A)]
  [Limits.PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms] {F : Y.Sheaf A}
  (e : EquivariantStructure ρ F) {q : Y ⟶ X} (hq : ∀ g y, q (ρ g y) = q y) {U U' : Opens X}
  (h : U' ≤ U)

/-- Let `q ∘ ρ g = q` and `U' ≤ U` be opens of `X`. The identification
`TopCat.Sheaf.pullbackCompIsoOfComm` of the square of inclusions into `Y` of the preimage `W''`
of the open `U'` of `U` under `q⁻¹ U → U`, through `q⁻¹ U` and, by `preimageRelativeOpenIso`,
through `q⁻¹ U'`, is equivariant: from the restriction to `W''` of the restriction of the
structure to `q⁻¹ U`, to the pullback along `W'' ≅ q⁻¹ U'` of the restriction of the structure
to `q⁻¹ U'`. -/
theorem IsHom.restrict_relativeOpen_pullbackCompIsoOfComm_hom_app :
    IsHom ((e.restrict _ (mapsTo_map_obj_of_apply_eq q hq U)).restrict _
        (Opens.mapsTo_relativeOpen_restrictAction ((Opens.map q).monotone h) ρ
          (mapsTo_map_obj_of_apply_eq q hq U) (mapsTo_map_obj_of_apply_eq q hq U')))
      ((e.restrict _ (mapsTo_map_obj_of_apply_eq q hq U')).pullback _
        (Opens.preimageRelativeOpenIso_hom_restrictAction q h ρ
          (mapsTo_map_obj_of_apply_eq q hq U) (mapsTo_map_obj_of_apply_eq q hq U')))
      ((Sheaf.pullbackCompIsoOfComm A
        (Opens.preimageRelativeOpenIso_hom_comp_ofHom_subtypeVal q h).symm).hom.app F) := by
  have key := IsHom.pullbackCompIsoOfComm_hom_app (e'' := e) (πf := MonoidHom.id G)
    (πg := MonoidHom.id G) (πf' := MonoidHom.id G) (πg' := MonoidHom.id G)
    (ofHom_subtypeVal_restrictAction _ _ (Opens.mapsTo_relativeOpen_restrictAction
      ((Opens.map q).monotone h) ρ (mapsTo_map_obj_of_apply_eq q hq U)
      (mapsTo_map_obj_of_apply_eq q hq U')))
    (ofHom_subtypeVal_restrictAction ρ _ (mapsTo_map_obj_of_apply_eq q hq U))
    (Opens.preimageRelativeOpenIso_hom_restrictAction q h ρ
      (mapsTo_map_obj_of_apply_eq q hq U) (mapsTo_map_obj_of_apply_eq q hq U'))
    (ofHom_subtypeVal_restrictAction ρ _ (mapsTo_map_obj_of_apply_eq q hq U'))
    (Opens.preimageRelativeOpenIso_hom_comp_ofHom_subtypeVal q h).symm rfl
  simp only [comap_id] at key
  rw [restrict_def, restrict_def, restrict_def]
  exact key

/-- The inverse of the identification of
`IsHom.restrict_relativeOpen_pullbackCompIsoOfComm_hom_app`, from the pullback along
`W'' ≅ q⁻¹ U'` of the restriction of the structure to `q⁻¹ U'` to the restriction to `W''` of
the restriction of the structure to `q⁻¹ U`, is equivariant. -/
theorem IsHom.restrict_relativeOpen_pullbackCompIsoOfComm_inv_app :
    IsHom ((e.restrict _ (mapsTo_map_obj_of_apply_eq q hq U')).pullback _
        (Opens.preimageRelativeOpenIso_hom_restrictAction q h ρ
          (mapsTo_map_obj_of_apply_eq q hq U) (mapsTo_map_obj_of_apply_eq q hq U')))
      ((e.restrict _ (mapsTo_map_obj_of_apply_eq q hq U)).restrict _
        (Opens.mapsTo_relativeOpen_restrictAction ((Opens.map q).monotone h) ρ
          (mapsTo_map_obj_of_apply_eq q hq U) (mapsTo_map_obj_of_apply_eq q hq U')))
      ((Sheaf.pullbackCompIsoOfComm A
        (Opens.preimageRelativeOpenIso_hom_comp_ofHom_subtypeVal q h).symm).inv.app F) :=
  IsHom.inv (φ := (Sheaf.pullbackCompIsoOfComm A
    (Opens.preimageRelativeOpenIso_hom_comp_ofHom_subtypeVal q h).symm).app F)
    (IsHom.restrict_relativeOpen_pullbackCompIsoOfComm_hom_app e hq h)

end EquivariantStructure

end SymplecticGeometry

end
