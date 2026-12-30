/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import SymplecticGeometry.Topology.Sheaves.Equivariant.OfMono
public import SymplecticGeometry.Topology.Sheaves.ExtensionByZero
import SymplecticGeometry.CategoryTheory.Sites.Sheaf
import SymplecticGeometry.Topology.Sheaves.Equivariant.InvariantPushforwardStalk

/-!
# Extension by zero from an invariant open subset: equivariant structure and invariant sections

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

Now let `p : Y ⟶ X` be a closed map with `p ∘ ρ g = p`, let `U` be an open of `X`, and take for
the invariant open the preimage `U' = p⁻¹ U`, with inclusions `j : U → X` and `j' : U' → Y`.
Taking invariant sections of pushforwards along `p` commutes with extension by zero: the sheaf of
invariant sections of `p_* (j'_! j'^* F)` is `j_! j^*` of that of `p_* F`
(`SymplecticGeometry.EquivariantStructure.invariantPushforwardExtendByZeroRestrictIso`), and
followed by the counit of `j`, this isomorphism is the morphism of sheaves of invariant sections
that the counit of `j'` induces
(`EquivariantStructure.invariantPushforwardExtendByZeroRestrictIso_hom_comp_counit`). The same
holds for an invariant open `U'` that is only equal to `p⁻¹ U`
(`SymplecticGeometry.EquivariantStructure.invariantPushforwardExtendByZeroRestrictIsoOfEq`).
The proof applies `TopologicalSpace.Opens.isoExtendByZeroObj` to that induced morphism. Its
restriction to `U` is an isomorphism, since the counit of `j'` is bijective on the sections over
every open of `U'` and so is the induced morphism on invariant sections over every open of `U`
(`SymplecticGeometry.EquivariantStructure.IsHom.bijective_invariantPushforwardMap_hom_app`). Its
source has zero stalks outside `U`, as `j'_! j'^* F` has zero stalks along the fibres of `p` over
those points and `p` is closed
(`SymplecticGeometry.EquivariantStructure.isZero_stalk_invariantPushforward_of_isClosedMap`). No
finiteness of `G` or of the fibres of `p` is needed.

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

section InvariantPushforward

variable {G : Type*} [Group G] {Y X : TopCat.{u}} {ρ : G →* (Y ≃ₜ Y)} {k : Type u} [Ring k]
  {F : Y.Sheaf (ModuleCat.{u} k)} (e : EquivariantStructure ρ F) (p : Y ⟶ X)
  (hp : ∀ g y, p (ρ g y) = p y) (U : Opens X)

/-- For a closed map `p` and an open `U` of `X` with preimage `U' = p⁻¹ U`, the sheaf of invariant
sections of the pushforward along `p` of `j'_! j'^* F` has zero stalks at the points outside
`U`. -/
theorem isZero_stalk_invariantPushforward_extendByZeroRestrict (hpc : IsClosedMap p) {x : X}
    (hx : x ∉ U) :
    Limits.IsZero (((e.extendByZeroRestrict _
      (mapsTo_map_obj_of_apply_eq p hp U)).invariantPushforward p hp).presheaf.stalk x) :=
  isZero_stalk_invariantPushforward_of_isClosedMap p hp _ hpc fun _ hy ↦
    ((Opens.map p).obj U).isZero_stalk_extendByZero_obj _ fun h ↦ hx (hy ▸ h)

/-- For an open `U` of `X` with preimage `U' = p⁻¹ U`, the morphism of sheaves of invariant
sections induced by the counit `j'_! j'^* F ⟶ F` is an isomorphism on `U`: the counit is
bijective on the sections over every open of `U'`
(`TopologicalSpace.Opens.isIso_extendByZeroAdjunction_counit_app_hom_app`). -/
theorem isIso_sheafRestrict_map_invariantPushforwardMap_extendByZeroAdjunction_counit_app :
    IsIso (U.sheafRestrict.map (invariantPushforwardMap p hp _
      (e.isHom_extendByZeroRestrict_counit _ (mapsTo_map_obj_of_apply_eq p hp U)))) := by
  refine Sheaf.isIso_of_bijective_app _ fun D ↦ ?_
  rw [Opens.sheafRestrict_map_hom_app]
  refine IsHom.bijective_invariantPushforwardMap_hom_app p hp _ _ ?_
  have := Opens.isIso_extendByZeroAdjunction_counit_app_hom_app (D := ModuleCat.{u} k)
    (V := (Opens.map p).obj (U.isOpenEmbedding_ofHomVal.functor.obj D.unop))
    (W := (Opens.map p).obj U) (fun y ⟨z, _, hz⟩ ↦ show p y ∈ U from hz ▸ z.property) F
  exact ConcreteCategory.bijective_of_isIso _

/-- For a closed map `p` with `p ∘ ρ g = p` and an open `U` of `X` with preimage `U' = p⁻¹ U`, the
sheaf of invariant sections of the pushforward along `p` of `j'_! j'^* F`, with the structure
`EquivariantStructure.extendByZeroRestrict`, is the extension by zero `j_! j^*` of the sheaf of
invariant sections of `p_* F`. Followed by the counit `j_! j^* (p_* F)^G ⟶ (p_* F)^G`, it is the
morphism of sheaves of invariant sections induced by the counit `j'_! j'^* F ⟶ F`
(`EquivariantStructure.invariantPushforwardExtendByZeroRestrictIso_hom_comp_counit`). -/
noncomputable def invariantPushforwardExtendByZeroRestrictIso (hpc : IsClosedMap p) :
    (e.extendByZeroRestrict _ (mapsTo_map_obj_of_apply_eq p hp U)).invariantPushforward p hp ≅
      (Sheaf.extendByZeroRestrictFunctor (e.invariantPushforward p hp)).obj U :=
  have := e.isIso_sheafRestrict_map_invariantPushforwardMap_extendByZeroAdjunction_counit_app p hp U
  U.isoExtendByZeroObj (fun _ ↦ e.isZero_stalk_invariantPushforward_extendByZeroRestrict p hp U hpc)
    (asIso (U.sheafRestrict.map (invariantPushforwardMap p hp _
      (e.isHom_extendByZeroRestrict_counit _ (mapsTo_map_obj_of_apply_eq p hp U)))))

/-- The inverse of the isomorphism
`EquivariantStructure.invariantPushforwardExtendByZeroRestrictIso`, followed by the morphism of
sheaves of invariant sections induced by the counit `j'_! j'^* F ⟶ F`, is the counit
`j_! j^* (p_* F)^G ⟶ (p_* F)^G`. -/
@[reassoc (attr := simp)]
theorem invariantPushforwardExtendByZeroRestrictIso_inv_comp_invariantPushforwardMap_counit
    (hpc : IsClosedMap p) :
    (e.invariantPushforwardExtendByZeroRestrictIso p hp U hpc).inv ≫
        invariantPushforwardMap p hp _
          (e.isHom_extendByZeroRestrict_counit _ (mapsTo_map_obj_of_apply_eq p hp U)) =
      (U.extendByZeroAdjunction _).counit.app (e.invariantPushforward p hp) := by
  have := e.isIso_sheafRestrict_map_invariantPushforwardMap_extendByZeroAdjunction_counit_app p hp U
  rw [invariantPushforwardExtendByZeroRestrictIso]
  exact U.isoExtendByZeroObj_inv_comp_eq_counit _ _ _ (asIso_hom _).symm

/-- The isomorphism `EquivariantStructure.invariantPushforwardExtendByZeroRestrictIso`, followed by
the counit `j_! j^* (p_* F)^G ⟶ (p_* F)^G`, is the morphism of sheaves of invariant sections
induced by the counit `j'_! j'^* F ⟶ F`. -/
@[reassoc (attr := simp)]
theorem invariantPushforwardExtendByZeroRestrictIso_hom_comp_counit (hpc : IsClosedMap p) :
    (e.invariantPushforwardExtendByZeroRestrictIso p hp U hpc).hom ≫
        (U.extendByZeroAdjunction _).counit.app (e.invariantPushforward p hp) =
      invariantPushforwardMap p hp _
        (e.isHom_extendByZeroRestrict_counit _ (mapsTo_map_obj_of_apply_eq p hp U)) := by
  rw [← e.invariantPushforwardExtendByZeroRestrictIso_inv_comp_invariantPushforwardMap_counit
    p hp U hpc, Iso.hom_inv_id_assoc]

/-- The isomorphism `EquivariantStructure.invariantPushforwardExtendByZeroRestrictIso`, for an
invariant open `U'` of `Y` that is equal to the preimage `p⁻¹ U` without being given as it: the
sheaf of invariant sections of the pushforward along `p` of `j'_! j'^* F`, for the inclusion `j'`
of `U'`, is `j_! j^*` of that of `p_* F`. -/
noncomputable def invariantPushforwardExtendByZeroRestrictIsoOfEq (hpc : IsClosedMap p)
    {U' : Opens Y} (hU' : (Opens.map p).obj U = U') (hU : ∀ g, Set.MapsTo (ρ g) U' U') :
    (e.extendByZeroRestrict U' hU).invariantPushforward p hp ≅
      (Sheaf.extendByZeroRestrictFunctor (e.invariantPushforward p hp)).obj U :=
  eqToIso (by subst hU'; rfl) ≪≫ e.invariantPushforwardExtendByZeroRestrictIso p hp U hpc

theorem invariantPushforwardExtendByZeroRestrictIsoOfEq_def (hpc : IsClosedMap p)
    {U' : Opens Y} (hU' : (Opens.map p).obj U = U') (hU : ∀ g, Set.MapsTo (ρ g) U' U') :
    e.invariantPushforwardExtendByZeroRestrictIsoOfEq p hp U hpc hU' hU =
      eqToIso (by subst hU'; rfl) ≪≫ e.invariantPushforwardExtendByZeroRestrictIso p hp U hpc :=
  (rfl)

/-- For `U' = p⁻¹ U`, the isomorphism
`EquivariantStructure.invariantPushforwardExtendByZeroRestrictIsoOfEq` is
`EquivariantStructure.invariantPushforwardExtendByZeroRestrictIso`. -/
@[simp]
theorem invariantPushforwardExtendByZeroRestrictIsoOfEq_rfl (hpc : IsClosedMap p)
    (hU : ∀ g, Set.MapsTo (ρ g) ((Opens.map p).obj U) ((Opens.map p).obj U)) :
    e.invariantPushforwardExtendByZeroRestrictIsoOfEq p hp U hpc rfl hU =
      e.invariantPushforwardExtendByZeroRestrictIso p hp U hpc := by
  rw [invariantPushforwardExtendByZeroRestrictIsoOfEq_def, eqToIso_refl, Iso.refl_trans]

/-- The isomorphism `EquivariantStructure.invariantPushforwardExtendByZeroRestrictIsoOfEq`,
followed by the counit `j_! j^* (p_* F)^G ⟶ (p_* F)^G`, is the morphism of sheaves of invariant
sections induced by the counit `j'_! j'^* F ⟶ F`. -/
@[reassoc (attr := simp)]
theorem invariantPushforwardExtendByZeroRestrictIsoOfEq_hom_comp_counit (hpc : IsClosedMap p)
    {U' : Opens Y} (hU' : (Opens.map p).obj U = U') (hU : ∀ g, Set.MapsTo (ρ g) U' U') :
    (e.invariantPushforwardExtendByZeroRestrictIsoOfEq p hp U hpc hU' hU).hom ≫
        (U.extendByZeroAdjunction _).counit.app (e.invariantPushforward p hp) =
      invariantPushforwardMap p hp _ (e.isHom_extendByZeroRestrict_counit U' hU) := by
  subst hU'
  rw [invariantPushforwardExtendByZeroRestrictIsoOfEq_rfl,
    invariantPushforwardExtendByZeroRestrictIso_hom_comp_counit]

end InvariantPushforward

end EquivariantStructure

end SymplecticGeometry

end
