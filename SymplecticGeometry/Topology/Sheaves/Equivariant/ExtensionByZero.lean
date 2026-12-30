/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Equivariant.Hom
public import SymplecticGeometry.Topology.Sheaves.ExtensionByZero
import SymplecticGeometry.Topology.Sheaves.Stalks

/-!
# The equivariant structure on extension by zero from an invariant open subset

Let a group `G` act on a space `Y` by homeomorphisms, through `ρ : G →* (Y ≃ₜ Y)`.

First, a general construction. Let `c : F₁ ⟶ F₂` be a morphism of sheaves on `Y` whose components
are monomorphisms, and let `e` be a `G`-equivariant structure on `F₂`. Suppose that for each `g`,
the pushforward of `c` along `ρ g` followed by the isomorphism of `g` of `e` factors through `c`,
by a morphism `φ g : ρ(g)_* F₁ ⟶ F₁`. Since `c` is a monomorphism, the `φ g` satisfy the conditions
of an equivariant structure; they are isomorphisms, since each `φ g` is a monomorphism and the
condition for `g * g⁻¹ = 1` splits it. This gives a `G`-equivariant structure on `F₁`
(`SymplecticGeometry.EquivariantStructure.ofMono`), the only one for which `c` is equivariant
(`SymplecticGeometry.EquivariantStructure.isHom_ofMono`,
`SymplecticGeometry.EquivariantStructure.eq_ofMono_of_isHom`).

Then the application. Let `U` be an open subset of `Y` with `ρ g` mapping `U` into `U` for every
`g`, and let `F` be a sheaf of modules on `Y` with a `G`-equivariant structure `e`. The counit
`j_! j^* F ⟶ F` of extension by zero along the inclusion `j` of `U` is a monomorphism
(`TopologicalSpace.Opens.mono_extendByZeroAdjunction_counit_app`). The pushforward of `j_! j^* F`
along `ρ g` has zero stalks outside `ρ g (U) ⊆ U`, so every morphism from it to `F` factors through
the counit (`TopologicalSpace.Opens.isoExtendByZeroObj_inv_comp`). The construction above then
gives the `G`-equivariant structure on `j_! j^* F`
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

open CategoryTheory Limits TopologicalSpace Opposite TopCat

universe u

namespace SymplecticGeometry

namespace EquivariantStructure

section OfMono

variable {G : Type*} [Group G] {Y : TopCat.{u}} {ρ : G →* (Y ≃ₜ Y)} {C : Type*} [Category* C]
  {F₁ F₂ : Y.Sheaf C} (e : EquivariantStructure ρ F₂) (c : F₁ ⟶ F₂)
  [hc : ∀ V, Mono (c.hom.app V)]
  (φ : ∀ g : G, (Presheaf.pushforward C (actionHom ρ g)).obj F₁.obj ⟶ F₁.obj)
  (hφ : ∀ g, φ g ≫ c.hom = (Presheaf.pushforward C (actionHom ρ g)).map c.hom ≫ (e.iso g).hom)

include hφ

omit hc in
/-- The factorization `φ g ≫ c = ρ(g)_* c ≫ e.iso g` on sections over `V`. -/
private theorem app_comp_app (g : G) (V : Opens Y) :
    (φ g).app (op V) ≫ c.hom.app (op V) =
      c.hom.app (op ((Opens.map (actionHom ρ g)).obj V)) ≫ (e.iso g).hom.app (op V) := by
  have := NatTrans.congr_app (hφ g) (op V)
  rwa [NatTrans.comp_app, NatTrans.comp_app, Presheaf.pushforward_map_app] at this

private theorem app_of_eq_one {x : G} (hx : x = 1) (V : Opens Y) :
    (φ x).app (op V) =
      F₁.obj.map (eqToHom (congrArg op (by rw [hx]; exact map_actionHom_one_obj ρ V))) := by
  subst hx
  rw [← cancel_mono (c.hom.app (op V)), app_comp_app e c φ hφ, e.iso_one_hom_app]
  exact (c.hom.naturality _).symm

private theorem app_mul (g h : G) (V : Opens Y) :
    (φ (g * h)).app (op V) =
      F₁.obj.map (eqToHom (congrArg op (map_actionHom_mul_obj ρ g h V))) ≫
        (φ h).app (op ((Opens.map (actionHom ρ g)).obj V)) ≫ (φ g).app (op V) := by
  rw [← cancel_mono (c.hom.app (op V)), app_comp_app e c φ hφ, e.iso_mul_hom_app,
    Category.assoc, Category.assoc, app_comp_app e c φ hφ, ← Category.assoc (c.hom.app _),
    ← Category.assoc ((φ h).app _), app_comp_app e c φ hφ, ← c.hom.naturality]
  simp only [Category.assoc]

private theorem isIso_app (g : G) (V : Opens Y) : IsIso ((φ g).app (op V)) := by
  have : Mono ((φ g).app (op V)) := by
    have : Mono ((φ g).app (op V) ≫ c.hom.app (op V)) := by
      rw [app_comp_app e c φ hφ]
      infer_instance
    exact mono_of_mono _ (c.hom.app (op V))
  have hV : V = (Opens.map (actionHom ρ g⁻¹)).obj ((Opens.map (actionHom ρ g)).obj V) := by
    rw [← map_actionHom_mul_obj, mul_inv_cancel, map_actionHom_one_obj]
  have hV₁ : V = (Opens.map (actionHom ρ (g * g⁻¹))).obj V := by
    rw [mul_inv_cancel, map_actionHom_one_obj]
  have h := congrArg (F₁.obj.map (eqToHom (congrArg op hV₁)) ≫ ·) (app_mul e c φ hφ g g⁻¹ V)
  simp only [app_of_eq_one e c φ hφ (mul_inv_cancel g), ← Functor.map_comp_assoc,
    ← Functor.map_comp, eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id] at h
  have : IsSplitEpi ((φ g).app (op V)) :=
    ⟨⟨{ section_ := F₁.obj.map (eqToHom (congrArg op hV)) ≫
          (φ g⁻¹).app (op ((Opens.map (actionHom ρ g)).obj V))
        id := by rw [Category.assoc]; exact h.symm }⟩⟩
  exact isIso_of_mono_of_isSplitEpi _

/-- The `G`-equivariant structure on `F₁` induced along a morphism `c : F₁ ⟶ F₂` whose components
are monomorphisms, from a `G`-equivariant structure `e` on `F₂`, given for each `g` a morphism
`φ g : ρ(g)_* F₁ ⟶ F₁` through which the pushforward of `c` along `ρ g` followed by the
isomorphism of `g` of `e` factors as `φ g ≫ c`. Its isomorphism of `g` is `φ g`
(`EquivariantStructure.ofMono_iso_hom`). -/
noncomputable def ofMono : EquivariantStructure ρ F₁ :=
  have (g : G) : IsIso (φ g) :=
    have (V : (Opens Y)ᵒᵖ) : IsIso ((φ g).app V) := isIso_app e c φ hφ g V.unop
    NatIso.isIso_of_isIso_app _
  mk' ρ (fun g ↦ asIso (φ g)) (fun V ↦ app_of_eq_one e c φ hφ rfl V)
    (fun g h V ↦ app_mul e c φ hφ g h V)

@[simp]
theorem ofMono_iso_hom (g : G) : ((ofMono e c φ hφ).iso g).hom = φ g := by
  rw [ofMono, mk'_iso, asIso_hom]

/-- The morphism `c` is equivariant from the structure induced along it to `e`. -/
theorem isHom_ofMono : IsHom (ofMono e c φ hφ) e c :=
  ⟨fun g ↦ by rw [ofMono_iso_hom, hφ]⟩

/-- A `G`-equivariant structure on `F₁` for which `c` is equivariant is the structure induced
along `c`. -/
theorem eq_ofMono_of_isHom {e₁ : EquivariantStructure ρ F₁} (h : IsHom e₁ e c) :
    e₁ = ofMono e c φ hφ := by
  have : Mono c.hom := NatTrans.mono_of_mono_app _
  ext g : 2
  apply Iso.ext
  rw [← cancel_mono c.hom, ofMono_iso_hom, hφ, h.comm]

end OfMono

section ExtendByZero

section Monoid

variable {G : Type*} [Monoid G] {Y : TopCat.{u}} {ρ : G →* (Y ≃ₜ Y)} {k : Type u} [Ring k]
  {F : Y.Sheaf (ModuleCat.{u} k)} (U : Opens Y)

/-- For an open subset `U` with `ρ g` mapping `U` into `U`, the pushforward along `ρ g` of the
extension by zero `j_! j^* F` of the restriction of a sheaf `F` to `U` has zero stalks at the
points outside `U`. -/
theorem isZero_stalk_pushforward_extendByZero_obj (g : G) (hU : Set.MapsTo (ρ g) U U) {y : Y}
    (hy : y ∉ U) :
    IsZero (((Sheaf.pushforward _ (actionHom ρ g)).obj
      ((U.extendByZero _).obj (U.sheafRestrict.obj F))).presheaf.stalk y) := by
  obtain ⟨x, rfl⟩ := (ρ g).surjective y
  have hx : x ∉ U := fun hx ↦ hy (hU hx)
  exact (U.isZero_stalk_extendByZero_obj _ hx).of_iso
    (Presheaf.stalkPushforwardIso (f := actionHom ρ g) (ρ g).isInducing _ x)

end Monoid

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
    ((U.isoExtendByZeroObj (fun _ hy ↦ isZero_stalk_pushforward_extendByZero_obj U g (hU g) hy)
        (Iso.refl _)).hom ≫
      (U.extendByZero _).map (U.sheafRestrict.map (ObjectProperty.homMk
        ((Sheaf.pushforwardObjIso _ _).hom ≫ (Presheaf.pushforward _ (actionHom ρ g)).map
          ((U.extendByZeroAdjunction _).counit.app F).hom ≫ (e.iso g).hom)))).hom

private theorem extendByZeroRestrictIsoHom_comp (g : G) :
    extendByZeroRestrictIsoHom e U hU g ≫ ((U.extendByZeroAdjunction _).counit.app F).hom =
      (Presheaf.pushforward _ (actionHom ρ g)).map
        ((U.extendByZeroAdjunction _).counit.app F).hom ≫ (e.iso g).hom := by
  have := U.isoExtendByZeroObj_inv_comp
    (fun _ hy ↦ isZero_stalk_pushforward_extendByZero_obj U g (hU g) hy) (Iso.refl _)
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
  ofMono e ((U.extendByZeroAdjunction _).counit.app F) (extendByZeroRestrictIsoHom e U hU)
    (extendByZeroRestrictIsoHom_comp e U hU)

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
  isHom_ofMono _ _ _ _

/-- A `G`-equivariant structure on `j_! j^* F` for which the counit `j_! j^* F ⟶ F` is
equivariant is the structure `EquivariantStructure.extendByZeroRestrict`. -/
theorem eq_extendByZeroRestrict_of_isHom_counit
    {e' : EquivariantStructure ρ ((U.extendByZero _).obj (U.sheafRestrict.obj F))}
    (h : IsHom e' e ((U.extendByZeroAdjunction _).counit.app F)) :
    e' = e.extendByZeroRestrict U hU :=
  eq_ofMono_of_isHom _ _ _ _ h

end ExtendByZero

end EquivariantStructure

end SymplecticGeometry

end
