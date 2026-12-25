/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Sites.Whiskering
public import Mathlib.RepresentationTheory.Basic
public import SymplecticGeometry.CategoryTheory.Sites.Continuous
public import SymplecticGeometry.CategoryTheory.Sites.Whiskering
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Basic

/-!
# Twist of an equivariant sheaf by the dual of a line

For a commutative ring `k`, a group `G`, and a `k`-module `L` on which `G` acts linearly, a
`G`-equivariant sheaf of `k`-modules `F` can be twisted by the dual of `L`: the sheaf `Hom(L, F)`,
whose sections over `V` are the linear maps `L → F(V)`, is a sheaf because `Hom(L, -)` is a right
adjoint, and `g` acts on it by `φ ↦ e_g ∘ φ ∘ g⁻¹`. For `L` finitely generated and projective it
is the tensor product of `F` with the dual of `L`, sectionwise, by Mathlib's `dualTensorHomEquiv`.

## Main declarations

* `SymplecticGeometry.EquivariantStructure.twist`: the equivariant structure of the twist
  `Hom(L, F)` of an equivariant sheaf `F` by the dual of a module `L` with a linear action, with the
  action on sections (`EquivariantStructure.twist_iso_hom_app_apply`, and
  `EquivariantStructure.twistIso_inv_app` for its inverse) and as a morphism of sheaves
  (`EquivariantStructure.homMk_twistIso_hom`); for `L = k` with the trivial action, the
  identification `CategoryTheory.Sheaf.sheafComposeIhomUnitIso` of `Hom(k, F)` with
  `F` intertwines it with the structure of `F`
  (`EquivariantStructure.twist_trivial_iso_hom_app_comp`). Restricting along a group hom
  commutes with twisting (`EquivariantStructure.comap_twist`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016]: the virtual orientation sheaf
  of an implicit atlas is glued from sheaves of invariant sections of orientation sheaves of the
  charts, twisted as here by the dual orientation lines of the obstruction spaces.
-/

public section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace SymplecticGeometry

open TopCat

variable {Y : TopCat.{u}}

namespace EquivariantStructure

section Twist

variable {G : Type*} [Group G] {ρ : G →* (Y ≃ₜ Y)} {k : Type u} [CommRing k]
  {F : Y.Sheaf (ModuleCat.{u} k)} {L : Type u} [AddCommGroup L] [Module k L]

/-- The isomorphism of `g` of the twist of `F` by a module `L` with a linear action `σ`: on
sections over `V`, it maps `φ : L ⟶ F(ρ(g)⁻¹ V)` to `σ(g⁻¹) ≫ φ ≫ e_g`, where `e_g` is the
isomorphism of `g` of `e` (`twist_iso_hom_app_apply`). -/
def twistIso (e : EquivariantStructure ρ F) (σ : Representation k G L) (g : G) :
    (Presheaf.pushforward _ (actionHom ρ g)).obj
        ((sheafCompose _ (ihom (ModuleCat.of k L))).obj F).obj ≅
      ((sheafCompose _ (ihom (ModuleCat.of k L))).obj F).obj :=
  Functor.isoWhiskerRight (e.iso g) (ihom (ModuleCat.of k L)) ≪≫
    Functor.isoWhiskerLeft F.obj (MonoidalClosed.internalHom.mapIso
      (LinearMap.GeneralLinearGroup.toLinearEquiv (σ.asGroupHom g⁻¹)).toModuleIso.op)

@[simp]
theorem twistIso_hom_app (e : EquivariantStructure ρ F) (σ : Representation k G L) (g : G)
    (V : Opens Y) :
    (e.twistIso σ g).hom.app (op V) =
      (ihom (ModuleCat.of k L)).map ((e.iso g).hom.app (op V)) ≫
        (MonoidalClosed.pre (ModuleCat.ofHom (σ g⁻¹))).app (F.obj.obj (op V)) :=
  (rfl)

/-- On sections over `V`, the inverse of the isomorphism of `g` of the twist maps
`φ : L ⟶ F(V)` to `σ(g) ≫ φ ≫ e_g⁻¹`, where `e_g` is the isomorphism of `g` of `e`. -/
@[simp]
theorem twistIso_inv_app (e : EquivariantStructure ρ F) (σ : Representation k G L) (g : G)
    (V : Opens Y) :
    (e.twistIso σ g).inv.app (op V) =
      (MonoidalClosed.pre (ModuleCat.ofHom (σ g))).app (F.obj.obj (op V)) ≫
        (ihom (ModuleCat.of k L)).map ((e.iso g).inv.app (op V)) := by
  rw [← cancel_epi ((e.twistIso σ g).hom.app (op V)), Iso.hom_inv_id_app, twistIso_hom_app,
    Category.assoc, ← NatTrans.comp_app_assoc, ← MonoidalClosed.pre_map, ← ModuleCat.ofHom_comp,
    ← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one, Module.End.one_eq_id,
    ModuleCat.ofHom_id, MonoidalClosed.pre_id, NatTrans.id_app, Category.id_comp,
    ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
  simp only [sheafCompose_obj_obj, Presheaf.pushforward_obj_obj, Functor.comp_obj]

/-- As a morphism of sheaves, the isomorphism of `g` of the twist is `Hom(L, -)` applied to the
isomorphism of `g` of `e`, read through
`CategoryTheory.Functor.sheafPushforwardContinuousCompSheafComposeIso`, followed by the
precomposition with `σ(g⁻¹)`. -/
theorem homMk_twistIso_hom (e : EquivariantStructure ρ F) (σ : Representation k G L) (g : G) :
    ObjectProperty.homMk (P := Presheaf.IsSheaf _)
        (X := (Sheaf.pushforward _ (actionHom ρ g)).obj
          ((sheafCompose _ (ihom (ModuleCat.of k L))).obj F))
        (Y := (sheafCompose _ (ihom (ModuleCat.of k L))).obj F) (e.twistIso σ g).hom =
      (Functor.sheafPushforwardContinuousCompSheafComposeIso (Opens.map (actionHom ρ g))
          (ihom (ModuleCat.of k L)) _ _).inv.app F ≫
        (sheafCompose _ (ihom (ModuleCat.of k L))).map
          (ObjectProperty.homMk (P := Presheaf.IsSheaf _)
            (X := (Sheaf.pushforward _ (actionHom ρ g)).obj F) (Y := F) (e.iso g).hom) ≫
        (sheafCompose_map _ (MonoidalClosed.pre (ModuleCat.ofHom (σ g⁻¹)))).app F := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun ⟨V⟩ ↦ ?_))
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app, NatTrans.comp_app,
    Functor.sheafPushforwardContinuousCompSheafComposeIso_inv_app_hom_app]
  -- the components of `homMk` and of the morphisms of `Hom(L, -)` are, by definition, those of
  -- the morphisms of presheaves and `ihom L` applied to them: the right side of `twistIso_hom_app`
  exact (twistIso_hom_app e σ g V).trans (Category.id_comp _).symm

/-- **The twist of an equivariant sheaf of modules by the dual of a line.** For a commutative ring
`k`, a group `G` acting on `Y` through `ρ`, a sheaf of `k`-modules `F` with a `G`-equivariant
structure `e`, and a `k`-module `L` with a linear action `σ` of `G`, the sheaf
`Hom(L, F) = (sheafCompose _ (ihom L)).obj F`, whose sections over `V` are the linear maps
`L ⟶ F(V)` with the restriction maps of `F`, gets the `G`-equivariant structure whose isomorphism
of `g` maps `φ : L ⟶ F(ρ(g)⁻¹ V)` to `σ(g⁻¹) ≫ φ ≫ e_g` (`twist_iso_hom_app_apply`).

This is the twist `F ⊗ L^∨` of `F` by the dual `L^∨ = Hom(L, k)` with the contragredient action:
for `L` finitely generated and projective, Mathlib's map `dualTensorHom : L^∨ ⊗ M → Hom(L, M)`,
`λ ⊗ s ↦ (v ↦ λ(v) • s)`, is bijective (`dualTensorHomEquiv`), and with `M = F(V)` it commutes
with the restriction maps and with the actions. For every `L`, `Hom(L, F)` is a sheaf, as
`Hom(L, -)` preserves limits, which the sectionwise tensor product with `L^∨` need not do. -/
def twist (e : EquivariantStructure ρ F) (σ : Representation k G L) :
    EquivariantStructure ρ ((sheafCompose _ (ihom (ModuleCat.of k L))).obj F) :=
  mk' ρ (e.twistIso σ)
    (fun V ↦ by
      rw [twistIso_hom_app, e.iso_one_hom_app, inv_one, map_one, Module.End.one_eq_id,
        ModuleCat.ofHom_id, MonoidalClosed.pre_id, NatTrans.id_app, Category.comp_id]
      simp only [sheafCompose_obj_obj, Functor.comp_map])
    fun g h V ↦ by
      rw [twistIso_hom_app, twistIso_hom_app, twistIso_hom_app, e.iso_mul_hom_app, mul_inv_rev,
        map_mul, Module.End.mul_eq_comp, ModuleCat.ofHom_comp, MonoidalClosed.pre_map,
        NatTrans.comp_app, Functor.map_comp, Functor.map_comp]
      simp only [Category.assoc, sheafCompose_obj_obj, Functor.comp_map]
      rw [(MonoidalClosed.pre (ModuleCat.ofHom (σ h⁻¹))).naturality_assoc]

@[simp]
theorem twist_iso (e : EquivariantStructure ρ F) (σ : Representation k G L) (g : G) :
    (e.twist σ).iso g = e.twistIso σ g :=
  mk'_iso _ _ _ g

/-- On a section `φ : L ⟶ F(ρ(g)⁻¹ V)`, the isomorphism of `g` of the twist is
`v ↦ e_g (φ (σ(g⁻¹) v))`. -/
theorem twist_iso_hom_app_apply (e : EquivariantStructure ρ F) (σ : Representation k G L)
    (g : G) (V : Opens Y)
    (φ : ModuleCat.of k L ⟶ F.obj.obj (op ((Opens.map (actionHom ρ g)).obj V))) :
    (((e.twist σ).iso g).hom.app (op V) φ).hom =
      ((e.iso g).hom.app (op V)).hom ∘ₗ φ.hom ∘ₗ σ g⁻¹ :=
  by
  rw [twist_iso]
  -- the internal hom of `ModuleCat` acts on `φ` by composition, by definition
  rfl

/-- Twisting commutes with restricting along a group hom `π : H →* G`: the restriction of the
twist of `e` by `σ` is the twist of the restriction of `e` by the restricted action `σ ∘ π`. -/
theorem comap_twist {H : Type*} [Group H] (e : EquivariantStructure ρ F)
    (σ : Representation k G L) (π : H →* G) :
    (e.twist σ).comap π = (e.comap π).twist (σ.comp π) := by
  ext h : 2
  refine Iso.ext (NatTrans.ext (funext fun ⟨V⟩ ↦ ?_))
  rw [comap_iso, twist_iso, twist_iso, twistIso_hom_app, twistIso_hom_app, comap_iso,
    MonoidHom.comp_apply, map_inv π]

/-- For the trivial action of `G` on `k`, the identification of `Hom(k, F)` with `F`
(`CategoryTheory.Sheaf.sheafComposeIhomUnitIso`) intertwines the isomorphism of `g` of the twisted
structure with that of `e`: twisting by `k` with the trivial action changes nothing. -/
theorem twist_trivial_iso_hom_app_comp (e : EquivariantStructure ρ F) (g : G) (V : Opens Y) :
    ((e.twist (Representation.trivial k G k)).iso g).hom.app (op V) ≫
        (Sheaf.sheafComposeIhomUnitIso F).hom.hom.app (op V) =
      (Sheaf.sheafComposeIhomUnitIso F).hom.hom.app (op ((Opens.map (actionHom ρ g)).obj V)) ≫
        (e.iso g).hom.app (op V) := by
  ext φ
  -- a term: a section of `Hom(k, F)` is a linear map out of `k` only after unfolding, so the
  -- goals that `rw` would produce do not typecheck without it
  exact (Sheaf.sheafComposeIhomUnitIso_hom_hom_app_apply _ _ _).trans
    ((congrArg (fun f ↦ f 1) (e.twist_iso_hom_app_apply _ g V φ)).trans
      (congrArg ((e.iso g).hom.app (op V))
        (Sheaf.sheafComposeIhomUnitIso_hom_hom_app_apply _ _ _).symm))

end Twist

end EquivariantStructure

end SymplecticGeometry

end
