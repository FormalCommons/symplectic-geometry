/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import SymplecticGeometry.Topology.Sheaves.Compose.Basic
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Stalk
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Twist.Basic
import SymplecticGeometry.Algebra.Category.ModuleCat.Monoidal.Ihom

/-!
# The action on stalks of the twist of an equivariant sheaf

Let `e` be a `G`-equivariant structure on a sheaf `F` of `k`-modules, and `σ` a linear action of
`G` on a `k`-module `L`. When the internal hom `Hom(L, -)` preserves the colimits that define the
stalks at a point `y` (for instance when `L` is finitely presented, by
`ModuleCat.preservesFilteredColimits_ihom`), the library's `TopCat.Presheaf.stalkCompIso`
identifies the stalk at `y` of the twist `Hom(L, F)` with `Hom(L, F_y)`. For an element `g` that
fixes `y`, the action of `g` on that stalk for the twisted structure `e.twist σ` is then
`φ ↦ σ(g⁻¹) ≫ φ ≫ e_g`, where `e_g` is the action of `g` on `F_y` for `e`: the same formula as on
sections (`EquivariantStructure.twist_iso_hom_app_apply`). In particular `g` acts trivially on the
stalk of the twist exactly when `σ(g⁻¹) ≫ φ ≫ e_g = φ` for every morphism `φ : L ⟶ F_y`.

That stabilizers act trivially on stalks is the hypothesis under which the library pulls an
equivariant sheaf back from the quotient (`EquivariantStructure.pullbackInvariantPushforwardIso`);
these lemmas check it for a twisted sheaf. Pardon works with equivariant sheaves on spaces with
finite group actions in Appendix A of [Pardon2016].

## Main results

* `SymplecticGeometry.EquivariantStructure.twist_stalkAction_comp_stalkCompIso_hom`: the action of
  `g` on the stalk of the twist, read through `stalkCompIso`, is `Hom(L, -)` applied to the action
  of `g` on `F_y`, followed by precomposition with `σ(g⁻¹)`; on elements,
  `SymplecticGeometry.EquivariantStructure.stalkCompIso_hom_twist_stalkAction_apply`.
* `SymplecticGeometry.EquivariantStructure.twist_stalkAction_eq_id_iff`: `g` acts by the identity
  on the stalk of the twist if and only if `σ(g⁻¹) ≫ φ ≫ e_g = φ` for every `φ : L ⟶ F_y`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016]
-/

public section

open CategoryTheory Limits TopologicalSpace Opposite TopCat

universe u

namespace SymplecticGeometry

namespace EquivariantStructure

variable {G : Type*} [Group G] {Y : TopCat.{u}} {ρ : G →* (Y ≃ₜ Y)} {k : Type u} [CommRing k]
  {F : Y.Sheaf (ModuleCat.{u} k)} {L : Type u} [AddCommGroup L] [Module k L]
  (e : EquivariantStructure ρ F) (σ : Representation k G L) {g : G} {y : Y} (hg : ρ g y = y)
  [PreservesColimitsOfShape (OpenNhds y)ᵒᵖ (ihom (ModuleCat.of k L))]

/-- For `g` fixing `y`, read the stalk at `y` of the twist `Hom(L, F)` as `Hom(L, F_y)` through
`TopCat.Presheaf.stalkCompIso`. Then the action of `g` on it for the twisted structure
`e.twist σ` is `Hom(L, -)` applied to the action `e_g` of `g` on `F_y`, followed by
precomposition with `σ(g⁻¹)`: it maps `φ : L ⟶ F_y` to `σ(g⁻¹) ≫ φ ≫ e_g`. -/
@[reassoc]
theorem twist_stalkAction_comp_stalkCompIso_hom :
    (e.twist σ).stalkAction hg ≫
        (Presheaf.stalkCompIso (ihom (ModuleCat.of k L)) y F.presheaf).hom =
      (Presheaf.stalkCompIso (ihom (ModuleCat.of k L)) y F.presheaf).hom ≫
        (ihom (ModuleCat.of k L)).map (e.stalkAction hg) ≫
          (MonoidalClosed.pre (ModuleCat.ofHom (σ g⁻¹))).app (F.presheaf.stalk y) := by
  refine Presheaf.stalk_hom_ext_of_isInducing (f := actionHom ρ g) (isInducing_of_isIso _) _
    fun V (hV : y ∈ (Opens.map (actionHom ρ g)).obj V) ↦ ?_
  -- the presheaf of the twist is `F.presheaf ⋙ ihom L` (`sheafCompose_obj_obj`), for which
  -- `germ_stalkCompIso_hom` is stated
  have h (W : Opens Y) (hW : y ∈ W) {Z : ModuleCat.{u} k}
      (f : (ihom (ModuleCat.of k L)).obj (F.presheaf.stalk y) ⟶ Z) :
      (TopCat.Sheaf.presheaf ((sheafCompose _ (ihom (ModuleCat.of k L))).obj F)).germ W y hW ≫
          (Presheaf.stalkCompIso (ihom (ModuleCat.of k L)) y F.presheaf).hom ≫ f =
        (ihom (ModuleCat.of k L)).map (F.presheaf.germ W y hW) ≫ f :=
    Presheaf.germ_stalkCompIso_hom_assoc _ y F.presheaf W hW f
  refine (germ_stalkAction_assoc (e.twist σ) hg V hV _).trans ?_
  rw [twist_iso, twistIso_hom_app, Category.assoc, h, ← Category.comp_id
    (Presheaf.stalkCompIso (ihom (ModuleCat.of k L)) y F.presheaf).hom, h, Category.comp_id,
    ← Functor.map_comp_assoc, germ_stalkAction e hg V hV,
    ← (MonoidalClosed.pre (ModuleCat.ofHom (σ g⁻¹))).naturality, Functor.map_comp_assoc]

/-- For `g` fixing `y`, read the stalk at `y` of the twist `Hom(L, F)` as `Hom(L, F_y)` through
`TopCat.Presheaf.stalkCompIso`. Then the action of `g` for the twisted structure `e.twist σ` maps
`φ : L ⟶ F_y` to `e_g ∘ φ ∘ σ(g⁻¹)`, where `e_g` is the action of `g` on `F_y`. -/
theorem stalkCompIso_hom_twist_stalkAction_apply
    (s : (TopCat.Sheaf.presheaf ((sheafCompose _ (ihom (ModuleCat.of k L))).obj F)).stalk y) :
    ((Presheaf.stalkCompIso (ihom (ModuleCat.of k L)) y F.presheaf).hom
        ((e.twist σ).stalkAction hg s)).hom =
      (e.stalkAction hg).hom ∘ₗ
        ((Presheaf.stalkCompIso (ihom (ModuleCat.of k L)) y F.presheaf).hom s).hom ∘ₗ
          σ g⁻¹ := by
  ext l
  rw [← ConcreteCategory.comp_apply, twist_stalkAction_comp_stalkCompIso_hom,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ModuleCat.pre_app_hom_apply,
    ModuleCat.ihom_map_hom_apply]
  simp

/-- An element `g` that fixes `y` acts by the identity on the stalk at `y` of the twist
`Hom(L, F)` if and only if `σ(g⁻¹) ≫ φ ≫ e_g = φ` for every morphism `φ : L ⟶ F_y`, where `e_g`
is the action of `g` on `F_y`. -/
theorem twist_stalkAction_eq_id_iff :
    (e.twist σ).stalkAction hg = 𝟙 _ ↔
      ∀ φ : ModuleCat.of k L ⟶ F.presheaf.stalk y,
        ModuleCat.ofHom (σ g⁻¹) ≫ φ ≫ e.stalkAction hg = φ := by
  rw [← cancel_mono (Presheaf.stalkCompIso (ihom (ModuleCat.of k L)) y F.presheaf).hom,
    twist_stalkAction_comp_stalkCompIso_hom, Category.id_comp,
    ← cancel_epi (Presheaf.stalkCompIso (ihom (ModuleCat.of k L)) y F.presheaf).inv,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, ModuleCat.hom_ext_iff, ModuleCat.hom_id,
    LinearMap.ext_iff]
  -- the elements of `(ihom L).obj F_y` are the morphisms `L ⟶ F_y`
  have hT (φ : (ihom (ModuleCat.of k L)).obj (F.presheaf.stalk y)) :
      ModuleCat.Hom.hom (A := ModuleCat.of k L)
        (((ihom (ModuleCat.of k L)).map (e.stalkAction hg) ≫
          (MonoidalClosed.pre (ModuleCat.ofHom (σ g⁻¹))).app (F.presheaf.stalk y)) φ) =
        (ModuleCat.ofHom (σ g⁻¹) ≫ φ ≫ e.stalkAction hg).hom := by
    rw [ConcreteCategory.comp_apply, ModuleCat.pre_app_hom, ModuleCat.ihom_map_hom,
      ModuleCat.hom_comp]
    -- a term: `rw` does not see `φ` as a morphism under the coercion of `(ihom L).obj F_y`
    exact congrArg (· ∘ₗ _) (ModuleCat.hom_comp (M := ModuleCat.of k L) φ _).symm
  exact ⟨fun h φ ↦ ModuleCat.hom_ext ((hT φ).symm.trans (congrArg _ (h φ))),
    fun h φ ↦ ModuleCat.hom_ext ((hT φ).trans (congrArg _ (h φ)))⟩

end EquivariantStructure

end SymplecticGeometry

end
