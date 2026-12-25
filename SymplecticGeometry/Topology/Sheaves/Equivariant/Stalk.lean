/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Equivariant.Basic
public import SymplecticGeometry.Topology.Sheaves.Stalks

/-!
# The action on the stalk at a fixed point of an equivariant sheaf

Let a monoid `G` act on a space `Y` by homeomorphisms, through `ρ : G →* (Y ≃ₜ Y)`, and let `e`
be a `G`-equivariant structure on a sheaf `F` on `Y`, with values in a category with colimits.
An element `g` that fixes a point `y` acts on the stalk `F_y`: the isomorphism `ρ(g)_* F ≅ F` of
`g` gives, through the library's `TopCat.Presheaf.stalkIsoOfPushforwardIso` for the homeomorphism
`ρ g`, an isomorphism `F_y ≅ F_{ρ g y}`, and `F_{ρ g y}` is `F_y` since `ρ g y = y`. On germs,
it sends the germ at `y` of a section `s` over `ρ(g)⁻¹ V` to the germ at `y` of the image of `s`
over `V` under the isomorphism of `g`. The neutral element acts by the identity, and the action of
a product `g * h` of two elements that fix `y` is that of `h` followed by that of `g`, so that
the stabilizer of `y` acts on `F_y` on the left. For the trivial action, the trivial equivariant
structure acts by the identity on every stalk.

For an equivariant sheaf to be pulled back from the quotient, every stabilizer must act trivially
on its stalk. For a finite group acting on a Hausdorff space, this condition is also sufficient.
Pardon works with equivariant sheaves on spaces with finite group actions in Appendix A of
[Pardon2016].

## Main definitions and results

* `SymplecticGeometry.EquivariantStructure.stalkAction`: for `g` with `ρ g y = y`, the
  endomorphism of the stalk of `F` at `y` by which `g` acts, an isomorphism
  (`EquivariantStructure.isIso_stalkAction`), computed on germs by
  `EquivariantStructure.germ_stalkAction`.
* `SymplecticGeometry.EquivariantStructure.stalkAction_one` and
  `SymplecticGeometry.EquivariantStructure.stalkAction_mul`: it is an action of the stabilizer.
* `SymplecticGeometry.EquivariantStructure.trivial_stalkAction`: the trivial structure acts by the
  identity on stalks.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016]
-/

public section

open CategoryTheory TopologicalSpace Opposite TopCat

universe u v

namespace SymplecticGeometry

namespace EquivariantStructure

variable {G : Type*} [Monoid G] {Y : TopCat.{u}} {ρ : G →* (Y ≃ₜ Y)}
  {C : Type v} [Category.{u} C] [Limits.HasColimits.{u} C] {F : Y.Sheaf C}
  (e : EquivariantStructure ρ F)

/-- For an element `g` that fixes a point `y`, the endomorphism of the stalk of `F` at `y` by
which `g` acts: the isomorphism `F_y ≅ F_{ρ g y}` that the isomorphism `ρ(g)_* F ≅ F` of `g`
induces on stalks (`TopCat.Presheaf.stalkIsoOfPushforwardIso`), followed by the identification
of `F_{ρ g y}` with `F_y`. -/
noncomputable def stalkAction {g : G} {y : Y} (hg : ρ g y = y) :
    F.presheaf.stalk y ⟶ F.presheaf.stalk y :=
  (Presheaf.stalkIsoOfPushforwardIso (ρ g).isInducing (e.iso g) y).hom ≫
    eqToHom (congrArg F.presheaf.stalk (by simpa using hg))

theorem stalkAction_def {g : G} {y : Y} (hg : ρ g y = y) :
    e.stalkAction hg =
      (Presheaf.stalkIsoOfPushforwardIso (ρ g).isInducing (e.iso g) y).hom ≫
        eqToHom (congrArg F.presheaf.stalk (by simpa using hg)) :=
  (rfl)

instance isIso_stalkAction {g : G} {y : Y} (hg : ρ g y = y) : IsIso (e.stalkAction hg) := by
  rw [stalkAction_def]
  infer_instance

/-- On germs, `g` acts through its isomorphism `ρ(g)_* F ≅ F`: the germ at `y` of a section `s`
of `F` over `ρ(g)⁻¹ V` goes to the germ at `y` of the image of `s` over `V`. -/
@[reassoc (attr := simp)]
theorem germ_stalkAction {g : G} {y : Y} (hg : ρ g y = y) (V : Opens Y)
    (hy : y ∈ (Opens.map (actionHom ρ g)).obj V) :
    F.presheaf.germ ((Opens.map (actionHom ρ g)).obj V) y hy ≫ e.stalkAction hg =
      (e.iso g).hom.app (op V) ≫ F.presheaf.germ V y (by simpa [hg] using hy) := by
  rw [stalkAction_def]
  exact (Presheaf.germ_stalkIsoOfPushforwardIso_hom_assoc _ (e.iso g) V y _ _).trans
    (whisker_eq _ (Presheaf.germ_comp_eqToHom_stalk _ (by simpa using hg) _ _))

/-- If `g` fixes `y` and acts by the identity on the stalk at `y`, then the isomorphism of `g`
preserves germs at `y`: a section over `ρ(g)⁻¹ V` and its image over `V` have the same germ. -/
theorem iso_hom_app_germ_of_stalkAction_eq_id {g : G} {y : Y} (hg : ρ g y = y)
    (h : e.stalkAction hg = 𝟙 _) (V : Opens Y) (hy : y ∈ (Opens.map (actionHom ρ g)).obj V) :
    (e.iso g).hom.app (op V) ≫ F.presheaf.germ V y (by simpa [hg] using hy) =
      F.presheaf.germ ((Opens.map (actionHom ρ g)).obj V) y hy := by
  rw [← germ_stalkAction e hg V hy, h, Category.comp_id]

/-- The neutral element acts by the identity on every stalk. -/
@[simp]
theorem stalkAction_one {y : Y} (h : ρ 1 y = y) : e.stalkAction h = 𝟙 _ := by
  refine Presheaf.stalk_hom_ext_of_isInducing (f := actionHom ρ 1) (ρ 1).isInducing _
    fun V hV ↦ ?_
  rw [germ_stalkAction e h V hV, iso_one_hom_app, Category.comp_id]
  exact F.presheaf.germ_res' _ _ _

/-- The action of a product `g * h` of two elements that fix `y` is that of `h` followed by that
of `g`. -/
theorem stalkAction_mul {g h : G} {y : Y} (hg : ρ g y = y) (hh : ρ h y = y)
    (hgh : ρ (g * h) y = y) : e.stalkAction hgh = e.stalkAction hh ≫ e.stalkAction hg := by
  refine Presheaf.stalk_hom_ext_of_isInducing (f := actionHom ρ (g * h)) (ρ (g * h)).isInducing _
    fun V hV ↦ ?_
  have hy : y ∈ (Opens.map (actionHom ρ g)).obj V := by simpa [hh] using hV
  rw [germ_stalkAction e hgh V hV, iso_mul_hom_app, Category.assoc, Category.assoc,
    ← germ_stalkAction e hg V hy, ← germ_stalkAction_assoc e hh _ (by simpa [hh] using hy),
    ← Category.assoc]
  exact congrArg (· ≫ _) (F.presheaf.germ_res' _ _ _)

/-- For the trivial action, the trivial equivariant structure acts by the identity on every
stalk. -/
@[simp]
theorem trivial_stalkAction (hρ : ∀ g, ρ g = 1) {g : G} {y : Y} (hg : ρ g y = y) :
    (trivial ρ F hρ).stalkAction hg = 𝟙 _ := by
  refine Presheaf.stalk_hom_ext_of_isInducing (f := actionHom ρ g) (ρ g).isInducing _
    fun V hV ↦ ?_
  rw [germ_stalkAction _ hg V hV, trivial_iso_hom_app, Category.comp_id]
  exact F.presheaf.germ_res' _ _ _

end EquivariantStructure

end SymplecticGeometry

end
