/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.Equivariant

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

Asking every stabilizer to fix each stalk pointwise is the condition under which an equivariant
sheaf on a space with an action of a finite group is pulled back from the quotient; Pardon works
with equivariant sheaves on such spaces in Appendix A of [Pardon2016].

## Main definitions and results

* `SymplecticGeometry.isInducing_actionHom`: the morphism `actionHom ρ g` is inducing.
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

/-- The homeomorphism `ρ g`, as a morphism of topological spaces, is inducing. -/
theorem isInducing_actionHom {G : Type*} [Monoid G] {Y : TopCat.{u}} (ρ : G →* (Y ≃ₜ Y))
    (g : G) : Topology.IsInducing (actionHom ρ g) :=
  (ρ g).isInducing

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
  (Presheaf.stalkIsoOfPushforwardIso (isInducing_actionHom ρ g) (e.iso g) y).hom ≫
    eqToHom (congrArg F.presheaf.stalk (show actionHom ρ g y = y from hg))

theorem stalkAction_def {g : G} {y : Y} (hg : ρ g y = y) :
    e.stalkAction hg =
      (Presheaf.stalkIsoOfPushforwardIso (isInducing_actionHom ρ g) (e.iso g) y).hom ≫
        eqToHom (congrArg F.presheaf.stalk (show actionHom ρ g y = y from hg)) :=
  (rfl)

instance isIso_stalkAction {g : G} {y : Y} (hg : ρ g y = y) : IsIso (e.stalkAction hg) := by
  rw [stalkAction_def]
  infer_instance

/-- On germs, `g` acts through its isomorphism `ρ(g)_* F ≅ F`: the germ at `y` of a section `s`
of `F` over `ρ(g)⁻¹ V` goes to the germ at `y` of the image of `s` over `V`. -/
@[reassoc]
theorem germ_stalkAction {g : G} {y : Y} (hg : ρ g y = y) (V : Opens Y) (hy : y ∈ V) :
    F.presheaf.germ ((Opens.map (actionHom ρ g)).obj V) y (by change ρ g y ∈ V; rwa [hg]) ≫
        e.stalkAction hg =
      (e.iso g).hom.app (op V) ≫ F.presheaf.germ V y hy := by
  rw [stalkAction_def]
  -- `exact`: the point `actionHom ρ g y` is `ρ g y` only by unfolding `actionHom`
  exact (Presheaf.germ_stalkIsoOfPushforwardIso_hom_assoc _ (e.iso g) V y _ _).trans
    (whisker_eq _ (Presheaf.germ_comp_eqToHom_stalk _ (show actionHom ρ g y = y from hg) _ _))

/-- The neutral element acts by the identity on every stalk. -/
@[simp]
theorem stalkAction_one {y : Y} (h : ρ 1 y = y) : e.stalkAction h = 𝟙 _ := by
  refine Presheaf.stalk_hom_ext_of_isInducing (isInducing_actionHom ρ 1) _
    fun V hV ↦ ?_
  have hy : y ∈ V := by rw [← h]; exact hV
  rw [germ_stalkAction e h V hy, iso_one_hom_app, Category.comp_id]
  exact F.presheaf.germ_res' _ _ _

/-- The action of a product `g * h` of two elements that fix `y` is that of `h` followed by that
of `g`. -/
theorem stalkAction_mul {g h : G} {y : Y} (hg : ρ g y = y) (hh : ρ h y = y)
    (hgh : ρ (g * h) y = y) : e.stalkAction hgh = e.stalkAction hh ≫ e.stalkAction hg := by
  refine Presheaf.stalk_hom_ext_of_isInducing (isInducing_actionHom ρ (g * h)) _
    fun V hV ↦ ?_
  have hy : y ∈ V := by rw [← hgh]; exact hV
  have hy' : y ∈ (Opens.map (actionHom ρ g)).obj V := by change ρ g y ∈ V; rwa [hg]
  rw [germ_stalkAction e hgh V hy, iso_mul_hom_app, Category.assoc, Category.assoc,
    ← germ_stalkAction e hg V hy, ← germ_stalkAction_assoc e hh _ hy', ← Category.assoc]
  exact congrArg (· ≫ _) (F.presheaf.germ_res' _ _ _)

/-- For the trivial action, the trivial equivariant structure acts by the identity on every
stalk. -/
@[simp]
theorem trivial_stalkAction (hρ : ∀ g, ρ g = 1) {g : G} {y : Y} (hg : ρ g y = y) :
    (trivial ρ F hρ).stalkAction hg = 𝟙 _ := by
  refine Presheaf.stalk_hom_ext_of_isInducing (isInducing_actionHom ρ g) _
    fun V hV ↦ ?_
  have hy : y ∈ V := by rw [← hg]; exact hV
  rw [germ_stalkAction _ hg V hy, trivial_iso_hom_app, Category.comp_id]
  exact F.presheaf.germ_res' _ _ _

end EquivariantStructure

end SymplecticGeometry

end
