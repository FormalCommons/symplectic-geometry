/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Sheaves.Stalks
public import TauCeti.Topology.Sheaves.Stalks

/-!
# Stalks of a pushforward along an inducing map

For a continuous map `f : X → Y` and a presheaf `F` on `X`, Mathlib's
`TopCat.Presheaf.stalkPushforward` is the comparison map `(f_* F)_{f x} → F_x`, and
`TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing` says that it is an
isomorphism when `f` is inducing: the preimages of the neighbourhoods of `f x` are then cofinal
among the neighbourhoods of `x`. This file names that isomorphism, for presheaves with values in
any category with colimits, and says what it does on germs.

## Main declarations

* `TopCat.Presheaf.stalkPushforwardIso`: for an inducing map `f`, the isomorphism
  `(f_* F)_{f x} ≅ F_x`.
* `TopCat.Presheaf.germ_stalkPushforwardIso_hom`, `TopCat.Presheaf.germ_stalkPushforwardIso_inv`:
  the isomorphism sends the germ at `f x` of a section of `f_* F` over `U` to the germ at `x` of
  the same section of `F` over `f⁻¹ U`, and back.
* `TopCat.Presheaf.stalkPushforwardIso_hom_naturality`: the isomorphism is natural in `F`.

This generalizes Tau Ceti's `TauCeti.Topology.pushforwardStalkIso`, which is the same
isomorphism, natural in the sheaf, for sheaves of abelian groups only; its definition is the same
`asIso` of Mathlib's comparison map. The naturality here is Tau Ceti's
`TopCat.Presheaf.stalkPushforward_naturality`.
-/

public section

universe v u

open CategoryTheory Topology TopologicalSpace

open scoped AlgebraicGeometry

namespace TopCat.Presheaf

variable {C : Type u} [Category.{v} C] [Limits.HasColimits.{v} C] {X Y : TopCat.{v}}

/-- For an inducing map `f : X ⟶ Y`, a presheaf `F` on `X` and a point `x` of `X`, the stalk of
the pushforward `f_* F` at `f x` is isomorphic to the stalk of `F` at `x`, by Mathlib's comparison
map `TopCat.Presheaf.stalkPushforward`.

This generalizes Tau Ceti's `TauCeti.Topology.pushforwardStalkIso` from sheaves of
abelian groups to presheaves with values in any category with colimits. -/
noncomputable def stalkPushforwardIso {f : X ⟶ Y} (hf : IsInducing f) (F : X.Presheaf C)
    (x : X) : (f _* F).stalk (f x) ≅ F.stalk x :=
  @asIso _ _ _ _ (F.stalkPushforward C f x)
    (stalkPushforward.stalkPushforward_iso_of_isInducing C hf F x)

/-- The forward map of `stalkPushforwardIso` is Mathlib's comparison map
`TopCat.Presheaf.stalkPushforward`. -/
theorem stalkPushforwardIso_hom {f : X ⟶ Y} (hf : IsInducing f) (F : X.Presheaf C) (x : X) :
    (stalkPushforwardIso hf F x).hom = F.stalkPushforward C f x :=
  (rfl)

/-- `stalkPushforwardIso` sends the germ at `f x` of a section of `f_* F` over an open set `U`
of `Y` to the germ at `x` of the same section of `F` over `f⁻¹ U`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem germ_stalkPushforwardIso_hom {f : X ⟶ Y} (hf : IsInducing f) (F : X.Presheaf C)
    (U : Opens Y) (x : X) (hx : f x ∈ U) :
    (f _* F).germ U (f x) hx ≫ (stalkPushforwardIso hf F x).hom =
      F.germ ((Opens.map f).obj U) x hx := by
  rw [stalkPushforwardIso_hom, stalkPushforward_germ]

/-- The inverse of `stalkPushforwardIso` sends the germ at `x` of a section of `F` over `f⁻¹ U`
to the germ at `f x` of the same section of `f_* F` over `U`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem germ_stalkPushforwardIso_inv {f : X ⟶ Y} (hf : IsInducing f) (F : X.Presheaf C)
    (U : Opens Y) (x : X) (hx : f x ∈ U) :
    F.germ ((Opens.map f).obj U) x hx ≫ (stalkPushforwardIso hf F x).inv =
      (f _* F).germ U (f x) hx := by
  rw [Iso.comp_inv_eq, germ_stalkPushforwardIso_hom]

/-- `stalkPushforwardIso` is natural in the presheaf: for a morphism `α : F ⟶ G` of presheaves on
`X`, it intertwines the map on stalks at `f x` induced by `f_* α` with the map on stalks at `x`
induced by `α`. -/
@[reassoc]
theorem stalkPushforwardIso_hom_naturality {f : X ⟶ Y} (hf : IsInducing f) {F G : X.Presheaf C}
    (α : F ⟶ G) (x : X) :
    (stalkFunctor C (f x)).map ((pushforward C f).map α) ≫ (stalkPushforwardIso hf G x).hom =
      (stalkPushforwardIso hf F x).hom ≫ (stalkFunctor C x).map α := by
  rw [stalkPushforwardIso_hom, stalkPushforwardIso_hom, stalkPushforward_naturality]

end TopCat.Presheaf

end
