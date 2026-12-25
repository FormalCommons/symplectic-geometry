/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.CategoryTheory.Sites.Whiskering
public import TauCeti.CategoryTheory.Sites.LocallyConstant.Basic

/-!
# Twisting a locally constant sheaf by an invertible object isomorphic to the unit

Let `A` be a closed monoidal category and `L` an object of `A` isomorphic to the unit `𝟙_ A`,
such as a free module of rank one over a commutative ring. Composing a sheaf `F` with values in
`A` with the internal hom functor `ihom L` gives a sheaf isomorphic to `F`: the isomorphism
`ihom (𝟙_ A) ≅ ihom L` that `L ≅ 𝟙_ A` induces (`MonoidalClosed.internalHom.mapIso`), followed
by `CategoryTheory.Sheaf.sheafComposeIhomUnitIso`. So the twisted sheaf is locally constant with
values in a property `P` whenever `F` is (Tau Ceti's
`CategoryTheory.Sheaf.IsLocallyConstantIn.of_iso`).

## Main results

* `CategoryTheory.Sheaf.IsLocallyConstantIn.sheafCompose_ihom`: for `L ≅ 𝟙_ A`, composing a
  locally constant sheaf with `ihom L` keeps it locally constant, with values in the same
  property.
-/

public section

open CategoryTheory MonoidalCategory

namespace CategoryTheory.Sheaf

variable {C : Type*} [Category C] {J : GrothendieckTopology C} {A : Type*} [Category A]
  [MonoidalCategory A] [MonoidalClosed A] [HasWeakSheafify J A] {P : ObjectProperty A}

/-- If `L` is isomorphic to the unit of the closed monoidal category `A` and `F` is locally
constant with values in `P`, then so is the sheaf `Hom(L, F)`, the composite of `F` with the
internal hom functor `ihom L`. -/
theorem IsLocallyConstantIn.sheafCompose_ihom {L : A} (e : L ≅ 𝟙_ A)
    [J.HasSheafCompose (ihom L)] [J.HasSheafCompose (ihom (𝟙_ A))] {F : Sheaf J A}
    (hF : F.IsLocallyConstantIn J P) :
    ((sheafCompose J (ihom L)).obj F).IsLocallyConstantIn J P :=
  hF.of_iso ((sheafComposeIhomUnitIso F).symm ≪≫
    (sheafComposeMapIso J (MonoidalClosed.internalHom.mapIso e.op)).app F)

end CategoryTheory.Sheaf

end
