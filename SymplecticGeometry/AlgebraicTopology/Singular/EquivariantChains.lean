/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.EquivariantChains

/-!
# The equivariant chain maps of the diagonal action as whiskerings

Tau Ceti's `TopPair.diagonalChainAction L P` is the relative singular chain bifunctor evaluated on
the pairing `L.prod' P` of an action on coefficients and an action on a pair, and the chain map
`TopPair.diagonalChainActionMap L τ` of an equivariant map of pairs `τ` is built as the whiskering
of `NatTrans.prod' (𝟙 L) τ` by that bifunctor. Tau Ceti does not expose that body, and gives only
its components (`TopPair.diagonalChainActionMap_app`). This file states the whiskering
(`TopPair.diagonalChainActionMap_eq_whiskerRight`), so that a natural transformation out of the
bifunctor, whiskered by the pairings `L.prod' P`, commutes with these chain maps by its own
naturality.

It also gives the action on homology: read in `Hₙ(P; L)`, an element `g` acts by the change of
coefficients along its action on `L`, followed by the map that its action on the pair induces
(`TopPair.homologyMap_diagonalChainAction_map_eq`), Tau Ceti's
`TopPair.diagonalChainAction_map_comp_eqToHom` taken to homology.
-/

public section

open CategoryTheory

universe w

namespace TopPair

variable {C : Type*} [Category* C] [Limits.HasCoproducts.{w} C] [Preadditive C] {G : Type*}
  [Monoid G] (L : SingleObj G ⥤ C) {P P' : SingleObj G ⥤ TopPair.{w}}

/-- The chain map of the diagonal actions induced by an equivariant map of pairs `τ` is the
whiskering of the map of pairings `NatTrans.prod' (𝟙 L) τ` by the relative singular chain
bifunctor. -/
lemma diagonalChainActionMap_eq_whiskerRight (τ : P ⟶ P') :
    diagonalChainActionMap L τ = (Functor.whiskerRight (NatTrans.prod' (𝟙 L) τ)
      (Functor.uncurry.obj (singularChainComplexFunctor C)) :
        diagonalChainAction L P ⟶ diagonalChainAction L P') := by
  ext Y : 2
  -- The component on the right is `(F.map (𝟙 (L.obj Y))).app _ ≫ (F.obj (L.obj Y)).map (τ.app Y)`
  -- for the bifunctor `F`, by `Functor.uncurry`. A term rather than `rw`, which cannot rewrite in
  -- it: its objects are typed by `diagonalChainAction` and by the bifunctor.
  exact (diagonalChainActionMap_app L τ Y).trans <| (Category.id_comp _).symm.trans <|
    congrArg (· ≫ _) (congrArg (NatTrans.app · _) ((singularChainComplexFunctor C).map_id _)).symm

variable [CategoryWithHomology C] (P : SingleObj G ⥤ TopPair.{w})

/-- **The diagonal action on homology**: read in the relative singular homology `Hₙ(P; L)`, through
the identification `TopPair.diagonalChainAction_obj_eq` of the value of the action with the
relative chain complex, an element `g` acts by the change of coefficients along its action on `L`,
followed by the map induced by its action on the pair. -/
@[reassoc]
lemma homologyMap_diagonalChainAction_map_eq (g : G) (n : ℕ) :
    HomologicalComplex.homologyMap
        (eqToHom (diagonalChainAction_obj_eq L (P := P) (SingleObj.star G)).symm ≫
          (diagonalChainAction L P).map (X := SingleObj.star G) (Y := SingleObj.star G) g ≫
          eqToHom (diagonalChainAction_obj_eq L (P := P) (SingleObj.star G))) n =
      (P.obj (SingleObj.star G)).singularHomologyCoefficientMap
          (L.map (X := SingleObj.star G) (Y := SingleObj.star G) g) n ≫
        TopPair.singularHomologyMap (P.map (X := SingleObj.star G) (Y := SingleObj.star G) g)
          (L.obj (SingleObj.star G)) n := by
  rw [diagonalChainAction_map_comp_eqToHom, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, HomologicalComplex.homologyMap_comp, singularHomologyCoefficientMap_def]

end TopPair

end
