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

end TopPair

end
