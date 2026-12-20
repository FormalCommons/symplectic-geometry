/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Algebra.Homology.Embedding.Extend
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.VirtualComplex

/-!
# The transfer on invariant equivariant chains

For an action `L` of a monoid `G` on a coefficient object, the transfer
`circleChains.diagonalActionTransfer`, from the cone `circleChains.diagonalAction L P` of an
action `P` of `G` on a circle pair to the relative singular chains of the underlying topological
pair with Tau Ceti's diagonal action `TopPair.diagonalChainAction`, extended to the cochain
degrees `1 - •` and shifted by one, commutes with the actions of `G`. So it induces a map on the
limits, the complexes of `G`-invariants: from the invariant equivariant chains
`circleChains.invariantFunctor C L` to the invariant relative chains of `P ⋙ CirclePair.forget`,
extended and shifted as above. This file builds that map as a natural transformation in `P`,
`SymplecticGeometry.circleChains.invariantTransfer`.

Extension by zero along `ComplexShape.embeddingUpIntLE 1` preserves limits (the instance in
`SymplecticGeometry.Algebra.Homology.Embedding.Extend`), and so does the shift, an equivalence. So
the extended and shifted limit is the limit of the extended and shifted chains, by Mathlib's
`preservesLimitIso`, and the component of `invariantTransfer` at `P` is the map of limits
`lim.map (diagonalActionTransfer L P)` followed by the inverse of that isomorphism
(`circleChains.invariantTransfer_app`). Its naturality in `P` comes from the naturality of
`circleChains.diagonalActionTransfer` (`circleChains.diagonalActionTransfer_naturality`) and of
Mathlib's `preservesLimitNatIso`. Followed by the projection of the limit at a point `Y` of
`SingleObj G`, it is the projection followed by the transfer `circleChains.bifunctorTransfer` at
`(L.obj Y, P.obj Y)` (`circleChains.invariantTransfer_app_comp_map_π`).

In cochain degree `-j` it sends the invariant equivariant chains `C^{S¹}_{j-1}` to the invariant
chains `C_j`, as Pardon's comparison of equivariant and ordinary virtual cochains does.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 8.4.2.
-/

public section

noncomputable section

open CategoryTheory Limits

universe u

namespace SymplecticGeometry

namespace circleChains

variable {C : Type*} [Category* C] [HasCoproducts.{u} C] [Preadditive C] [HasZeroObject C]
  [HasBinaryBiproducts C] {G : Type*} [Monoid G]

/-- **Naturality of the transfer with twisted coefficients**: for an equivariant map `τ : P ⟶ Q`
of actions of `G` on circle pairs, the transfers `circleChains.diagonalActionTransfer` of `P` and
of `Q` commute with the map of cones and with the map of relative chains, extended and shifted,
that `τ` induces. -/
@[reassoc]
lemma diagonalActionTransfer_naturality (L : SingleObj G ⥤ C)
    {P Q : SingleObj G ⥤ CirclePair.{u}} (τ : P ⟶ Q) :
    (Functor.whiskerRight (NatTrans.prod' (𝟙 L) τ) (bifunctor C) :
        diagonalAction L P ⟶ diagonalAction L Q) ≫ diagonalActionTransfer L Q =
      diagonalActionTransfer L P ≫ Functor.whiskerRight
        (TopPair.diagonalChainActionMap L (Functor.whiskerRight τ CirclePair.forget))
        ((ComplexShape.embeddingUpIntLE 1).extendFunctor C ⋙
          shiftFunctor (CochainComplex C ℤ) (1 : ℤ)) := by
  ext Y : 2
  have := (bifunctorTransfer C).naturality
    ((𝟙 (L.obj Y), τ.app Y) : (L.obj Y, P.obj Y) ⟶ (L.obj Y, Q.obj Y))
  rw [Functor.comp_map, Functor.comp_map, Functor.prod_map, Functor.id_map,
    chainsFunctor_map_id_prod, ← Functor.whiskerRight_app τ CirclePair.forget Y,
    ← TopPair.diagonalChainActionMap_app] at this
  -- `rw [NatTrans.comp_app]` fails on the left side, whose first map is typed by
  -- `L.prod' P ⋙ bifunctor C` rather than by `diagonalAction L P`.
  refine (NatTrans.comp_app _ _ Y).trans ?_
  rw [bifunctorTransfer_app, bifunctorTransfer_app] at this
  rwa [NatTrans.comp_app, diagonalActionTransfer_app, diagonalActionTransfer_app,
    diagonalActionTriangleMor₃_def, diagonalActionTriangleMor₃_def, diagonalActionProjMap_def,
    diagonalActionProjMap_def]

variable (C) [HasLimitsOfShape (SingleObj G) C] (L : SingleObj G ⥤ C)

/-- **The transfer on invariant equivariant chains.** For an action `L` of a monoid `G` on a
coefficient object, the natural transformation, in an action `P` of `G` on a circle pair, from the
invariant equivariant chains `circleChains.invariantFunctor C L`, the limit of
`circleChains.diagonalAction L P`, to Tau Ceti's invariant relative chains of
`P ⋙ CirclePair.forget`, the limit of `TopPair.diagonalChainAction L (P ⋙ CirclePair.forget)`,
extended to the cochain degrees `1 - •` along `ComplexShape.embeddingUpIntLE 1` and shifted by
one. It is induced on limits by the transfer `circleChains.diagonalActionTransfer`, which commutes
with the actions of `G`. -/
-- The source and target of the first natural transformation are given, since they are those of
-- `circleChains.diagonalActionTransfer` only up to unfolding `circleChains.diagonalAction`.
def invariantTransfer :
    invariantFunctor C L ⟶ (Functor.whiskeringRight _ _ _).obj CirclePair.forget.{u} ⋙
      TopPair.diagonalChainActionFunctor L ⋙ lim ⋙
        (ComplexShape.embeddingUpIntLE 1).extendFunctor C ⋙
          shiftFunctor (CochainComplex C ℤ) (1 : ℤ) :=
  Functor.whiskerRight (G := Functor.prod' ((Functor.const _).obj L) (𝟭 _) ⋙
      prodFunctorToFunctorProd _ _ _ ⋙ (Functor.whiskeringRight _ _ _).obj (bifunctor C))
    (H := (Functor.whiskeringRight _ _ _).obj CirclePair.forget.{u} ⋙
      TopPair.diagonalChainActionFunctor L ⋙ (Functor.whiskeringRight _ _ _).obj
        ((ComplexShape.embeddingUpIntLE 1).extendFunctor C ⋙
          shiftFunctor (CochainComplex C ℤ) (1 : ℤ)))
    { app P := diagonalActionTransfer L P
      naturality _ _ τ := diagonalActionTransfer_naturality L τ } lim ≫
  Functor.whiskerLeft ((Functor.whiskeringRight _ _ _).obj CirclePair.forget.{u} ⋙
      TopPair.diagonalChainActionFunctor L)
    (preservesLimitNatIso ((ComplexShape.embeddingUpIntLE 1).extendFunctor C ⋙
      shiftFunctor (CochainComplex C ℤ) (1 : ℤ))).inv

variable {C}

/-- The component of the transfer on invariant equivariant chains at `P` is the map of limits
induced by `circleChains.diagonalActionTransfer`, followed by the inverse of the comparison
`preservesLimitIso` of the extended and shifted limit with the limit of the extended and shifted
chains. -/
lemma invariantTransfer_app (P : SingleObj G ⥤ CirclePair.{u}) :
    (invariantTransfer C L).app P = lim.map (diagonalActionTransfer L P) ≫
      (preservesLimitIso ((ComplexShape.embeddingUpIntLE 1).extendFunctor C ⋙
        shiftFunctor (CochainComplex C ℤ) (1 : ℤ)) _).inv :=
  (rfl)

/-- The transfer on invariant equivariant chains, followed by the extended and shifted projection
of the invariant chains at `Y`, is the projection of the invariant equivariant chains at `Y`
followed by the transfer `circleChains.bifunctorTransfer` at `(L.obj Y, P.obj Y)`. -/
@[reassoc]
lemma invariantTransfer_app_comp_map_π (P : SingleObj G ⥤ CirclePair.{u}) (Y : SingleObj G) :
    (invariantTransfer C L).app P ≫ ((ComplexShape.embeddingUpIntLE 1).extendFunctor C).map
        (limit.π (TopPair.diagonalChainAction L (P ⋙ CirclePair.forget)) Y)⟦(1 : ℤ)⟧' =
      limit.π (diagonalAction L P) Y ≫ (bifunctorTransfer C).app (L.obj Y, P.obj Y) :=
  -- A term rather than `rw`: the composites are typed by `invariantFunctor C L` and
  -- `diagonalAction L P`, which agree only after unfolding, so `rw` cannot rewrite in them.
  (Category.assoc _ _ _).trans <|
    (congrArg (lim.map _ ≫ ·) (preservesLimitIso_inv_π _ _ _)).trans <|
      (limMap_π _ _).trans (congrArg (limit.π _ Y ≫ ·) ((diagonalActionTransfer_app L P Y).trans
        (by rw [diagonalActionTriangleMor₃_def, diagonalActionProjMap_def]
            exact (bifunctorTransfer_app C _).symm)))

end circleChains

end SymplecticGeometry

end
