/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

/-!
# Naturality of the chain homotopies of homotopies of pairs

A homotopy `H` between maps of topological pairs induces a chain homotopy
`TopPair.Homotopy.singularChainComplexMap` between the induced maps of relative singular chain
complexes. This file shows that these chain homotopies are natural: if two homotopies of maps of
pairs form a commutative square with maps of pairs `u` and `v`, on the ambient spaces, then their
chain homotopies commute with the relative chain maps of `u` and `v`
(`TopPair.Homotopy.singularChainComplexMap_hom_comm`).

The proof reduces to the absolute case, Tau Ceti's
`TopCat.Homotopy.singularChainComplexFunctorObjMap_hom_comm`, which it applies to the ambient
homotopies: the quotient maps from ambient to relative chains are epimorphisms, and the chain
homotopies of pairs and the relative chain maps are the absolute ones on the quotients
(`TopPair.Homotopy.singularChainComplexMap_hom`, `TopPair.singularChainComplexπ_pair_naturality`).

This is the naturality of the prism operator, in its relative form.

## References

* [S. Eilenberg, N. Steenrod, *Foundations of Algebraic Topology*][EilenbergSteenrod1952],
  Chapter VII
* [A. Hatcher, *Algebraic Topology*][Hatcher2002], §2.1
-/

public section

open CategoryTheory Limits MonoidalCategory

universe w v u

namespace TopCat.Homotopy

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  {X Y : TopCat.{w}} {f g : X ⟶ Y}

/-- The components of the singular chain homotopy of a homotopy `H` of continuous maps are those
of the chain homotopy of the simplicial homotopy `H.toSSet` between the singular simplicial
sets. -/
lemma singularChainComplexFunctorObjMap_hom (H : TopCat.Homotopy f g) (R : C) (p q : ℕ) :
    (H.singularChainComplexFunctorObjMap R).hom p q = (H.toSSet.chainComplexMap R).hom p q :=
  (rfl)

end TopCat.Homotopy

namespace TopPair.Homotopy

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  {P P' Q Q' : TopPair.{w}} {f g : P ⟶ P'} {f' g' : Q ⟶ Q'}

/-- The chain homotopies of homotopies `H` and `H'` of maps of pairs which form a commutative
square, on the ambient spaces, with maps of pairs `u : P ⟶ Q` and `v : P' ⟶ Q'`, that is,
`H' (u x, t) = v (H (x, t))`, commute with the relative singular chain maps of `u` and `v`. -/
@[reassoc]
lemma singularChainComplexMap_hom_comm (H : Homotopy f g) (H' : Homotopy f' g') {u : P ⟶ Q}
    {v : P' ⟶ Q'} (huv : Hom.fst u ▷ TopCat.I ≫ H'.fst.h = H.fst.h ≫ Hom.fst v) (R : C)
    (p q : ℕ) :
    (P.singularChainComplexMap u R).f p ≫ (H'.singularChainComplexMap R).hom p q =
      (H.singularChainComplexMap R).hom p q ≫ (P'.singularChainComplexMap v R).f q := by
  have : Epi ((P.singularChainComplexπ R).f p) :=
    inferInstanceAs (Epi (((TopPair.toSSetPair.obj P).chainComplexπ R).f p))
  -- The absolute square for the ambient homotopies, followed by the quotient onto `Q'`.
  have h := H.fst.singularChainComplexFunctorObjMap_hom_comm_assoc H'.fst huv R p q
    ((Q'.singularChainComplexπ R).f q)
  simp only [TauCeti.singularChainComplexFunctor_obj_map,
    TopCat.Homotopy.singularChainComplexFunctorObjMap_hom] at h
  -- The naturality squares of the quotient maps in degrees `p` and `q`. They are stated as terms:
  -- the ambient chain complex of a pair has two forms, `TopCat.toSSet.obj P.fst` and
  -- `(toSSetPair.obj P).right`, equal only by unfolding, so `rw` cannot split `(a ≫ b).f p`
  -- here, while `HomologicalComplex.comp_f` holds by definition.
  have hu : (SSet.chainComplexMap (TopCat.toSSet.map (Hom.fst u)) R).f p ≫
      (Q.singularChainComplexπ R).f p =
        (P.singularChainComplexπ R).f p ≫ (P.singularChainComplexMap u R).f p :=
    HomologicalComplex.congr_hom (singularChainComplexπ_pair_naturality u R) p
  have hv : (SSet.chainComplexMap (TopCat.toSSet.map (Hom.fst v)) R).f q ≫
      (Q'.singularChainComplexπ R).f q =
        (P'.singularChainComplexπ R).f q ≫ (P'.singularChainComplexMap v R).f q :=
    HomologicalComplex.congr_hom (singularChainComplexπ_pair_naturality v R) q
  refine (cancel_epi ((P.singularChainComplexπ R).f p)).1 ?_
  exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hu).trans
    (Category.assoc _ _ _))).symm.trans <|
    (congrArg (_ ≫ ·) (H'.singularChainComplexMap_hom R p q)).trans <|
    h.trans <| (congrArg (_ ≫ ·) hv).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (H.singularChainComplexMap_hom R p q).symm).trans (Category.assoc _ _ _)))

end TopPair.Homotopy

end
