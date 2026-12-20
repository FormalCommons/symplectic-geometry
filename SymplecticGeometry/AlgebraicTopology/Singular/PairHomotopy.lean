/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.PairMap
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
(`TopPair.Homotopy.singularChainComplexπFst_f_comp_singularChainComplexMap_hom`,
`TopPair.singularChainComplexπFst_f_pair_naturality`, the forms of Tau Ceti's
`TopPair.Homotopy.singularChainComplexMap_hom` and `TopPair.singularChainComplexπ_pair_naturality`
with the quotient maps written as `TopPair.singularChainComplexπFst`).

This is the naturality of the prism operator, in its relative form.

## References

* [S. Eilenberg, N. Steenrod, *Foundations of Algebraic Topology*][EilenbergSteenrod1952],
  Chapter VII
* [A. Hatcher, *Algebraic Topology*][Hatcher2002], §2.1
-/

public section

open CategoryTheory Limits MonoidalCategory

universe w v u

namespace TopPair.Homotopy

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  {P P' Q Q' : TopPair.{w}} {f g : P ⟶ P'} {f' g' : Q ⟶ Q'}

/-- The chain homotopy of a homotopy `H` of maps of pairs `P ⟶ P'` is, on the quotients, the chain
homotopy of the ambient homotopy `H.fst`: it commutes, in each pair of degrees `p` and `q`, with
the quotient maps from the chains of the ambient spaces to the relative chains.

This is Tau Ceti's `TopPair.Homotopy.singularChainComplexMap_hom`, with the quotient maps written
as `TopPair.singularChainComplexπFst`, so that it and its `reassoc` form rewrite composites with
chain maps into the chains of `P.fst`. -/
@[reassoc]
lemma singularChainComplexπFst_f_comp_singularChainComplexMap_hom (H : Homotopy f g) (R : C)
    (p q : ℕ) :
    (P.singularChainComplexπFst R).f p ≫ (H.singularChainComplexMap R).hom p q =
      (H.fst.toSSet.chainComplexMap R).hom p q ≫ (P'.singularChainComplexπFst R).f q :=
  -- The two statements differ only in how the sources of the quotient maps are written.
  H.singularChainComplexMap_hom R p q

/-- The chain homotopies of homotopies `H` and `H'` of maps of pairs which form a commutative
square, on the ambient spaces, with maps of pairs `u : P ⟶ Q` and `v : P' ⟶ Q'`, that is,
`H' (u x, t) = v (H (x, t))`, commute with the relative singular chain maps of `u` and `v`. -/
@[reassoc]
lemma singularChainComplexMap_hom_comm (H : Homotopy f g) (H' : Homotopy f' g') {u : P ⟶ Q}
    {v : P' ⟶ Q'} (huv : Hom.fst u ▷ TopCat.I ≫ H'.fst.h = H.fst.h ≫ Hom.fst v) (R : C)
    (p q : ℕ) :
    (P.singularChainComplexMap u R).f p ≫ (H'.singularChainComplexMap R).hom p q =
      (H.singularChainComplexMap R).hom p q ≫ (P'.singularChainComplexMap v R).f q := by
  have : Epi ((P.singularChainComplexπFst R).f p) :=
    inferInstanceAs (Epi (((TopPair.toSSetPair.obj P).chainComplexπ R).f p))
  rw [← cancel_epi ((P.singularChainComplexπFst R).f p),
    ← singularChainComplexπFst_f_pair_naturality_assoc,
    singularChainComplexπFst_f_comp_singularChainComplexMap_hom,
    singularChainComplexπFst_f_comp_singularChainComplexMap_hom_assoc,
    ← singularChainComplexπFst_f_pair_naturality]
  -- The absolute square for the ambient homotopies, followed by the quotient onto `Q'`.
  have h := H.fst.singularChainComplexFunctorObjMap_hom_comm_assoc H'.fst huv R p q
    ((Q'.singularChainComplexπFst R).f q)
  simp only [TauCeti.singularChainComplexFunctor_obj_map,
    TopCat.Homotopy.singularChainComplexFunctorObjMap] at h
  exact h

end TopPair.Homotopy

end
