/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
public import TauCeti.AlgebraicTopology.Singular.Relative

/-!
# Singular chains as the chain complex of the singular simplicial set

Tau Ceti's singular chain complex `TauCeti.singularChains R` of a space `X` is, by definition,
the chain complex `SSet.chainComplex` of the singular simplicial set of `X` with coefficients in
`ModuleCat.of R R`. Several constructions state their targets in the second form, and the two
agree only after unfolding `singularChainComplexFunctor`, so a composite that passes from one
form to the other is joined by `eqToHom` of their equality. This file gives that equality and
says how the resulting `eqToHom` acts on chains:

* `TauCeti.singularChains_obj`: `(singularChains R).obj X` is
  `(TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R)`;
* `TauCeti.eqToHom_singularChains_obj_X_apply`: in each degree, the `eqToHom` of that equality
  sends a chain to itself;
* `TopPair.singularChainComplexπ_f_singularChains_map_f_apply`: on each chain, the quotient map
  onto the relative singular chains is natural in maps of pairs, with the ambient chains in the
  form `singularChains R` (Tau Ceti's `TopPair.singularChainComplexπ_pair_naturality` states the
  square of chain maps with the ambient chains in the form `SSet.chainComplex`);
* `TopPair.inv_singularChainComplexπ_comp_chainComplexMap` and its form on chains
  `TopPair.inv_singularChainComplexπ_f_singularChainComplexMap_f_apply`: where the quotient maps
  are isomorphisms, as for pairs with empty subspace, their inverses are natural in maps of pairs.
-/

public section

open CategoryTheory

universe u

namespace TauCeti

variable (R : Type u) [Ring R]

/-- The singular chain complex `singularChains R` of a space `X` is the chain complex of its
singular simplicial set, with coefficients in `R`. The two agree only after unfolding
`singularChainComplexFunctor`, so a composite that passes from one form to the other goes
through `eqToHom` of this equality. -/
theorem singularChains_obj (X : TopCat.{u}) :
    (singularChains R).obj X = (TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R) :=
  (rfl)

variable {R} in
/-- In degree `n`, the `eqToHom` of `singularChains_obj`, from the chains of the singular
simplicial set of `X` to `singularChains R`, sends each chain to itself. -/
-- Stated in the type of `x`, the chains of the singular simplicial set: the left side lies in
-- the chains of `singularChains R`, which agree with them only after unfolding, and `simp` needs
-- the two to agree reducibly to close the goal.
@[simp]
theorem eqToHom_singularChains_obj_X_apply (X : TopCat.{u}) (n : ℕ)
    (x : ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R)).X n) :
    Eq (α := ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R)).X n)
      (ModuleCat.Hom.hom (eqToHom (congrArg (·.X n) (singularChains_obj R X).symm) :
        ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R)).X n ⟶
          ((singularChains R).obj X).X n) x) x :=
  rfl

end TauCeti

namespace TopPair

open TauCeti

variable (R : Type u) [Ring R]

variable {R} in
/-- **Naturality of the quotient onto relative chains, on chains.** For a map of pairs
`f : P ⟶ Q` and a singular `j`-chain `x` of `P.fst`, the relative chain of `Q` of the
pushforward of `x` along the ambient map of `f` is the image under the map of relative chains of
`f` of the relative chain of `x`.

This is Tau Ceti's `TopPair.singularRelπ_naturality`, a square of chain maps that also writes the
ambient chains as `singularChains R`, taken in degree `j` and applied to `x`. -/
theorem singularChainComplexπ_f_singularChains_map_f_apply {P Q : TopPair.{u}} (f : P ⟶ Q)
    {j : ℕ} (x : ((singularChains R).obj P.fst).X j) :
    ((Q.singularChainComplexπ (ModuleCat.of R R)).f j).hom
        ((((singularChains R).map (Hom.fst f)).f j).hom x) =
      ((singularChainComplexMap f (ModuleCat.of R R)).f j).hom
        (((P.singularChainComplexπ (ModuleCat.of R R)).f j).hom x) :=
  ConcreteCategory.congr_hom
    (HomologicalComplex.congr_hom (singularChainComplexπ_pair_naturality f (ModuleCat.of R R)) j) x

/-- **Naturality of the inverse of the quotient onto relative chains.** For a map of pairs
`f : P ⟶ Q` whose quotient maps onto the relative chains are isomorphisms, the inverse of the
quotient map of `P`, followed by the map of ambient chains of `f`, is the map of relative chains
of `f` followed by the inverse of the quotient map of `Q`. -/
theorem inv_singularChainComplexπ_comp_chainComplexMap {C : Type*} [Category C]
    [Limits.HasCoproducts.{u} C] [Preadditive C] {P Q : TopPair.{u}} (f : P ⟶ Q) (M : C)
    [IsIso (P.singularChainComplexπ M)] [IsIso (Q.singularChainComplexπ M)] :
    inv (P.singularChainComplexπ M) ≫ SSet.chainComplexMap (toSSetPair.map f).right M =
      singularChainComplexMap f M ≫ inv (Q.singularChainComplexπ M) := by
  rw [IsIso.eq_comp_inv, Category.assoc, IsIso.inv_comp_eq]
  exact ((SSetPair.chainComplexFunctorπ C).app M).naturality (toSSetPair.map f)

variable {R} in
/-- **Naturality of the inverse of the quotient onto relative chains, on chains.** For a map of
pairs `f : P ⟶ Q` whose quotient maps onto the relative chains are isomorphisms and a relative
`j`-chain `y` of `P`, the inverse of the quotient map of `Q` sends the image of `y` under the map
of relative chains of `f` to the pushforward along the ambient map of `f` of the inverse image of
`y`. -/
theorem inv_singularChainComplexπ_f_singularChainComplexMap_f_apply {P Q : TopPair.{u}}
    (f : P ⟶ Q) [IsIso (P.singularChainComplexπ (ModuleCat.of R R))]
    [IsIso (Q.singularChainComplexπ (ModuleCat.of R R))] {j : ℕ}
    (y : (P.singularChainComplex (ModuleCat.of R R)).X j) :
    ((inv (Q.singularChainComplexπ (ModuleCat.of R R))).f j).hom
        (((singularChainComplexMap f (ModuleCat.of R R)).f j).hom y) =
      (((singularChains R).map (Hom.fst f)).f j).hom
        (((inv (P.singularChainComplexπ (ModuleCat.of R R))).f j).hom y) :=
  ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
    (inv_singularChainComplexπ_comp_chainComplexMap f (ModuleCat.of R R)).symm j) y

end TopPair

end
