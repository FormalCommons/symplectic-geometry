/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic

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
  sends a chain to itself.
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

end
