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
  sends a chain to itself;
* `TauCeti.eqToHom_singularChains_obj_X_ιChainComplex_apply`: it sends the chain of a singular
  simplex in the singular simplicial set to `TauCeti.simplexChain`.
-/

public section

open CategoryTheory Simplicial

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

variable {R} in
/-- In degree `n`, the `eqToHom` of `singularChains_obj` sends the chain of a singular simplex
`σ` with coefficient `r` in the singular simplicial set to the chain `simplexChain σ r` of
`singularChains R`. -/
-- `simp` does not rewrite with this lemma, so it is not `@[simp]`; use it with `rw`.
theorem eqToHom_singularChains_obj_X_ιChainComplex_apply {X : TopCat.{u}} {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) (r : R) :
    ModuleCat.Hom.hom (eqToHom (congrArg (·.X n) (singularChains_obj R X).symm) :
        ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R)).X n ⟶
          ((singularChains R).obj X).X n)
        (((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of R R) σ).hom r) =
      simplexChain σ r :=
  rfl

end TauCeti

end
