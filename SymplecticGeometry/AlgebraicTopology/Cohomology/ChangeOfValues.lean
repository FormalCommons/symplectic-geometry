/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic

/-!
# Change of cochain values in singular cohomology and cup products

Tau Ceti's `TopCat.singularCohomologyValueMap` is the map on singular cohomology induced by a
morphism `g : M ⟶ M'` of cochain values, composition of cochains with `g`. This file computes it
on the class of a cocycle (`TopCat.singularCohomologyValueMap_homologyπ`), and shows that it
carries cup products along a pairing `μ` to cup products along a pairing `μ'` whenever the
morphisms of values intertwine them, `(g₁ ⊗ g₂) ≫ μ' = μ ≫ g`. The proof combines Tau Ceti's
`TopCat.singularCup_homologyMap_linearYonedaObjMap_left`,
`TopCat.singularCup_homologyMap_linearYonedaObjMap_right` and
`TopCat.homologyMap_linearYonedaObjMap_singularCup`.

## Main results

* `TopCat.singularCup_singularCohomologyValueMap`: the change of cochain values carries cup
  products to cup products.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Sections 3.1 and 3.2.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex

universe w v u

namespace TopCat

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] {M M' : C}

/-- The change of cochain values sends the class of a cocycle to the class of the cocycle composed
with the morphism of values (see `ChainComplex.iCycles_cyclesMap_linearYonedaObjMap_apply`). -/
theorem singularCohomologyValueMap_homologyπ (X : TopCat.{w}) (R : C) (k : Type*) [Ring k]
    [Linear k C] (g : M ⟶ M') (n : ℕ) (a : (X.singularCochainComplex R k M).cycles n) :
    X.singularCohomologyValueMap (R := R) k g n ((X.singularCochainComplex R k M).homologyπ n a) =
      (X.singularCochainComplex R k M').homologyπ n
        (cyclesMap (((toSSet.obj X).chainComplex R).linearYonedaObjMap k g) n a) :=
  ChainComplex.homologyMap_linearYonedaObjMap_homologyπ_apply (k := k) _ g n a

variable [MonoidalCategory C] [MonoidalPreadditive C] {R S T N N' P P' : C}

/-- **The change of cochain values carries cup products to cup products**: if `g₁ : M ⟶ M'`,
`g₂ : N ⟶ N'` and `g : P ⟶ P'` intertwine the pairings, `(g₁ ⊗ g₂) ≫ μ' = μ ≫ g`, then the cup
product along `μ'` of the images of `a` and `b` under `g₁` and `g₂` is the image under `g` of
their cup product along `μ`. -/
theorem singularCup_singularCohomologyValueMap (X : TopCat.{w}) (k : Type*) [CommRing k]
    [Linear k C] [MonoidalLinear k C] (u : T ⟶ R ⊗ S) {μ : M ⊗ N ⟶ P} {μ' : M' ⊗ N' ⟶ P'}
    {g₁ : M ⟶ M'} {g₂ : N ⟶ N'} {g : P ⟶ P'} (hμ : (g₁ ⊗ₘ g₂) ≫ μ' = μ ≫ g)
    (p q n : ℕ) (h : p + q = n) (a : X.singularCohomology R k M p)
    (b : X.singularCohomology S k N q) :
    X.singularCup k u μ' p q n h (X.singularCohomologyValueMap k g₁ p a)
        (X.singularCohomologyValueMap k g₂ q b) =
      X.singularCohomologyValueMap k g n (X.singularCup k u μ p q n h a b) := by
  rw [singularCup_homologyMap_linearYonedaObjMap_left,
    singularCup_homologyMap_linearYonedaObjMap_right,
    homologyMap_linearYonedaObjMap_singularCup, ← Category.assoc, ← tensorHom_def', hμ]

end TopCat

end
