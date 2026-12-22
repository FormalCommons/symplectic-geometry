/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.Kunneth.RelativePair
public import SymplecticGeometry.Topology.Category.TopPair
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.System
public import TauCeti.Topology.Homeomorph.Action
import SymplecticGeometry.AlgebraicTopology.Singular.Kunneth.Assoc

/-!
# The cross product of local homology at points, with a multiplication of the coefficients

Let `R` be a coefficient object of a monoidal abelian category with a multiplication
`μ : R ⊗ R ⟶ R`. For points `x` of a space `X` and `y` of a space `Y`, this file defines the
cross product of local homology

`Hₚ(X, X ∖ {x}; R) ⊗ H_q(Y, Y ∖ {y}; R) ⟶ Hₙ(X × Y, X × Y ∖ {(x, y)}; R)`, for `p + q = n`

(`SymplecticGeometry.localHomologyMulCrossAt`): the cross product of the pairs `(X, X ∖ {x})`
and `(Y, Y ∖ {y})` (`TopCat.singularHomologyCrossRelPair`), followed by the map of pairs given by
the identity of `X × Y` (`TopPair.prodComplSingletonIso`) and by the map of coefficients that `μ`
induces. The degrees are free, tied by an equation, so that statements such as associativity need
no casts of degrees.

When `μ` is associative, so is this cross product
(`SymplecticGeometry.localHomologyMulCrossAt_assoc`): the map of local homology induced by the
homeomorphism `(X × Y) × Z ≃ₜ X × (Y × Z)` sends `(a × b) × c` to `a × (b × c)`. This is
`TopCat.singularHomologyCrossRelPair_compl_singleton_mul_assoc`, read in local homology.

The integral cross product `SymplecticGeometry.localHomologyCrossAt` (coefficients `ULift ℤ`,
multiplied by `ModuleCat.uliftTensorSelfIso`) and the `k`-linear cross product
`SymplecticGeometry.localHomologyLinearCross` (coefficients the unit `k`, multiplied by the left
unitor) are instances of it, and their associativity laws are derived from the one here.

## Main definitions

* `SymplecticGeometry.localHomologyMulCrossAt`: the cross product of local homology at points,
  followed by a multiplication of the coefficients.

## Main results

* `SymplecticGeometry.localHomologyMulCrossAt_assoc`: its associativity, for an associative
  multiplication.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.B, the cross product and
  its associativity.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Limits

universe w v u

namespace SymplecticGeometry

open TauCeti

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [HasCoproducts.{w} C]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight T)]
  [∀ T : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft T)]
  [∀ T : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight T)]
  {R : C} (μ : R ⊗ R ⟶ R)

section Cross

variable {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]

/-- **The cross product of local homology at points, followed by a multiplication `μ` of the
coefficients**, `Hₚ(X, X ∖ {x}; R) ⊗ H_q(Y, Y ∖ {y}; R) ⟶ Hₙ(X × Y, X × Y ∖ {(x, y)}; R)` for
`p + q = n`: the cross product of the pairs `(X, X ∖ {x})` and `(Y, Y ∖ {y})`, then the map of
pairs given by the identity of `X × Y`, then the map of coefficients induced by `μ`. -/
def localHomologyMulCrossAt (x : X) (y : Y) (p q n : ℕ) (h : p + q = n) :
    localHomology R ({x} : Set X) p ⊗ localHomology R ({y} : Set Y) q ⟶
      localHomology R ({(x, y)} : Set (X × Y)) n :=
  TopCat.singularHomologyCrossRelPair (TopCat.of X) (TopCat.of Y) {x}ᶜ {y}ᶜ R R p q n h ≫
    TopPair.singularHomologyMap (TopPair.prodComplSingletonIso x y).hom (R ⊗ R) n ≫
    TopPair.singularHomologyCoefficientMap μ _ n

theorem localHomologyMulCrossAt_def (x : X) (y : Y) (p q n : ℕ) (h : p + q = n) :
    localHomologyMulCrossAt μ x y p q n h =
      TopCat.singularHomologyCrossRelPair (TopCat.of X) (TopCat.of Y) {x}ᶜ {y}ᶜ R R p q n h ≫
        TopPair.singularHomologyMap (TopPair.prodComplSingletonIso x y).hom (R ⊗ R) n ≫
        TopPair.singularHomologyCoefficientMap μ _ n :=
  (rfl)

/-- The cross product in degree `n`, for `p + q = n`, is the one in degree `p + q` followed by the
change of degree. -/
theorem localHomologyMulCrossAt_eq_comp_eqToHom (x : X) (y : Y) (p q n : ℕ) (h : p + q = n) :
    localHomologyMulCrossAt μ x y p q n h =
      localHomologyMulCrossAt μ x y p q (p + q) rfl ≫
        eqToHom (congrArg (localHomology R ({(x, y)} : Set (X × Y))) h) := by
  subst h
  rw [eqToHom_refl, Category.comp_id]

end Cross

section Assoc

variable {X Y Z : Type w} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- **Associativity of the cross product of local homology at points.** For an associative
multiplication `μ` of the coefficients, the map of local homology induced by the homeomorphism
`(X × Y) × Z ≃ₜ X × (Y × Z)` sends `(a × b) × c` to `a × (b × c)`, for
`a ∈ Hₚ(X, X ∖ {x}; R)`, `b ∈ H_q(Y, Y ∖ {y}; R)` and `c ∈ H_r(Z, Z ∖ {z}; R)`. The factors keep
their order, so no sign enters. -/
@[reassoc]
theorem localHomologyMulCrossAt_assoc (hμ : (μ ▷ R) ≫ μ = (α_ R R R).hom ≫ (R ◁ μ) ≫ μ)
    (x : X) (y : Y) (z : Z) (p q r pq qr n : ℕ) (hpq : p + q = pq) (hqr : q + r = qr)
    (hn : pq + r = n) (hn' : p + qr = n) :
    (localHomologyMulCrossAt μ x y p q pq hpq ▷ localHomology R ({z} : Set Z) r) ≫
      localHomologyMulCrossAt μ (x, y) z pq r n hn ≫
        localHomologyMap R (Homeomorph.prodAssoc X Y Z).toContinuousMap
          (Homeomorph.preimage_singleton_subset_of_apply_eq (y := (x, y, z)) rfl) n =
      (α_ _ _ _).hom ≫ (localHomology R ({x} : Set X) p ◁
          localHomologyMulCrossAt μ y z q r qr hqr) ≫
        localHomologyMulCrossAt μ x (y, z) p qr n hn' := by
  simp only [localHomologyMulCrossAt_def, localHomologyMap_def, Category.assoc]
  exact TopCat.singularHomologyCrossRelPair_compl_singleton_mul_assoc x y z p q r pq qr n
    hpq hqr hn hn' μ hμ

end Assoc

end SymplecticGeometry

end
