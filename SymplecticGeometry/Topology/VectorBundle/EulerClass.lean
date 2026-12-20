/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.VectorBundle.EulerClass
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero

/-!
# Euler classes of cocycles, and values of degree-zero Euler classes

`TauCeti.eulerClass_homologyπ` computes the Euler class of the class of a relative cocycle `u` of
the Thom pair `(E, E₀)` of a real vector bundle over `B`: it is the class of the cocycle of `B`
obtained by restricting `u` to the total space and pulling it back along the zero section. This
unfolds `TauCeti.eulerClass_def` at the level of cocycles.

For a class `u` of `H⁰(E, E₀; K)` of the Thom pair of a real vector bundle `E` over `B`, with
coefficients in a commutative ring `K`, the Euler class `TauCeti.eulerClass … 0 u` lies in
`H⁰(B; K)`, and so is determined by its values at the points of `B`.
`TauCeti.singularCohomologyZeroEval_eulerClass` computes the value at `b`: it is the value at the
zero vector of the image in `H⁰(E_b; K)` of the restriction of `u` to the fibre pair
`(E_b, E_b ∖ {0})`. It holds in every rank and needs no orientation.

The statement and proof adapt a step of the proof of Tau Ceti's
`TauCeti.span_singularCohomologyMap_fiberThomPairMap_eq_top_iff`
(`TauCeti/Topology/VectorBundle/Thom/RankZero.lean`), where it is proved inline for a bundle of
rank zero.

## Main results

* `TauCeti.eulerClass_homologyπ`: the Euler class of the class of a cocycle is the class of its
  pull-back along the zero section.
* `TauCeti.singularCohomologyZeroEval_eulerClass`: the value of a degree-zero Euler class at a
  point is the value at the zero vector of the restriction to the fibre over it.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §9 (the Euler class).
-/

public section

open Bundle CategoryTheory Limits MonoidalCategory HomologicalComplex

universe w v u

namespace TauCeti

/-- **The Euler class of a cocycle.** For a cocycle `u` of degree `n` of the Thom pair `(E, E₀)`
of a real vector bundle over `B`, the Euler class of its class is the class of the cocycle of `B`
obtained from `u` by restriction to the total space `E` followed by pull-back along the zero
section. -/
theorem eulerClass_homologyπ {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
    {R : C} {k : Type*} [Ring k] [Linear k C] {M : C} {B : Type w} [TopologicalSpace B]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type w}
    [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
    [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E] (n : ℕ)
    (u : ((thomPair F E).singularCochainComplex R k M).cycles n) :
    eulerClass R k M F E n (((thomPair F E).singularCochainComplex R k M).homologyπ n u) =
      ((TopCat.of B).singularCochainComplex R k M).homologyπ n
        (cyclesMap (((thomPair F E).singularCochainComplexShortComplex R k M).f ≫
          TopCat.singularCochainComplexMap (zeroSectionHom F E)) n u) := by
  rw [eulerClass_def, ← ConcreteCategory.comp_apply, ← homologyMap_comp]
  exact ConcreteCategory.congr_hom (homologyπ_naturality _ n) u

/-- **The value of a degree-zero Euler class at a point** `b` of the base is the value at the
zero vector of the restriction of the class to the fibre pair `(E_b, E_b ∖ {0})`, read in
`H⁰(E_b; K)`. -/
theorem singularCohomologyZeroEval_eulerClass {B : Type w} [TopologicalSpace B] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type w} [TopologicalSpace (TotalSpace F E)]
    [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle F E] [VectorBundle ℝ F E] {K : Type w} [CommRing K]
    (u : (thomPair F E).singularCohomology (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) 0)
    (b : B) :
    singularCohomologyZeroEval b
        (eulerClass (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) F E 0 u) =
      singularCohomologyZeroEval
        (X := (TopPair.ofSubset (X := TopCat.of (E b)) ({0}ᶜ : Set (E b))).fst) (0 : E b)
        ((TopPair.ofSubset (X := TopCat.of (E b)) ({0}ᶜ : Set (E b))).singularCohomologyπ _ K _ 0
          (TopPair.singularCohomologyMap (fiberThomPairMap F E b) 0 u)) := by
  rw [eulerClass_def, ConcreteCategory.comp_apply, singularCohomologyZeroEval_naturality]
  -- The zero vector `0 : E b` stands for a point of the ambient space of the fibre pair, so the
  -- goal is not type-correct at the transparency of `rw`; the last steps go through `Eq.trans`.
  have h := ConcreteCategory.congr_hom (TopPair.singularCohomologyπ_naturality
    (R := 𝟙_ (ModuleCat.{w} K)) (k := K) (M := 𝟙_ (ModuleCat.{w} K)) (fiberThomPairMap F E b) 0) u
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  refine Eq.trans ?_ (congrArg (singularCohomologyZeroEval _) h)
  refine Eq.trans ?_ (singularCohomologyZeroEval_naturality _ _ _).symm
  exact congrArg (singularCohomologyZeroEval · _)
    ((zeroSectionHom_apply F E b).trans (fiberThomPairMap_fst_apply F E b 0).symm)

end TauCeti

end
