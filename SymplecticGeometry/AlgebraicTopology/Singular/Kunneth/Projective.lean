/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.Kunneth.RelativePair
public import TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Basic
import TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Projective
import TauCeti.AlgebraicTopology.Singular.Empty

/-!
# The Künneth map of two pairs, and the Künneth theorem for a pair times a space

For subsets `A ⊆ X` and `B ⊆ Y` of topological spaces, this file defines the **Künneth map of
the pairs** `(X, A)` and `(Y, B)` in singular homology (`TopCat.singularHomologyKunnethRelPair`),

`⨁_{p + q = n} Hₚ(X, A; R) ⊗ H_q(Y, B; S) ⟶ Hₙ(X × Y, A × Y ∪ X × B; R ⊗ S)`,

as the algebraic Künneth map `HomologicalComplex.homologyKunneth` of the relative chain complexes
`C(X, A; R)` and `C(Y, B; S)`, followed by the map induced on homology by the shuffle map of the
product of the pairs (`TopCat.shufflePair`). On the summand `Hₚ(X, A; R) ⊗ H_q(Y, B; S)` it is
the cross product of the pairs `TopCat.singularHomologyCrossRelPair`
(`TopCat.ι_singularHomologyKunnethRelPair`).

## Main results

* `TopCat.isIso_singularHomologyKunnethRelPair_of_projective`: **the relative Künneth theorem
  with a projective second factor**. Over a commutative ring `k`, with a projective coefficient
  module `S` and a pair `(Y, B)` whose homology modules `H_q(Y, B; S)` are all projective, the
  Künneth map of the pairs `(X, A)` and `(Y, B)` is an isomorphism for every coefficient module
  `R`, provided that the interiors of `A × Y` and `X × B` in their union cover it. Nothing more is
  assumed of `(X, A)`: neither split cycles nor an open subspace.
* `TopCat.isIso_singularHomologyKunnethRelPair_empty_of_projective`: **the Künneth theorem for a
  pair times a space**, the case `B = ∅`, where the covering condition always holds and only the
  homology modules `H_q(Y; S)` need to be projective.

The proof combines two results of Tau Ceti. Under the covering condition, the shuffle map of the
pairs is a quasi-isomorphism (`TopCat.quasiIso_shufflePair`). The relative chains of `(Y, B)` are
projective, as a direct summand of the singular chains of `Y`
(`SSetPair.projective_chainComplex_X`), so the algebraic Künneth map is an isomorphism
(`HomologicalComplex.isIso_homologyKunneth_of_projective_right`). For `B = ∅`, the homology of
`(Y, ∅)` is that of `Y` (Tau Ceti's `TauCeti/AlgebraicTopology/Singular/Empty.lean`).
The definition and the summand lemma follow those of Tau Ceti's absolute Künneth map
`TopCat.singularHomologyKunneth` and `TopCat.ι_singularHomologyKunneth`
(`TauCeti/AlgebraicTopology/Singular/Kunneth/Basic.lean`), with the shuffle map of a product of
pairs in place of the absolute one; the proof of the isomorphism adapts that of Tau Ceti's
`TauCeti.isIso_cubicalHomologyKunnethRel_of_projective` to singular chains of pairs. Tau Ceti's
`TopCat.singularHomologyKunnethRel` is the Künneth map of a pair `(X, A)` and a space `Y`, with
target the homology of `(X × Y, A × Y)`; the map here instead has a pair `(Y, B)` as second
factor, so that its summands are the cross products of pairs `TopCat.singularHomologyCrossRelPair`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.B, the topological
  Künneth formula.
* [C. Weibel, *An Introduction to Homological Algebra*][Weibel1994], Section 3.6, the Künneth
  formula.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory HomologicalComplex Limits
  AlgebraicTopology

universe w v u

namespace TopCat

section Kunneth

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [HasCoproducts.{w} C]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight T)]
  (X Y : TopCat.{w}) (A : Set X) (B : Set Y) (R S : C) (n : ℕ)
  [∀ p, PreservesColimitsOfShape WalkingParallelPair
    (tensorLeft (((TopPair.ofSubset A).singularChainComplex R).homology p))]
  [∀ q, PreservesColimitsOfShape WalkingParallelPair
    (tensorRight (((TopPair.ofSubset B).singularChainComplex S).cycles q))]
  [∀ q, PreservesColimitsOfShape WalkingParallelPair
    (tensorRight (((TopPair.ofSubset B).singularChainComplex S).X ((ComplexShape.down ℕ).prev q)))]

/-- **The Künneth map of two pairs**
`⨁_{p + q = n} Hₚ(X, A; R) ⊗ H_q(Y, B; S) ⟶ Hₙ(X × Y, A × Y ∪ X × B; R ⊗ S)`, where `A × Y` and
`X × B` are the preimages of `A` and `B` under the projections: the algebraic Künneth map of the
relative chain complexes `C(X, A; R)` and `C(Y, B; S)`, followed by the map induced by the
shuffle map of the product of the pairs. Its restriction to the summand
`Hₚ(X, A; R) ⊗ H_q(Y, B; S)` is the cross product of the pairs
`TopCat.singularHomologyCrossRelPair`. -/
def singularHomologyKunnethRelPair :
    GradedObject.Monoidal.tensorObj (fun p ↦ (TopPair.ofSubset A).singularHomology R p)
        (fun q ↦ (TopPair.ofSubset B).singularHomology S q) n ⟶
      (TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)).singularHomology (R ⊗ S) n :=
  homologyKunneth ((TopPair.ofSubset A).singularChainComplex R)
      ((TopPair.ofSubset B).singularChainComplex S) n ≫
    homologyMap (shufflePair X Y A B R S) n

/-- The Künneth map of two pairs is the algebraic Künneth map of the relative chain complexes
followed by the map induced by the shuffle map of the product of the pairs. -/
theorem singularHomologyKunnethRelPair_def :
    singularHomologyKunnethRelPair X Y A B R S n =
      homologyKunneth ((TopPair.ofSubset A).singularChainComplex R)
          ((TopPair.ofSubset B).singularChainComplex S) n ≫
        homologyMap (shufflePair X Y A B R S) n :=
  (rfl)

/-- On the summand `Hₚ(X, A; R) ⊗ H_q(Y, B; S)`, the Künneth map of two pairs is the cross product
of the pairs. -/
@[reassoc (attr := simp)]
theorem ι_singularHomologyKunnethRelPair (p q : ℕ) (h : p + q = n) :
    GradedObject.Monoidal.ιTensorObj (fun p ↦ (TopPair.ofSubset A).singularHomology R p)
        (fun q ↦ (TopPair.ofSubset B).singularHomology S q) p q n h ≫
      singularHomologyKunnethRelPair X Y A B R S n =
      singularHomologyCrossRelPair X Y A B R S p q n h := by
  rw [singularHomologyKunnethRelPair_def, ι_homologyKunneth_assoc,
    singularHomologyCrossRelPair_def]

end Kunneth

section Projective

variable {k : Type u} [CommRing k]

/-- **The relative Künneth theorem with a projective second factor.** Over a commutative ring
`k`, let `S` be a projective module and `B ⊆ Y` a subspace whose relative homology modules
`H_q(Y, B; S)` are all projective, and suppose that the interiors of `A × Y` and `X × B` in their
union cover it. Then for every module `R`, the Künneth map
`⨁_{p + q = n} Hₚ(X, A; R) ⊗ H_q(Y, B; S) ⟶ Hₙ(X × Y, A × Y ∪ X × B; R ⊗ S)` is an
isomorphism. -/
theorem isIso_singularHomologyKunnethRelPair_of_projective (X Y : TopCat.{u}) (A : Set X)
    (B : Set Y) (R S : ModuleCat.{u} k) [Module.Projective k S]
    [∀ q, Projective ((TopPair.ofSubset B).singularHomology S q)]
    (h : interior ((↑) ⁻¹' (fst X Y ⁻¹' A) : Set ↥(fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)) ∪
      interior ((↑) ⁻¹' (snd X Y ⁻¹' B) : Set ↥(fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)) = Set.univ)
    (n : ℕ) :
    IsIso (singularHomologyKunnethRelPair X Y A B R S n) := by
  -- The relative chains of `(Y, B)` are a direct summand of the singular chains of `Y`.
  have (q : ℕ) : Module.Projective k (((TopPair.ofSubset B).singularChainComplex S).X q) :=
    ModuleCat.projective_of_module_projective _
  have (q : ℕ) :
      Module.Projective k (((TopPair.ofSubset B).singularChainComplex S).homology q) :=
    ModuleCat.projective_of_module_projective _
  have := isIso_homologyKunneth_of_projective_right
    ((TopPair.ofSubset B).singularChainComplex S) ((TopPair.ofSubset A).singularChainComplex R) n
  have := quasiIso_shufflePair X Y R S h
  rw [singularHomologyKunnethRelPair_def]
  infer_instance

/-- **The Künneth theorem for a pair times a space with projective homology.** Over a
commutative ring `k`, let `S` be a projective module and `Y` a space whose singular homology
modules `H_q(Y; S)` are all projective. Then for every pair `(X, A)` and every module `R`, the
Künneth map `⨁_{p + q = n} Hₚ(X, A; R) ⊗ H_q(Y, ∅; S) ⟶ Hₙ(X × Y, A × Y ∪ X × ∅; R ⊗ S)` is an
isomorphism. -/
theorem isIso_singularHomologyKunnethRelPair_empty_of_projective (X Y : TopCat.{u}) (A : Set X)
    (R S : ModuleCat.{u} k) [Module.Projective k S]
    [hY : ∀ q, Projective (((singularHomologyFunctor (ModuleCat.{u} k) q).obj S).obj Y)]
    (n : ℕ) :
    IsIso (singularHomologyKunnethRelPair X Y A (∅ : Set Y) R S n) := by
  -- The homology of `(Y, ∅)` is that of `Y`.
  -- The subspace of the pair is the subtype of `∅`, which instance search does not see through.
  have : IsEmpty (TopPair.ofSubset (∅ : Set Y)).snd := inferInstanceAs (IsEmpty (∅ : Set Y))
  have (q : ℕ) : Projective ((TopPair.ofSubset (∅ : Set Y)).singularHomology S q) :=
    Projective.of_iso (asIso ((TopPair.ofSubset (∅ : Set Y)).singularHomologyπ S q)) (hY q)
  -- With `B = ∅`, the union `A × Y ∪ X × ∅` is `A × Y`, so the covering condition holds.
  exact isIso_singularHomologyKunnethRelPair_of_projective X Y A ∅ R S
    (Set.eq_univ_of_univ_subset (Set.subset_union_of_subset_left (interior_eq_univ.2
      (Set.eq_univ_of_forall fun y ↦ y.property.resolve_right (Set.notMem_empty _))).ge _)) n

end Projective

end TopCat
