/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Kunneth.Pair
public import SymplecticGeometry.AlgebraicTopology.Singular.MayerVietoris.Relative
public import TauCeti.AlgebraicTopology.Singular.AlexanderWhitney.RelativeCup
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.CrossProduct
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Basic
import SymplecticGeometry.Algebra.Homology.Homotopy.DescCokernel
import SymplecticGeometry.Algebra.Homology.Monoidal.DescTensor
import SymplecticGeometry.Algebra.Homology.Monoidal.Abelian
import SymplecticGeometry.AlgebraicTopology.Singular.AlexanderWhitney.RelativeCup

/-!
# The homology cross product of two pairs

Let `A ⊆ X` and `B ⊆ Y` be subsets of topological spaces, and write `A × Y` and `X × B` for
their preimages under the projections of `X × Y`. This file defines the **cross product of the
pairs** `(X, A)` and `(Y, B)` in singular homology (`TopCat.singularHomologyCrossRelPair`),

`Hₚ(X, A; R) ⊗ H_q(Y, B; S) ⟶ Hₙ(X × Y, A × Y ∪ X × B; R ⊗ S)`, for `p + q = n`,

as the cross product of the relative chain complexes `C(X, A; R)` and `C(Y, B; S)`, followed by
the map induced on homology by the shuffle map of the product of the pairs
(`TopCat.shufflePair`). The coefficients `R` and `S` are objects of any abelian monoidal category
with the coproducts that the singular chains use, as for Tau Ceti's relative cross product
`TopCat.singularHomologyCrossRel`, which has a pair in the first factor only.
The two products agree: precomposed with `𝟙 ⊗ π`, for the map `π : H_q(Y; S) ⟶ H_q(Y, B; S)`,
`TopCat.singularHomologyCrossRelPair` is `TopCat.singularHomologyCrossRel` followed by the map of
pairs `(X × Y, A × Y) ⟶ (X × Y, A × Y ∪ X × B)`. This is Tau Ceti's
`TopCat.singularHomologyCrossRel_comp_singularHomologyMap`, rewritten with
`TopCat.singularHomologyCrossRelPair_def` and `id_tensorHom`.

The shuffle map of the pairs factors through the small chains `C(X × Y; A × Y + X × B; R ⊗ S)` of
`X × Y`, relative to its singular simplices lying in `A × Y` or in `X × B`
(`TopCat.shuffleSmallPair`, and `TopCat.shuffleSmallPair_comp_smallSingularSubcomplexPairToUnion`).
There the relative Alexander–Whitney diagonal applies, and its composite with the small shuffle
map, `TopCat.shuffleAlexanderWhitneyPair`, is chain homotopic to the identity of
`C(X, A; R) ⊗ C(Y, B; S)` (`TopCat.shuffleAlexanderWhitneyPairHomotopy`): this is the relative
form of the Eilenberg–Zilber homotopy `SSet.shuffleAlexanderWhitneyHomotopy`, which is natural, so
it descends along the two quotient maps (`Homotopy.descCokernel₂`).

## Main definitions

* `TopCat.singularHomologyCrossRelPair`: the cross product of two pairs in singular homology.
* `TopCat.shuffleSmallPair`: the shuffle map of the pairs into the small chains.
* `TopCat.shuffleAlexanderWhitneyPair`: the relative Alexander–Whitney map of the pairs after
  `TopCat.shuffleSmallPair`, an endomorphism of `C(X, A; R) ⊗ C(Y, B; S)`.
* `TopCat.shuffleAlexanderWhitneyPairHomotopy`: the homotopy from it to the identity.
* `TopCat.singularHomologyCrossRelPairLinear`: with coefficients in a commutative ring `k`,
  the cross product of the pairs followed by the change of coefficients along the unitor
  `k ⊗ k ≅ k`, which multiplies coefficients, as a morphism
  `Hₚ(X, A; k) ⊗ H_q(Y, B; k) ⟶ Hₙ(X × Y, A × Y ∪ X × B; k)`.
* `TopCat.singularHomologyCrossRelPairBilinear`: the same, curried into a `k`-bilinear map
  `Hₚ(X, A; k) → H_q(Y, B; k) → Hₙ(X × Y, A × Y ∪ X × B; k)`. Statements about it compose with
  maps of pairs and with the linear structure of the homology modules directly.

## Main results

* `TopCat.singularChainComplexπOfSubset_tensorHom_singularChainComplexπOfSubset_shufflePair`: the
  characterization of `TopCat.shufflePair` through the quotient maps
  `TopPair.singularChainComplexπOfSubset`, whose sources are the chains of the spaces.
  `TopCat.singularChainComplexπOfSubset_tensorHom_id_shuffleRel` restates Tau Ceti's lemma for
  `TopCat.shuffleRel` in the same way.
* `TopCat.singularRelπ_tensorHom_singularRelπ_shufflePair_leftUnitor`: with coefficients in a
  commutative ring, the shuffle map of the pairs followed by the change of coefficients along the
  unitor, on the chains of the spaces, is Tau Ceti's cross product `TauCeti.singularCrossProduct`
  followed by the quotient map. The quotient maps are written as Tau Ceti's
  `TopPair.singularRelπ`, whose sources are the chains `(TauCeti.singularChains k).obj _` that
  the cross product is written with, so that composites with it reassociate by `rw`.
* `TopCat.singularHomologyCrossRelPair_naturality`: naturality in maps of pairs on both sides,
  which is Tau Ceti's `TopCat.homologyCross_comp_homologyMap_shufflePair_naturality` written with
  `TopCat.singularHomologyCrossRelPair_def`.
* `TopCat.singularHomologyCrossRelPair_ofInclusion_naturality`: the same for maps of pairs of
  nested subsets, each pair read as a subspace pair of the larger subset through
  `TopPair.ofSubsetPreimageValIso`.
* `TopCat.singularHomologyCrossRelPair_comp_singularHomologyCongrDegreeIso_hom`: the cross
  product commutes with the changes of degree `TopPair.singularHomologyCongrDegreeIso`.
* `TopCat.singularHomologyCrossRelPair_coefficient_naturality`: naturality in the two coefficient
  objects, from Tau Ceti's `TopCat.shufflePair_coefficient_naturality`.
* `TopCat.singularHomologyCrossRelPair_comp_braiding`: graded commutativity, which is Tau Ceti's
  `TopCat.homologyCross_comp_homologyMap_shufflePair_comp_braiding` written with
  `TopCat.singularHomologyCrossRelPair_def`.
* `TopCat.singularHomologyCrossRelPairBilinear_apply`: the bilinear cross product is the cross
  product of the pairs with coefficients `𝟙_ (ModuleCat k)` followed by the change of
  coefficients along the unitor.
* `TopCat.singularHomologyCrossRelPairLinear_naturality` and
  `TopCat.singularHomologyCrossRelPairBilinear_naturality`: `(f × g)_* (a × b) = f_* a × g_* b`
  for the cross product with coefficients in `k`, in both forms, and maps of pairs `f` and `g`.

The proof of the coefficient naturality adapts that of
`TopCat.singularHomologyCrossRel_naturality` (Tau Ceti,
`TauCeti/AlgebraicTopology/Singular/Kunneth/Relative.lean`) from the relative shuffle map
`TopCat.shuffleRel` to the shuffle map of a product of pairs. It also adapts Tau Ceti's
`TopCat.singularHomologyCross_coefficient_naturality`
(`TauCeti/AlgebraicTopology/Singular/CrossProduct.lean`) to pairs, through the characterization
of `TopCat.shufflePair` as in `TopCat.shufflePair_naturality`.

The shuffle map descends to the small chains along the tensor product of the two quotient maps
(`CategoryTheory.ShortComplex.ShortExact.descTensor`), as in the construction of
`TopCat.shufflePair` (Tau Ceti's `TauCeti/AlgebraicTopology/Singular/Kunneth/Pair.lean`), whose
two private identities between the projections of tensor products are restated here
as `TopCat.singularChainComplexπ_tensorHom_singularChainComplexπ_eq_comp` and
`TopCat.singularChainComplexπ_tensorHom_id_comp_id_tensorHom_chainComplexMap`.
`TopCat.alexanderWhitneyDiagonal_comp_tensorHom_fst_snd` is a step of the proof of
`TauCeti.singularCross_eq_singularCup` (Tau Ceti, `Cohomology/Cross/Product.lean`), and the
descent of the homotopy adapts the use of `SSet.shuffleAlexanderWhitneyHomotopy` in
`TauCeti.singularEilenbergZilberCohomologyIso_hom_singularCross` (same file) to relative chains.
The bilinear cross product and its naturality follow Tau Ceti's
`TopCat.singularHomologyCrossBilinear` and `TopCat.singularHomologyCrossBilinear_naturality`
(`TauCeti/AlgebraicTopology/Singular/ModuleChains/HomologyCross.lean`), which treat the absolute
cross product; here both factors are pairs.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.B, the relative cross
  product `Hₚ(X, A) ⊗ H_q(Y, B) ⟶ Hₙ(X × Y, A × Y ∪ X × B)`.
* [S. Eilenberg and J. A. Zilber, *On products of complexes*][EilenbergZilber1953],
  Amer. J. Math. 75 (1953).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory HomologicalComplex Limits
  AlgebraicTopology

universe w v u

namespace TopCat

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [HasCoproducts.{w} C]

open scoped ChainComplex

section AlexanderWhitney

variable (X Y : TopCat.{w}) (R S : C)

/-- The Alexander–Whitney diagonal of `X × Y`, followed by the chain maps of the two projections,
is the Alexander–Whitney map of `X` and `Y`. -/
@[reassoc]
theorem alexanderWhitneyDiagonal_comp_tensorHom_fst_snd :
    (X ⊗ Y).alexanderWhitneyDiagonal (𝟙 (R ⊗ S)) ≫
        (SSet.chainComplexMap (toSSet.map (fst X Y)) R ⊗ₘ
          SSet.chainComplexMap (toSSet.map (snd X Y)) S) =
      alexanderWhitney X Y R S := by
  have hdiag : lift (𝟙 (X ⊗ Y)) (𝟙 (X ⊗ Y)) ≫ (fst X Y ⊗ₘ snd X Y) = 𝟙 (X ⊗ Y) := by
    ext <;> simp
  rw [TauCeti.alexanderWhitneyDiagonal_eq_comp_alexanderWhitney,
    (SSet.chainComplexFunctor C).map_id]
  simp only [NatTrans.id_app, Category.id_comp, Category.assoc]
  rw [← alexanderWhitney_naturality, ← Category.assoc, SSet.chainComplexMap, SSet.chainComplexMap,
    ← Functor.map_comp, ← Functor.map_comp, hdiag, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

end AlexanderWhitney

section Projections

variable (X Y : TopCat.{w}) (A : Set X) (B : Set Y) (R S : C)

/-- The projection `C(X; R) ⊗ C(Y; S) ⟶ C(X, A; R) ⊗ C(Y, B; S)` is the projection in the first
variable followed by the projection in the second. -/
theorem singularChainComplexπ_tensorHom_singularChainComplexπ_eq_comp :
    TopPair.singularChainComplexπOfSubset R A ⊗ₘ TopPair.singularChainComplexπOfSubset S B =
      (TopPair.singularChainComplexπOfSubset R A ⊗ₘ 𝟙 ((toSSet.obj Y).chainComplex S)) ≫
        (𝟙 ((TopPair.ofSubset A).singularChainComplex R) ⊗ₘ
          TopPair.singularChainComplexπOfSubset S B) := by
  rw [tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]

/-- The projection `C(X; R) ⟶ C(X, A; R)` and the inclusion `C(B; S) ⟶ C(Y; S)`, tensored in the
two variables, commute. -/
@[reassoc]
theorem singularChainComplexπ_tensorHom_id_comp_id_tensorHom_chainComplexMap :
    (TopPair.singularChainComplexπOfSubset R A ⊗ₘ
        𝟙 ((toSSet.obj (TopPair.ofSubset B).snd).chainComplex S)) ≫
      (𝟙 ((TopPair.ofSubset A).singularChainComplex R) ⊗ₘ
        SSet.chainComplexMap (toSSet.map (TopPair.ιOfSubset B)) S) =
      (𝟙 ((toSSet.obj X).chainComplex R) ⊗ₘ
        SSet.chainComplexMap (toSSet.map (TopPair.ιOfSubset B)) S) ≫
      (TopPair.singularChainComplexπOfSubset R A ⊗ₘ 𝟙 ((toSSet.obj Y).chainComplex S)) := by
  rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.id_comp,
    Category.comp_id, Category.comp_id]

/-- The inclusion `C(A; R) ⊗ K ⟶ C(X; R) ⊗ K` vanishes in `C(X, A; R) ⊗ K`. -/
@[reassoc]
theorem chainComplexMap_tensorHom_id_comp_singularChainComplexπ_tensorHom_id
    (K : ChainComplex C ℕ) :
    (SSet.chainComplexMap (toSSet.map (TopPair.ιOfSubset A)) R ⊗ₘ 𝟙 K) ≫
      (TopPair.singularChainComplexπOfSubset R A ⊗ₘ 𝟙 K) = 0 :=
  -- the maps of `tensorRightShortComplex` are these up to unfolding the short complex of the pair
  (tensorRightShortComplex K ((TopPair.ofSubset A).singularChainComplexShortComplex R)).zero

/-- The inclusion `K ⊗ C(B; S) ⟶ K ⊗ C(Y; S)` vanishes in `K ⊗ C(Y, B; S)`. -/
@[reassoc]
theorem id_tensorHom_chainComplexMap_comp_id_tensorHom_singularChainComplexπ
    (K : ChainComplex C ℕ) :
    (𝟙 K ⊗ₘ SSet.chainComplexMap (toSSet.map (TopPair.ιOfSubset B)) S) ≫
      (𝟙 K ⊗ₘ TopPair.singularChainComplexπOfSubset S B) = 0 :=
  -- the maps of `tensorLeftShortComplex` are these up to unfolding the short complex of the pair
  (tensorLeftShortComplex K ((TopPair.ofSubset B).singularChainComplexShortComplex S)).zero

end Projections

variable [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight T)]

section ShufflePair

variable (X Y : TopCat.{w}) (A : Set X) (B : Set Y) (R S : C)

/-- `TopCat.singularChainComplexπ_tensorHom_singularChainComplexπ_shufflePair`, with the quotient
maps written as `TopPair.singularChainComplexπOfSubset`, whose sources are the chains of `X`, `Y`
and `X × Y`, so that composites with maps between the chains of these spaces reassociate by
`rw`. -/
@[reassoc]
theorem singularChainComplexπOfSubset_tensorHom_singularChainComplexπOfSubset_shufflePair :
    (TopPair.singularChainComplexπOfSubset R A ⊗ₘ TopPair.singularChainComplexπOfSubset S B) ≫
        shufflePair X Y A B R S =
      shuffle X Y R S ≫
        TopPair.singularChainComplexπOfSubset (R ⊗ S) (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B) :=
  -- The two statements differ only in how the sources of the quotient maps are written.
  singularChainComplexπ_tensorHom_singularChainComplexπ_shufflePair X Y A B R S

/-- `TopCat.singularChainComplexπ_tensorHom_id_shuffleRel`, with the quotient maps written as
`TopPair.singularChainComplexπOfSubset`, whose sources are the chains of `X` and `X × Y`, so that
composites with maps between the chains of these spaces reassociate by `rw`. -/
@[reassoc]
theorem singularChainComplexπOfSubset_tensorHom_id_shuffleRel :
    (TopPair.singularChainComplexπOfSubset R A ⊗ₘ 𝟙 ((toSSet.obj Y).chainComplex S)) ≫
        shuffleRel X Y A R S =
      shuffle X Y R S ≫ TopPair.singularChainComplexπOfSubset (R ⊗ S) (fst X Y ⁻¹' A) :=
  -- The two statements differ only in how the sources of the quotient maps are written.
  singularChainComplexπ_tensorHom_id_shuffleRel X Y A R S

omit [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight T)] in
/-- The tensor product of the quotient maps `C(X; R) ⟶ C(X, A; R)` and `C(Y; S) ⟶ C(Y, B; S)`,
written with `TopPair.singularChainComplexπOfSubset`, is an epimorphism; so a map out of
`C(X, A; R) ⊗ C(Y, B; S)`, such as `TopCat.shufflePair`, is determined by its composite with it. -/
instance epi_singularChainComplexπOfSubset_tensorHom_singularChainComplexπOfSubset :
    Epi (TopPair.singularChainComplexπOfSubset R A ⊗ₘ TopPair.singularChainComplexπOfSubset S B) :=
  inferInstanceAs (Epi ((TopPair.ofSubset A).singularChainComplexπ R ⊗ₘ
    (TopPair.ofSubset B).singularChainComplexπ S))

end ShufflePair

section CrossProduct

variable (k : Type w) [CommRing k] (X Y : TopCat.{w}) (A : Set X) (B : Set Y)

/-- With coefficients in a commutative ring `k`, the shuffle map of the pairs `(X, A)` and
`(Y, B)` followed by the coefficient change along the unitor `k ⊗ k ≅ k`, precomposed with the
quotient maps from the chains of `X` and `Y`, is Tau Ceti's cross product
`TauCeti.singularCrossProduct` followed by the quotient map to the chains of
`(X × Y, A × Y ∪ X × B)`. The quotient maps are written as `TopPair.singularRelπ`, with sources
the chains `(TauCeti.singularChains k).obj _`, as for the cross product. -/
@[reassoc]
theorem singularRelπ_tensorHom_singularRelπ_shufflePair_leftUnitor :
    (TopPair.singularRelπ k (TopPair.ofSubset A) ⊗ₘ TopPair.singularRelπ k (TopPair.ofSubset B)) ≫
      shufflePair X Y A B (ModuleCat.of k k) (ModuleCat.of k k) ≫
        ((SSetPair.chainComplexFunctor (ModuleCat.{w} k)).map (λ_ (𝟙_ (ModuleCat.{w} k))).hom).app
          (TopPair.toSSetPair.obj (TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B))) =
      TauCeti.singularCrossProduct k X Y ≫
        TopPair.singularRelπ k (TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)) := by
  have h := singularChainComplexπOfSubset_tensorHom_singularChainComplexπOfSubset_shufflePair_assoc
    X Y A B (ModuleCat.of k k) (ModuleCat.of k k)
    (((SSetPair.chainComplexFunctor (ModuleCat.{w} k)).map (λ_ (𝟙_ (ModuleCat.{w} k))).hom).app
      (TopPair.toSSetPair.obj (TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B))))
  rw [← TopPair.singularChainComplexπOfSubset_coefficient_naturality] at h
  simp only [TauCeti.singularCrossProduct_def, TopPair.singularRelπ_eq]
  -- `h` is the goal with the sources of the quotient maps written as the chains of
  -- `TopCat.toSSet.obj _` instead of `(TauCeti.singularChains k).obj _`, and with
  -- `ModuleCat.of k k` for `𝟙_ (ModuleCat k)`; these agree only after unfolding
  -- `TauCeti.singularChains` and the monoidal unit.
  exact h.trans (Category.assoc _ _ _).symm

end CrossProduct

section CrossRelPair

variable (X Y : TopCat.{w}) (A : Set X) (B : Set Y) (R S : C)
  (p q n : ℕ) (h : p + q = n)
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorLeft (((TopPair.ofSubset A).singularChainComplex R).homology p))]
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorRight (((TopPair.ofSubset B).singularChainComplex S).cycles q))]
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorRight (((TopPair.ofSubset B).singularChainComplex S).X ((ComplexShape.down ℕ).prev q)))]

/-- **The homology cross product of two pairs**
`Hₚ(X, A; R) ⊗ H_q(Y, B; S) ⟶ Hₙ(X × Y, A × Y ∪ X × B; R ⊗ S)` for `p + q = n`, where `A × Y` and
`X × B` are the preimages of `A` and `B` under the projections: the cross product of the chain
complexes `C(X, A; R)` and `C(Y, B; S)` followed by the map induced by the shuffle map of the
product of the pairs. -/
def singularHomologyCrossRelPair :
    (TopPair.ofSubset A).singularHomology R p ⊗ (TopPair.ofSubset B).singularHomology S q ⟶
      (TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)).singularHomology (R ⊗ S) n :=
  homologyCross ((TopPair.ofSubset A).singularChainComplex R)
    ((TopPair.ofSubset B).singularChainComplex S) p q n h ≫
      homologyMap (shufflePair X Y A B R S) n

/-- The cross product of two pairs is the cross product of the relative chain complexes followed
by the map induced by the shuffle map of the product of the pairs. -/
theorem singularHomologyCrossRelPair_def :
    singularHomologyCrossRelPair X Y A B R S p q n h =
      homologyCross ((TopPair.ofSubset A).singularChainComplex R)
        ((TopPair.ofSubset B).singularChainComplex S) p q n h ≫
          homologyMap (shufflePair X Y A B R S) n :=
  (rfl)

/-- **Naturality of the cross product of two pairs** in maps of pairs `(X, A) ⟶ (X', A')` and
`(Y, B) ⟶ (Y', B')`: `f_* a × g_* b = (f × g)_* (a × b)`. -/
@[reassoc]
theorem singularHomologyCrossRelPair_naturality {X' Y' : TopCat.{w}} {A' : Set X'} {B' : Set Y'}
    (f : X ⟶ X') (hf : Set.MapsTo f A A') (g : Y ⟶ Y') (hg : Set.MapsTo g B B')
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorLeft (((TopPair.ofSubset A').singularChainComplex R).homology p))]
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((TopPair.ofSubset B').singularChainComplex S).cycles q))]
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorRight
        (((TopPair.ofSubset B').singularChainComplex S).X ((ComplexShape.down ℕ).prev q)))] :
    (TopPair.singularHomologyMap (TopPair.ofSubsetMap f hf) R p ⊗ₘ
        TopPair.singularHomologyMap (TopPair.ofSubsetMap g hg) S q) ≫
          singularHomologyCrossRelPair X' Y' A' B' R S p q n h =
      singularHomologyCrossRelPair X Y A B R S p q n h ≫ TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (f ⊗ₘ g) (mapsTo_tensorHom_preimage_union f g hf hg)) (R ⊗ S) n := by
  rw [singularHomologyCrossRelPair_def, singularHomologyCrossRelPair_def, Category.assoc]
  exact homologyCross_comp_homologyMap_shufflePair_naturality X Y A B R S p q n h f hf g hg

/-- **The cross product of two pairs and changes of degree.** For `p = p'`, `q = q'` and
`n = n'`, the cross product in degrees `(p, q, n)` followed by the change of degree
`TopPair.singularHomologyCongrDegreeIso` along `n = n'` is the tensor product of the changes of
degree along `p = p'` and `q = q'` followed by the cross product in degrees `(p', q', n')`. -/
@[reassoc]
theorem singularHomologyCrossRelPair_comp_singularHomologyCongrDegreeIso_hom {p' q' n' : ℕ}
    (h' : p' + q' = n') (hp : p = p') (hq : q = q') (hn : n = n')
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorLeft (((TopPair.ofSubset A).singularChainComplex R).homology p'))]
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((TopPair.ofSubset B).singularChainComplex S).cycles q'))]
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorRight
        (((TopPair.ofSubset B).singularChainComplex S).X ((ComplexShape.down ℕ).prev q')))] :
    singularHomologyCrossRelPair X Y A B R S p q n h ≫
        ((TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)).singularHomologyCongrDegreeIso
          (R ⊗ S) hn).hom =
      (((TopPair.ofSubset A).singularHomologyCongrDegreeIso R hp).hom ⊗ₘ
          ((TopPair.ofSubset B).singularHomologyCongrDegreeIso S hq).hom) ≫
        singularHomologyCrossRelPair X Y A B R S p' q' n' h' := by
  subst hp hq hn
  simp

section Coefficients

variable {X Y A B R S} {R' S' : C} (φ : R ⟶ R') (ψ : S ⟶ S')

/-- **Naturality of the cross product of two pairs** in the two coefficient objects:
`φ_* a × ψ_* b = (φ ⊗ ψ)_* (a × b)`. -/
@[reassoc]
theorem singularHomologyCrossRelPair_coefficient_naturality
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorLeft (((TopPair.ofSubset A).singularChainComplex R').homology p))]
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((TopPair.ofSubset B).singularChainComplex S').cycles q))]
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorRight
        (((TopPair.ofSubset B).singularChainComplex S').X ((ComplexShape.down ℕ).prev q)))] :
    ((TopPair.ofSubset A).singularHomologyCoefficientMap φ p ⊗ₘ
        (TopPair.ofSubset B).singularHomologyCoefficientMap ψ q) ≫
        singularHomologyCrossRelPair X Y A B R' S' p q n h =
      singularHomologyCrossRelPair X Y A B R S p q n h ≫
        (TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)).singularHomologyCoefficientMap
          (φ ⊗ₘ ψ) n := by
  rw [TopPair.singularHomologyCoefficientMap_def, TopPair.singularHomologyCoefficientMap_def,
    TopPair.singularHomologyCoefficientMap_def, singularHomologyCrossRelPair_def,
    singularHomologyCrossRelPair_def, Category.assoc,
    ← homologyMap_comp, ← shufflePair_coefficient_naturality, homologyMap_comp]
  -- `homologyCross_naturality` writes the tensor product of chain maps as
  -- `HomologicalComplex.tensorHom`, which is `⊗ₘ` only up to unfolding the monoidal structure
  exact homologyCross_naturality_assoc _ _ p q n h _

end Coefficients

/-- **Graded commutativity of the cross product of two pairs**: for `a ∈ Hₚ(X, A; R)` and
`b ∈ H_q(Y, B; S)`, the maps induced by the coefficient braiding `R ⊗ S ⟶ S ⊗ R` and by the swap
`X × Y ⟶ Y × X` send `a × b` to `(-1)^(p * q) b × a`. This is Tau Ceti's
`TopCat.homologyCross_comp_homologyMap_shufflePair_comp_braiding` written with
`TopCat.singularHomologyCrossRelPair_def`. -/
@[reassoc]
theorem singularHomologyCrossRelPair_comp_braiding [BraidedCategory C]
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorLeft (((TopPair.ofSubset B).singularChainComplex S).homology q))]
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((TopPair.ofSubset A).singularChainComplex R).cycles p))]
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorRight
        (((TopPair.ofSubset A).singularChainComplex R).X ((ComplexShape.down ℕ).prev p)))] :
    singularHomologyCrossRelPair X Y A B R S p q n h ≫
        (TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)).singularHomologyCoefficientMap
          (β_ R S).hom n ≫
        TopPair.singularHomologyMap
          (TopPair.ofSubsetMap (β_ X Y).hom (mapsTo_braiding_hom_preimage_union X Y A B))
          (S ⊗ R) n =
      ((-1 : ℤ) ^ (p * q)) •
        ((β_ _ _).hom ≫ singularHomologyCrossRelPair Y X B A S R q p n (by omega)) := by
  rw [singularHomologyCrossRelPair_def, singularHomologyCrossRelPair_def,
    TopPair.singularHomologyCoefficientMap_def, Category.assoc]
  exact homologyCross_comp_homologyMap_shufflePair_comp_braiding X Y A B R S p q n h

end CrossRelPair

section CrossRelPairOfInclusion

variable {X Y X' Y' : TopCat.{w}} {a b : Set X} {c d : Set Y} {a' b' : Set X'} {c' d' : Set Y'}
  {hab : a ⊆ b} {hcd : c ⊆ d} {hab' : a' ⊆ b'} {hcd' : c' ⊆ d'} (R S : C) (p q n : ℕ)
  (h : p + q = n)

/-- **Naturality of the cross product of pairs of nested subsets.** Let
`φ : (b, a) ⟶ (b', a')` and `ψ : (d, c) ⟶ (d', c')` be maps of pairs of nested subsets, and read
each such pair as the pair of the larger subset and the preimage of the smaller one
(`TopPair.ofSubsetPreimageValIso`). Applying `φ` and `ψ` before the cross product of pairs
`TopCat.singularHomologyCrossRelPair` is applying the product of their maps of ambient spaces
after it. -/
@[reassoc]
theorem singularHomologyCrossRelPair_ofInclusion_naturality
    (φ : TopPair.ofInclusion hab ⟶ TopPair.ofInclusion hab')
    (ψ : TopPair.ofInclusion hcd ⟶ TopPair.ofInclusion hcd')
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorLeft (((TopPair.ofSubset (X := TopCat.of b) (Subtype.val ⁻¹' a)).singularChainComplex
        R).homology p))]
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((TopPair.ofSubset (X := TopCat.of d) (Subtype.val ⁻¹' c)).singularChainComplex
        S).cycles q))]
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((TopPair.ofSubset (X := TopCat.of d) (Subtype.val ⁻¹' c)).singularChainComplex
        S).X ((ComplexShape.down ℕ).prev q)))]
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorLeft (((TopPair.ofSubset (X := TopCat.of b')
        (Subtype.val ⁻¹' a')).singularChainComplex R).homology p))]
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((TopPair.ofSubset (X := TopCat.of d')
        (Subtype.val ⁻¹' c')).singularChainComplex S).cycles q))]
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((TopPair.ofSubset (X := TopCat.of d')
        (Subtype.val ⁻¹' c')).singularChainComplex S).X ((ComplexShape.down ℕ).prev q)))] :
    ((TopPair.singularHomologyMap φ R p ≫
          TopPair.singularHomologyMap (TopPair.ofSubsetPreimageValIso hab').inv R p) ⊗ₘ
        (TopPair.singularHomologyMap ψ S q ≫
          TopPair.singularHomologyMap (TopPair.ofSubsetPreimageValIso hcd').inv S q)) ≫
      singularHomologyCrossRelPair (TopCat.of b') (TopCat.of d') (Subtype.val ⁻¹' a')
        (Subtype.val ⁻¹' c') R S p q n h =
    (TopPair.singularHomologyMap (TopPair.ofSubsetPreimageValIso hab).inv R p ⊗ₘ
        TopPair.singularHomologyMap (TopPair.ofSubsetPreimageValIso hcd).inv S q) ≫
      singularHomologyCrossRelPair (TopCat.of b) (TopCat.of d) (Subtype.val ⁻¹' a)
        (Subtype.val ⁻¹' c) R S p q n h ≫
      TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (TopPair.Hom.fst φ ⊗ₘ TopPair.Hom.fst ψ)
          (mapsTo_tensorHom_preimage_union _ _ (TopPair.mapsTo_fst_of_hom_ofInclusion φ)
            (TopPair.mapsTo_fst_of_hom_ofInclusion ψ))) (R ⊗ S) n := by
  rw [← TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMap_comp,
    ← TopPair.ofSubsetPreimageValIso_inv_comp_ofSubsetMap hab hab' φ,
    ← TopPair.ofSubsetPreimageValIso_inv_comp_ofSubsetMap hcd hcd' ψ,
    TopPair.singularHomologyMap_comp, TopPair.singularHomologyMap_comp, ← tensorHom_comp_tensorHom,
    Category.assoc]
  exact congrArg (_ ≫ ·) (singularHomologyCrossRelPair_naturality _ _ _ _ R S p q n h _ _ _ _)

end CrossRelPairOfInclusion

section ShuffleSmall

variable (X Y : TopCat.{w}) (A : Set X) (B : Set Y) (R S : C)

/-- The shuffle map carries `C(A; R) ⊗ C(Y; S)` into the small chains of `A × Y`. -/
private theorem shuffle_cokernel_condition_small_fst :
    (SSet.chainComplexMap (toSSet.map (TopPair.ιOfSubset A)) R ⊗ₘ
        𝟙 ((toSSet.obj Y).chainComplex S)) ≫ shuffle X Y R S ≫
      smallSingularSubcomplexπ ![fst X Y ⁻¹' A, snd X Y ⁻¹' B] (R ⊗ S) = 0 := by
  have h := shuffle_naturality (TopPair.ιOfSubset A) (𝟙 Y) R S
  simp only [CategoryTheory.Functor.map_id] at h
  rw [reassoc_of% h, chainComplexMap_comp_smallSingularSubcomplexπ _ (i := 0)
    (by rintro _ ⟨z, rfl⟩; exact z.1.property) (R ⊗ S), comp_zero]

/-- The shuffle map carries `C(X; R) ⊗ C(B; S)` into the small chains of `X × B`. -/
private theorem shuffle_cokernel_condition_small_snd :
    (𝟙 ((toSSet.obj X).chainComplex R) ⊗ₘ
        SSet.chainComplexMap (toSSet.map (TopPair.ιOfSubset B)) S) ≫ shuffle X Y R S ≫
      smallSingularSubcomplexπ ![fst X Y ⁻¹' A, snd X Y ⁻¹' B] (R ⊗ S) = 0 := by
  have h := shuffle_naturality (𝟙 X) (TopPair.ιOfSubset B) R S
  simp only [CategoryTheory.Functor.map_id] at h
  rw [reassoc_of% h, chainComplexMap_comp_smallSingularSubcomplexπ _ (i := 1)
    (by rintro _ ⟨z, rfl⟩; exact z.2.property) (R ⊗ S), comp_zero]

/-- **The shuffle map into the small chains** `C(X, A; R) ⊗ C(Y, B; S) ⟶ C(X × Y; A × Y + X × B)`,
induced by the shuffle map; followed by the map to `C(X × Y, A × Y ∪ X × B)` it is
`TopCat.shufflePair`. -/
def shuffleSmallPair :
    (TopPair.ofSubset A).singularChainComplex R ⊗ (TopPair.ofSubset B).singularChainComplex S ⟶
      ((X ⊗ Y).smallSingularSubcomplex ![fst X Y ⁻¹' A, snd X Y ⁻¹' B]).pair.chainComplex
        (R ⊗ S) :=
  ((TopPair.ofSubset A).shortExact_singularChainComplexShortComplex R).descTensor
    ((TopPair.ofSubset B).shortExact_singularChainComplexShortComplex S) _
    (shuffle_cokernel_condition_small_fst X Y A B R S)
    (shuffle_cokernel_condition_small_snd X Y A B R S)

/-- On `C(X; R) ⊗ C(Y; S)`, the small-chain shuffle map of the pairs is the shuffle map followed by
the projection to the small chains. -/
@[reassoc]
theorem singularChainComplexπ_tensorHom_singularChainComplexπ_shuffleSmallPair :
    (TopPair.singularChainComplexπOfSubset R A ⊗ₘ TopPair.singularChainComplexπOfSubset S B) ≫
        shuffleSmallPair X Y A B R S =
      shuffle X Y R S ≫ smallSingularSubcomplexπ ![fst X Y ⁻¹' A, snd X Y ⁻¹' B] (R ⊗ S) :=
  ShortComplex.ShortExact.tensorHom_g_g_descTensor
    ((TopPair.ofSubset A).shortExact_singularChainComplexShortComplex R)
    ((TopPair.ofSubset B).shortExact_singularChainComplexShortComplex S) _
    (shuffle_cokernel_condition_small_fst X Y A B R S)
    (shuffle_cokernel_condition_small_snd X Y A B R S)

/-- The small-chain shuffle map followed by the map to the relative chains of the union is the
shuffle map of the pairs. -/
theorem shuffleSmallPair_comp_smallSingularSubcomplexPairToUnion :
    shuffleSmallPair X Y A B R S ≫ SSetPair.chainComplexMap
        (smallSingularSubcomplexPairToUnion (fst X Y ⁻¹' A) (snd X Y ⁻¹' B)) (R ⊗ S) =
      shufflePair X Y A B R S := by
  refine (cancel_epi (TopPair.singularChainComplexπOfSubset R A ⊗ₘ
      TopPair.singularChainComplexπOfSubset S B)).1 ?_
  rw [singularChainComplexπ_tensorHom_singularChainComplexπ_shuffleSmallPair_assoc,
    smallSingularSubcomplexπ_comp_chainComplexMap_smallSingularSubcomplexPairToUnion,
    singularChainComplexπOfSubset_tensorHom_singularChainComplexπOfSubset_shufflePair]

end ShuffleSmall

section Homotopy

variable (X Y : TopCat.{w}) (A : Set X) (B : Set Y) (R S : C)

/-- The relative Alexander–Whitney map of the two pairs, after the small-chain shuffle map: an
endomorphism of `C(X, A; R) ⊗ C(Y, B; S)`. -/
def shuffleAlexanderWhitneyPair :
    (TopPair.ofSubset A).singularChainComplex R ⊗ (TopPair.ofSubset B).singularChainComplex S ⟶
      (TopPair.ofSubset A).singularChainComplex R ⊗ (TopPair.ofSubset B).singularChainComplex S :=
  shuffleSmallPair X Y A B R S ≫
    relativeAlexanderWhitneyDiagonal (fst X Y ⁻¹' A) (snd X Y ⁻¹' B) (𝟙 (R ⊗ S)) ≫
      (TopPair.singularChainComplexMap
          (TopPair.ofSubsetMap (fst X Y) (Set.mapsTo_preimage _ _)) R ⊗ₘ
        TopPair.singularChainComplexMap
          (TopPair.ofSubsetMap (snd X Y) (Set.mapsTo_preimage _ _)) S)

/-- `shuffleAlexanderWhitneyPair` is the small-chain shuffle map, followed by the relative
Alexander–Whitney diagonal and the chain maps of the two projections. -/
theorem shuffleAlexanderWhitneyPair_def :
    shuffleAlexanderWhitneyPair X Y A B R S =
      shuffleSmallPair X Y A B R S ≫
        relativeAlexanderWhitneyDiagonal (fst X Y ⁻¹' A) (snd X Y ⁻¹' B) (𝟙 (R ⊗ S)) ≫
          (TopPair.singularChainComplexMap
              (TopPair.ofSubsetMap (fst X Y) (Set.mapsTo_preimage _ _)) R ⊗ₘ
            TopPair.singularChainComplexMap
              (TopPair.ofSubsetMap (snd X Y) (Set.mapsTo_preimage _ _)) S) :=
  (rfl)

/-- On `C(X; R) ⊗ C(Y; S)`, the map `shuffleAlexanderWhitneyPair` is the shuffle map followed by the
Alexander–Whitney map, projected to `C(X, A; R) ⊗ C(Y, B; S)`. -/
@[reassoc]
theorem singularChainComplexπ_tensorHom_singularChainComplexπ_shuffleAlexanderWhitneyPair :
    (TopPair.singularChainComplexπOfSubset R A ⊗ₘ TopPair.singularChainComplexπOfSubset S B) ≫
        shuffleAlexanderWhitneyPair X Y A B R S =
      shuffle X Y R S ≫ alexanderWhitney X Y R S ≫
        (TopPair.singularChainComplexπOfSubset R A ⊗ₘ
          TopPair.singularChainComplexπOfSubset S B) := by
  rw [shuffleAlexanderWhitneyPair_def,
    singularChainComplexπ_tensorHom_singularChainComplexπ_shuffleSmallPair_assoc,
    smallSingularSubcomplexπ_relativeAlexanderWhitneyDiagonal_assoc, tensorHom_comp_tensorHom,
    ← TopPair.singularChainComplexπOfSubset_naturality,
    ← TopPair.singularChainComplexπOfSubset_naturality, ← tensorHom_comp_tensorHom,
    alexanderWhitneyDiagonal_comp_tensorHom_fst_snd_assoc]

/-- The Eilenberg–Zilber homotopy `AW ∘ shuffle ≃ id`, descended to `C(X, A; R) ⊗ C(Y, B; S)`: the
relative Alexander–Whitney map of the pairs after the small-chain shuffle map is homotopic to the
identity. -/
def shuffleAlexanderWhitneyPairHomotopy :
    _root_.Homotopy (shuffleAlexanderWhitneyPair X Y A B R S) (𝟙 _) :=
  have hS := shortExact_tensorRightShortComplex_singularChainComplexShortComplex X Y A R S
  have hS₂ := shortExact_tensorLeftShortComplex_singularChainComplexShortComplex X Y A B R S
  -- the maps of the short exact sequences, written through `TopPair.ιOfSubset` and
  -- `TopPair.singularChainComplexπOfSubset`, so that the conditions below hold by `rw`
  _root_.Homotopy.descCokernel₂
    (SSet.shuffleAlexanderWhitneyHomotopy (toSSet.obj X) (toSSet.obj Y) R S)
    (TopPair.singularChainComplexπOfSubset R A ⊗ₘ TopPair.singularChainComplexπOfSubset S B)
    (SSet.chainComplexMap (toSSet.map (TopPair.ιOfSubset A)) R ⊗ₘ
      𝟙 ((toSSet.obj Y).chainComplex S))
    (TopPair.singularChainComplexπOfSubset R A ⊗ₘ 𝟙 ((toSSet.obj Y).chainComplex S)) _
    (fun i ↦ (hS.map_of_exact (HomologicalComplex.eval C _ i)).gIsCokernel)
    (fun i j ↦ by
      have h := SSet.shuffleAlexanderWhitneyHomotopy_hom_naturality R S
        (toSSet.map (TopPair.ιOfSubset A)) (𝟙 (toSSet.obj Y)) i j
      simp only [CategoryTheory.Functor.map_id] at h
      rw [reassoc_of% h, ← comp_f, singularChainComplexπ_tensorHom_singularChainComplexπ_eq_comp,
        chainComplexMap_tensorHom_id_comp_singularChainComplexπ_tensorHom_id_assoc, zero_comp,
        zero_f, comp_zero])
    (𝟙 ((TopPair.ofSubset A).singularChainComplex R) ⊗ₘ
      SSet.chainComplexMap (toSSet.map (TopPair.ιOfSubset B)) S)
    (𝟙 ((TopPair.ofSubset A).singularChainComplex R) ⊗ₘ
      TopPair.singularChainComplexπOfSubset S B) _
    (fun i ↦ (hS₂.map_of_exact (HomologicalComplex.eval C _ i)).gIsCokernel)
    (TopPair.singularChainComplexπOfSubset R A ⊗ₘ
      𝟙 ((toSSet.obj (TopPair.ofSubset B).snd).chainComplex S))
    (fun i ↦ ((shortExact_tensorRightShortComplex_singularChainComplexShortComplex X
      (TopPair.ofSubset B).snd A R S).map_of_exact (HomologicalComplex.eval C _ i)).epi_g)
    (𝟙 ((toSSet.obj X).chainComplex R) ⊗ₘ
      SSet.chainComplexMap (toSSet.map (TopPair.ιOfSubset B)) S)
    (singularChainComplexπ_tensorHom_id_comp_id_tensorHom_chainComplexMap X Y A B R S)
    (fun i j ↦ by
      -- the naturality of the Eilenberg–Zilber homotopy along the inclusion of `B`
      have h := SSet.shuffleAlexanderWhitneyHomotopy_hom_naturality R S
        (𝟙 (toSSet.obj X)) (toSSet.map (TopPair.ιOfSubset B)) i j
      simp only [CategoryTheory.Functor.map_id] at h
      rw [reassoc_of% h, ← comp_f, singularChainComplexπ_tensorHom_singularChainComplexπ_eq_comp,
        ← singularChainComplexπ_tensorHom_id_comp_id_tensorHom_chainComplexMap_assoc,
        id_tensorHom_chainComplexMap_comp_id_tensorHom_singularChainComplexπ, comp_zero, zero_f,
        comp_zero])
    (by rw [← Category.assoc, ← singularChainComplexπ_tensorHom_singularChainComplexπ_eq_comp,
      singularChainComplexπ_tensorHom_singularChainComplexπ_shuffleAlexanderWhitneyPair,
      ← Category.assoc, shuffle_alexanderWhitney])
    (by rw [Category.comp_id, Category.id_comp,
      singularChainComplexπ_tensorHom_singularChainComplexπ_eq_comp])

end Homotopy

section Bilinear

variable (k : Type w) [CommRing k] (X Y : TopCat.{w}) (A : Set X) (B : Set Y)

/-- **The cross product of two pairs with coefficients in a commutative ring** `k`, as a morphism
`Hₚ(X, A; k) ⊗ H_q(Y, B; k) ⟶ Hₙ(X × Y, A × Y ∪ X × B; k)`, for `p + q = n`: the cross product of
the pairs, followed by the change of coefficients along the left unitor `k ⊗ k ≅ k`, which
multiplies them. -/
def singularHomologyCrossRelPairLinear (p q n : ℕ) (h : p + q = n) :
    (TopPair.ofSubset A).singularHomology (ModuleCat.of k k) p ⊗
        (TopPair.ofSubset B).singularHomology (ModuleCat.of k k) q ⟶
      (TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)).singularHomology
        (ModuleCat.of k k) n :=
  singularHomologyCrossRelPair X Y A B (ModuleCat.of k k) (ModuleCat.of k k) p q n h ≫
    (TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)).singularHomologyCoefficientMap
      (λ_ (𝟙_ (ModuleCat.{w} k))).hom n

/-- The cross product of two pairs with coefficients in `k` is the cross product of the pairs
followed by the change of coefficients along the unitor. The unitor is that of the monoidal unit
`𝟙_ (ModuleCat k)`, which is `ModuleCat.of k k` by definition. -/
theorem singularHomologyCrossRelPairLinear_def (p q n : ℕ) (h : p + q = n) :
    singularHomologyCrossRelPairLinear k X Y A B p q n h =
      singularHomologyCrossRelPair X Y A B (ModuleCat.of k k) (ModuleCat.of k k) p q n h ≫
        (TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)).singularHomologyCoefficientMap
          (λ_ (𝟙_ (ModuleCat.{w} k))).hom n :=
  (rfl)

/-- **The bilinear cross product of two pairs** with coefficients in a commutative ring `k`:
the `k`-bilinear map `Hₚ(X, A; k) × H_q(Y, B; k) → Hₙ(X × Y, A × Y ∪ X × B; k)`, for `p + q = n`,
which is `TopCat.singularHomologyCrossRelPairLinear` curried: the cross product of the pairs
followed by the identification `k ⊗ k ≅ k` of the coefficients by the left unitor. -/
def singularHomologyCrossRelPairBilinear (p q n : ℕ) (h : p + q = n) :
    ((TopPair.ofSubset A).singularHomology (ModuleCat.of k k) p : ModuleCat.{w} k) →ₗ[k]
      ((TopPair.ofSubset B).singularHomology (ModuleCat.of k k) q : ModuleCat.{w} k) →ₗ[k]
        ((TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)).singularHomology
          (ModuleCat.of k k) n : ModuleCat.{w} k) :=
  TensorProduct.curry (singularHomologyCrossRelPairLinear k X Y A B p q n h).hom

/-- On a pure tensor `a ⊗ b`, the cross product of two pairs with coefficients in `k` is the
bilinear cross product of `a` and `b`. -/
theorem singularHomologyCrossRelPairLinear_tmul (p q n : ℕ) (h : p + q = n)
    (a : ((TopPair.ofSubset A).singularHomology (ModuleCat.of k k) p : ModuleCat.{w} k))
    (b : ((TopPair.ofSubset B).singularHomology (ModuleCat.of k k) q : ModuleCat.{w} k)) :
    (singularHomologyCrossRelPairLinear k X Y A B p q n h).hom (a ⊗ₜ b) =
      singularHomologyCrossRelPairBilinear k X Y A B p q n h a b :=
  (rfl)

/-- The bilinear cross product of two pairs is the cross product of the pairs with coefficients
`𝟙_ (ModuleCat k)` followed by the change of coefficients along the unitor `k ⊗ k ≅ k`. -/
theorem singularHomologyCrossRelPairBilinear_apply (p q n : ℕ) (h : p + q = n)
    (a : ((TopPair.ofSubset A).singularHomology (ModuleCat.of k k) p : ModuleCat.{w} k))
    (b : ((TopPair.ofSubset B).singularHomology (ModuleCat.of k k) q : ModuleCat.{w} k)) :
    singularHomologyCrossRelPairBilinear k X Y A B p q n h a b =
      (TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)).singularHomologyCoefficientMap
        (λ_ (𝟙_ (ModuleCat.{w} k))).hom n
        (singularHomologyCrossRelPair X Y A B (𝟙_ (ModuleCat.{w} k)) (𝟙_ _) p q n h (a ⊗ₜ b)) :=
  (rfl)

variable {k X Y A B}

/-- **Naturality of the cross product of two pairs with coefficients in `k`** in maps of pairs
`f : (X, A) ⟶ (X', A')` and `g : (Y, B) ⟶ (Y', B')`: `f_* a × g_* b = (f × g)_* (a × b)`. -/
@[reassoc]
theorem singularHomologyCrossRelPairLinear_naturality {X' Y' : TopCat.{w}} {A' : Set X'}
    {B' : Set Y'} (f : X ⟶ X') (hf : Set.MapsTo f A A') (g : Y ⟶ Y') (hg : Set.MapsTo g B B')
    {p q n : ℕ} (h : p + q = n) :
    (TopPair.singularHomologyMap (TopPair.ofSubsetMap f hf) (ModuleCat.of k k) p ⊗ₘ
        TopPair.singularHomologyMap (TopPair.ofSubsetMap g hg) (ModuleCat.of k k) q) ≫
        singularHomologyCrossRelPairLinear k X' Y' A' B' p q n h =
      singularHomologyCrossRelPairLinear k X Y A B p q n h ≫
        TopPair.singularHomologyMap
          (TopPair.ofSubsetMap (f ⊗ₘ g) (mapsTo_tensorHom_preimage_union f g hf hg))
          (ModuleCat.of k k) n := by
  rw [singularHomologyCrossRelPairLinear_def, singularHomologyCrossRelPairLinear_def,
    singularHomologyCrossRelPair_naturality_assoc,
    TopPair.singularHomologyMap_singularHomologyCoefficientMap, Category.assoc]
  -- the coefficient map leaves the coefficients as `𝟙_ (ModuleCat k)`, the statement writes
  -- `ModuleCat.of k k`: the same module by definition
  rfl

/-- **Naturality of the bilinear cross product of two pairs** in maps of pairs
`f : (X, A) ⟶ (X', A')` and `g : (Y, B) ⟶ (Y', B')`: `(f × g)_* (a × b) = f_* a × g_* b`. -/
theorem singularHomologyCrossRelPairBilinear_naturality {X' Y' : TopCat.{w}} {A' : Set X'}
    {B' : Set Y'} (f : X ⟶ X') (hf : Set.MapsTo f A A') (g : Y ⟶ Y') (hg : Set.MapsTo g B B')
    {p q n : ℕ} (h : p + q = n)
    (a : ((TopPair.ofSubset A).singularHomology (ModuleCat.of k k) p : ModuleCat.{w} k))
    (b : ((TopPair.ofSubset B).singularHomology (ModuleCat.of k k) q : ModuleCat.{w} k)) :
    TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (f ⊗ₘ g) (mapsTo_tensorHom_preimage_union f g hf hg))
        (ModuleCat.of k k) n (singularHomologyCrossRelPairBilinear k X Y A B p q n h a b) =
      singularHomologyCrossRelPairBilinear k X' Y' A' B' p q n h
        (TopPair.singularHomologyMap (TopPair.ofSubsetMap f hf) (ModuleCat.of k k) p a)
        (TopPair.singularHomologyMap (TopPair.ofSubsetMap g hg) (ModuleCat.of k k) q b) :=
  (ConcreteCategory.congr_hom (singularHomologyCrossRelPairLinear_naturality f hf g hg h)
    (a ⊗ₜ b)).symm

end Bilinear

end TopCat
