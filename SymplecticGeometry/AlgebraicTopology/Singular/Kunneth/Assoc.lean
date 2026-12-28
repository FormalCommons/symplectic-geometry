/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.Kunneth.RelativePair
public import SymplecticGeometry.AlgebraicTopology.SimplicialSet.ShuffleAssoc
public import SymplecticGeometry.Topology.Category.TopPair
public import SymplecticGeometry.Topology.Category.TopCat.Monoidal
import SymplecticGeometry.Algebra.Homology.Monoidal.HomologyCrossHomotopy
import SymplecticGeometry.Algebra.Homology.Monoidal.SplitMono
import SymplecticGeometry.Algebra.Homology.Monoidal.Abelian

/-!
# Associativity of the homology cross product of pairs

For subsets `A ⊆ X`, `B ⊆ Y` and `D ⊆ Z` of topological spaces, the homology cross product of
pairs `TopCat.singularHomologyCrossRelPair` is associative
(`TopCat.singularHomologyCrossRelPair_assoc`): for `a ∈ Hₚ(X, A; R)`, `b ∈ H_q(Y, B; S)` and
`c ∈ H_r(Z, D; T)`, the map induced by the coefficient associator `(R ⊗ S) ⊗ T ≅ R ⊗ (S ⊗ T)`
and by the associator `(X × Y) × Z ≅ X × (Y × Z)`, a map of pairs
(`TopCat.mapsTo_associator_hom_preimage_union` in `Topology/Category/TopPair.lean`), sends
`(a × b) × c` to `a × (b × c)`, with no sign. For a coefficient object `R` with an associative
multiplication `μ : R ⊗ R ⟶ R`, applied after each cross product, the same holds without the
coefficient associator
(`TopCat.singularHomologyCrossRelPair_mul_assoc`), by the naturality of the cross product of
pairs in the coefficients (`TopCat.singularHomologyCrossRelPair_coefficient_naturality`). That
step is stated once, for any products into the homology of a pair that are associative up to
the coefficient associator and natural in the coefficients
(`TopPair.singularHomologyCoefficientMap_mul_assoc_of_assoc`), and both associativities after a
multiplication in this file are derived from it. With coefficients in a commutative ring `k`
and the unitor `k ⊗ k ≅ k` as multiplication, this gives the associativity of the bilinear
cross product of pairs (`TopCat.singularHomologyCrossRelPairBilinear_assoc`).

For points `x ∈ X`, `y ∈ Y` and `z ∈ Z` of spaces given as types, the cross product of the pairs
`(X, X ∖ {x})` and `(Y, Y ∖ {y})` followed by the map of pairs given by the identity of `X × Y`
(`TopPair.prodComplSingletonIso`) lands in the homology of `(X × Y, X × Y ∖ {(x, y)})`. This cross
product at complements of points is associative along the homeomorphism
`(X × Y) × Z ≃ₜ X × (Y × Z)`, for any coefficients
(`TopCat.singularHomologyCrossRelPair_compl_singleton_assoc`) and after an associative
multiplication of the coefficients
(`TopCat.singularHomologyCrossRelPair_compl_singleton_mul_assoc`): by the naturality of the
cross product of pairs in maps of pairs, the maps of pairs move to the end of both sides, where
the associativity of pairs applies; the remaining maps of pairs agree because the associator of
`TopCat` is that homeomorphism (`TopCat.tensorObjIsoProd_hom_whiskerRight_comp_ofHom_prodAssoc`).
Both the cross product of local homology at points
(`SymplecticGeometry.localHomologyMulCrossAt_assoc`) and the cross product of local homology at the
origin of a vector space (`TauCeti.singularHomologyComplZeroPairCross_assoc`) are derived from
these.

Tau Ceti proves the absolute statement `TopCat.singularHomologyCross_assoc` by cancelling the
isomorphism that the Alexander–Whitney map induces on homology. For pairs that argument would need
the relative Eilenberg–Zilber theorem `TopCat.quasiIso_shufflePair` of Tau Ceti's
`Singular/Kunneth/Pair.lean`. Here, instead, the two iterated shuffle maps are shown to be equal
at chain level. For spaces this is `TopCat.shuffle_assoc`, the simplicial equation
`SSet.shuffle_assoc` moved along the lax monoidal structure of `toSSet`. For pairs it is
`TopCat.shufflePair_assoc`: both sides, after the projection
`(C(X) ⊗ C(Y)) ⊗ C(Z) ⟶ (C(X, A) ⊗ C(Y, B)) ⊗ C(Z, D)`, are the sides of `TopCat.shuffle_assoc`
followed by the projection to the relative chains, and that projection is an epimorphism: it is
the composite of the cokernel maps of three short exact sequences, which bring in the subspaces
one factor at a time, as `TopCat.shufflePair` is built. On homology, the associativity of the
algebraic cross product and its naturality conclude
(`HomologicalComplex.homologyCross_homologyMap_assoc_of_homotopy`, applied to the homotopy that
the equation gives).

The homology step follows the proof of Tau Ceti's `TopCat.singularHomologyCross_assoc`
(`TauCeti/AlgebraicTopology/Singular/CrossProduct.lean`), with the chain-level equation in place
of the Alexander–Whitney map.

## Main results

* `TopCat.shuffle_assoc`: the two iterated shuffle maps of spaces are equal.
* `TopCat.shufflePair_assoc`: the two iterated shuffle maps of pairs are equal.
* `TopCat.singularHomologyCrossRelPair_assoc`: associativity of the cross product of pairs.
* `TopCat.singularHomologyCrossRelPair_mul_assoc`: the same, followed by an associative
  multiplication of the coefficients.
* `TopCat.singularHomologyCrossRelPairBilinear_assoc`: associativity of the bilinear cross
  product of pairs with coefficients in a commutative ring.
* `TopCat.singularHomologyCrossRelPair_compl_singleton_assoc`,
  `TopCat.singularHomologyCrossRelPair_compl_singleton_mul_assoc`: associativity of the cross
  product of pairs at complements of points, followed by the identification of the product of
  the pairs with the complement of a point of the product.
* `TopPair.singularHomologyCoefficientMap_mul_assoc_of_assoc`: associativity of products into the
  homology of a pair after an associative multiplication of the coefficients, from their
  associativity and their naturality in the coefficients.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.B, the cross product and
  its associativity.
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

section Absolute

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  [HasCoproducts.{w} C]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight T)]
  (X Y Z : TopCat.{w}) (R S T : C)

/-- The comparison of the two composites of lax monoidal structure maps of `toSSet`. -/
private lemma shuffle_whiskerRight_shuffle_eq :
    (shuffle X Y R S ▷ (toSSet.obj Z).chainComplex T) ≫ shuffle (X ⊗ Y) Z (R ⊗ S) T ≫
        ((SSet.chainComplexFunctor C).map (α_ R S T).hom).app (toSSet.obj ((X ⊗ Y) ⊗ Z)) ≫
          SSet.chainComplexMap (toSSet.map (α_ X Y Z).hom) (R ⊗ (S ⊗ T)) =
      ((SSet.shuffle (toSSet.obj X) (toSSet.obj Y) R S ▷ (toSSet.obj Z).chainComplex T) ≫
        SSet.shuffle (toSSet.obj X ⊗ toSSet.obj Y) (toSSet.obj Z) (R ⊗ S) T ≫
        ((SSet.chainComplexFunctor C).map (α_ R S T).hom).app
          ((toSSet.obj X ⊗ toSSet.obj Y) ⊗ toSSet.obj Z) ≫
        SSet.chainComplexMap (α_ (toSSet.obj X) (toSSet.obj Y) (toSSet.obj Z)).hom
          (R ⊗ (S ⊗ T))) ≫
      SSet.chainComplexMap (toSSet.obj X ◁ Functor.LaxMonoidal.μ toSSet Y Z ≫
        Functor.LaxMonoidal.μ toSSet X (Y ⊗ Z)) (R ⊗ (S ⊗ T)) := by
  have h₁ : (SSet.chainComplexMap (Functor.LaxMonoidal.μ toSSet X Y) (R ⊗ S) ▷
        (toSSet.obj Z).chainComplex T) ≫
        SSet.shuffle (toSSet.obj (X ⊗ Y)) (toSSet.obj Z) (R ⊗ S) T =
      SSet.shuffle (toSSet.obj X ⊗ toSSet.obj Y) (toSSet.obj Z) (R ⊗ S) T ≫
        SSet.chainComplexMap (Functor.LaxMonoidal.μ toSSet X Y ▷ toSSet.obj Z) ((R ⊗ S) ⊗ T) := by
    have := SSet.shuffle_naturality (R := R ⊗ S) (S := T) (Functor.LaxMonoidal.μ toSSet X Y)
      (𝟙 (toSSet.obj Z))
    rwa [SSet.chainComplexMap_id, tensorHom_id, tensorHom_id] at this
  have h₂ := Functor.LaxMonoidal.associativity toSSet X Y Z
  simp only [shuffle_def, comp_whiskerRight, Category.assoc]
  rw [reassoc_of% h₁]
  congr 2
  rw [← Functor.map_comp_assoc, NatTrans.naturality_assoc, ← Functor.map_comp,
    ← Functor.map_comp, Category.assoc, h₂]

/-- The second iterated shuffle map of spaces is that of the singular simplicial sets, followed by
the lax monoidal structure maps of `toSSet`. -/
private lemma whiskerLeft_shuffle_shuffle_eq :
    (α_ _ _ _).hom ≫ ((toSSet.obj X).chainComplex R ◁ shuffle Y Z S T) ≫
        shuffle X (Y ⊗ Z) R (S ⊗ T) =
      ((α_ _ _ _).hom ≫ ((toSSet.obj X).chainComplex R ◁
          SSet.shuffle (toSSet.obj Y) (toSSet.obj Z) S T) ≫
        SSet.shuffle (toSSet.obj X) (toSSet.obj Y ⊗ toSSet.obj Z) R (S ⊗ T)) ≫
      SSet.chainComplexMap (toSSet.obj X ◁ Functor.LaxMonoidal.μ toSSet Y Z ≫
        Functor.LaxMonoidal.μ toSSet X (Y ⊗ Z)) (R ⊗ (S ⊗ T)) := by
  have h₁ : ((toSSet.obj X).chainComplex R ◁
        SSet.chainComplexMap (Functor.LaxMonoidal.μ toSSet Y Z) (S ⊗ T)) ≫
        SSet.shuffle (toSSet.obj X) (toSSet.obj (Y ⊗ Z)) R (S ⊗ T) =
      SSet.shuffle (toSSet.obj X) (toSSet.obj Y ⊗ toSSet.obj Z) R (S ⊗ T) ≫
        SSet.chainComplexMap (toSSet.obj X ◁ Functor.LaxMonoidal.μ toSSet Y Z) (R ⊗ (S ⊗ T)) := by
    have := SSet.shuffle_naturality (R := R) (S := S ⊗ T) (𝟙 (toSSet.obj X))
      (Functor.LaxMonoidal.μ toSSet Y Z)
    rwa [SSet.chainComplexMap_id, id_tensorHom, id_tensorHom] at this
  simp only [shuffle_def, whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% h₁, ← Functor.map_comp]

/-- **Associativity of the shuffle map of spaces.** The two iterated shuffle maps
`(C(X; R) ⊗ C(Y; S)) ⊗ C(Z; T) ⟶ C(X × (Y × Z); R ⊗ (S ⊗ T))` are equal: the shuffle map of
`X × Y` followed by that of `(X × Y) × Z`, the coefficient associator and the map induced by the
associator `(X × Y) × Z ≅ X × (Y × Z)`, and the associator of chain complexes followed by the
shuffle map of `Y × Z` and that of `X × (Y × Z)`. -/
@[reassoc]
theorem shuffle_assoc :
    (shuffle X Y R S ▷ (toSSet.obj Z).chainComplex T) ≫ shuffle (X ⊗ Y) Z (R ⊗ S) T ≫
        ((SSet.chainComplexFunctor C).map (α_ R S T).hom).app (toSSet.obj ((X ⊗ Y) ⊗ Z)) ≫
          SSet.chainComplexMap (toSSet.map (α_ X Y Z).hom) (R ⊗ (S ⊗ T)) =
      (α_ ((toSSet.obj X).chainComplex R) ((toSSet.obj Y).chainComplex S)
          ((toSSet.obj Z).chainComplex T)).hom ≫ ((toSSet.obj X).chainComplex R ◁ shuffle Y Z S T) ≫
        shuffle X (Y ⊗ Z) R (S ⊗ T) := by
  rw [shuffle_whiskerRight_shuffle_eq, whiskerLeft_shuffle_shuffle_eq, SSet.shuffle_assoc]

end Absolute

section CoefficientMap

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  [CategoryWithHomology C] [MonoidalCategory C]

/-- **Associativity after an associative multiplication of the coefficients.** Let
`μ : R ⊗ R ⟶ R` be associative, `(μ ▷ R) ≫ μ = (α_ R R R).hom ≫ (R ◁ μ) ≫ μ`. Take products
`xab : a ⊗ b ⟶ ab₂` and `xbc : b ⊗ c ⟶ bc₂`, followed by maps `mab : ab₂ ⟶ ab` and
`mbc : bc₂ ⟶ bc`, and products `xl₂`, `xl` of `ab₂` and `ab` with `c`, and `xr₂`, `xr` of `a`
with `bc₂` and `bc`, into the homology `Hₙ(P; -)` of a pair, with coefficients `(R ⊗ R) ⊗ R`,
`R ⊗ R`, `R ⊗ (R ⊗ R)` and `R ⊗ R`. If `mab` and `mbc` correspond to `μ ▷ R` and `R ◁ μ`
under these products, and the products are associative up to the coefficient associator, then
they are associative once the coefficients are multiplied by `μ`. -/
theorem _root_.TopPair.singularHomologyCoefficientMap_mul_assoc_of_assoc {R : C}
    (μ : R ⊗ R ⟶ R) (hμ : (μ ▷ R) ≫ μ = (α_ R R R).hom ≫ (R ◁ μ) ≫ μ) (P : TopPair.{w})
    (n : ℕ) {a b c ab₂ ab bc₂ bc : C} (xab : a ⊗ b ⟶ ab₂) (mab : ab₂ ⟶ ab)
    (xbc : b ⊗ c ⟶ bc₂) (mbc : bc₂ ⟶ bc)
    (xl₂ : ab₂ ⊗ c ⟶ P.singularHomology ((R ⊗ R) ⊗ R) n)
    (xl : ab ⊗ c ⟶ P.singularHomology (R ⊗ R) n)
    (hl : (mab ▷ c) ≫ xl = xl₂ ≫ P.singularHomologyCoefficientMap (μ ▷ R) n)
    (xr₂ : a ⊗ bc₂ ⟶ P.singularHomology (R ⊗ (R ⊗ R)) n)
    (xr : a ⊗ bc ⟶ P.singularHomology (R ⊗ R) n)
    (hr : (a ◁ mbc) ≫ xr = xr₂ ≫ P.singularHomologyCoefficientMap (R ◁ μ) n)
    (h : (xab ▷ c) ≫ xl₂ ≫ P.singularHomologyCoefficientMap (α_ R R R).hom n =
      (α_ a b c).hom ≫ (a ◁ xbc) ≫ xr₂) :
    ((xab ≫ mab) ▷ c) ≫ xl ≫ P.singularHomologyCoefficientMap μ n =
      (α_ a b c).hom ≫ (a ◁ (xbc ≫ mbc)) ≫ xr ≫ P.singularHomologyCoefficientMap μ n := by
  rw [comp_whiskerRight_assoc, reassoc_of% hl, ← TopPair.singularHomologyCoefficientMap_comp, hμ]
  simp only [TopPair.singularHomologyCoefficientMap_comp]
  rw [reassoc_of% h, whiskerLeft_comp_assoc, reassoc_of% hr]

end CoefficientMap

section Relative

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [HasCoproducts.{w} C]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight T)]

open scoped ChainComplex

variable (X Y Z : TopCat.{w}) (A : Set X) (B : Set Y) (D : Set Z)

variable (R S T : C)

/-- On `(C(X; R) ⊗ C(Y; S)) ⊗ C(Z; T)`, the first iterated shuffle map of the pairs, followed by
the coefficient associator and the associator of the spaces, is the first iterated shuffle map
of the spaces followed by the projection to the relative chains. -/
private theorem singularChainComplexπ_tensorHom_shufflePair_assoc_left :
    ((TopPair.singularChainComplexπOfSubset R A ⊗ₘ TopPair.singularChainComplexπOfSubset S B) ⊗ₘ
          TopPair.singularChainComplexπOfSubset T D) ≫
      (shufflePair X Y A B R S ▷ (TopPair.ofSubset D).singularChainComplex T) ≫
        shufflePair (X ⊗ Y) Z (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B) D (R ⊗ S) T ≫
          ((SSetPair.chainComplexFunctor C).map (α_ R S T).hom).app (TopPair.toSSetPair.obj
            (TopPair.ofSubset (fst (X ⊗ Y) Z ⁻¹' (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B) ∪
              snd (X ⊗ Y) Z ⁻¹' D))) ≫
            TopPair.singularChainComplexMap (TopPair.ofSubsetMap (α_ X Y Z).hom
              (mapsTo_associator_hom_preimage_union X Y Z A B D)) (R ⊗ (S ⊗ T)) =
      ((shuffle X Y R S ▷ (toSSet.obj Z).chainComplex T) ≫ shuffle (X ⊗ Y) Z (R ⊗ S) T ≫
        ((SSet.chainComplexFunctor C).map (α_ R S T).hom).app (toSSet.obj ((X ⊗ Y) ⊗ Z)) ≫
          SSet.chainComplexMap (toSSet.map (α_ X Y Z).hom) (R ⊗ (S ⊗ T))) ≫
        TopPair.singularChainComplexπOfSubset (R ⊗ (S ⊗ T))
          (fst X (Y ⊗ Z) ⁻¹' A ∪ snd X (Y ⊗ Z) ⁻¹' (fst Y Z ⁻¹' B ∪ snd Y Z ⁻¹' D)) := by
  rw [tensorHom_comp_whiskerRight_assoc,
    singularChainComplexπOfSubset_tensorHom_singularChainComplexπOfSubset_shufflePair,
    ← whiskerRight_comp_tensorHom_assoc,
    singularChainComplexπOfSubset_tensorHom_singularChainComplexπOfSubset_shufflePair_assoc,
    ← TopPair.singularChainComplexπOfSubset_coefficient_naturality_assoc,
    ← TopPair.singularChainComplexπOfSubset_naturality]
  simp only [Category.assoc]

/-- On `(C(X; R) ⊗ C(Y; S)) ⊗ C(Z; T)`, the second iterated shuffle map of the pairs is the second
iterated shuffle map of the spaces followed by the projection to the relative chains. -/
private theorem singularChainComplexπ_tensorHom_shufflePair_assoc_right :
    ((TopPair.singularChainComplexπOfSubset R A ⊗ₘ TopPair.singularChainComplexπOfSubset S B) ⊗ₘ
          TopPair.singularChainComplexπOfSubset T D) ≫
      (α_ ((TopPair.ofSubset A).singularChainComplex R)
        ((TopPair.ofSubset B).singularChainComplex S)
        ((TopPair.ofSubset D).singularChainComplex T)).hom ≫
        ((TopPair.ofSubset A).singularChainComplex R ◁ shufflePair Y Z B D S T) ≫
          shufflePair X (Y ⊗ Z) A (fst Y Z ⁻¹' B ∪ snd Y Z ⁻¹' D) R (S ⊗ T) =
      ((α_ ((toSSet.obj X).chainComplex R) ((toSSet.obj Y).chainComplex S)
          ((toSSet.obj Z).chainComplex T)).hom ≫
        ((toSSet.obj X).chainComplex R ◁ shuffle Y Z S T) ≫ shuffle X (Y ⊗ Z) R (S ⊗ T)) ≫
        TopPair.singularChainComplexπOfSubset (R ⊗ (S ⊗ T))
          (fst X (Y ⊗ Z) ⁻¹' A ∪ snd X (Y ⊗ Z) ⁻¹' (fst Y Z ⁻¹' B ∪ snd Y Z ⁻¹' D)) := by
  rw [associator_naturality_assoc, tensorHom_comp_whiskerLeft_assoc,
    singularChainComplexπOfSubset_tensorHom_singularChainComplexπOfSubset_shufflePair,
    ← whiskerLeft_comp_tensorHom_assoc,
    singularChainComplexπOfSubset_tensorHom_singularChainComplexπOfSubset_shufflePair]
  simp only [Category.assoc]

/-- The short complex `(C(A) ⊗ C(Y)) ⊗ C(Z) ⟶ (C(X) ⊗ C(Y)) ⊗ C(Z) ⟶ (C(X, A) ⊗ C(Y)) ⊗ C(Z)`. -/
private abbrev shortComplex₁ (Y' : TopCat.{w}) : ShortComplex (ChainComplex C ℕ) :=
  tensorRightShortComplex ((toSSet.obj Z).chainComplex T)
    (tensorRightShortComplex ((toSSet.obj Y').chainComplex S)
      ((TopPair.ofSubset A).singularChainComplexShortComplex R))

/-- The short complex
`(C(X, A) ⊗ C(B)) ⊗ C(Z) ⟶ (C(X, A) ⊗ C(Y)) ⊗ C(Z) ⟶ (C(X, A) ⊗ C(Y, B)) ⊗ C(Z)`. -/
private abbrev shortComplex₂ (Z' : TopCat.{w}) : ShortComplex (ChainComplex C ℕ) :=
  tensorRightShortComplex ((toSSet.obj Z').chainComplex T)
    (tensorLeftShortComplex ((TopPair.ofSubset A).singularChainComplex R)
      ((TopPair.ofSubset B).singularChainComplexShortComplex S))

/-- The short complex
`(C(X, A) ⊗ C(Y, B)) ⊗ C(D) ⟶ (C(X, A) ⊗ C(Y, B)) ⊗ C(Z) ⟶ (C(X, A) ⊗ C(Y, B)) ⊗ C(Z, D)`. -/
private abbrev shortComplex₃ : ShortComplex (ChainComplex C ℕ) :=
  tensorLeftShortComplex
    ((TopPair.ofSubset A).singularChainComplex R ⊗ (TopPair.ofSubset B).singularChainComplex S)
    ((TopPair.ofSubset D).singularChainComplexShortComplex T)

omit [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight T)] in
private theorem shortExact_shortComplex₁ (Y' : TopCat.{w}) :
    (shortComplex₁ X Z A R S T Y').ShortExact := by
  have (q : ℕ) : IsSplitMono (Hom.f (𝟙 ((toSSet.obj Y').chainComplex S)) q) := by
    rw [id_f]
    infer_instance
  have (p : ℕ) := isSplitMono_tensorHom_f
    ((TopPair.ofSubset A).singularChainComplexShortComplex R).f
    (𝟙 ((toSSet.obj Y').chainComplex S)) p
  exact shortExact_tensorRightShortComplex _ _
    (shortExact_tensorRightShortComplex_singularChainComplexShortComplex X Y' A R S)

omit [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight T)] in
private theorem shortExact_shortComplex₂ (Z' : TopCat.{w}) :
    (shortComplex₂ X Y A B R S T Z').ShortExact := by
  have (q : ℕ) : IsSplitMono (Hom.f (𝟙 ((TopPair.ofSubset A).singularChainComplex R)) q) := by
    rw [id_f]
    infer_instance
  have (p : ℕ) := isSplitMono_tensorHom_f (𝟙 ((TopPair.ofSubset A).singularChainComplex R))
    ((TopPair.ofSubset B).singularChainComplexShortComplex S).f p
  exact shortExact_tensorRightShortComplex _ _
    (shortExact_tensorLeftShortComplex_singularChainComplexShortComplex X Y A B R S)

omit [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight T)] in
private theorem shortExact_shortComplex₃ :
    (shortComplex₃ X Y Z A B D R S T).ShortExact :=
  shortExact_tensorLeftShortComplex _
    ((TopPair.ofSubset D).shortExact_singularChainComplexShortComplex T)

omit [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight T)] in
/-- The three projections of the short exact sequences compose to the projection
`(C(X) ⊗ C(Y)) ⊗ C(Z) ⟶ (C(X, A) ⊗ C(Y, B)) ⊗ C(Z, D)`. -/
@[reassoc]
private theorem singularChainComplexπ_tensorHom_id_comp_id_tensorHom_singularChainComplexπ_comp :
    ((TopPair.singularChainComplexπOfSubset R A ⊗ₘ 𝟙 ((toSSet.obj Y).chainComplex S)) ⊗ₘ
        𝟙 ((toSSet.obj Z).chainComplex T)) ≫
      ((𝟙 ((TopPair.ofSubset A).singularChainComplex R) ⊗ₘ
          TopPair.singularChainComplexπOfSubset S B) ⊗ₘ 𝟙 ((toSSet.obj Z).chainComplex T)) ≫
        (𝟙 ((TopPair.ofSubset A).singularChainComplex R ⊗
          (TopPair.ofSubset B).singularChainComplex S) ⊗ₘ
          TopPair.singularChainComplexπOfSubset T D) =
      (TopPair.singularChainComplexπOfSubset R A ⊗ₘ TopPair.singularChainComplexπOfSubset S B) ⊗ₘ
        TopPair.singularChainComplexπOfSubset T D := by
  simp only [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]

/-- **Associativity of the shuffle map of pairs.** For subsets `A ⊆ X`, `B ⊆ Y` and `D ⊆ Z`,
the two iterated shuffle maps
`(C(X, A; R) ⊗ C(Y, B; S)) ⊗ C(Z, D; T) ⟶ C(X × (Y × Z), A × (Y × Z) ∪ X × (B × Z ∪ Y × D))`
are equal: the shuffle map of the pairs `(X, A)` and `(Y, B)`, followed by that of the product
pair with `(Z, D)`, the coefficient associator and the map of pairs induced by the associator of
the spaces, and the associator of chain complexes followed by the shuffle map of `(Y, B)` and
`(Z, D)` and that of `(X, A)` with the product pair. -/
@[reassoc]
theorem shufflePair_assoc :
    (shufflePair X Y A B R S ▷ (TopPair.ofSubset D).singularChainComplex T) ≫
        shufflePair (X ⊗ Y) Z (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B) D (R ⊗ S) T ≫
          ((SSetPair.chainComplexFunctor C).map (α_ R S T).hom).app (TopPair.toSSetPair.obj
            (TopPair.ofSubset (fst (X ⊗ Y) Z ⁻¹' (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B) ∪
              snd (X ⊗ Y) Z ⁻¹' D))) ≫
            TopPair.singularChainComplexMap (TopPair.ofSubsetMap (α_ X Y Z).hom
              (mapsTo_associator_hom_preimage_union X Y Z A B D)) (R ⊗ (S ⊗ T)) =
      (α_ ((TopPair.ofSubset A).singularChainComplex R)
          ((TopPair.ofSubset B).singularChainComplex S)
          ((TopPair.ofSubset D).singularChainComplex T)).hom ≫
        ((TopPair.ofSubset A).singularChainComplex R ◁ shufflePair Y Z B D S T) ≫
          shufflePair X (Y ⊗ Z) A (fst Y Z ⁻¹' B ∪ snd Y Z ⁻¹' D) R (S ⊗ T) := by
  -- the projection `(C(X) ⊗ C(Y)) ⊗ C(Z) ⟶ (C(X, A) ⊗ C(Y, B)) ⊗ C(Z, D)` is an epimorphism,
  -- as the composite of the cokernel maps of three short exact sequences
  have : Epi ((TopPair.singularChainComplexπOfSubset R A ⊗ₘ
      TopPair.singularChainComplexπOfSubset S B) ⊗ₘ TopPair.singularChainComplexπOfSubset T D) := by
    rw [← singularChainComplexπ_tensorHom_id_comp_id_tensorHom_singularChainComplexπ_comp]
    exact epi_comp' (shortExact_shortComplex₁ X Z A R S T Y).epi_g
      (epi_comp' (shortExact_shortComplex₂ X Y A B R S T Z).epi_g
        (shortExact_shortComplex₃ X Y Z A B D R S T).epi_g)
  rw [← cancel_epi ((TopPair.singularChainComplexπOfSubset R A ⊗ₘ
      TopPair.singularChainComplexπOfSubset S B) ⊗ₘ TopPair.singularChainComplexπOfSubset T D),
    singularChainComplexπ_tensorHom_shufflePair_assoc_left,
    singularChainComplexπ_tensorHom_shufflePair_assoc_right, shuffle_assoc]

variable [∀ T : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft T)]
  [∀ T : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight T)]
  (p q r pq qr n : ℕ) (hpq : p + q = pq) (hqr : q + r = qr) (hn : pq + r = n) (hn' : p + qr = n)

/-- **Associativity of the homology cross product of pairs.** For subsets `A ⊆ X`, `B ⊆ Y` and
`D ⊆ Z` and classes `a ∈ Hₚ(X, A; R)`, `b ∈ H_q(Y, B; S)` and `c ∈ H_r(Z, D; T)`, the map
induced by the coefficient associator `(R ⊗ S) ⊗ T ≅ R ⊗ (S ⊗ T)` and by the associator
`(X × Y) × Z ≅ X × (Y × Z)`, a map of pairs, sends `(a × b) × c` to `a × (b × c)`, with no
sign. -/
@[reassoc]
theorem singularHomologyCrossRelPair_assoc :
    singularHomologyCrossRelPair X Y A B R S p q pq hpq ▷
        (TopPair.ofSubset D).singularHomology T r ≫
      singularHomologyCrossRelPair (X ⊗ Y) Z (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B) D (R ⊗ S) T
          pq r n hn ≫
        (TopPair.ofSubset (fst (X ⊗ Y) Z ⁻¹' (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B) ∪
            snd (X ⊗ Y) Z ⁻¹' D)).singularHomologyCoefficientMap (α_ R S T).hom n ≫
          TopPair.singularHomologyMap (TopPair.ofSubsetMap (α_ X Y Z).hom
            (mapsTo_associator_hom_preimage_union X Y Z A B D)) (R ⊗ (S ⊗ T)) n =
      (α_ _ _ _).hom ≫
        (TopPair.ofSubset A).singularHomology R p ◁
          singularHomologyCrossRelPair Y Z B D S T q r qr hqr ≫
        singularHomologyCrossRelPair X (Y ⊗ Z) A (fst Y Z ⁻¹' B ∪ snd Y Z ⁻¹' D) R (S ⊗ T)
          p qr n hn' := by
  have := homologyCross_homologyMap_assoc_of_homotopy (shufflePair X Y A B R S)
    (shufflePair (X ⊗ Y) Z (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B) D (R ⊗ S) T ≫
      ((SSetPair.chainComplexFunctor C).map (α_ R S T).hom).app (TopPair.toSSetPair.obj
        (TopPair.ofSubset (fst (X ⊗ Y) Z ⁻¹' (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B) ∪
          snd (X ⊗ Y) Z ⁻¹' D))) ≫
        TopPair.singularChainComplexMap (TopPair.ofSubsetMap (α_ X Y Z).hom
          (mapsTo_associator_hom_preimage_union X Y Z A B D)) (R ⊗ (S ⊗ T)))
    (shufflePair Y Z B D S T) (shufflePair X (Y ⊗ Z) A (fst Y Z ⁻¹' B ∪ snd Y Z ⁻¹' D) R (S ⊗ T))
    (_root_.Homotopy.ofEq (shufflePair_assoc X Y Z A B D R S T)) p q r pq qr n hpq hqr hn hn'
  simp only [homologyMap_comp] at this
  simp only [singularHomologyCrossRelPair_def, TopPair.singularHomologyCoefficientMap_def,
    Category.assoc]
  exact this

variable {R} in
/-- **Associativity of the cross product of pairs followed by a multiplication.** Let
`μ : R ⊗ R ⟶ R` be associative, `(μ ▷ R) ≫ μ = (α_ R R R).hom ≫ (R ◁ μ) ≫ μ`, and write `a × b`
for the cross product of pairs with coefficients in `R` followed by the map induced by `μ`. Then
the map of pairs induced by the associator `(X × Y) × Z ≅ X × (Y × Z)` sends `(a × b) × c` to
`a × (b × c)`. -/
theorem singularHomologyCrossRelPair_mul_assoc (μ : R ⊗ R ⟶ R)
    (hμ : (μ ▷ R) ≫ μ = (α_ R R R).hom ≫ (R ◁ μ) ≫ μ) :
    (singularHomologyCrossRelPair X Y A B R R p q pq hpq ≫
        (TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)).singularHomologyCoefficientMap μ pq) ▷
        (TopPair.ofSubset D).singularHomology R r ≫
      singularHomologyCrossRelPair (X ⊗ Y) Z (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B) D R R pq r n hn ≫
        (TopPair.ofSubset (fst (X ⊗ Y) Z ⁻¹' (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B) ∪
            snd (X ⊗ Y) Z ⁻¹' D)).singularHomologyCoefficientMap μ n ≫
          TopPair.singularHomologyMap (TopPair.ofSubsetMap (α_ X Y Z).hom
            (mapsTo_associator_hom_preimage_union X Y Z A B D)) R n =
      (α_ _ _ _).hom ≫
        (TopPair.ofSubset A).singularHomology R p ◁
          (singularHomologyCrossRelPair Y Z B D R R q r qr hqr ≫
            (TopPair.ofSubset (fst Y Z ⁻¹' B ∪ snd Y Z ⁻¹' D)).singularHomologyCoefficientMap
              μ qr) ≫
        singularHomologyCrossRelPair X (Y ⊗ Z) A (fst Y Z ⁻¹' B ∪ snd Y Z ⁻¹' D) R R p qr n hn' ≫
          (TopPair.ofSubset (fst X (Y ⊗ Z) ⁻¹' A ∪
            snd X (Y ⊗ Z) ⁻¹' (fst Y Z ⁻¹' B ∪ snd Y Z ⁻¹' D))).singularHomologyCoefficientMap
              μ n := by
  have h₁ := singularHomologyCrossRelPair_coefficient_naturality
    (A := fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B) (B := D) (p := pq) (q := r) (n := n) (h := hn) μ (𝟙 R)
  have h₂ := singularHomologyCrossRelPair_coefficient_naturality (A := A)
    (B := fst Y Z ⁻¹' B ∪ snd Y Z ⁻¹' D) (p := p) (q := qr) (n := n) (h := hn') (𝟙 R) μ
  simp only [TopPair.singularHomologyCoefficientMap_id, tensorHom_id, id_tensorHom] at h₁ h₂
  have h₃ := singularHomologyCrossRelPair_assoc X Y Z A B D R R R p q r pq qr n hpq hqr hn hn'
  -- Apply the general statement, with the map of pairs induced by the associator absorbed into
  -- the products on the left; the coefficient maps commute with it.
  have key := TopPair.singularHomologyCoefficientMap_mul_assoc_of_assoc μ hμ _ n
    (singularHomologyCrossRelPair X Y A B R R p q pq hpq)
    ((TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)).singularHomologyCoefficientMap μ pq)
    (singularHomologyCrossRelPair Y Z B D R R q r qr hqr)
    ((TopPair.ofSubset (fst Y Z ⁻¹' B ∪ snd Y Z ⁻¹' D)).singularHomologyCoefficientMap μ qr)
    (singularHomologyCrossRelPair (X ⊗ Y) Z (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B) D (R ⊗ R) R
        pq r n hn ≫
      TopPair.singularHomologyMap (TopPair.ofSubsetMap (α_ X Y Z).hom
        (mapsTo_associator_hom_preimage_union X Y Z A B D)) ((R ⊗ R) ⊗ R) n)
    (singularHomologyCrossRelPair (X ⊗ Y) Z (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B) D R R pq r n hn ≫
      TopPair.singularHomologyMap (TopPair.ofSubsetMap (α_ X Y Z).hom
        (mapsTo_associator_hom_preimage_union X Y Z A B D)) (R ⊗ R) n)
    (by simp only [Category.assoc, TopPair.singularHomologyMap_singularHomologyCoefficientMap,
      reassoc_of% h₁])
    (singularHomologyCrossRelPair X (Y ⊗ Z) A (fst Y Z ⁻¹' B ∪ snd Y Z ⁻¹' D) R (R ⊗ R)
      p qr n hn')
    (singularHomologyCrossRelPair X (Y ⊗ Z) A (fst Y Z ⁻¹' B ∪ snd Y Z ⁻¹' D) R R p qr n hn') h₂
    (by simpa only [Category.assoc, TopPair.singularHomologyMap_singularHomologyCoefficientMap]
      using h₃)
  simpa only [Category.assoc, TopPair.singularHomologyMap_singularHomologyCoefficientMap] using key

end Relative

section Bilinear

variable {k : Type w} [CommRing k] {X Y Z : TopCat.{w}} {A : Set X} {B : Set Y} {D : Set Z}
  {p q r pq qr n : ℕ}

/-- **Associativity of the bilinear cross product of pairs.** With coefficients in a commutative
ring `k`, for `a ∈ Hₚ(X, A; k)`, `b ∈ H_q(Y, B; k)` and `c ∈ H_r(Z, D; k)`, the map of pairs
induced by the associator `(X × Y) × Z ≅ X × (Y × Z)` sends `(a × b) × c` to `a × (b × c)`. -/
theorem singularHomologyCrossRelPairBilinear_assoc (hpq : p + q = pq) (hqr : q + r = qr)
    (hn : pq + r = n) (hn' : p + qr = n)
    (a : ((TopPair.ofSubset A).singularHomology (ModuleCat.of k k) p : ModuleCat.{w} k))
    (b : ((TopPair.ofSubset B).singularHomology (ModuleCat.of k k) q : ModuleCat.{w} k))
    (c : ((TopPair.ofSubset D).singularHomology (ModuleCat.of k k) r : ModuleCat.{w} k)) :
    TopPair.singularHomologyMap (TopPair.ofSubsetMap (α_ X Y Z).hom
        (mapsTo_associator_hom_preimage_union X Y Z A B D)) (ModuleCat.of k k) n
        (singularHomologyCrossRelPairBilinear k (X ⊗ Y) Z (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B) D
          pq r n hn (singularHomologyCrossRelPairBilinear k X Y A B p q pq hpq a b) c) =
      singularHomologyCrossRelPairBilinear k X (Y ⊗ Z) A (fst Y Z ⁻¹' B ∪ snd Y Z ⁻¹' D)
        p qr n hn' a (singularHomologyCrossRelPairBilinear k Y Z B D q r qr hqr b c) := by
  have key := ConcreteCategory.congr_hom (singularHomologyCrossRelPair_mul_assoc X Y Z A B D
    p q r pq qr n hpq hqr hn hn' (R := 𝟙_ (ModuleCat.{w} k)) (λ_ (𝟙_ (ModuleCat.{w} k))).hom
    (by monoidal)) ((a ⊗ₜ b) ⊗ₜ c)
  simp only [ConcreteCategory.comp_apply] at key
  rw [ModuleCat.MonoidalCategory.whiskerRight_apply,
    ModuleCat.MonoidalCategory.associator_hom_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply] at key
  simp only [ConcreteCategory.comp_apply] at key
  rw [singularHomologyCrossRelPairBilinear_apply, singularHomologyCrossRelPairBilinear_apply,
    singularHomologyCrossRelPairBilinear_apply, singularHomologyCrossRelPairBilinear_apply]
  -- `key` is stated with the coefficients `𝟙_ (ModuleCat k)` and the goal with
  -- `ModuleCat.of k k`; they agree only up to unfolding, so `exact` closes it where `rw` cannot.
  exact key

end Bilinear

section ComplSingleton

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [HasCoproducts.{w} C]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight T)]
  [∀ T : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft T)]
  [∀ T : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight T)]
  {X Y Z : Type w} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  (x : X) (y : Y) (z : Z)
  (p q r pq qr n : ℕ) (hpq : p + q = pq) (hqr : q + r = qr) (hn : pq + r = n) (hn' : p + qr = n)

/-- **Associativity of the cross product of pairs at complements of points.** Write `a × b` for
the cross product of the pairs `(X, X ∖ {x})` and `(Y, Y ∖ {y})`
(`TopCat.singularHomologyCrossRelPair`) followed by the map of pairs given by the identity of
`X × Y` (`TopPair.prodComplSingletonIso`), which lands in
`Hₙ(X × Y, X × Y ∖ {(x, y)}; R ⊗ S)`. Then for `a ∈ Hₚ(X, X ∖ {x}; R)`,
`b ∈ H_q(Y, Y ∖ {y}; S)` and `c ∈ H_r(Z, Z ∖ {z}; T)`, the map induced by the coefficient
associator `(R ⊗ S) ⊗ T ≅ R ⊗ (S ⊗ T)` and by the homeomorphism
`(X × Y) × Z ≃ₜ X × (Y × Z)` sends `(a × b) × c` to `a × (b × c)`, with no sign. -/
@[reassoc]
theorem singularHomologyCrossRelPair_compl_singleton_assoc (R S T : C) :
    (singularHomologyCrossRelPair (of X) (of Y) {x}ᶜ {y}ᶜ R S p q pq hpq ≫
        TopPair.singularHomologyMap (TopPair.prodComplSingletonIso x y).hom (R ⊗ S) pq) ▷
        (TopPair.ofSubset ({z}ᶜ : Set (of Z))).singularHomology T r ≫
      singularHomologyCrossRelPair (of (X × Y)) (of Z) {(x, y)}ᶜ {z}ᶜ (R ⊗ S) T pq r n hn ≫
        TopPair.singularHomologyMap (TopPair.prodComplSingletonIso (x, y) z).hom ((R ⊗ S) ⊗ T) n ≫
        (TopPair.ofSubset ({((x, y), z)}ᶜ : Set (of ((X × Y) × Z)))).singularHomologyCoefficientMap
          (α_ R S T).hom n ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetMap _
          (mapsTo_prodAssoc_compl_singleton x y z)) (R ⊗ (S ⊗ T)) n =
      (α_ _ _ _).hom ≫
        (TopPair.ofSubset ({x}ᶜ : Set (of X))).singularHomology R p ◁
          (singularHomologyCrossRelPair (of Y) (of Z) {y}ᶜ {z}ᶜ S T q r qr hqr ≫
            TopPair.singularHomologyMap (TopPair.prodComplSingletonIso y z).hom (S ⊗ T) qr) ≫
        singularHomologyCrossRelPair (of X) (of (Y × Z)) {x}ᶜ {(y, z)}ᶜ R (S ⊗ T) p qr n hn' ≫
          TopPair.singularHomologyMap (TopPair.prodComplSingletonIso x (y, z)).hom (R ⊗ (S ⊗ T))
            n := by
  simp only [TopPair.prodComplSingletonIso_hom]
  -- The cross products of pairs are natural in the maps that identify the subspaces with the
  -- complements of points, the identity on the other factor.
  have hZ : Set.MapsTo (𝟙 (of Z)) ({z}ᶜ : Set (of Z)) {z}ᶜ := fun _ h ↦ h
  have hX : Set.MapsTo (𝟙 (of X)) ({x}ᶜ : Set (of X)) {x}ᶜ := fun _ h ↦ h
  have hnatL := singularHomologyCrossRelPair_naturality (of X ⊗ of Y) (of Z) _ ({z}ᶜ : Set (of Z))
    (R ⊗ S) T pq r n hn (A' := ({(x, y)}ᶜ : Set (of (X × Y)))) (tensorObjIsoProd X Y).hom
    (mapsTo_preimage_fst_compl_union_preimage_snd_compl x y) (𝟙 _) hZ
  have hnatR := singularHomologyCrossRelPair_naturality (of X) (of Y ⊗ of Z) ({x}ᶜ : Set (of X)) _
    R (S ⊗ T) p qr n hn' (B' := ({(y, z)}ᶜ : Set (of (Y × Z)))) (𝟙 _) hX
    (tensorObjIsoProd Y Z).hom (mapsTo_preimage_fst_compl_union_preimage_snd_compl y z)
  simp only [TopPair.ofSubsetMap_id, TopPair.singularHomologyMap_id, tensorHom_id] at hnatL
  simp only [TopPair.ofSubsetMap_id, TopPair.singularHomologyMap_id, id_tensorHom] at hnatR
  have hA := singularHomologyCrossRelPair_assoc (of X) (of Y) (of Z) {x}ᶜ {y}ᶜ {z}ᶜ R S T
    p q r pq qr n hpq hqr hn hn'
  -- Move the maps of pairs to the end of both sides.
  simp only [Category.assoc, comp_whiskerRight, whiskerLeft_comp]
  rw [reassoc_of% hnatL, reassoc_of% hnatR, ← TopPair.singularHomologyMap_comp_assoc,
    TopPair.singularHomologyMap_singularHomologyCoefficientMap_assoc, ← reassoc_of% hA,
    ← TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMap_comp,
    ← TopPair.singularHomologyMap_comp]
  -- Both sides are now the same maps followed by a map of pairs; those agree.
  congr 4
  refine TopPair.hom_ext_of_fst _ ?_
  simp only [TopPair.Hom.fst_comp, TopPair.ofSubsetMap_fst]
  -- The associator of `TopCat` is the homeomorphism `(X × Y) × Z ≃ₜ X × (Y × Z)`.
  rw [Category.assoc]
  exact tensorObjIsoProd_hom_whiskerRight_comp_ofHom_prodAssoc X Y Z

/-- **Associativity of the cross product at complements of points followed by a
multiplication.** Let `μ : R ⊗ R ⟶ R` be associative,
`(μ ▷ R) ≫ μ = (α_ R R R).hom ≫ (R ◁ μ) ≫ μ`, and write `a × b` for the cross product of the
pairs `(X, X ∖ {x})` and `(Y, Y ∖ {y})` with coefficients in `R`, followed by the map of pairs
given by the identity of `X × Y` and by the map induced by `μ`. Then the homeomorphism
`(X × Y) × Z ≃ₜ X × (Y × Z)` sends `(a × b) × c` to `a × (b × c)`. -/
theorem singularHomologyCrossRelPair_compl_singleton_mul_assoc {R : C} (μ : R ⊗ R ⟶ R)
    (hμ : (μ ▷ R) ≫ μ = (α_ R R R).hom ≫ (R ◁ μ) ≫ μ) :
    (singularHomologyCrossRelPair (of X) (of Y) {x}ᶜ {y}ᶜ R R p q pq hpq ≫
        TopPair.singularHomologyMap (TopPair.prodComplSingletonIso x y).hom (R ⊗ R) pq ≫
        (TopPair.ofSubset ({(x, y)}ᶜ : Set (of (X × Y)))).singularHomologyCoefficientMap μ pq) ▷
        (TopPair.ofSubset ({z}ᶜ : Set (of Z))).singularHomology R r ≫
      singularHomologyCrossRelPair (of (X × Y)) (of Z) {(x, y)}ᶜ {z}ᶜ R R pq r n hn ≫
        TopPair.singularHomologyMap (TopPair.prodComplSingletonIso (x, y) z).hom (R ⊗ R) n ≫
        (TopPair.ofSubset ({((x, y), z)}ᶜ : Set (of ((X × Y) × Z)))).singularHomologyCoefficientMap
          μ n ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetMap _
          (mapsTo_prodAssoc_compl_singleton x y z)) R n =
      (α_ _ _ _).hom ≫
        (TopPair.ofSubset ({x}ᶜ : Set (of X))).singularHomology R p ◁
          (singularHomologyCrossRelPair (of Y) (of Z) {y}ᶜ {z}ᶜ R R q r qr hqr ≫
            TopPair.singularHomologyMap (TopPair.prodComplSingletonIso y z).hom (R ⊗ R) qr ≫
            (TopPair.ofSubset ({(y, z)}ᶜ : Set (of (Y × Z)))).singularHomologyCoefficientMap
              μ qr) ≫
        singularHomologyCrossRelPair (of X) (of (Y × Z)) {x}ᶜ {(y, z)}ᶜ R R p qr n hn' ≫
          TopPair.singularHomologyMap (TopPair.prodComplSingletonIso x (y, z)).hom (R ⊗ R) n ≫
          TopPair.singularHomologyCoefficientMap μ
            (TopPair.ofSubset ({(x, (y, z))}ᶜ : Set (of (X × (Y × Z))))) n := by
  -- The cross products of pairs are natural in the coefficients.
  have h₁ := singularHomologyCrossRelPair_coefficient_naturality
    (A := ({(x, y)}ᶜ : Set (of (X × Y)))) (B := ({z}ᶜ : Set (of Z))) (p := pq) (q := r) (n := n)
    (h := hn) μ (𝟙 R)
  have h₂ := singularHomologyCrossRelPair_coefficient_naturality (A := ({x}ᶜ : Set (of X)))
    (B := ({(y, z)}ᶜ : Set (of (Y × Z)))) (p := p) (q := qr) (n := n) (h := hn') (𝟙 R) μ
  simp only [TopPair.singularHomologyCoefficientMap_id, tensorHom_id, id_tensorHom] at h₁ h₂
  have h₃ := singularHomologyCrossRelPair_compl_singleton_assoc x y z p q r pq qr n hpq hqr hn hn'
    R R R
  -- Apply the general statement, with the maps of pairs absorbed into the products; the
  -- coefficient maps commute with the maps of pairs.
  have key := TopPair.singularHomologyCoefficientMap_mul_assoc_of_assoc μ hμ _ n
    (singularHomologyCrossRelPair (of X) (of Y) {x}ᶜ {y}ᶜ R R p q pq hpq ≫
      TopPair.singularHomologyMap (TopPair.prodComplSingletonIso x y).hom (R ⊗ R) pq)
    ((TopPair.ofSubset ({(x, y)}ᶜ : Set (of (X × Y)))).singularHomologyCoefficientMap μ pq)
    (singularHomologyCrossRelPair (of Y) (of Z) {y}ᶜ {z}ᶜ R R q r qr hqr ≫
      TopPair.singularHomologyMap (TopPair.prodComplSingletonIso y z).hom (R ⊗ R) qr)
    ((TopPair.ofSubset ({(y, z)}ᶜ : Set (of (Y × Z)))).singularHomologyCoefficientMap μ qr)
    (singularHomologyCrossRelPair (of (X × Y)) (of Z) {(x, y)}ᶜ {z}ᶜ (R ⊗ R) R pq r n hn ≫
      TopPair.singularHomologyMap (TopPair.prodComplSingletonIso (x, y) z).hom ((R ⊗ R) ⊗ R) n ≫
      TopPair.singularHomologyMap (TopPair.ofSubsetMap _
        (mapsTo_prodAssoc_compl_singleton x y z)) ((R ⊗ R) ⊗ R) n)
    (singularHomologyCrossRelPair (of (X × Y)) (of Z) {(x, y)}ᶜ {z}ᶜ R R pq r n hn ≫
      TopPair.singularHomologyMap (TopPair.prodComplSingletonIso (x, y) z).hom (R ⊗ R) n ≫
      TopPair.singularHomologyMap (TopPair.ofSubsetMap _
        (mapsTo_prodAssoc_compl_singleton x y z)) (R ⊗ R) n)
    (by simp only [Category.assoc, TopPair.singularHomologyMap_singularHomologyCoefficientMap,
      TopPair.singularHomologyMap_singularHomologyCoefficientMap_assoc, reassoc_of% h₁])
    (singularHomologyCrossRelPair (of X) (of (Y × Z)) {x}ᶜ {(y, z)}ᶜ R (R ⊗ R) p qr n hn' ≫
      TopPair.singularHomologyMap (TopPair.prodComplSingletonIso x (y, z)).hom (R ⊗ (R ⊗ R)) n)
    (singularHomologyCrossRelPair (of X) (of (Y × Z)) {x}ᶜ {(y, z)}ᶜ R R p qr n hn' ≫
      TopPair.singularHomologyMap (TopPair.prodComplSingletonIso x (y, z)).hom (R ⊗ R) n)
    (by simp only [Category.assoc, TopPair.singularHomologyMap_singularHomologyCoefficientMap,
      reassoc_of% h₂])
    (by simpa only [Category.assoc, TopPair.singularHomologyMap_singularHomologyCoefficientMap,
      TopPair.singularHomologyMap_singularHomologyCoefficientMap_assoc] using h₃)
  simpa only [Category.assoc, TopPair.singularHomologyMap_singularHomologyCoefficientMap,
    TopPair.singularHomologyMap_singularHomologyCoefficientMap_assoc] using key

end ComplSingleton

end TopCat

end
