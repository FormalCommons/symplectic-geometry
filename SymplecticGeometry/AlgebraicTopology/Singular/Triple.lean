/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Category.TopPair
public import SymplecticGeometry.Topology.Category.TopTriple
public import TauCeti.AlgebraicTopology.Singular.Triple
import SymplecticGeometry.AlgebraicTopology.Singular.PairMap

/-!
# The singular chain sequence of a triple of nested subsets

Nested subsets `B ⊆ A ⊆ X` give Tau Ceti's triple `TauCeti.TopTriple.ofSubset`, whose outer pair
is the pair `(X, A)` of `TopPair.ofSubset A`, but only up to unfolding the outer pair functor.
This file restates the singular chain sequence `C(A, B) ⟶ C(X, B) ⟶ C(X, A)` of the triple and its
connecting morphism `Hₙ(X, A) ⟶ Hₘ(A, B)` with the outer pair written as `TopPair.ofSubset A`, as
`TopPair.singularChainComplexπOfSubset` does for the quotient map of a pair. Composites with maps
into the relative chains or the relative homology of `(X, A)` then reassociate by `rw`.

For triples `TauCeti.TopTriple.ofInclusions` of nested subsets of one space, whose pairs are of
the form `TopPair.ofInclusion`, the file also writes the naturality of the connecting morphism
along inclusions with the maps of pairs given by `TopPair.ofInclusionInclusion`.

## Main definitions and results

* `TauCeti.TopTriple.singularChainComplexShortComplexOfSubset`: the chain sequence of the triple,
  with last term the relative chains of `TopPair.ofSubset A`, and its exactness
  `TauCeti.TopTriple.shortExact_singularChainComplexShortComplexOfSubset`. Its second map is the
  map of relative chains of `TopPair.ofSubsetMap (𝟙 X) h : (X, B) ⟶ (X, A)`, up to the
  identification `TopPair.singularChainComplexFunctor_obj_obj` of the values of
  `TopPair.singularChainComplexFunctor` with Tau Ceti's relative chains
  (`TauCeti.TopTriple.eqToHom_comp_singularChainComplexShortComplexOfSubset_g`).
* `TauCeti.TopTriple.singularHomologyδOfSubset`: the connecting morphism of the triple, with source
  the relative homology of `TopPair.ofSubset A`; it is the connecting morphism of the chain
  sequence (`TauCeti.TopTriple.singularHomologyδOfSubset_def`), and the connecting morphism of the
  pair `(X, A)` followed by the map to relative homology
  (`TauCeti.TopTriple.singularHomologyδOfSubset_eq_comp_singularHomologyπ`).
  `TauCeti.TopTriple.singularHomologyδOfSubset_comp_singularHomologyMap_ofSubsetPreimageValIso_inv`
  reads it in the pair of `A` and the preimage of `B` (`TopPair.ofSubsetPreimageValIso`), where
  it is the connecting morphism of `(X, A)` followed by the map to the relative homology of that
  pair, by `TopPair.singularHomologyπ_comp_singularHomologyMap_ofSubsetPreimageValIso_inv` for the
  inner pair.
* `TauCeti.TopTriple.singularHomologyMap_ofSubsetMap_comp_singularHomologyδOfSubset`: the map
  `Hₙ(X, B) ⟶ Hₙ(X, A)` of `TopPair.ofSubsetMap (𝟙 X) h` followed by the connecting morphism is
  zero, Tau Ceti's `TauCeti.TopTriple.comp_singularHomologyδ` with that map of pairs.
* `TauCeti.TopTriple.singularHomologyδ_coefficient_naturality`: the connecting morphism of any
  triple is natural in the coefficients;
  `TauCeti.TopTriple.singularHomologyδOfSubset_coefficient_naturality` is its form for nested
  subsets.
* `TauCeti.TopTriple.singularHomologyδ_comp_singularHomologyCongrDegreeIso_hom`: the connecting
  morphism of a triple commutes with the changes of degree `TopPair.singularHomologyCongrDegreeIso`.
* `TauCeti.TopTriple.singularHomologyδOfSubset_naturality`: the connecting morphism of triples of
  nested subsets is natural along the map of triples `TauCeti.TopTriple.ofSubsetMap` given by a
  continuous map.
* `TauCeti.TopTriple.comp_singularHomologyδOfSubset_comp_add_eq_zero`: for two maps of triples
  `(X₁, A₁, B₁) ⟶ (X, A, B)` and `(X₂, A₂, B₂) ⟶ (X, A, B)` and classes whose images in
  `Hₙ(X, A)` add up to the image of a class of `Hₙ(X, B)`, the images in `Hₘ(A, B)` of their
  connecting images add up to zero;
  `TauCeti.TopTriple.singularHomologyδOfSubset_map_apply_add_eq_zero` is its form for elements,
  with coefficients in a category of modules.
* `TopPair.shortExact_singularChainComplexMap` and
  `TopPair.shortExact_singularChainComplexFunctor_obj_map`: maps of pairs
  `(X₁, A₁) ⟶ (X₂, A₂) ⟶ (X₃, A₃)` that are, up to isomorphism, the pairs of the triple
  `(X₃, X₁, A₁)` give a short exact sequence of relative chains; for instance the pairs
  `(A, ∅) ⟶ (X, ∅) ⟶ (X, A)`. `TopPair.singularChainComplexFunctor_obj_map_eq_zero` and
  `TopPair.singularChainComplexFunctor_obj_map_comp_map_eq_zero` give the
  vanishing of the composite.
* `TauCeti.TopTriple.singularHomologyδ_ofInclusions_naturality`: the connecting morphism of
  triples `TauCeti.TopTriple.ofInclusions` of nested subsets `s ⊆ t ⊆ x` of one space is natural
  along the inclusions `(x, t, s) ⟶ (x', t', s')`, with the maps of pairs written as
  `TopPair.ofInclusionInclusion`.

## References

* [S. Eilenberg and N. Steenrod, *Foundations of Algebraic Topology*][EilenbergSteenrod1952],
  Chapters I–III, the exact sequence of a triple.
* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 2.1, the long exact sequence of a
  triple and its naturality.
-/

public section

noncomputable section

open CategoryTheory Limits

universe w v u

namespace TauCeti

namespace TopTriple

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
  {X : TopCat.{w}} {A B : Set X} (h : B ⊆ A)

/-- The singular chain sequence `C(A, B) ⟶ C(X, B) ⟶ C(X, A)` of the triple of nested subsets
`B ⊆ A ⊆ X`: `TauCeti.TopTriple.singularChainComplexShortComplex` of `TopTriple.ofSubset h`, with
its last term written as the relative chains of `TopPair.ofSubset A` rather than as those of the
outer pair of the triple. -/
noncomputable abbrev singularChainComplexShortComplexOfSubset : ShortComplex (ChainComplex C ℕ) :=
  ShortComplex.mk (X₃ := (TopPair.ofSubset A).singularChainComplex R) _ _
    ((ofSubset h).singularChainComplexMap_innerToTotal_comp_totalToOuter R)

/-- The singular chain sequence of a triple of nested subsets is short exact. -/
lemma shortExact_singularChainComplexShortComplexOfSubset :
    (singularChainComplexShortComplexOfSubset R h).ShortExact :=
  (ofSubset h).shortExact_singularChainComplexShortComplex R

/-- The second map of the singular chain sequence of the triple of nested subsets `B ⊆ A ⊆ X`,
read in the relative chains that `TopPair.singularChainComplexFunctor` gives, is the map of
relative chains of the inclusion of pairs `(X, B) ⟶ (X, A)`. -/
lemma eqToHom_comp_singularChainComplexShortComplexOfSubset_g :
    eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _) ≫
        (singularChainComplexShortComplexOfSubset R h).g =
      ((TopPair.singularChainComplexFunctor C).obj R).map (TopPair.ofSubsetMap (𝟙 X) h) ≫
        eqToHom (TopPair.singularChainComplexFunctor_obj_obj _ _) := by
  rw [TopPair.singularChainComplexFunctor_obj_map_comp_eqToHom]
  exact congrArg (_ ≫ TopPair.singularChainComplexMap · R) (totalToOuter_app_ofSubset _)

/-- The connecting morphism `Hₙ(X, A) ⟶ Hₘ(A, B)` of the triple of nested subsets `B ⊆ A ⊆ X`, for
`m + 1 = n`: `TauCeti.TopTriple.singularHomologyδ` of `TopTriple.ofSubset h`, with its source
written as the relative homology of `TopPair.ofSubset A`. -/
noncomputable abbrev singularHomologyδOfSubset (n m : ℕ) (hm : m + 1 = n := by lia) :
    (TopPair.ofSubset A).singularHomology R n ⟶
      (innerPair.obj (ofSubset h)).singularHomology R m :=
  (ofSubset h).singularHomologyδ R n m hm

lemma singularHomologyδOfSubset_eq (n m : ℕ) (hm : m + 1 = n) :
    singularHomologyδOfSubset R h n m hm = (ofSubset h).singularHomologyδ R n m hm :=
  (rfl)

/-- The connecting morphism of a triple of nested subsets is the connecting morphism of its
singular chain sequence. -/
lemma singularHomologyδOfSubset_def (n m : ℕ) (hm : m + 1 = n) :
    singularHomologyδOfSubset R h n m hm =
      (shortExact_singularChainComplexShortComplexOfSubset R h).δ n m (by simpa) :=
  -- `TauCeti.TopTriple.singularHomologyδ_def`, whose short complex is this one up to unfolding the
  -- outer pair of the triple
  (ofSubset h).singularHomologyδ_def R n m hm

/-- The connecting morphism of the triple of nested subsets `B ⊆ A ⊆ X` is the connecting morphism
`Hₙ(X, A) ⟶ Hₘ(A)` of the pair `(X, A)` followed by the map to `Hₘ(A, B)`. -/
lemma singularHomologyδOfSubset_eq_comp_singularHomologyπ (n m : ℕ) (hm : m + 1 = n) :
    singularHomologyδOfSubset R h n m hm =
      (TopPair.ofSubset A).singularHomologyδ R n m hm ≫
        (innerPair.obj (ofSubset h)).singularHomologyπ R m :=
  -- `TauCeti.TopTriple.singularHomologyδ_eq_comp_singularHomologyπ`, whose outer pair is
  -- `TopPair.ofSubset A` up to unfolding
  (ofSubset h).singularHomologyδ_eq_comp_singularHomologyπ R n m hm

/-- The connecting morphism `Hₙ(X, A) ⟶ Hₘ(A, B)` of the triple of nested subsets `B ⊆ A ⊆ X`,
read in the pair of `A` and the preimage of `B` (`TopPair.ofSubsetPreimageValIso`), is the
connecting morphism `Hₙ(X, A) ⟶ Hₘ(A)` of the pair `(X, A)` followed by the map to the relative
homology of that pair. -/
lemma singularHomologyδOfSubset_comp_singularHomologyMap_ofSubsetPreimageValIso_inv (n m : ℕ)
    (hm : m + 1 = n) :
    singularHomologyδOfSubset R h n m hm ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetPreimageValIso h).inv R m =
      (TopPair.ofSubset A).singularHomologyδ R n m hm ≫
        (TopPair.ofSubset (X := TopCat.of A) (Subtype.val ⁻¹' B)).singularHomologyπ R m := by
  rw [singularHomologyδOfSubset_eq_comp_singularHomologyπ]
  -- Term mode, not `rw`: the source of `TopPair.singularHomologyπ` of the inner pair, the homology
  -- of `A`, is written as that of the subspace of `TopPair.ofSubset A` in the connecting morphism,
  -- and the two forms agree only up to unfolding.
  exact (Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·)
      (TopPair.singularHomologyπ_comp_singularHomologyMap_ofSubsetPreimageValIso_inv R h m))

/-- `singularHomologyδOfSubset_comp_singularHomologyMap_ofSubsetPreimageValIso_inv` followed by a
further morphism `g'`. -/
-- Written out, not generated by `@[reassoc]`: the generated form keeps a composite
-- `(_ ≫ _) ≫ _`, since an object of the chain is spelled differently as the target of one
-- morphism and as the source of the next, and `Category.assoc` does not match it.
lemma singularHomologyδOfSubset_comp_singularHomologyMap_ofSubsetPreimageValIso_inv_assoc (n m : ℕ)
    (hm : m + 1 = n) {Z : _} (g' : _ ⟶ Z) :
    singularHomologyδOfSubset R h n m hm ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetPreimageValIso h).inv R m ≫ g' =
      (TopPair.ofSubset A).singularHomologyδ R n m hm ≫
        (TopPair.ofSubset (X := TopCat.of A) (Subtype.val ⁻¹' B)).singularHomologyπ R m ≫ g' :=
  (Category.assoc _ _ _).symm.trans <|
    (eq_whisker
      (singularHomologyδOfSubset_comp_singularHomologyMap_ofSubsetPreimageValIso_inv ..)
        g').trans <|
      Category.assoc _ _ _

/-- The map `Hₙ(X, B) ⟶ Hₙ(X, A)` of the inclusion of pairs, followed by the connecting morphism
`Hₙ(X, A) ⟶ Hₘ(A, B)` of the triple of nested subsets `B ⊆ A ⊆ X`, is zero: Tau Ceti's
`TauCeti.TopTriple.comp_singularHomologyδ` for `TopTriple.ofSubset h`, with the map of pairs
written as `TopPair.ofSubsetMap (𝟙 X) h`. -/
-- Not a `rw` by `TauCeti.TopTriple.totalToOuter_app_ofSubset`: the pairs of the triple are
-- `TopPair.ofSubset B` and `TopPair.ofSubset A` only up to unfolding.
@[reassoc]
lemma singularHomologyMap_ofSubsetMap_comp_singularHomologyδOfSubset (n m : ℕ)
    (hm : m + 1 = n) :
    TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 X) h) R n ≫
      singularHomologyδOfSubset R h n m hm = 0 :=
  totalToOuter_app_ofSubset h ▸ (ofSubset h).comp_singularHomologyδ R n m hm

section Coefficient

variable {R} {R' : C} (φ : R ⟶ R') (T : TopTriple.{w})

/-- The connecting morphism `Hₙ(X, A) ⟶ Hₘ(A, B)` of a triple `(X, A, B)` is natural in the
coefficients. -/
@[reassoc, elementwise]
lemma singularHomologyδ_coefficient_naturality (n m : ℕ) (hm : m + 1 = n) :
    T.singularHomologyδ R n m hm ≫ (innerPair.obj T).singularHomologyCoefficientMap φ m =
      (outerPair.obj T).singularHomologyCoefficientMap φ n ≫ T.singularHomologyδ R' n m hm := by
  rw [T.singularHomologyδ_eq_comp_singularHomologyπ R n m hm,
    T.singularHomologyδ_eq_comp_singularHomologyπ R' n m hm]
  -- Term-mode steps, not `rw`: the source of `TopPair.singularHomologyπ` of the inner pair, the
  -- homology of the middle space, is written as that of the subspace of the outer pair in the
  -- connecting morphism, and the two forms agree only up to unfolding.
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (SSetPair.homologyπ_coefficient_naturality (TopPair.toSSetPair.obj (innerPair.obj T)) φ
      m).symm).trans ?_)
  exact (Category.assoc _ _ _).symm.trans
    ((TopPair.singularHomologyδ_coefficient_naturality φ (outerPair.obj T) n m hm =≫
      (innerPair.obj T).singularHomologyπ R' m).trans (Category.assoc _ _ _))

/-- The connecting morphism `Hₙ(X, A) ⟶ Hₘ(A, B)` of the triple of nested subsets `B ⊆ A ⊆ X` is
natural in the coefficients, with the coefficient map of its source written for
`TopPair.ofSubset A`. -/
@[reassoc, elementwise]
lemma singularHomologyδOfSubset_coefficient_naturality (n m : ℕ) (hm : m + 1 = n) :
    singularHomologyδOfSubset R h n m hm ≫
        (innerPair.obj (ofSubset h)).singularHomologyCoefficientMap φ m =
      (TopPair.ofSubset A).singularHomologyCoefficientMap φ n ≫
        singularHomologyδOfSubset R' h n m hm :=
  (ofSubset h).singularHomologyδ_coefficient_naturality φ n m hm

end Coefficient

section CongrDegree

variable (T : TopTriple.{w})

/-- The connecting morphism `Hₙ(X, A) ⟶ Hₘ(A, B)` of a triple `(X, A, B)` commutes with the
identifications `TopPair.singularHomologyCongrDegreeIso` of the homologies in equal degrees: for
`n = n'` and `m = m'`, the connecting morphism in degrees `(n, m)` followed by the change of
degree along `m = m'` is the change of degree along `n = n'` followed by the connecting morphism
in degrees `(n', m')`. -/
@[reassoc, elementwise nosimp]
lemma singularHomologyδ_comp_singularHomologyCongrDegreeIso_hom {n m n' m' : ℕ}
    (hm : m + 1 = n) (hm' : m' + 1 = n') (hn : n = n') (hmm : m = m') :
    T.singularHomologyδ R n m hm ≫ ((innerPair.obj T).singularHomologyCongrDegreeIso R hmm).hom =
      ((outerPair.obj T).singularHomologyCongrDegreeIso R hn).hom ≫
        T.singularHomologyδ R n' m' hm' := by
  subst hn hmm
  simp

end CongrDegree

section Naturality

variable {Y : TopCat.{w}} {A' B' : Set Y} (h' : B' ⊆ A')

/-- The connecting morphism of triples of nested subsets is natural: for a continuous map
`f : X ⟶ Y` sending `A` into `A'` and `B` into `B'`, the connecting morphism
`Hₙ(X, A) ⟶ Hₘ(A, B)` followed by the map `Hₘ(A, B) ⟶ Hₘ(A', B')` of `f` is the map
`Hₙ(X, A) ⟶ Hₙ(Y, A')` of `f` followed by the connecting morphism `Hₙ(Y, A') ⟶ Hₘ(A', B')`. -/
@[reassoc]
lemma singularHomologyδOfSubset_naturality (f : X ⟶ Y) (hA : Set.MapsTo f A A')
    (hB : Set.MapsTo f B B') (n m : ℕ) (hm : m + 1 = n) :
    singularHomologyδOfSubset R h n m hm ≫
        TopPair.singularHomologyMap (innerPair.map (ofSubsetMap h h' f hA hB)) R m =
      TopPair.singularHomologyMap (TopPair.ofSubsetMap f hA) R n ≫
        singularHomologyδOfSubset R h' n m hm :=
  outerPair_map_ofSubsetMap h h' f hA hB ▸ singularHomologyδ_naturality _ R n m hm

end Naturality

section SumOfMaps

variable {X₁ X₂ : TopCat.{w}} {A₁ B₁ : Set X₁} {A₂ B₂ : Set X₂} (h₁ : B₁ ⊆ A₁) (h₂ : B₂ ⊆ A₂)
  (f₁ : X₁ ⟶ X) (f₂ : X₂ ⟶ X) (hA₁ : Set.MapsTo f₁ A₁ A) (hB₁ : Set.MapsTo f₁ B₁ B)
  (hA₂ : Set.MapsTo f₂ A₂ A) (hB₂ : Set.MapsTo f₂ B₂ B)

/-- Let `f₁ : (X₁, A₁, B₁) ⟶ (X, A, B)` and `f₂ : (X₂, A₂, B₂) ⟶ (X, A, B)` be maps of triples of
nested subsets, and let `a₁ : Z ⟶ Hₙ(X₁, A₁)`, `a₂ : Z ⟶ Hₙ(X₂, A₂)` and `b : Z ⟶ Hₙ(X, B)` be
such that `a₁` and `a₂` followed by the maps to `Hₙ(X, A)` add up to `b` followed by the map
`Hₙ(X, B) ⟶ Hₙ(X, A)`. Then `a₁` and `a₂`, followed by the connecting morphisms to `Hₘ(A₁, B₁)`
and `Hₘ(A₂, B₂)` and then by the maps to `Hₘ(A, B)`, add up to zero. -/
lemma comp_singularHomologyδOfSubset_comp_add_eq_zero (n m : ℕ) (hm : m + 1 = n) {Z : C}
    (a₁ : Z ⟶ (TopPair.ofSubset A₁).singularHomology R n)
    (a₂ : Z ⟶ (TopPair.ofSubset A₂).singularHomology R n)
    (b : Z ⟶ (TopPair.ofSubset B).singularHomology R n)
    (hab : a₁ ≫ TopPair.singularHomologyMap (TopPair.ofSubsetMap f₁ hA₁) R n +
        a₂ ≫ TopPair.singularHomologyMap (TopPair.ofSubsetMap f₂ hA₂) R n =
      b ≫ TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 X) h) R n) :
    a₁ ≫ singularHomologyδOfSubset R h₁ n m hm ≫
        TopPair.singularHomologyMap (innerPair.map (ofSubsetMap h₁ h f₁ hA₁ hB₁)) R m +
      a₂ ≫ singularHomologyδOfSubset R h₂ n m hm ≫
        TopPair.singularHomologyMap (innerPair.map (ofSubsetMap h₂ h f₂ hA₂ hB₂)) R m = 0 := by
  rw [singularHomologyδOfSubset_naturality, singularHomologyδOfSubset_naturality,
    ← Category.assoc, ← Category.assoc, ← Preadditive.add_comp, hab, Category.assoc,
    singularHomologyMap_ofSubsetMap_comp_singularHomologyδOfSubset, comp_zero]

/-- `comp_singularHomologyδOfSubset_comp_add_eq_zero` for classes, with coefficients in a category
of modules: if the images of `α₁ ∈ Hₙ(X₁, A₁)` and `α₂ ∈ Hₙ(X₂, A₂)` in `Hₙ(X, A)` add up to the
image of `β ∈ Hₙ(X, B)`, then the images in `Hₘ(A, B)` of the connecting images
`δ α₁ ∈ Hₘ(A₁, B₁)` and `δ α₂ ∈ Hₘ(A₂, B₂)` add up to zero. -/
lemma singularHomologyδOfSubset_map_apply_add_eq_zero {k : Type*} [Ring k] (R : ModuleCat.{w} k)
    (n m : ℕ) (hm : m + 1 = n) (α₁ : ((TopPair.ofSubset A₁).singularHomology R n : ModuleCat k))
    (α₂ : ((TopPair.ofSubset A₂).singularHomology R n : ModuleCat k))
    (β : ((TopPair.ofSubset B).singularHomology R n : ModuleCat k))
    (hαβ : TopPair.singularHomologyMap (TopPair.ofSubsetMap f₁ hA₁) R n α₁ +
        TopPair.singularHomologyMap (TopPair.ofSubsetMap f₂ hA₂) R n α₂ =
      TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 X) h) R n β) :
    TopPair.singularHomologyMap (innerPair.map (ofSubsetMap h₁ h f₁ hA₁ hB₁)) R m
        (singularHomologyδOfSubset R h₁ n m hm α₁) +
      TopPair.singularHomologyMap (innerPair.map (ofSubsetMap h₂ h f₂ hA₂ hB₂)) R m
        (singularHomologyδOfSubset R h₂ n m hm α₂) = 0 := by
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    singularHomologyδOfSubset_naturality, singularHomologyδOfSubset_naturality,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ← map_add, hαβ,
    ← ConcreteCategory.comp_apply, singularHomologyMap_ofSubsetMap_comp_singularHomologyδOfSubset]
  simp

end SumOfMaps

section Inclusion

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)

/-- The connecting morphism of triples `(x, t, s)` of nested subsets of a space is natural along
inclusions `(x, t, s) ⟶ (x', t', s')`. -/
@[reassoc]
lemma singularHomologyδ_ofInclusions_naturality {Y : TopCat.{w}} {s t x s' t' x' : Set Y}
    (hst : s ⊆ t) (htx : t ⊆ x) (hst' : s' ⊆ t') (htx' : t' ⊆ x') (hs : s ⊆ s') (ht : t ⊆ t')
    (hx : x ⊆ x') (n : ℕ) :
    (ofInclusions hst htx).singularHomologyδ R (n + 1) n ≫
        TopPair.singularHomologyMap (TopPair.ofInclusionInclusion hst hst' hs ht) R n =
      TopPair.singularHomologyMap (TopPair.ofInclusionInclusion htx htx' ht hx) R (n + 1) ≫
        (ofInclusions hst' htx').singularHomologyδ R (n + 1) n := by
  let φ : ofInclusions hst htx ⟶ ofInclusions hst' htx' :=
    homMk (TopCat.ofHom (ContinuousMap.inclusion hs)) (TopCat.ofHom (ContinuousMap.inclusion ht))
      (TopCat.ofHom (ContinuousMap.inclusion hx)) rfl rfl
  have h := singularHomologyδ_naturality φ R (n + 1) n
  rwa [TopPair.eq_ofInclusionInclusion hs ht (innerPair.map φ)
      (fun _ ↦ rfl),
    TopPair.eq_ofInclusionInclusion ht hx (outerPair.map φ)
      (fun _ ↦ rfl)] at h

end Inclusion

end TopTriple

end TauCeti

namespace TopPair

open TauCeti TopTriple

/-- A map of pairs `h : (X, A) ⟶ (Y, B)` whose ambient map takes values in `B` induces the zero
map of relative singular chains: `TopPair.singularChainComplexMap_eq_zero_of_fac`, read through
`TopPair.singularChainComplexFunctor`. -/
lemma singularChainComplexFunctor_obj_map_eq_zero {C : Type u} [Category.{v} C]
    [HasCoproducts.{w} C] [Preadditive C] (R : C) {P Q : TopPair.{w}} (h : P ⟶ Q)
    (hh : Set.range (Hom.fst h) ⊆ Set.range Q.map) :
    ((singularChainComplexFunctor C).obj R).map h = 0 := by
  rw [singularChainComplexFunctor_obj_map, singularChainComplexMap_eq_zero_of_fac h R
    (TopCat.ofHom (Q.liftSnd (Hom.fst h).hom fun x ↦ hh ⟨x, rfl⟩))
    (by ext x; exact Q.map_liftSnd _ _ x), zero_comp, comp_zero]

/-- Maps of pairs `f : (X₁, A₁) ⟶ (X₂, A₂)` and `g : (X₂, A₂) ⟶ (X₃, A₃)` such that the ambient
map of `f ≫ g` takes values in `A₃` induce maps of relative singular chains whose composite is
zero. -/
lemma singularChainComplexFunctor_obj_map_comp_map_eq_zero {C : Type u} [Category.{v} C]
    [HasCoproducts.{w} C] [Preadditive C] (R : C) {P₁ P₂ P₃ : TopPair.{w}} {f : P₁ ⟶ P₂}
    {g : P₂ ⟶ P₃} (hfg : Set.range (Hom.fst (f ≫ g)) ⊆ Set.range P₃.map) :
    ((singularChainComplexFunctor C).obj R).map f ≫
      ((singularChainComplexFunctor C).obj R).map g = 0 := by
  rw [← Functor.map_comp]
  exact singularChainComplexFunctor_obj_map_eq_zero R _ hfg

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
  {P₁ P₂ P₃ : TopPair.{w}} {f : P₁ ⟶ P₂} {g : P₂ ⟶ P₃}

/-- **Three pairs that form a triple up to isomorphism.** Let `f : (X₁, A₁) ⟶ (X₂, A₂)` and
`g : (X₂, A₂) ⟶ (X₃, A₃)` be maps of pairs such that the ambient map of `f` is an embedding, its
map of subspaces is surjective, the ambient map of `g` is a homeomorphism and the ambient map of
`f ≫ g` has image the subspace `A₃`. Then the relative singular chains
`C(X₁, A₁) ⟶ C(X₂, A₂) ⟶ C(X₃, A₃)` form a short exact sequence. Up to isomorphism, the three
pairs are those of the triple `(X₃, X₁, A₁)`, whose sequence is short exact by Tau Ceti's
`TauCeti.TopTriple.shortExact_singularChainComplexShortComplex`. -/
lemma shortExact_singularChainComplexMap [IsIso (Hom.fst g)]
    (hf : Topology.IsEmbedding (Hom.fst f)) (hf' : Function.Surjective (Hom.snd f))
    (hfg : Set.range (Hom.fst (f ≫ g)) = Set.range P₃.map)
    (w : singularChainComplexMap f R ≫ singularChainComplexMap g R = 0) :
    (ShortComplex.mk _ _ w).ShortExact := by
  let T := TopTriple.of P₁.map (Hom.fst f ≫ Hom.fst g) P₁.isEmbedding_map
    (((TopCat.isIso_iff_isHomeomorph (Hom.fst g)).1 ‹_›).isEmbedding.comp hf)
  have hrange (x : P₁.fst) : (Hom.fst f ≫ Hom.fst g) x ∈ Set.range P₃.map :=
    hfg ▸ ⟨x, rfl⟩
  -- The maps of pairs from the pairs `(X₃, A₁)` and `(X₃, X₁)` of `T` to `P₂` and `P₃`; its pair
  -- `(X₁, A₁)` is `P₁`.
  let e : P₃.fst ⟶ P₂.fst := inv (Hom.fst g)
  let s : P₁.snd ⟶ P₂.snd := Hom.snd f
  let k₂ : totalPair.obj T ⟶ P₂ := TopPair.ofHom e s (by
    -- The maps of the pair `(X₃, A₁)` of `T`, which are those of `T` only up to unfolding.
    change Hom.snd f ≫ P₂.map = (P₁.map ≫ Hom.fst f ≫ Hom.fst g) ≫ inv (Hom.fst g)
    simp [Hom.w])
  let k₃ : outerPair.obj T ⟶ P₃ := TopPair.ofHom (𝟙 P₃.fst)
    (TopCat.ofHom (P₃.liftSnd (Hom.fst f ≫ Hom.fst g).hom hrange)) (by
      ext x
      exact P₃.map_liftSnd _ hrange x)
  have : IsIso k₂ := by
    have : IsIso (Hom.fst k₂) := inferInstanceAs (IsIso (inv (Hom.fst g)))
    exact isIso_of_isIso_fst_of_surjective_snd _ hf'
  have : IsIso k₃ := by
    have : IsIso (Hom.fst k₃) := inferInstanceAs (IsIso (𝟙 P₃.fst))
    refine isIso_of_isIso_fst_of_surjective_snd _ fun a ↦ ?_
    obtain ⟨x, hx⟩ : P₃.map a ∈ Set.range (Hom.fst (f ≫ g)) := hfg ▸ ⟨a, rfl⟩
    exact ⟨x, (P₃.liftSnd_apply_eq_iff _ hrange x a).2 hx⟩
  let φ : T.singularChainComplexShortComplex R ⟶ ShortComplex.mk _ _ w :=
    { τ₁ := 𝟙 _
      τ₂ := singularChainComplexMap k₂ R
      τ₃ := singularChainComplexMap k₃ R
      comm₁₂ := by
        dsimp
        rw [Category.id_comp, ← singularChainComplexMap_comp]
        congr 1
        refine hom_ext_of_fst _ ?_
        -- `Hom.fst_comp` and the ambient maps of `innerToTotal.app T` and `k₂`, all by definition.
        change Hom.fst f = (Hom.fst f ≫ Hom.fst g) ≫ inv (Hom.fst g)
        simp
      comm₂₃ := by
        dsimp
        rw [← singularChainComplexMap_comp, ← singularChainComplexMap_comp]
        congr 1
        refine hom_ext_of_fst _ ?_
        -- `Hom.fst_comp` and the ambient maps of `totalToOuter.app T`, `k₂` and `k₃`, all by
        -- definition.
        change inv (Hom.fst g) ≫ Hom.fst g = 𝟙 _ ≫ 𝟙 _
        simp }
  have : IsIso φ := by
    have : IsIso φ.τ₂ := inferInstanceAs
      (IsIso ((toSSetPair ⋙ (SSetPair.chainComplexFunctor C).obj R).map k₂))
    have : IsIso φ.τ₃ := inferInstanceAs
      (IsIso ((toSSetPair ⋙ (SSetPair.chainComplexFunctor C).obj R).map k₃))
    exact ShortComplex.isIso_of_isIso φ
  exact ShortComplex.shortExact_of_iso (asIso φ) (T.shortExact_singularChainComplexShortComplex R)

/-- `TopPair.shortExact_singularChainComplexMap`, for the maps of relative singular chains read
through `TopPair.singularChainComplexFunctor`. -/
lemma shortExact_singularChainComplexFunctor_obj_map [IsIso (Hom.fst g)]
    (hf : Topology.IsEmbedding (Hom.fst f)) (hf' : Function.Surjective (Hom.snd f))
    (hfg : Set.range (Hom.fst (f ≫ g)) = Set.range P₃.map) :
    (ShortComplex.mk _ _
      (singularChainComplexFunctor_obj_map_comp_map_eq_zero R hfg.subset)).ShortExact := by
  have w' : singularChainComplexMap f R ≫ singularChainComplexMap g R = 0 := by
    simpa [singularChainComplexFunctor_obj_map] using
      singularChainComplexFunctor_obj_map_comp_map_eq_zero R hfg.subset =≫
        eqToHom (singularChainComplexFunctor_obj_obj P₃ R)
  refine ShortComplex.shortExact_of_iso (ShortComplex.isoMk
    (eqToIso (singularChainComplexFunctor_obj_obj P₁ R).symm)
    (eqToIso (singularChainComplexFunctor_obj_obj P₂ R).symm)
    (eqToIso (singularChainComplexFunctor_obj_obj P₃ R).symm) ?_ ?_)
    (shortExact_singularChainComplexMap R hf hf' hfg w') <;>
  simp [singularChainComplexFunctor_obj_map]

end TopPair

end
