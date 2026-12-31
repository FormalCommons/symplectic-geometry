/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.Kunneth.RelativePair
public import TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Basic
import TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Projective
import SymplecticGeometry.AlgebraicTopology.Singular.Empty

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
  with a projective first factor**. Over a commutative ring `k`, with a projective coefficient
  module `R` and a pair `(X, A)` whose homology modules `Hₚ(X, A; R)` are all projective, the
  Künneth map of the pairs `(X, A)` and `(Y, B)` is an isomorphism for every coefficient module
  `S`, provided that the interiors of `A × Y` and `X × B` in their union cover it. Nothing more is
  assumed of `(Y, B)`: neither split cycles nor an open subspace.
* `TopCat.isIso_singularHomologyKunnethRelPair_of_projective_right`: the same with the factors
  exchanged, for a projective coefficient module `S` and a pair `(Y, B)` whose homology modules
  `H_q(Y, B; S)` are all projective. The two names follow those of Tau Ceti's
  `HomologicalComplex.isIso_homologyKunneth_of_projective` and
  `HomologicalComplex.isIso_homologyKunneth_of_projective_right`, which they apply.
* `TopCat.isIso_singularHomologyKunnethRelPair_empty_of_projective`: **the Künneth theorem for a
  pair times a space**, the case `B = ∅`, where the covering condition always holds and only the
  homology modules `H_q(Y; S)` need to be projective.
* `TopCat.eq_top_of_forall_singularHomologyCrossRelPair_mem`: when the Künneth map of the pairs
  is an epimorphism, a submodule of `Hₙ(X × Y, A × Y ∪ X × B; R ⊗ S)` that contains every cross
  product of pairs is everything. Its proof adapts that of Tau Ceti's
  `TopCat.eq_top_of_forall_singularHomologyCross_mem`
  (`TauCeti/AlgebraicTopology/Singular/Kunneth/Basic.lean`) to the Künneth map of pairs.
  `TopCat.eq_top_of_forall_singularHomologyCrossRelPairBilinear_mem` is its form with
  coefficients in a commutative ring `k`, for the bilinear cross product of pairs
  (`TopCat.singularHomologyCrossRelPairBilinear`).

The proof of the isomorphism combines two results of Tau Ceti. Under the covering condition, the
shuffle map of the pairs is a quasi-isomorphism (`TopCat.quasiIso_shufflePair`). The relative
chains of `(Y, B)` are projective, as a direct summand of the singular chains of `Y`
(`SSetPair.projective_chainComplex_X`), so the algebraic Künneth map is an isomorphism
(`HomologicalComplex.isIso_homologyKunneth_of_projective_right`, or
`HomologicalComplex.isIso_homologyKunneth_of_projective` for a projective first factor, with
the relative chains of `(X, A)` in its place). For `B = ∅`, the homology of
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
theorem isIso_singularHomologyKunnethRelPair_of_projective_right (X Y : TopCat.{u}) (A : Set X)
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

/-- **The relative Künneth theorem with a projective first factor.** Over a commutative ring
`k`, let `R` be a projective module and `A ⊆ X` a subspace whose relative homology modules
`Hₚ(X, A; R)` are all projective, and suppose that the interiors of `A × Y` and `X × B` in their
union cover it. Then for every module `S`, the Künneth map
`⨁_{p + q = n} Hₚ(X, A; R) ⊗ H_q(Y, B; S) ⟶ Hₙ(X × Y, A × Y ∪ X × B; R ⊗ S)` is an
isomorphism. -/
theorem isIso_singularHomologyKunnethRelPair_of_projective (X Y : TopCat.{u}) (A : Set X)
    (B : Set Y) (R S : ModuleCat.{u} k) [Module.Projective k R]
    [∀ p, Projective ((TopPair.ofSubset A).singularHomology R p)]
    (h : interior ((↑) ⁻¹' (fst X Y ⁻¹' A) : Set ↥(fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)) ∪
      interior ((↑) ⁻¹' (snd X Y ⁻¹' B) : Set ↥(fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)) = Set.univ)
    (n : ℕ) :
    IsIso (singularHomologyKunnethRelPair X Y A B R S n) := by
  -- The relative chains of `(X, A)` are a direct summand of the singular chains of `X`.
  have (p : ℕ) : Module.Projective k (((TopPair.ofSubset A).singularChainComplex R).X p) :=
    ModuleCat.projective_of_module_projective _
  have (p : ℕ) :
      Module.Projective k (((TopPair.ofSubset A).singularChainComplex R).homology p) :=
    ModuleCat.projective_of_module_projective _
  have := isIso_homologyKunneth_of_projective
    ((TopPair.ofSubset A).singularChainComplex R) ((TopPair.ofSubset B).singularChainComplex S) n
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
  have (q : ℕ) : Projective ((TopPair.ofSubset (∅ : Set Y)).singularHomology S q) :=
    Projective.of_iso (asIso ((TopPair.ofSubset (∅ : Set Y)).singularHomologyπ S q)) (hY q)
  -- With `B = ∅`, the union `A × Y ∪ X × ∅` is `A × Y`, so the covering condition holds.
  exact isIso_singularHomologyKunnethRelPair_of_projective_right X Y A ∅ R S
    (Set.eq_univ_of_univ_subset (Set.subset_union_of_subset_left (interior_eq_univ.2
      (Set.eq_univ_of_forall fun y ↦ y.property.resolve_right (Set.notMem_empty _))).ge _)) n

/-- **A submodule containing every cross product of two pairs is everything**, when the Künneth
map of the pairs is an epimorphism: over a commutative ring `k`, a submodule of
`Hₙ(X × Y, A × Y ∪ X × B; R ⊗ S)` that contains every cross product `a × b` of classes
`a ∈ Hₚ(X, A; R)` and `b ∈ H_q(Y, B; S)` with `p + q = n` is the whole module. -/
theorem eq_top_of_forall_singularHomologyCrossRelPair_mem (X Y : TopCat.{u}) (A : Set X)
    (B : Set Y) (R S : ModuleCat.{u} k) (n : ℕ)
    [Epi (singularHomologyKunnethRelPair X Y A B R S n)]
    (M : Submodule k
      ((TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)).singularHomology (R ⊗ S) n :
        ModuleCat.{u} k))
    (hM : ∀ p q (h : p + q = n)
      (a : ((TopPair.ofSubset A).singularHomology R p : ModuleCat.{u} k))
      (b : ((TopPair.ofSubset B).singularHomology S q : ModuleCat.{u} k)),
      singularHomologyCrossRelPair X Y A B R S p q n h (a ⊗ₜ b) ∈ M) :
    M = ⊤ := by
  -- The quotient by `M` kills every cross product, hence the image of the Künneth map, which is
  -- everything.
  let Q : (TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)).singularHomology (R ⊗ S) n ⟶
      ModuleCat.of k (_ ⧸ M) := ModuleCat.ofHom M.mkQ
  have hQ : singularHomologyKunnethRelPair X Y A B R S n ≫ Q = 0 := by
    refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q h ↦ ?_
    rw [ι_singularHomologyKunnethRelPair_assoc, comp_zero]
    refine ModuleCat.MonoidalCategory.tensor_ext fun a b ↦ ?_
    exact (Submodule.Quotient.mk_eq_zero _).2 (hM p q h a b)
  have hQ0 : Q = 0 := (cancel_epi _).1 (hQ.trans comp_zero.symm)
  refine eq_top_iff.2 fun y _ ↦ ?_
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
  exact congrArg (fun φ ↦ φ.hom y) hQ0


/-- **A submodule containing every bilinear cross product of two pairs is everything**, when the
Künneth map of the pairs with coefficients `k` is an epimorphism: a submodule of
`Hₙ(X × Y, A × Y ∪ X × B; k)` that contains every bilinear cross product `a × b` of classes
`a ∈ Hₚ(X, A; k)` and `b ∈ H_q(Y, B; k)` with `p + q = n` is the whole module. -/
theorem eq_top_of_forall_singularHomologyCrossRelPairBilinear_mem (X Y : TopCat.{u}) (A : Set X)
    (B : Set Y) (n : ℕ)
    [Epi (singularHomologyKunnethRelPair X Y A B (ModuleCat.of k k) (ModuleCat.of k k) n)]
    (M : Submodule k
      ((TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)).singularHomology (ModuleCat.of k k) n :
        ModuleCat.{u} k))
    (hM : ∀ p q (h : p + q = n)
      (a : ((TopPair.ofSubset A).singularHomology (ModuleCat.of k k) p : ModuleCat.{u} k))
      (b : ((TopPair.ofSubset B).singularHomology (ModuleCat.of k k) q : ModuleCat.{u} k)),
      singularHomologyCrossRelPairBilinear k X Y A B p q n h a b ∈ M) :
    M = ⊤ := by
  let P := TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)
  -- The preimage of `M` under the unitor `k ⊗ k ≅ k` contains every cross product.
  have hM' : M.comap (P.singularHomologyCoefficientMap (λ_ (𝟙_ (ModuleCat.{u} k))).hom n).hom =
      ⊤ :=
    eq_top_of_forall_singularHomologyCrossRelPair_mem X Y A B _ _ n _ fun p q h a b ↦ by
      rw [Submodule.mem_comap, ← singularHomologyCrossRelPairBilinear_apply]
      exact hM p q h a b
  refine eq_top_iff.2 fun y _ ↦ ?_
  have hy : P.singularHomologyCoefficientMap (λ_ (𝟙_ (ModuleCat.{u} k))).inv n y ∈
      M.comap (P.singularHomologyCoefficientMap (λ_ (𝟙_ (ModuleCat.{u} k))).hom n).hom :=
    hM' ▸ Submodule.mem_top
  rwa [Submodule.mem_comap, TopPair.singularHomologyCoefficientMap_inv_hom_id_apply] at hy

end Projective

end TopCat
