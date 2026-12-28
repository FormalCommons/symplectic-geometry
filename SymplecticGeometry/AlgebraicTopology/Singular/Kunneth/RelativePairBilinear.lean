/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.Kunneth.RelativePair

/-!
# The bilinear cross product of two pairs with coefficients in a commutative ring

For subsets `A ⊆ X` and `B ⊆ Y` of topological spaces and a commutative ring `k`, the cross
product of the pairs (`TopCat.singularHomologyCrossRelPair`) with coefficients `k` lands in
homology with coefficients `k ⊗ k`. Followed by the change of coefficients along the unitor
`k ⊗ k ≅ k`, which multiplies coefficients, it becomes a `k`-bilinear map

`Hₚ(X, A; k) × H_q(Y, B; k) → Hₙ(X × Y, A × Y ∪ X × B; k)`, for `p + q = n`,

`TopCat.singularHomologyCrossRelPairBilinear`. Statements about it compose with maps of pairs and
with the linear structure of the homology modules directly, without passing through the tensor
product `k ⊗ k`.

## Main definitions

* `TopCat.singularHomologyCrossRelPairBilinear`: the bilinear cross product of two pairs.

## Main results

* `TopCat.singularHomologyCrossRelPairBilinear_apply`: it is the cross product of the pairs with
  coefficients `𝟙_ (ModuleCat k)` followed by the change of coefficients along the unitor.
* `TopCat.singularHomologyCrossRelPairBilinear_naturality`: `(f × g)_* (a × b) = f_* a × g_* b`
  for maps of pairs `f` and `g`.

The definition and its naturality follow Tau Ceti's `TopCat.singularHomologyCrossBilinear` and
`TopCat.singularHomologyCrossBilinear_naturality`
(`TauCeti/AlgebraicTopology/Singular/ModuleChains/HomologyCross.lean`), which treat the absolute
cross product, with pairs in both factors.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.B, the relative cross
  product.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

universe w

namespace TopCat

variable (k : Type w) [CommRing k] (X Y : TopCat.{w}) (A : Set X) (B : Set Y)

/-- **The bilinear cross product of two pairs** with coefficients in a commutative ring `k`:
the `k`-bilinear map `Hₚ(X, A; k) × H_q(Y, B; k) → Hₙ(X × Y, A × Y ∪ X × B; k)`, for `p + q = n`,
given by the cross product of the pairs followed by the identification `k ⊗ k ≅ k` of the
coefficients by the left unitor, which multiplies them. -/
def singularHomologyCrossRelPairBilinear (p q n : ℕ) (h : p + q = n) :
    ((TopPair.ofSubset A).singularHomology (ModuleCat.of k k) p : ModuleCat.{w} k) →ₗ[k]
      ((TopPair.ofSubset B).singularHomology (ModuleCat.of k k) q : ModuleCat.{w} k) →ₗ[k]
        ((TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)).singularHomology
          (ModuleCat.of k k) n : ModuleCat.{w} k) :=
  TensorProduct.curry
    (singularHomologyCrossRelPair X Y A B (𝟙_ (ModuleCat.{w} k)) (𝟙_ _) p q n h ≫
      (TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)).singularHomologyCoefficientMap
        (λ_ (𝟙_ (ModuleCat.{w} k))).hom n).hom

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
        (TopPair.singularHomologyMap (TopPair.ofSubsetMap g hg) (ModuleCat.of k k) q b) := by
  have key := singularHomologyCrossRelPair_naturality_assoc X Y A B (𝟙_ (ModuleCat.{w} k))
    (𝟙_ _) p q n h f hf g hg
    ((TopPair.ofSubset (fst X' Y' ⁻¹' A' ∪ snd X' Y' ⁻¹' B')).singularHomologyCoefficientMap
        (λ_ (𝟙_ (ModuleCat.{w} k))).hom n)
  rw [TopPair.singularHomologyMap_singularHomologyCoefficientMap] at key
  exact (ConcreteCategory.congr_hom key (a ⊗ₜ b)).symm

end TopCat
