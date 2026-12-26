/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding

/-!
# Naturality of local homology in the coefficients

A morphism of coefficient objects `ψ : R ⟶ R'` induces maps
`Hₖ(M, M ∖ S; R) ⟶ Hₖ(M, M ∖ S; R')` of local homology, the change-of-coefficients maps of the
pairs `(M, M ∖ S)`. This file shows that they commute with the maps of Tau Ceti's local homology:

* with the map `TauCeti.localHomologyMap` induced by a continuous map
  (`TauCeti.localHomologyMap_coefficient_naturality`);
* with the restriction `TauCeti.localHomologyRestriction` from a larger set to a smaller one
  (`TauCeti.localHomologyRestriction_coefficient_naturality`);
* with the identification `TauCeti.localHomologyIsoOfIsOpenEmbedding` of the local homology at a
  point along an open embedding
  (`TauCeti.localHomologyIsoOfIsOpenEmbedding_hom_coefficient_naturality`, and
  `TauCeti.localHomologyIsoOfIsOpenEmbedding_inv_coefficient_naturality` for its inverse).

All three are special cases of the naturality of relative singular homology in the
coefficients, `TopPair.singularHomologyMap_singularHomologyCoefficientMap`.
-/

public section

open CategoryTheory Limits Topology

universe w v u

namespace TauCeti

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] {R R' : A}
  {M : Type w} [TopologicalSpace M]

/-- **Maps of local homology are natural in the coefficients.** For a continuous map
`j : M → N` and `j ⁻¹' T ⊆ S`, the map `Hₖ(M, M ∖ S) ⟶ Hₖ(N, N ∖ T)` commutes with the maps
induced by a morphism of coefficients `ψ : R ⟶ R'`. -/
@[reassoc]
theorem localHomologyMap_coefficient_naturality {N : Type w} [TopologicalSpace N] (ψ : R ⟶ R')
    (j : C(M, N)) {S : Set M} {T : Set N} (h : j ⁻¹' T ⊆ S) (k : ℕ) :
    localHomologyMap R j h k ≫
        (TopPair.ofSubset (Tᶜ : Set (TopCat.of N))).singularHomologyCoefficientMap ψ k =
      (TopPair.ofSubset (Sᶜ : Set (TopCat.of M))).singularHomologyCoefficientMap ψ k ≫
        localHomologyMap R' j h k := by
  rw [localHomologyMap_def, localHomologyMap_def]
  exact TopPair.singularHomologyMap_singularHomologyCoefficientMap ψ _ k

/-- **Restrictions of local homology are natural in the coefficients.** For `S ⊆ T`, the
restriction `Hₖ(M, M ∖ T) ⟶ Hₖ(M, M ∖ S)` commutes with the maps induced by a morphism of
coefficients `ψ : R ⟶ R'`. -/
@[reassoc]
theorem localHomologyRestriction_coefficient_naturality (ψ : R ⟶ R') {S T : Set M} (h : S ⊆ T)
    (k : ℕ) :
    localHomologyRestriction R h k ≫
        (TopPair.ofSubset (Sᶜ : Set (TopCat.of M))).singularHomologyCoefficientMap ψ k =
      (TopPair.ofSubset (Tᶜ : Set (TopCat.of M))).singularHomologyCoefficientMap ψ k ≫
        localHomologyRestriction R' h k := by
  have := localHomologyMap_coefficient_naturality ψ (ContinuousMap.id M) (S := T) (T := S) h k
  -- `localHomologyMap_id` gives the restriction from `T` to `ContinuousMap.id M ⁻¹' S`, which
  -- is `S` by definition; the implicit arguments must be named since `h` alone does not fix them.
  rwa [localHomologyMap_id R (S := T) (T := S) h, localHomologyMap_id R' (S := T) (T := S) h]
    at this

/-- **Local homology along an open embedding is natural in the coefficients.** For an open
embedding `ι : M → N` into a `T₁` space and a point `x` of `M`, the identification
`Hₖ(M, M ∖ {x}) ≅ Hₖ(N, N ∖ {ι x})` commutes with the maps induced by a morphism of
coefficients `ψ : R ⟶ R'`. -/
@[reassoc]
theorem localHomologyIsoOfIsOpenEmbedding_hom_coefficient_naturality {N : Type w}
    [TopologicalSpace N] [T1Space N] (ψ : R ⟶ R') {ι : M → N} (hι : IsOpenEmbedding ι) (x : M)
    (k : ℕ) :
    (localHomologyIsoOfIsOpenEmbedding R hι x k).hom ≫
        (TopPair.ofSubset ({ι x}ᶜ : Set (TopCat.of N))).singularHomologyCoefficientMap ψ k =
      (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyCoefficientMap ψ k ≫
        (localHomologyIsoOfIsOpenEmbedding R' hι x k).hom := by
  rw [localHomologyIsoOfIsOpenEmbedding_hom, localHomologyIsoOfIsOpenEmbedding_hom]
  exact localHomologyMap_coefficient_naturality ψ _ _ k

/-- **Local homology along an open embedding is natural in the coefficients**, for the inverse
identification. For an open embedding `ι : M → N` into a `T₁` space and a point `x` of `M`, the
map `Hₖ(N, N ∖ {ι x}) ⟶ Hₖ(M, M ∖ {x})` commutes with the maps induced by a morphism of
coefficients `ψ : R ⟶ R'`. -/
@[reassoc]
theorem localHomologyIsoOfIsOpenEmbedding_inv_coefficient_naturality {N : Type w}
    [TopologicalSpace N] [T1Space N] (ψ : R ⟶ R') {ι : M → N} (hι : IsOpenEmbedding ι) (x : M)
    (k : ℕ) :
    (localHomologyIsoOfIsOpenEmbedding R hι x k).inv ≫
        (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyCoefficientMap ψ k =
      (TopPair.ofSubset ({ι x}ᶜ : Set (TopCat.of N))).singularHomologyCoefficientMap ψ k ≫
        (localHomologyIsoOfIsOpenEmbedding R' hι x k).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv,
    localHomologyIsoOfIsOpenEmbedding_hom_coefficient_naturality]

end TauCeti

end
