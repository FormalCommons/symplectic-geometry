/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.System
public import TauCeti.AlgebraicTopology.Singular.Relative
public import TauCeti.Topology.Category.TopPair
import SymplecticGeometry.Topology.Category.TopPair
import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding

/-!
# Excision of a neighbourhood of a point

Let `M` be a `T₁` space and `Y ⊆ M` a neighbourhood of a point `y`, not necessarily open. Then the
inclusion `(Y, Y ∖ {y}) ⟶ (M, M ∖ {y})` induces an isomorphism on relative singular homology in
every degree, with coefficients in an object of an abelian category. This is excision of the
closed set `M ∖ int Y` from `M ∖ {y}`: both `Y` and `M` contain the open neighbourhood `int Y` of
`y`, whose inclusions are excisions by Tau Ceti's
`TauCeti.isIso_localHomologyMap_singleton_of_isOpenEmbedding_comp`.

The result is stated for the local homology of the subspace `Y`
(`TauCeti.isIso_localHomologyMap_subtypeVal_of_mem_nhds`), and for the pair of a preimage
`π ⁻¹' T` and its complement of `y`, included into `(M, M ∖ {y})` by Tau Ceti's
`TopCat.restrictPreimagePairMap`, both on relative singular homology
(`TopCat.isIso_singularHomologyMap_restrictPreimagePairMap_of_mem_nhds`) and on the homology of
the chains of the relative singular chain functor
(`TopCat.isIso_homologyMap_restrictPreimagePairMap_of_mem_nhds`). The last form is the one in
which the closed strata of a stratified space enter the stratified chains
(`SymplecticGeometry.stratumPair`).

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 3.3: excision for local homology.
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology

universe w v u

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {M : Type w} [TopologicalSpace M] [T1Space M]

namespace TauCeti

/-- **Excision of a neighbourhood of a point.** If `Y` is a neighbourhood of `y` in a `T₁` space
`M`, the inclusion of `Y` induces an isomorphism `Hₖ(Y, Y ∖ {y}) ≅ Hₖ(M, M ∖ {y})`. -/
theorem isIso_localHomologyMap_subtypeVal_of_mem_nhds {Y : Set M} {y : M} (hY : Y ∈ 𝓝 y)
    (h : ContinuousMap.subtypeVal Y ⁻¹' {y} ⊆ {⟨y, mem_of_mem_nhds hY⟩}) (k : ℕ) :
    IsIso (localHomologyMap R (ContinuousMap.subtypeVal Y) h k) :=
  -- The interior of `Y` is an open neighbourhood of `y` in both `Y` and `M`.
  isIso_localHomologyMap_singleton_of_isOpenEmbedding_comp R
    (ContinuousMap.inclusion interior_subset)
    (IsOpenEmbedding.inclusion interior_subset (isOpen_interior.preimage continuous_subtypeVal))
    (ContinuousMap.subtypeVal Y) isOpen_interior.isOpenEmbedding_subtypeVal
    ⟨y, mem_interior_iff_mem_nhds.2 hY⟩ h k

end TauCeti

namespace TopCat

variable {S : Type*} (π : M → S) {T : Set S} {y : M}

/-- **Excision of a neighbourhood of a point, for a preimage.** If the preimage `π ⁻¹' T` is a
neighbourhood of `y` in a `T₁` space `M`, the inclusion of pairs
`(π ⁻¹' T, π ⁻¹' T ∩ {y}ᶜ) ⟶ (M, M ∖ {y})` induces an isomorphism on relative singular homology in
every degree. -/
theorem isIso_singularHomologyMap_restrictPreimagePairMap_of_mem_nhds (hT : π ⁻¹' T ∈ 𝓝 y)
    (k : ℕ) :
    IsIso (TopPair.singularHomologyMap
      (restrictPreimagePairMap (X := TopCat.of M) π ({y}ᶜ : Set M) T) R k) := by
  have hy : y ∈ π ⁻¹' T := mem_of_mem_nhds hT
  have h : ContinuousMap.subtypeVal (π ⁻¹' T) ⁻¹' {y} ⊆ {⟨y, hy⟩} := fun _ hz ↦ Subtype.ext hz
  have := TauCeti.isIso_localHomologyMap_subtypeVal_of_mem_nhds R hT h k
  rw [TauCeti.localHomologyMap_def] at this
  -- The inclusion of pairs is that of the local homology of the subspace `π ⁻¹' T`, read through
  -- the identification of `(π ⁻¹' T, π ⁻¹' T ∖ {y})` with the pair of subsets of `M`.
  have e : restrictPreimagePairMap (X := TopCat.of M) π ({y}ᶜ : Set M) T =
      (TopPair.ofSubsetComplSingletonIso hy).inv ≫
        TopPair.ofSubsetMap (X := TopCat.of (π ⁻¹' T)) (Y := TopCat.of M)
          (TopCat.ofHom (ContinuousMap.subtypeVal _))
          ((mapsTo_preimage _ _).mono_left (compl_subset_compl.2 h)) := by
    refine TopPair.hom_ext_of_fst _ ?_
    rw [TopPair.Hom.fst_comp, TopPair.ofSubsetComplSingletonIso_inv_fst, TopPair.ofSubsetMap_fst,
      restrictPreimagePairMap_fst, Category.id_comp]
  rw [e, TopPair.singularHomologyMap_comp]
  exact IsIso.comp_isIso' inferInstance this

/-- **Excision of a neighbourhood of a point, for the chain functor.** If the preimage `π ⁻¹' T`
is a neighbourhood of `y` in a `T₁` space `M`, the map of chains that the relative singular chain
functor `TopPair.singularChainComplexFunctor` gives to the inclusion of pairs
`(π ⁻¹' T, π ⁻¹' T ∩ {y}ᶜ) ⟶ (M, M ∖ {y})` induces an isomorphism on homology in every
degree. -/
theorem isIso_homologyMap_restrictPreimagePairMap_of_mem_nhds (hT : π ⁻¹' T ∈ 𝓝 y) (k : ℕ) :
    IsIso (HomologicalComplex.homologyMap (((TopPair.singularChainComplexFunctor A).obj R).map
      (restrictPreimagePairMap (X := TopCat.of M) π ({y}ᶜ : Set M) T)) k) := by
  -- The map induced on relative singular homology is, by definition, the map induced on the
  -- homology of the relative singular chains by `TopPair.singularChainComplexMap`.
  have : IsIso (HomologicalComplex.homologyMap (TopPair.singularChainComplexMap
      (restrictPreimagePairMap (X := TopCat.of M) π ({y}ᶜ : Set M) T) R) k) :=
    isIso_singularHomologyMap_restrictPreimagePairMap_of_mem_nhds R π hT k
  rw [TopPair.singularChainComplexFunctor_obj_map, HomologicalComplex.homologyMap_comp,
    HomologicalComplex.homologyMap_comp]
  infer_instance

end TopCat

end
