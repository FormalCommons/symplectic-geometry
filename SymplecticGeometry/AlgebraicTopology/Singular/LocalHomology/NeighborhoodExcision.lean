/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

import TauCeti.AlgebraicTopology.Singular.LocalHomology.System
public import TauCeti.AlgebraicTopology.Singular.Relative
public import TauCeti.Topology.Category.TopPair
import SymplecticGeometry.Topology.Category.TopPair
import SymplecticGeometry.AlgebraicTopology.Singular.ChainComplexFunctor
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding

/-!
# Excision of a neighbourhood of a point

Let `M` be a `T₁` space and `π ⁻¹' T ⊆ M` a preimage that is a neighbourhood of a point `y`, not
necessarily open. Then the inclusion of pairs `(π ⁻¹' T, π ⁻¹' T ∩ {y}ᶜ) ⟶ (M, M ∖ {y})`, Tau
Ceti's `TopCat.restrictPreimagePairMap`, induces an isomorphism in every degree, with
coefficients in an object of an abelian category. On the local homology of the subspace
`π ⁻¹' T` this is `TauCeti.isIso_localHomologyMap_singleton_of_isEmbedding`, applied to the
inclusion of a subspace that is a neighbourhood of `y`; this file reads it on the pair of
subsets of `M`, both on relative singular homology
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
  -- The ascription states the map at `{y}` rather than at `{(subtypeVal _) ⟨y, hy⟩}`, so that
  -- `localHomologyMap_def` rewrites it and its target pair is the one of `e` below.
  have : IsIso (TauCeti.localHomologyMap R (ContinuousMap.subtypeVal (π ⁻¹' T)) h k) :=
    TauCeti.isIso_localHomologyMap_singleton_of_isEmbedding R
      (g := ContinuousMap.subtypeVal (π ⁻¹' T)) IsEmbedding.subtypeVal (x := ⟨y, hy⟩)
      (by rw [ContinuousMap.subtypeVal_apply]; convert hT; ext; simp) h k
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
      (restrictPreimagePairMap (X := TopCat.of M) π ({y}ᶜ : Set M) T)) k) :=
  (TopPair.isIso_homologyMap_singularChainComplexFunctor_obj_map_iff _ R k).2
    (isIso_singularHomologyMap_restrictPreimagePairMap_of_mem_nhds R π hT k)

end TopCat

end
