/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.HomotopyKSheaf
public import TauCeti.Topology.Sheaves.KSheaf.Pullback

/-!
# Maps of relative singular chains induced by continuous maps

For a continuous map `j : M → N` and subsets `S ⊆ M`, `T ⊆ N` with `j ⁻¹' T ⊆ S`, the map of
pairs `j : (M, M ∖ S) ⟶ (N, N ∖ T)` induces a chain map `C(M, M ∖ S) ⟶ C(N, N ∖ T)` of the
relative singular chains of Tau Ceti's `TauCeti.localChainComplex` (`TauCeti.localChainMap`). It
commutes with the restriction maps `TauCeti.localChainRestriction`, and on homology it is Tau
Ceti's map of local homology `TauCeti.localHomologyMap`, whose definition this one follows at the
level of chains. The identity and composition lemmas `TauCeti.localChainMap_id` and
`TauCeti.localChainMap_comp` follow Tau Ceti's `TauCeti.localHomologyMap_id` and
`TauCeti.localHomologyMap_comp` step for step, at the level of chains.

So for monotone maps `Z` and `Z'` from the compact subsets of a space `X` to the subsets of `M`
and of `N`, with `j ⁻¹' Z' K ⊆ Z K` for every `K`, these chain maps form a morphism
`C_(p - •)(M, M ∖ Z K) ⟶ C_(p - •)(N, N ∖ Z' K)` of the K-presheaves of relative chains of Tau
Ceti's `TauCeti.localChainKPresheaf` (`TauCeti.localChainKPresheafMap`). The pullback of that
K-presheaf by a continuous map `f` is the one along `K ↦ Z (f K)`
(`TauCeti.pullback_obj_localChainKPresheaf`).

## Main definitions

* `TauCeti.localChainMap R j h`: the chain map `C(M, M ∖ S) ⟶ C(N, N ∖ T)` induced by `j`.
* `TauCeti.localChainKPresheafMap R j hZ p`: the morphism of K-presheaves of relative chains
  induced by `j`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Lemma A.6.3 (Lemma A.6.2 in arXiv:1309.2370v4), for
  the K-presheaves of relative chains.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace HomologicalComplex Set

universe w v u

namespace TauCeti

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {M N : Type w} [TopologicalSpace M] [TopologicalSpace N] (j : C(M, N))

/-- For a continuous map `j : M → N` and sets `S ⊆ M`, `T ⊆ N` with `j ⁻¹' T ⊆ S`, the chain map
`C(M, M ∖ S) ⟶ C(N, N ∖ T)` of relative singular chains induced by the map of pairs
`j : (M, M ∖ S) ⟶ (N, N ∖ T)`. -/
def localChainMap {S : Set M} {T : Set N} (h : j ⁻¹' T ⊆ S) :
    localChainComplex R S ⟶ localChainComplex R T :=
  TopPair.singularChainComplexMap
    (TopPair.ofSubsetMap (X := TopCat.of M) (Y := TopCat.of N) (B := Sᶜ) (B' := Tᶜ)
      (TopCat.ofHom j) ((mapsTo_preimage _ _).mono_left (compl_subset_compl.2 h))) R

lemma localChainMap_def {S : Set M} {T : Set N} (h : j ⁻¹' T ⊆ S) :
    localChainMap R j h =
      TopPair.singularChainComplexMap
        (TopPair.ofSubsetMap (X := TopCat.of M) (Y := TopCat.of N) (B := Sᶜ) (B' := Tᶜ)
          (TopCat.ofHom j) ((mapsTo_preimage _ _).mono_left (compl_subset_compl.2 h))) R :=
  (rfl)

/-- The chain map induced by the identity is the restriction map. -/
@[simp]
lemma localChainMap_id {S T : Set M} (h : ContinuousMap.id M ⁻¹' T ⊆ S) :
    localChainMap R (ContinuousMap.id M) h = localChainRestriction R h := by
  rw [localChainMap_def, localChainRestriction_def]
  exact congrArg (TopPair.singularChainComplexMap · R) (TopPair.hom_ext_of_fst _ (rfl))

/-- The chain maps induced by `j` and `j'` compose to the chain map induced by `j' ∘ j`. -/
@[reassoc (attr := simp)]
lemma localChainMap_comp {P : Type w} [TopologicalSpace P] (j' : C(N, P)) {S : Set M}
    {T : Set N} {W : Set P} (h : j ⁻¹' T ⊆ S) (h' : j' ⁻¹' W ⊆ T) :
    localChainMap R j h ≫ localChainMap R j' h' =
      localChainMap R (j'.comp j) ((preimage_mono h').trans h) := by
  rw [localChainMap_def, localChainMap_def, localChainMap_def,
    ← TopPair.singularChainComplexMap_comp]
  exact congrArg (TopPair.singularChainComplexMap · R)
    (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (rfl))

/-- The chain maps induced by `j` commute with the restriction maps. -/
@[reassoc]
lemma localChainMap_comp_localChainRestriction {S S' : Set M} {T T' : Set N} (hS : S ⊆ S')
    (hT : T ⊆ T') (h : j ⁻¹' T ⊆ S) (h' : j ⁻¹' T' ⊆ S') :
    localChainMap R j h' ≫ localChainRestriction R hT =
      localChainRestriction R hS ≫ localChainMap R j h := by
  rw [localChainMap_def, localChainMap_def, localChainRestriction_def, localChainRestriction_def,
    ← TopPair.singularChainComplexMap_comp, ← TopPair.singularChainComplexMap_comp]
  exact congrArg (TopPair.singularChainComplexMap · R)
    (TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ rfl)

/-- On homology, the chain map induced by `j` is the map of local homology induced by `j`. -/
@[simp]
lemma homologyMap_localChainMap {S : Set M} {T : Set N} (h : j ⁻¹' T ⊆ S) (k : ℕ) :
    homologyMap (localChainMap R j h) k = localHomologyMap R j h k := by
  rw [localHomologyMap_def, localChainMap_def]

/-- The pullback of the K-presheaf of relative chains `K ↦ C_(p - •)(M, M ∖ Z K)` on `X` by a
continuous map `f : Y ⟶ X` (Tau Ceti's `TopCat.KPresheaf.pullback`) is the K-presheaf of relative
chains along the composite support map `K ↦ Z (f K)` on `Y`. -/
lemma pullback_obj_localChainKPresheaf {X Y : TopCat.{w}} (Z : Compacts X →o Set M) (p : ℤ)
    (f : Y ⟶ X) :
    (TopCat.KPresheaf.pullback f).obj (localChainKPresheaf R Z p) =
      localChainKPresheaf R (Z.comp ⟨Compacts.map f f.hom.continuous, Compacts.map_mono _ _⟩) p :=
  (rfl)

variable {X : TopCat.{w}} {Z : Compacts X →o Set M} {Z' : Compacts X →o Set N}

/-- For monotone maps `Z`, `Z'` from the compact subsets of `X` to the subsets of `M` and `N` with
`j ⁻¹' Z' K ⊆ Z K` for every `K`, the morphism `C_(p - •)(M, M ∖ Z K) ⟶ C_(p - •)(N, N ∖ Z' K)` of
K-presheaves of relative singular chains induced by `j`. -/
def localChainKPresheafMap (hZ : ∀ K, j ⁻¹' Z' K ⊆ Z K) (p : ℤ) :
    localChainKPresheaf R Z p ⟶ localChainKPresheaf R Z' p where
  app K := extendMap (localChainMap R j (hZ K.unop)) _
  naturality K L h := by
    rw [localChainKPresheaf_map, localChainKPresheaf_map]
    exact (extendMap_comp ..).symm.trans
      ((congrArg (extendMap · _) (localChainMap_comp_localChainRestriction ..).symm).trans
        (extendMap_comp ..))

@[simp]
lemma localChainKPresheafMap_app (hZ : ∀ K, j ⁻¹' Z' K ⊆ Z K) (p : ℤ) (K : (Compacts X)ᵒᵖ) :
    (localChainKPresheafMap R j hZ p).app K = extendMap (localChainMap R j (hZ K.unop)) _ :=
  (rfl)

end TauCeti

end
