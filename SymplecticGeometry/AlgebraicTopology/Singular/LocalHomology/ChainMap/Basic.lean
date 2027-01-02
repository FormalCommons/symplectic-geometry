/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.HomotopyKSheaf
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.System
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
Ceti's `TauCeti.localChainKPresheaf` (`TauCeti.localChainKPresheafMap`), which compose as the maps
do (`TauCeti.localChainKPresheafMap_comp`, and `TauCeti.localChainKPresheafMap_id` for the
identity), and whose cohomology, read in local homology through
`HomologicalComplex.extendHomologyIso`, is the map of local homology induced by `j`
(`TauCeti.homologyMap_localChainKPresheafMap_app_comp_extendHomologyIso_hom`). The pullback of
that K-presheaf by a continuous map `f` is the one along `K ↦ Z (f K)`
(`TauCeti.pullback_obj_localChainKPresheaf`), and its cohomology in degree `p - k` is the
K-presheaf `K ↦ H_k(M, M ∖ Z K)` of local homology (`TauCeti.localChainKPresheafHomologyIsoOf`).
This extends Tau Ceti's `TauCeti.localChainKPresheafHomologyIso` from `Compacts.coeOrderHom` to
any `Z`, and its proof is the proof of that declaration.
On a compact set `L` with `Z L = ∅` these chains are those of `M` modulo itself, and vanish
(`TauCeti.isZero_localChainKPresheaf_obj_of_eq_empty`).

## Main definitions

* `TauCeti.localChainMap R j h`: the chain map `C(M, M ∖ S) ⟶ C(N, N ∖ T)` induced by `j`.
* `TauCeti.localChainKPresheafMap R j hZ p`: the morphism of K-presheaves of relative chains
  induced by `j`.
* `TauCeti.localChainKPresheafHomologyIsoOf R Z p k hi`: the cohomology of the K-presheaf of
  relative chains along `Z` is local homology along `Z`.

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
    localChainMap R (ContinuousMap.id M) h = localChainRestriction R (S := T) (T := S) h := by
  rw [localChainMap_def, localChainRestriction_def R (S := T) (T := S) h]
  exact congrArg (TopPair.singularChainComplexMap · R) (TopPair.hom_ext_of_fst _ (rfl))

/-- The chain map induced by the identity, from the relative chains along `S` to themselves, is
the identity. -/
lemma localChainMap_id_self {S : Set M} (h : ContinuousMap.id M ⁻¹' S ⊆ S) :
    localChainMap R (ContinuousMap.id M) h = 𝟙 _ :=
  (localChainMap_id R h).trans (localChainRestriction_refl R S)

/-- A morphism into the relative chains of degree `n` along `S`, followed by the component of
the chain map induced by the identity, is itself. -/
lemma comp_localChainMap_id_f {S : Set M} (h : ContinuousMap.id M ⁻¹' S ⊆ S) {K : A} {n : ℕ}
    (x : K ⟶ (localChainComplex R S).X n) :
    x ≫ (localChainMap R (ContinuousMap.id M) h).f n = x := by
  rw [localChainMap_id_self, id_f, Category.comp_id]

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

/-- At a compact set `L` with `Z L = ∅`, the relative chains `C_(p - •)(M, M ∖ Z L)`, those of
`M` modulo itself, vanish. -/
lemma isZero_localChainKPresheaf_obj_of_eq_empty {X : TopCat.{w}} {Z : Compacts X →o Set M}
    (p : ℤ) {L : Compacts X} (hL : Z L = ∅) :
    IsZero ((localChainKPresheaf R Z p).obj (Opposite.op L)) := by
  rw [localChainKPresheaf_obj, Opposite.unop_op, hL]
  exact ((ComplexShape.embeddingUpIntLE p).extendFunctor A).map_isZero
    (isZero_localChainComplex_empty R)

/-- **The cohomology of local chains along a support map is local homology.** For a monotone map
`Z` from the compact subsets of `X` to the subsets of `M`, the cohomology in degree `i = p - k` of
the K-presheaf `K ↦ C_(p - •)(M, M ∖ Z K)` is the K-presheaf `K ↦ Hₖ(M, M ∖ Z K)`. Tau Ceti's
`TauCeti.localChainKPresheafHomologyIso` is the case of `Compacts.coeOrderHom`; the proof is
its proof. -/
def localChainKPresheafHomologyIsoOf {X : TopCat.{w}} (Z : Compacts X →o Set M) (p : ℤ) (k : ℕ)
    {i : ℤ} (hi : p - k = i) :
    localChainKPresheaf R Z p ⋙ homologyFunctor A (ComplexShape.up ℤ) i ≅
      Z.monotone.functor.op ⋙ localHomologyFunctor R M k :=
  NatIso.ofComponents
    (fun K ↦ (localChainComplex R (Z K.unop)).extendHomologyIso
      (ComplexShape.embeddingUpIntLE p) hi)
    fun _ ↦ (extendHomologyIso_hom_naturality _ _ hi).trans
      (congrArg (_ ≫ ·) (homologyMap_localChainRestriction R _ k))

-- Not `@[simp]`: after this rewrite, the composites around the right side keep the folded
-- objects of the left side, which agree with those of the right side only after unfolding, so
-- `Category.comp_id`, `Category.id_comp` and the `cancelIso` simproc no longer match. `simp`
-- would then fail on `x ≫ 𝟙 _ = x` and on `x ≫ y = 𝟙 _`, for the left sides `x` of this lemma
-- and `y` of `localChainKPresheafHomologyIsoOf_inv_app`,
-- which it proves while this lemma is untagged.
-- Stated in the type of the right side: the left side's type agrees with it only after
-- unfolding the functors, and `simp` needs the two to agree reducibly to close the goal.
lemma localChainKPresheafHomologyIsoOf_hom_app {X : TopCat.{w}} (Z : Compacts X →o Set M) (p : ℤ)
    (k : ℕ) {i : ℤ} (hi : p - k = i) (K : (Compacts X)ᵒᵖ) :
    Eq (α := ((localChainComplex R (Z K.unop)).extend
        (ComplexShape.embeddingUpIntLE p)).homology i ⟶
        (localChainComplex R (Z K.unop)).homology k)
      ((localChainKPresheafHomologyIsoOf R Z p k hi).hom.app K)
      ((localChainComplex R (Z K.unop)).extendHomologyIso
        (ComplexShape.embeddingUpIntLE p) hi).hom :=
  (rfl)

-- Not `@[simp]`, for the reason given at `localChainKPresheafHomologyIsoOf_hom_app`.
-- Stated in the type of the right side, as `localChainKPresheafHomologyIsoOf_hom_app`.
lemma localChainKPresheafHomologyIsoOf_inv_app {X : TopCat.{w}} (Z : Compacts X →o Set M) (p : ℤ)
    (k : ℕ) {i : ℤ} (hi : p - k = i) (K : (Compacts X)ᵒᵖ) :
    Eq (α := (localChainComplex R (Z K.unop)).homology k ⟶
        ((localChainComplex R (Z K.unop)).extend (ComplexShape.embeddingUpIntLE p)).homology i)
      ((localChainKPresheafHomologyIsoOf R Z p k hi).inv.app K)
      ((localChainComplex R (Z K.unop)).extendHomologyIso
        (ComplexShape.embeddingUpIntLE p) hi).inv :=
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

-- Not `@[simp]`: after this rewrite, the composites around the right side keep the folded
-- objects of the left side, which agree with those of the right side only after unfolding, so
-- `Category.comp_id`, `Category.id_comp` and the `cancelIso` simproc no longer match. `simp`
-- would then fail on `x ≫ 𝟙 _ = x` and on `𝟙 _ ≫ x = x`, for the left side `x`,
-- which it proves while this lemma is untagged.
-- Stated in the type of the right side: the left side's type agrees with it only after
-- unfolding `localChainKPresheaf`, and `simp` needs the two to agree reducibly to close the goal.
lemma localChainKPresheafMap_app (hZ : ∀ K, j ⁻¹' Z' K ⊆ Z K) (p : ℤ) (K : (Compacts X)ᵒᵖ) :
    Eq (α := (localChainComplex R (Z K.unop)).extend (ComplexShape.embeddingUpIntLE p) ⟶
        (localChainComplex R (Z' K.unop)).extend (ComplexShape.embeddingUpIntLE p))
      ((localChainKPresheafMap R j hZ p).app K) (extendMap (localChainMap R j (hZ K.unop)) _) :=
  (rfl)

/-- On cohomology in degree `i = p - k`, the morphism of K-presheaves of relative chains induced by
`j`, at a compact set `K` and read in local homology through `extendHomologyIso`, is the map
`H_k(M, M ∖ Z K) ⟶ H_k(N, N ∖ Z' K)` of local homology induced by `j`. -/
@[reassoc]
lemma homologyMap_localChainKPresheafMap_app_comp_extendHomologyIso_hom
    (hZ : ∀ K, j ⁻¹' Z' K ⊆ Z K) (p : ℤ) (k : ℕ) {i : ℤ} (hi : p - k = i) (K : (Compacts X)ᵒᵖ) :
    homologyMap ((localChainKPresheafMap R j hZ p).app K) i ≫
        ((localChainComplex R (Z' K.unop)).extendHomologyIso
          (ComplexShape.embeddingUpIntLE p) hi).hom =
      ((localChainComplex R (Z K.unop)).extendHomologyIso
          (ComplexShape.embeddingUpIntLE p) hi).hom ≫
        localHomologyMap R j (hZ K.unop) k := by
  rw [localChainKPresheafMap_app]
  exact (extendHomologyIso_hom_naturality _ _ hi).trans
    (congrArg (_ ≫ ·) (homologyMap_localChainMap R j _ k))

/-- The morphism of K-presheaves of relative chains induced by the identity of `M`, from the
K-presheaf along `Z` to itself, is the identity. -/
@[simp]
lemma localChainKPresheafMap_id (hZ : ∀ K, ContinuousMap.id M ⁻¹' Z K ⊆ Z K) (p : ℤ) :
    localChainKPresheafMap R (ContinuousMap.id M) hZ p = 𝟙 _ := by
  ext K : 2
  exact (congrArg (extendMap · _) (localChainMap_id_self R _)).trans (extendMap_id _ _)

/-- The morphisms of K-presheaves of relative chains induced by `j` and `j'` compose to the one
induced by `j' ∘ j`. -/
@[reassoc (attr := simp)]
lemma localChainKPresheafMap_comp {P : Type w} [TopologicalSpace P] (j' : C(N, P))
    {Z'' : Compacts X →o Set P} (hZ : ∀ K, j ⁻¹' Z' K ⊆ Z K) (hZ' : ∀ K, j' ⁻¹' Z'' K ⊆ Z' K)
    (p : ℤ) :
    localChainKPresheafMap R j hZ p ≫ localChainKPresheafMap R j' hZ' p =
      localChainKPresheafMap R (j'.comp j) (fun K ↦ (preimage_mono (hZ' K)).trans (hZ K)) p := by
  ext K : 2
  exact (extendMap_comp ..).symm.trans (congrArg (extendMap · _) (localChainMap_comp ..))

end TauCeti

end
