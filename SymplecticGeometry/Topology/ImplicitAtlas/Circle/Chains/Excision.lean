/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.Homology
import TauCeti.AlgebraicTopology.Singular.Excision

/-!
# Excision for the equivariant chains

Let `f : P ⟶ Q` be an equivariant map of circle pairs, with pairs $(Y, Y')$ and $(Z, Z')$, that is
an embedding of ambient spaces, whose image $A \subseteq Z$ and the subspace $Z'$ have interiors
covering $Z$, and such that $Y'$ is the preimage of $Z'$. Then `f` induces isomorphisms on the
cohomology of the equivariant chains `circleChains R` in every degree
(`SymplecticGeometry.circleChains.isIso_homologyMap_map_of_excision`). The main case is the
inclusion of circle pairs $(U, U \cap B) \to (X, B)$ for invariant subsets `U` and `B` of a space
`X` with a continuous action of `Circle` whose interiors cover `X`
(`SymplecticGeometry.circleChains.isIso_homologyMap_map_subMulAction`).

The proof goes through the Borel pairs. In cochain degrees $\ge 0$ both sides vanish
(`circleChains.isZero_homology_obj`). In degree $-(j+1)$, the natural isomorphism
`circleChains.homologyIso` reduces the claim to the map $H_j(B(Y), B(Y')) \to H_j(B(Z), B(Z'))$.
The map $B(Y) \to B(Z)$ is an embedding (`circleBorel.isEmbedding_baseSpaceMap`), so it identifies
the pair $(B(Y), B(Y'))$ with the pair $(I, I \cap B(Z'))$ of its image $I$
(`circleBorel.mem_baseSubset_iff_baseSpaceMap_mem`). The quotient map $E(Z) \to B(Z)$ is open, so
the images of the interiors of $A \times ES^1$ and $Z' \times ES^1$ are open, and they cover $B(Z)$
(`circleBorel.interior_range_baseSpaceMap_union_interior_baseSubset`). Tau Ceti's singular
excision `TopPair.isIso_singularHomologyMap_excisionMap` then applies.

## Main results

* `SymplecticGeometry.circleBorel.isIso_singularHomologyMap_base_map_of_excision`: excision for
  the Borel pairs.
* `SymplecticGeometry.circleChains.isIso_homologyMap_map_of_excision`: excision for the
  equivariant chains.
* `SymplecticGeometry.circleChains.isIso_homologyMap_map_subMulAction`: the case of invariant
  subsets.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Proposition 2.21: excision.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), §8.1][Pardon2016] (equivariant homology
  of pairs through the Borel construction).
-/

public section

noncomputable section

universe u

open CategoryTheory Limits HomologicalComplex Topology

namespace SymplecticGeometry

open CirclePair

namespace circleBorel

attribute [local instance] CirclePair.mulAction CirclePair.continuousSMul

variable {P Q : CirclePair.{u}} (f : P ⟶ Q)

/-- If the subspace of `P` is the preimage of that of `Q` under `f`, then the subspace $B(Y')$ of
the Borel pair of `P` is the preimage of the subspace $B(Z')$ of that of `Q` under the map
$B(Y) \to B(Z)$. -/
lemma mem_baseSubset_iff_baseSpaceMap_mem
    (hsub : ∀ y, TopPair.Hom.fst (forget.map f) y ∈ Set.range (forget.obj Q).map →
      y ∈ Set.range (forget.obj P).map) (x : baseSpace P) :
    x ∈ baseSubset P ↔ baseSpaceMap f x ∈ baseSubset Q := by
  obtain ⟨y, rfl⟩ := quotientMap_surjective P x
  rw [baseSpaceMap_quotientMap_apply, quotientMap_mem_baseSubset_iff,
    quotientMap_mem_baseSubset_iff]
  refine ⟨fun hy ↦ mapsTo_totalSpaceMap f hy, fun hy ↦ ?_⟩
  rw [mem_totalSubset_iff, totalSpaceMap_fst] at hy
  exact (mem_totalSubset_iff y).2 (hsub y.1 hy)

/-- If the interiors of the image of `f` and of the subspace of `Q` cover the ambient space of
`Q`, then the interiors of the image of $B(Y) \to B(Z)$ and of the subspace $B(Z')$ cover $B(Z)$,
since the quotient map $E(Z) \to B(Z)$ is open and surjective. -/
lemma interior_range_baseSpaceMap_union_interior_baseSubset
    (hcov : interior (Set.range (TopPair.Hom.fst (forget.map f))) ∪
      interior (Set.range (forget.obj Q).map) = Set.univ) :
    interior (Set.range (baseSpaceMap f)) ∪ interior (baseSubset Q) = Set.univ := by
  have hopen (s : Set (forget.obj Q).fst) (hs : IsOpen s) :
      IsOpen (quotientMap Q '' (Prod.fst ⁻¹' s : Set (totalSpace Q))) := by
    rw [coe_quotientMap]
    exact MulAction.isOpenQuotientMap_quotientMk.isOpenMap _ (hs.preimage continuous_fst)
  refine Set.eq_univ_of_forall fun z ↦ ?_
  obtain ⟨y, rfl⟩ := quotientMap_surjective Q z
  rcases hcov.symm ▸ Set.mem_univ y.1 with h | h
  · refine Or.inl (interior_maximal ?_ (hopen _ isOpen_interior) ⟨y, h, rfl⟩)
    rw [range_baseSpaceMap, range_totalSpaceMap]
    exact Set.image_mono (Set.preimage_mono interior_subset)
  · refine Or.inr (interior_maximal ?_ (hopen _ isOpen_interior) ⟨y, h, rfl⟩)
    rintro _ ⟨x, hx, rfl⟩
    exact (quotientMap_mem_baseSubset_iff Q).2 ((mem_totalSubset_iff x).2 (interior_subset hx))

/-- **Excision for the Borel pairs.** Let `f : P ⟶ Q` be an equivariant map of circle pairs, with
pairs $(Y, Y')$ and $(Z, Z')$, that is an embedding of ambient spaces, such that $Y'$ is the
preimage of $Z'$ and the interiors of the image of `f` and of $Z'$ cover $Z$. Then the map of
Borel pairs $(B(Y), B(Y')) \to (B(Z), B(Z'))$ induces isomorphisms on singular homology. -/
theorem isIso_singularHomologyMap_base_map_of_excision {C : Type*} [Category C] [Abelian C]
    [HasCoproducts.{u} C] (M : C) (hf : IsEmbedding (TopPair.Hom.fst (forget.map f)))
    (hsub : ∀ y, TopPair.Hom.fst (forget.map f) y ∈ Set.range (forget.obj Q).map →
      y ∈ Set.range (forget.obj P).map)
    (hcov : interior (Set.range (TopPair.Hom.fst (forget.map f))) ∪
      interior (Set.range (forget.obj Q).map) = Set.univ) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (base.map f) M n) := by
  let e := TopPair.ofSubsetIso (X := baseSpace P) (Y := TopCat.of (Set.range (baseSpaceMap f)))
    (B := baseSubset P)
    (isEmbedding_baseSpaceMap hf).toHomeomorph (B' := Subtype.val ⁻¹' baseSubset Q) fun x ↦ by
      rw [Set.mem_preimage, IsEmbedding.toHomeomorph_apply_coe]
      exact mem_baseSubset_iff_baseSpaceMap_mem f hsub x
  have hfac : base.map f =
      e.hom ≫ TopPair.excisionMap (Set.range (baseSpaceMap f)) (baseSubset Q) := by
    refine TopPair.hom_ext_of_fst _ ?_
    -- `erw` here and below: `base.obj P` is `TopPair.ofSubset (baseSubset P)` only after unfolding
    -- `base`, so the motives that `rw` builds are not type-correct at reducible transparency.
    erw [TopPair.Hom.fst_comp, TopPair.ofSubsetIso_hom, base_map_fst]
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    erw [ConcreteCategory.comp_apply, TopPair.ofSubsetMap_fst_apply, TopPair.excisionMap_fst_apply,
      TopCat.ofHom_apply]
    exact (IsEmbedding.toHomeomorph_apply_coe _ x).symm
  have h₂ := TopPair.isIso_singularHomologyMap_excisionMap M _ _
    (interior_range_baseSpaceMap_union_interior_baseSubset f hcov) n
  have h₁ : IsIso (TopPair.singularHomologyMap e.hom M n) :=
    (TopPair.singularHomologyMapIso M e n).isIso_hom
  erw [hfac, TopPair.singularHomologyMap_comp]
  exact IsIso.comp_isIso' h₁ h₂

end circleBorel

namespace circleChains

variable (R : Type u) [CommRing R]

/-- **Excision for the equivariant chains.** Let `f : P ⟶ Q` be an equivariant map of circle
pairs, with pairs $(Y, Y')$ and $(Z, Z')$, that is an embedding of ambient spaces, such that $Y'$
is the preimage of $Z'$ and the interiors of the image of `f` and of $Z'$ cover $Z$. Then `f`
induces isomorphisms on the cohomology of the equivariant chains `circleChains R` in every
degree. -/
theorem isIso_homologyMap_map_of_excision {P Q : CirclePair.{u}} (f : P ⟶ Q)
    (hf : IsEmbedding (TopPair.Hom.fst (forget.map f)))
    (hsub : ∀ y, TopPair.Hom.fst (forget.map f) y ∈ Set.range (forget.obj Q).map →
      y ∈ Set.range (forget.obj P).map)
    (hcov : interior (Set.range (TopPair.Hom.fst (forget.map f))) ∪
      interior (Set.range (forget.obj Q).map) = Set.univ) (n : ℤ) :
    IsIso (homologyMap ((circleChains R).map f) n) := by
  rcases le_or_gt 0 n with hn | hn
  · exact ⟨0, (isZero_homology_obj R P hn).eq_of_src _ _,
      (isZero_homology_obj R Q hn).eq_of_src _ _⟩
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = -((j : ℤ) + 1) := ⟨(-n - 1).toNat, by omega⟩
  have := circleBorel.isIso_singularHomologyMap_base_map_of_excision f (ModuleCat.of R R) hf hsub
    hcov j
  have h := (NatIso.isIso_map_iff (homologyIso R j) f).2 (by
    rw [Functor.comp_map, TopPair.singularHomologyFunctor_map]
    infer_instance)
  rwa [Functor.comp_map, homologyFunctor_map] at h

/-- **Excision for the equivariant chains, for invariant subsets.** Let `Circle` act continuously
on `X`, and let `U` and `B` be invariant subsets of `X` whose interiors cover `X`. Then the
inclusion of circle pairs $(U, U \cap B) \to (X, B)$ induces isomorphisms on the cohomology of
the equivariant chains `circleChains R` in every degree. -/
theorem isIso_homologyMap_map_subMulAction {X : Type u} [TopologicalSpace X] [MulAction Circle X]
    [ContinuousSMul Circle X] (U B : SubMulAction Circle X)
    (h : interior (U : Set X) ∪ interior (B : Set X) = Set.univ) (n : ℤ) :
    IsIso (homologyMap ((circleChains R).map
      (CirclePair.ofHom (X := TopCat.of U) (Y := TopCat.of X) (S := Subtype.val ⁻¹' (B : Set X))
        (T := (B : Set X)) (hS := fun g _ hx ↦ B.smul_mem g hx)
        (hT := fun g _ hx ↦ B.smul_mem g hx)
        (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩) (fun _ _ ↦ rfl)
        (fun _ hx ↦ hx))) n) := by
  refine isIso_homologyMap_map_of_excision R _ ?_ (fun y hy ↦ ?_) ?_ n
  -- `erw`: the pair `forget.obj (of _ S _)` is `TopPair.ofSubset S` only after unfolding `forget`
  -- and `of`, so `rw` does not match `forget_map_ofHom` and `TopPair.range_ofSubset_map`.
  · erw [forget_map_ofHom, TopPair.ofSubsetMap_fst]
    exact IsEmbedding.subtypeVal
  · erw [TopPair.range_ofSubset_map, forget_map_ofHom, TopPair.ofSubsetMap_fst_apply] at hy
    erw [TopPair.range_ofSubset_map]
    exact hy
  · erw [TopPair.range_ofSubset_map, forget_map_ofHom, TopPair.ofSubsetMap_fst]
    exact (congrArg (fun s : Set X ↦ interior s ∪ interior (B : Set X) = Set.univ)
      Subtype.range_coe).mpr h

end circleChains

end SymplecticGeometry

end
