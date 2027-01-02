/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.System

/-!
# Restriction of local homology: between equal sets, and after a map of pairs

For sets `S` and `T` of a space `M` with `S = T`, Tau Ceti's restriction maps
`TauCeti.localHomologyRestriction` in the two directions, `Hₖ(M, M ∖ T) ⟶ Hₖ(M, M ∖ S)` and
back, are inverse to each other. This file packages them as an isomorphism,
`SymplecticGeometry.localHomologyRestrictionIso`, the image of the equality `S = T`, seen as an
isomorphism in the poset of subsets of `M`, under Tau Ceti's presheaf
`TauCeti.localHomologyFunctor`, whose maps are these restrictions. It identifies the local
homology along two descriptions of one set, such as `{x} × {y}` and `{(x, y)}`, or the image of
`{y}` under a map and `{f y}`, without transporting along the equality of the sets.

The file also shows how the restriction meets the maps from the homology of a pair: for
`B ⊆ M ∖ T` and `S ⊆ T`, mapping `Hₖ(M, B)` to the local homology at `T` and then restricting to
`S` is the map from `Hₖ(M, B)` to the local homology at `S`; and it commutes with changes of
coefficients. In the same way, a map of local homology after the map from the homology of a pair
is the map of the composite.

## Main definitions

* `SymplecticGeometry.localHomologyRestrictionIso`: for `S = T`, the isomorphism
  `Hₖ(M, M ∖ T) ≅ Hₖ(M, M ∖ S)` given by restriction, with inverse the restriction back
  (`SymplecticGeometry.localHomologyRestrictionIso_hom`,
  `SymplecticGeometry.localHomologyRestrictionIso_inv`). It is the identification of local
  homology along the equality of the sets
  (`SymplecticGeometry.localHomologyRestrictionIso_eq_eqToIso`,
  `SymplecticGeometry.localHomologyRestriction_eq_eqToHom`).

## Main results

* `SymplecticGeometry.singularHomologyMap_ofSubsetMap_comp_localHomologyRestriction`: the map
  `Hₖ(M, B) ⟶ Hₖ(M, M ∖ T)` followed by the restriction to `S ⊆ T` is the map
  `Hₖ(M, B) ⟶ Hₖ(M, M ∖ S)`.
* `SymplecticGeometry.singularHomologyMap_ofSubsetMap_comp_localHomologyMap`: the map
  `Hₖ(X, B) ⟶ Hₖ(M, M ∖ S)` of `g : X ⟶ M` followed by the map of local homology of `j : M → N`
  is the map `Hₖ(X, B) ⟶ Hₖ(N, N ∖ T)` of `g ≫ j`.
* `SymplecticGeometry.localHomologyRestriction_comp_singularHomologyCoefficientMap`: the
  restriction along `S ⊆ T` commutes with the change of coefficients along `R ⟶ R'`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.3 (local homology).
-/

public section

noncomputable section

open CategoryTheory Limits

universe w v u

namespace SymplecticGeometry

open TauCeti

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A) {M : Type w}
  [TopologicalSpace M]

/-- **The restriction isomorphism of local homology between equal sets**: for `S = T`, the
restriction `Hₖ(M, M ∖ T) ⟶ Hₖ(M, M ∖ S)` along `S ⊆ T` is an isomorphism, with inverse the
restriction along `T ⊆ S`. -/
def localHomologyRestrictionIso {S T : Set M} (h : S = T) (k : ℕ) :
    localHomology R T k ≅ localHomology R S k :=
  (localHomologyFunctor R M k).mapIso (eqToIso h).op

/-- The restriction isomorphism between equal sets is the restriction along `S ⊆ T`. -/
@[simp]
theorem localHomologyRestrictionIso_hom {S T : Set M} (h : S = T) (k : ℕ) :
    (localHomologyRestrictionIso R h k).hom = localHomologyRestriction R h.subset k :=
  (rfl)

/-- The inverse of the restriction isomorphism between equal sets is the restriction along
`T ⊆ S`. -/
@[simp]
theorem localHomologyRestrictionIso_inv {S T : Set M} (h : S = T) (k : ℕ) :
    (localHomologyRestrictionIso R h k).inv = localHomologyRestriction R h.superset k :=
  (rfl)

/-- The restriction isomorphism between equal sets is the identification of local homology along
the equality of the sets. -/
theorem localHomologyRestrictionIso_eq_eqToIso {S T : Set M} (h : S = T) (k : ℕ) :
    localHomologyRestrictionIso R h k =
      eqToIso (congrArg (fun s ↦ localHomology R s k) h.symm) := by
  subst h
  ext
  simp

/-- The restriction along an inclusion `S ⊆ T` of equal sets is the identification of local
homology along the equality of the sets. -/
theorem localHomologyRestriction_eq_eqToHom {S T : Set M} (h : S = T) (k : ℕ) :
    localHomologyRestriction R h.subset k =
      eqToHom (congrArg (fun s ↦ localHomology R s k) h.symm) := by
  rw [← localHomologyRestrictionIso_hom R h, localHomologyRestrictionIso_eq_eqToIso, eqToIso.hom]

/-- For `B ⊆ M ∖ T` and `S ⊆ T`, the map `Hₖ(M, B) ⟶ Hₖ(M, M ∖ T)` followed by the restriction
`Hₖ(M, M ∖ T) ⟶ Hₖ(M, M ∖ S)` is the map `Hₖ(M, B) ⟶ Hₖ(M, M ∖ S)`. -/
@[reassoc, elementwise]
theorem singularHomologyMap_ofSubsetMap_comp_localHomologyRestriction
    {B S T : Set M} (hB : B ⊆ Tᶜ) (h : S ⊆ T) (k : ℕ) :
    TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of M)) hB) R k ≫
        localHomologyRestriction R h k =
      TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (𝟙 (TopCat.of M)) (hB.trans (Set.compl_subset_compl.2 h))) R k := by
  rw [localHomologyRestriction_def, ← TopPair.singularHomologyMap_comp]
  exact congrArg (TopPair.singularHomologyMap · R k)
    (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (Category.comp_id _))

/-- For a map `g : X ⟶ M` carrying `B` into `M ∖ S` and a continuous map `j : M → N` with
`j ⁻¹' T ⊆ S`, the map `Hₖ(X, B) ⟶ Hₖ(M, M ∖ S)` of `g` followed by the map
`Hₖ(M, M ∖ S) ⟶ Hₖ(N, N ∖ T)` of local homology of `j` is the map `Hₖ(X, B) ⟶ Hₖ(N, N ∖ T)` of
`g ≫ j`. -/
@[reassoc, elementwise]
theorem singularHomologyMap_ofSubsetMap_comp_localHomologyMap {N : Type w} [TopologicalSpace N]
    {X : TopCat.{w}} {B : Set X} {S : Set M} {T : Set N} (g : X ⟶ TopCat.of M)
    (hg : Set.MapsTo g B Sᶜ) (j : C(M, N)) (h : j ⁻¹' T ⊆ S) (k : ℕ) :
    TopPair.singularHomologyMap (TopPair.ofSubsetMap g hg) R k ≫ localHomologyMap R j h k =
      TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (B' := Tᶜ) (g ≫ TopCat.ofHom j)
          (((Set.mapsTo_preimage j Tᶜ).mono_left (Set.compl_subset_compl.2 h)).comp hg)) R k := by
  rw [localHomologyMap_def, ← TopPair.singularHomologyMap_comp]
  exact congrArg (TopPair.singularHomologyMap · R k)
    (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ rfl)

variable {R} in
/-- The restriction `Hₖ(M, M ∖ T) ⟶ Hₖ(M, M ∖ S)` along `S ⊆ T` commutes with the change of
coefficients along a morphism `φ : R ⟶ R'`. -/
@[reassoc]
theorem localHomologyRestriction_comp_singularHomologyCoefficientMap {R' : A} (φ : R ⟶ R')
    {S T : Set M} (h : S ⊆ T) (k : ℕ) :
    localHomologyRestriction R h k ≫
        (TopPair.ofSubset (Sᶜ : Set (TopCat.of M))).singularHomologyCoefficientMap φ k =
      (TopPair.ofSubset (Tᶜ : Set (TopCat.of M))).singularHomologyCoefficientMap φ k ≫
        localHomologyRestriction R' h k := by
  rw [localHomologyRestriction_def, localHomologyRestriction_def]
  exact TopPair.singularHomologyMap_singularHomologyCoefficientMap φ _ k

end SymplecticGeometry

end
