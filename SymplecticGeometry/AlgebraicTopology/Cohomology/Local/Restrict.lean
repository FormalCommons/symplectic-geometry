/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Excision
public import SymplecticGeometry.Data.Set.Function
public import SymplecticGeometry.Topology.ContinuousMap.Basic
import SymplecticGeometry.Topology.Category.TopPair

/-!
# Local cohomology only depends on a neighbourhood of the point

Let `Y` be a `T1` space, `B ⊆ Y` and `y ∈ B`. The relative singular cohomology of the pair
`(B, B ∖ {y})` is determined by any open set of `Y` around `y` inside `B`: for an open `O ⊆ Y`
with `y ∈ O ⊆ B`, the inclusion `(O, O ∖ {y}) ⟶ (B, B ∖ {y})` is an isomorphism on cohomology, in
every degree and for all coefficients
(`TopPair.isIso_singularCohomologyMap_ofSubsetMap_inclusion`), and so injective there
(`TopPair.injective_singularCohomologyMap_ofSubsetMap_inclusion`). As `{y}` is closed in `B`, this
is Tau Ceti's excision along the open embedding `O ↪ B`
(`TopPair.isIso_singularCohomologyMap_ofSubsetMap_of_isOpenEmbedding`).

For the neighbourhood `univ` of `y` in `Y` itself, the inclusion `(univ, univ ∖ {y}) ⟶ (Y, Y ∖ {y})`
is the isomorphism of pairs of the homeomorphism `univ ≃ₜ Y`, so it stays injective on cohomology
after composing with any isomorphism of pairs
(`TopPair.injective_singularCohomologyMap_ofSubsetMap_subtypeVal_univ_comp`).

## Main results

* `TopPair.isIso_singularCohomologyMap_ofSubsetMap_inclusion`: in a `T1` space, restriction
  from `(B, B ∖ {y})` to `(O, O ∖ {y})`, for `O` open in `Y` with `y ∈ O ⊆ B`, is an isomorphism
  on relative cohomology.
* `TopPair.injective_singularCohomologyMap_ofSubsetMap_inclusion`: that restriction is, in
  particular, injective on relative cohomology.
* `TopPair.injective_singularCohomologyMap_ofSubsetMap_subtypeVal_univ_comp`: the inclusion
  `(univ, univ ∖ {y}) ⟶ (Y, Y ∖ {y})`, followed by an isomorphism of pairs, is injective on
  cohomology.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.2 (local homology groups)
  and Section 3.1 (excision in cohomology).
-/

public section

noncomputable section

open CategoryTheory Limits Set

universe w v u

namespace TopPair

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
  (k : Type*) [Ring k] [Linear k C] (M : C)

/-- **Restriction to a smaller open neighbourhood is an isomorphism on local cohomology.** In a
`T1` space `Y`, let `O ⊆ B` with `O` open and `y ∈ O`. The inclusion of pairs
`(O, O ∖ {y}) ⟶ (B, B ∖ {y})` induces isomorphisms `Hⁿ(B, B ∖ {y}) ⟶ Hⁿ(O, O ∖ {y})`: it is
excision of `B ∖ O` from `(B, B ∖ {y})`, read on `O`. -/
theorem isIso_singularCohomologyMap_ofSubsetMap_inclusion {Y : Type w} [TopologicalSpace Y]
    [T1Space Y] {O B : Set Y} (hO : IsOpen O) (hOB : O ⊆ B) {y : Y} (hy : y ∈ O) (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (ofSubsetMap (X := TopCat.of O) (Y := TopCat.of B)
        (TopCat.ofHom (ContinuousMap.inclusion hOB))
        (B := {Subtype.mk y hy}ᶜ) (B' := {Subtype.mk y (hOB hy)}ᶜ)
        ((Set.inclusion_injective hOB).mapsTo_compl_singleton _)) n) := by
  -- `(B, B ∖ {y})` is excised to `(O, O ∖ {y})` along the open embedding `O ↪ B`. The instance is
  -- built first and then matched with the goal: elaborating it against the goal times out.
  have hf : Topology.IsOpenEmbedding (TopCat.ofHom (X := O) (Y := B)
      (ContinuousMap.inclusion hOB)) :=
    Topology.IsOpenEmbedding.inclusion hOB (hO.preimage continuous_subtypeVal)
  have h := isIso_singularCohomologyMap_ofSubsetMap_of_isOpenEmbedding (R := R) (k := k) (M := M)
    hf (S := {Subtype.mk y hy}ᶜ) (T := {Subtype.mk y (hOB hy)}ᶜ)
    ((Set.inclusion_injective hOB).mapsTo_compl_singleton _)
    (fun _ hw h ↦ hw (congrArg (Set.inclusion hOB) h)) isClosed_singleton.isOpen_compl
    (fun _ hw ↦ ⟨⟨y, hy⟩, (of_not_not hw).symm⟩) n
  exact h

/-- **Restriction to a smaller open neighbourhood is injective on local cohomology.** In a `T1`
space `Y`, let `O ⊆ B` with `O` open and `y ∈ O`. The inclusion of pairs
`(O, O ∖ {y}) ⟶ (B, B ∖ {y})` induces injective maps `Hⁿ(B, B ∖ {y}) ⟶ Hⁿ(O, O ∖ {y})`. -/
theorem injective_singularCohomologyMap_ofSubsetMap_inclusion {Y : Type w} [TopologicalSpace Y]
    [T1Space Y] {O B : Set Y} (hO : IsOpen O) (hOB : O ⊆ B) {y : Y} (hy : y ∈ O) (n : ℕ) :
    Function.Injective (ConcreteCategory.hom (TopPair.singularCohomologyMap (R := R) (k := k)
      (M := M) (ofSubsetMap (X := TopCat.of O) (Y := TopCat.of B)
        (TopCat.ofHom (ContinuousMap.inclusion hOB))
        (B := {Subtype.mk y hy}ᶜ) (B' := {Subtype.mk y (hOB hy)}ᶜ)
        ((Set.inclusion_injective hOB).mapsTo_compl_singleton _)) n)) :=
  have := isIso_singularCohomologyMap_ofSubsetMap_inclusion R k M hO hOB hy n
  ConcreteCategory.injective_of_mono_of_preservesPullback _

/-- **The whole space as a neighbourhood of a point.** For a point `y` of `Y` and an isomorphism
of pairs `i` out of `(Y, Y ∖ {y})`, the inclusion `(univ, univ ∖ {y}) ⟶ (Y, Y ∖ {y})` followed by
`i` is injective on cohomology, in every degree: the inclusion is the isomorphism of pairs of the
homeomorphism `univ ≃ₜ Y`. -/
theorem injective_singularCohomologyMap_ofSubsetMap_subtypeVal_univ_comp {Y : Type w}
    [TopologicalSpace Y] (y : Y) {Q : TopPair.{w}} (i : ofSubset (X := TopCat.of Y) {y}ᶜ ≅ Q)
    (n : ℕ) :
    Function.Injective (ConcreteCategory.hom (TopPair.singularCohomologyMap (R := R) (k := k)
      (M := M) (ofSubsetMap (X := TopCat.of (univ : Set Y)) (Y := TopCat.of Y)
        (TopCat.ofHom (ContinuousMap.subtypeVal univ)) (B := {⟨y, mem_univ y⟩}ᶜ)
        (B' := {y}ᶜ) (ContinuousMap.mapsTo_subtypeVal_compl_singleton _ _) ≫
        i.hom) n)) := by
  let j := ofSubsetIso (X := TopCat.of (univ : Set Y)) (Y := TopCat.of Y)
    (Homeomorph.Set.univ Y) (B := {⟨y, mem_univ y⟩}ᶜ) (B' := {y}ᶜ)
    (fun w ↦ by simp [Subtype.ext_iff]) ≪≫ i
  have hj : j.hom = ofSubsetMap (X := TopCat.of (univ : Set Y)) (Y := TopCat.of Y)
      (TopCat.ofHom (ContinuousMap.subtypeVal univ)) (B := {⟨y, mem_univ y⟩}ᶜ)
      (B' := {y}ᶜ) (ContinuousMap.mapsTo_subtypeVal_compl_singleton _ _) ≫ i.hom := by
    rw [Iso.trans_hom]
    congr 1
    refine hom_ext_of_fst _ (ConcreteCategory.hom_ext _ _ fun w ↦ ?_)
    rw [ofSubsetIso_hom_fst_apply]
    -- The `MapsTo` proof inside the `ofSubsetMap` term is a lambda whose type is
    -- `Set.MapsTo …` only up to unfolding, so the goal fails `rw`'s type check;
    -- `generalize_proofs` replaces it by a hypothesis.
    generalize_proofs
    rw [ofSubsetMap_fst_apply]
    simp only [ConcreteCategory.hom_ofHom]
    exact (ContinuousMap.subtypeVal_apply univ w).symm
  have hinj := ConcreteCategory.injective_of_mono_of_preservesPullback
    (singularCohomologyMapIso R k M j n).hom
  rwa [singularCohomologyMapIso_hom, hj] at hinj

end TopPair

end
