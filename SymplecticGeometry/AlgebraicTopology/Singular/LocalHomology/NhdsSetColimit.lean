/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.System
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Neighborhood

/-!
# Maps out of local homology are determined on neighbourhoods

Let `M` be a Hausdorff space and `S ⊆ M`. With coefficients in an abelian category whose filtered
colimits are exact, `Hₖ(M, M ∖ S)` is the colimit of the groups `Hₖ(M, M ∖ U)` over the
neighbourhoods `U` of `S`, with the restrictions as legs (Tau Ceti's
`TauCeti.isColimitComplPairCocone`, applied to the downward directed family of neighbourhoods of
`S`). So two maps out of `Hₖ(M, M ∖ S)` are equal once they agree after each of these
restrictions (`TauCeti.localHomology_hom_ext_of_forall_mem_nhdsSet`).

The proof adapts the one of Tau Ceti's `TauCeti.exists_mem_nhdsSet_localHomologyRestriction_eq`,
stated there for coefficients in a module: it uses the same family of neighbourhoods of `S`,
indexed by the order dual, with the complement of a compact set disjoint from `S` as the
neighbourhood that misses it, and the same reading of `TauCeti.isColimitComplPairCocone` as a
colimit of local homology groups and restrictions (Tau Ceti's private `isColimitLocalHomology`).
It ends with `IsColimit.hom_ext` where Tau Ceti's proof takes a representative of a class.

## Main results

* `TauCeti.localHomology_hom_ext_of_forall_mem_nhdsSet`: two maps out of `Hₖ(M, M ∖ S)` that
  agree after the restriction from every neighbourhood of `S` are equal.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 3.3, the proof of Lemma 3.27, which
  Tau Ceti's file cites for its colimit over neighbourhoods.
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology

universe w v u

namespace TauCeti

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A]
  [HasFilteredColimitsOfSize.{w, w} A] [AB5OfSize.{w, w} A] (R : A) {M : Type w}
  [TopologicalSpace M] [T2Space M]

/-- **Maps out of local homology are determined on neighbourhoods.** In a Hausdorff space, for
coefficients with exact filtered colimits, two maps out of `Hₖ(M, M ∖ S)` are equal once they
agree after the restriction from `Hₖ(M, M ∖ U)` for every neighbourhood `U` of `S`. -/
theorem localHomology_hom_ext_of_forall_mem_nhdsSet {S : Set M} {k : ℕ} {X : A}
    {f g : localHomology R S k ⟶ X}
    (h : ∀ U (hU : U ∈ 𝓝ˢ S), localHomologyRestriction R (subset_of_mem_nhdsSet hU) k ≫ f =
      localHomologyRestriction R (subset_of_mem_nhdsSet hU) k ≫ g) :
    f = g := by
  have hc := isColimitComplPairCocone
    (K := fun U : {U : Set M // U ∈ 𝓝ˢ S}ᵒᵈ ↦ (OrderDual.ofDual U).val)
    (fun _ _ h ↦ leOfHom h) (fun U ↦ subset_of_mem_nhdsSet (OrderDual.ofDual U).property) R k
    (fun T hT hTS ↦ ⟨OrderDual.toDual ⟨Tᶜ,
      hT.isClosed.isOpen_compl.mem_nhdsSet.2 hTS.subset_compl_left⟩, disjoint_compl_right⟩)
  rw [TopPair.singularHomologyFunctor_eq_toSSetPair_comp] at hc
  refine hc.hom_ext fun U ↦ ?_
  have := h _ (OrderDual.ofDual U).property
  rw [localHomologyRestriction_def] at this
  -- The legs of the colimit are the maps `TopPair.singularHomologyMap` of the restrictions, and
  -- its point is `Hₖ(M, M ∖ S)`, by unfolding the composite functor; Tau Ceti states no lemma
  -- for this, and `TopPair.singularHomologyFunctor_map` does not apply to the diagram as given.
  exact this

end TauCeti

end
