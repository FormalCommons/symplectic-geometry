/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding

/-!
# Local homology along a finite set

Let `M` be a `T₁` space and `S ⊆ M` a finite set. In every degree `k` and with coefficients in
any abelian category with coproducts, the local homology `Hₖ(M, M ∖ S)` is the biproduct of the
local homology groups `Hₖ(M, M ∖ {x})` over the points `x ∈ S`, with the restriction maps
`TauCeti.localHomologyRestriction` as projections.

The inclusion of the summand at `x` is Tau Ceti's `TauCeti.localHomologyAlong` for the open
neighbourhood `M ∖ (S ∖ {x})` of `x`, which meets `S` only in `x`: the local homology at `x`,
read on that neighbourhood by excision, and pushed into `Hₖ(M, M ∖ S)`. Tau Ceti's lemmas
`TauCeti.localHomologyAlong_comp_localHomologyRestriction_self` and
`TauCeti.localHomologyAlong_comp_localHomologyRestriction_of_ne` are the relations between these
inclusions and the restrictions. The remaining relation, that the composites of the restrictions
with the inclusions sum to the identity, follows from the fact that maps into `Hₖ(M, M ∖ S)` are
determined by their restrictions to the points of `S`
(`TauCeti.localHomology_hom_ext_of_finite`). This is Tau Ceti's
`TopPair.singularHomology_iInter_hom_ext` for the sets `M ∖ {x}`, `x ∈ S`: they are open, any two
of them cover `M`, and their intersection is `M ∖ S`.

## Main results

* `TauCeti.localHomology_hom_ext_of_finite`: two maps into `Hₖ(M, M ∖ S)` that agree after the
  restriction to every point of `S` are equal.
* `TauCeti.localHomologyBicone`: the bicone on the groups `Hₖ(M, M ∖ {x})`, `x ∈ S`, with point
  `Hₖ(M, M ∖ S)`, the restrictions as projections and `TauCeti.localHomologyAlong` as inclusions.
* `TauCeti.isBilimitLocalHomologyBicone`: this bicone is a biproduct.
* `TauCeti.isIso_biproductLift_localHomologyRestriction`: the restrictions together give an
  isomorphism from `Hₖ(M, M ∖ S)` onto the biproduct of the `Hₖ(M, M ∖ {x})`.
* `TauCeti.localHomology_hom_ext_of_finite_of_localHomologyAlong`: two maps out of
  `Hₖ(M, M ∖ S)` that agree on the summand of every point of `S` are equal.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 2.1, Theorem 2.20 (excision), and
  Section 3.3, the local homology groups `Hₙ(M | A)`.
-/

public section

noncomputable section

open CategoryTheory Limits Set

universe w v u

namespace TauCeti

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {M : Type w} [TopologicalSpace M] [T1Space M]

/-- **Maps into local homology along a finite set are determined at its points.** In a `T₁`
space, two maps into `Hₖ(M, M ∖ S)`, for a finite set `S`, are equal once they agree after the
restriction to `Hₖ(M, M ∖ {x})` for every `x ∈ S`. -/
theorem localHomology_hom_ext_of_finite {S : Set M} [Finite S] {k : ℕ} {Y : A}
    {u v : Y ⟶ localHomology R S k}
    (h : ∀ x (hx : x ∈ S), u ≫ localHomologyRestriction R (singleton_subset_iff.2 hx) k =
      v ≫ localHomologyRestriction R (singleton_subset_iff.2 hx) k) :
    u = v := by
  refine TopPair.singularHomology_iInter_hom_ext R (X := TopCat.of M)
    (U := fun x : S ↦ ({(x : M)}ᶜ : Set M)) (fun x y hxy ↦ ?_) ?_ k fun x _ ↦ ?_
  · simp only [isOpen_compl_singleton.interior_eq, ← compl_inter]
    rw [singleton_inter_eq_empty.2 fun h ↦ hxy (Subtype.ext h), compl_empty]
  · rw [← compl_iUnion, iUnion_of_singleton_coe]
  · have := h x x.property
    rw [localHomologyRestriction_def] at this
    -- Both sides are the maps induced by the identity of `M`, up to the proofs that it maps
    -- `M ∖ S` into `M ∖ {x}`.
    exact this

/-- The bicone exhibiting `Hₖ(M, M ∖ S)`, for a finite set `S` in a `T₁` space, as the biproduct
of the local homology groups `Hₖ(M, M ∖ {x})`, `x ∈ S`. Its projections are the restrictions and
its inclusion at `x` is `TauCeti.localHomologyAlong` for the open neighbourhood `M ∖ (S ∖ {x})`
of `x`. -/
@[simps pt π ι]
abbrev localHomologyBicone (S : Set M) [Finite S] (k : ℕ) :
    Bicone fun x : S ↦ localHomology R ({(x : M)} : Set M) k where
  pt := localHomology R S k
  π x := localHomologyRestriction R (singleton_subset_iff.2 x.property) k
  ι x := localHomologyAlong R (S.toFinite.sdiff (t := {(x : M)})).isClosed.isOpen_compl
    (fun h ↦ h.2 rfl)
    (fun _ hz hzS ↦ by_contra fun h ↦ hz ⟨hzS, h⟩) k
  ι_π x y := by
    split_ifs with hxy
    · subst hxy
      exact localHomologyAlong_comp_localHomologyRestriction_self R _ _ _ x.property k
    · exact localHomologyAlong_comp_localHomologyRestriction_of_ne R _ _ _ y.property
        (fun h ↦ hxy (Subtype.ext h).symm) k

/-- **Local homology along a finite set is the biproduct of the local homology at its points.**
In a `T₁` space, `localHomologyBicone` is a bilimit: `Hₖ(M, M ∖ S)` is the biproduct of the
groups `Hₖ(M, M ∖ {x})`, `x ∈ S`, with the restrictions as projections. -/
def isBilimitLocalHomologyBicone (S : Set M) [Finite S] (k : ℕ) :
    (localHomologyBicone R S k).IsBilimit :=
  have := Fintype.ofFinite S
  isBilimitOfTotal _ <| localHomology_hom_ext_of_finite R fun x hx ↦ by
    rw [Preadditive.sum_comp, Category.id_comp, Finset.sum_eq_single ⟨x, hx⟩]
    · rw [Category.assoc, localHomologyAlong_comp_localHomologyRestriction_self _ _ _ _ hx,
        Category.comp_id]
    · intro y _ hy
      rw [Category.assoc, localHomologyAlong_comp_localHomologyRestriction_of_ne _ _ _ _ hx
        (fun h ↦ hy (Subtype.ext h).symm), comp_zero]
    · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- The local homology groups of a `T₁` space at the points of a finite set have a biproduct,
given by `localHomologyBicone`. -/
instance hasBiproduct_localHomology (S : Set M) [Finite S] (k : ℕ) :
    HasBiproduct fun x : S ↦ localHomology R ({(x : M)} : Set M) k :=
  HasBiproduct.mk ⟨_, isBilimitLocalHomologyBicone R S k⟩

/-- In a `T₁` space, the restrictions `Hₖ(M, M ∖ S) ⟶ Hₖ(M, M ∖ {x})`, `x ∈ S`, together give an
isomorphism from the local homology along a finite set `S` onto the biproduct of the local
homology groups at its points. -/
instance isIso_biproductLift_localHomologyRestriction (S : Set M) [Finite S] (k : ℕ) :
    IsIso (biproduct.lift fun x : S ↦
      localHomologyRestriction R (singleton_subset_iff.2 x.property) k) :=
  (biproduct.uniqueUpToIso _ (isBilimitLocalHomologyBicone R S k)).isIso_hom

/-- **Maps out of local homology along a finite set are determined at its points.** In a `T₁`
space, two maps out of `Hₖ(M, M ∖ S)`, for a finite set `S`, are equal once they agree on the
summand `Hₖ(M, M ∖ {x})` of `localHomologyBicone` for every `x ∈ S`. -/
theorem localHomology_hom_ext_of_finite_of_localHomologyAlong {S : Set M} [Finite S] {k : ℕ}
    {Y : A} {f g : localHomology R S k ⟶ Y}
    (h : ∀ x : S, (localHomologyBicone R S k).ι x ≫ f = (localHomologyBicone R S k).ι x ≫ g) :
    f = g :=
  (isBilimitLocalHomologyBicone R S k).isColimit.hom_ext fun x ↦ h x.as

end TauCeti

end
