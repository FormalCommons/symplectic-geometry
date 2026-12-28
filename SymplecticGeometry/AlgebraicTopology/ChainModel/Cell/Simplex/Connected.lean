/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Simplex.Basic

/-!
# Unions of faces of the standard simplex are preconnected

Each closed face of the standard simplex on a finite linearly ordered type `ι` is
path-connected, since it is contractible: it is homeomorphic to the standard simplex on its
vertices (`PLCell.stdSimplexFaceIso`), and the instance `ContractibleSpace` on
`(stdSimplex ι).face V` says so. Two faces whose sets of vertices meet share
a vertex, so a union of faces whose sets of vertices meet pairwise is preconnected
(`IsPreconnected.biUnion_of_reflTransGen`). In particular, when `ι` has at least three elements,
any two faces of codimension one meet, since they miss at most two vertices, and any union of
such faces is preconnected. When `ι` has at least four elements, the part of the face opposite to
`a` covered by the faces opposite to the vertices of `I` is the union of the faces with vertex
sets `univ \ {i, a}`, `i ∈ I`, any two of which share a vertex outside `{i, j, a}`; so it is
preconnected too. This is what lets circle maps on the standard simplex be glued one face of
codimension one at a time
(`SymplecticGeometry/AlgebraicTopology/ChainModel/Cell/Simplex/CircleGluing.lean`).

## Main results

* `SymplecticGeometry.PLCell.isPathConnected_stdSimplex_preimage_Iic`: a closed face is
  path-connected.
* `SymplecticGeometry.PLCell.isPreconnected_biUnion_stdSimplex_preimage_Iic`: a union of closed
  faces whose sets of vertices meet pairwise is preconnected.
* `SymplecticGeometry.PLCell.isPreconnected_biUnion_stdSimplexFacet`,
  `SymplecticGeometry.PLCell.isPreconnected_biUnion_simplexFacet`: a union of faces of
  codimension one of the standard simplex on at least three vertices is preconnected.
* `SymplecticGeometry.PLCell.isPreconnected_biUnion_stdSimplexFacet_inter_stdSimplexFacet`: on at
  least four vertices, so is its intersection with another face of codimension one.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

open Set

namespace SymplecticGeometry

namespace PLCell

universe u

variable {ι : Type u} [LinearOrder ι] [Fintype ι] [Nonempty ι]

/-- A closed face of the standard simplex is path-connected. -/
theorem isPathConnected_stdSimplex_preimage_Iic (V : (stdSimplex ι).Idx) :
    IsPathConnected ((stdSimplex ι).stratum ⁻¹' Iic V) :=
  -- The goal is stated on the subtype of the preimage; instance search finds the contractibility
  -- of the face only under its name `(stdSimplex ι).face V`.
  isPathConnected_iff_pathConnectedSpace.2
    (inferInstanceAs (PathConnectedSpace ((stdSimplex ι).face V)))

/-- The vertex `i` of the standard simplex lies in the closed face at `V` when `i ∈ V`. -/
theorem single_mem_stdSimplex_preimage_Iic {V : (stdSimplex ι).Idx} {i : ι} (hi : i ∈ V.val) :
    (Convexity.StdSimplex.single i : stdSimplex ι) ∈ (stdSimplex ι).stratum ⁻¹' Iic V := by
  rw [mem_preimage, mem_Iic, stdSimplex_stratum_le_iff, Convexity.StdSimplex.weights_single]
  exact Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.mpr hi)

/-- A union of closed faces of the standard simplex whose sets of vertices meet pairwise is
preconnected. -/
theorem isPreconnected_biUnion_stdSimplex_preimage_Iic {t : Set (stdSimplex ι).Idx}
    (ht : ∀ V ∈ t, ∀ W ∈ t, (V.val ∩ W.val).Nonempty) :
    IsPreconnected (⋃ V ∈ t, (stdSimplex ι).stratum ⁻¹' Iic V) := by
  refine IsPreconnected.biUnion_of_reflTransGen
    (fun V _ => (isPathConnected_stdSimplex_preimage_Iic V).isConnected.isPreconnected)
    fun V hV W hW => Relation.ReflTransGen.single ⟨?_, hV⟩
  obtain ⟨i, hi⟩ := ht V hV W hW
  rw [Finset.mem_inter] at hi
  exact ⟨_, single_mem_stdSimplex_preimage_Iic hi.1, single_mem_stdSimplex_preimage_Iic hi.2⟩

section Facet

variable [Nontrivial ι]

/-- **A union of faces of codimension one of the standard simplex on `ι` is preconnected** when
`ι` has at least three elements. Two such faces meet, since a vertex other than the two that they
miss lies on both. -/
theorem isPreconnected_biUnion_stdSimplexFacet (hι : 3 ≤ Fintype.card ι) (I : Set ι) :
    IsPreconnected (⋃ i ∈ I, (stdSimplex ι).stratum ⁻¹' Iic (stdSimplexFacet i)) := by
  classical
  have h := isPreconnected_biUnion_stdSimplex_preimage_Iic (t := stdSimplexFacet '' I) ?_
  · rwa [biUnion_image] at h
  rintro - ⟨i, -, rfl⟩ - ⟨j, -, rfl⟩
  -- A third vertex `k`, other than `i` and `j`, lies on both faces.
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {i, j}) (t := Finset.univ)
    (Finset.card_le_two.trans_lt (by rw [Finset.card_univ]; omega))
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  exact ⟨k, by simp [hk.1, hk.2]⟩

/-- The part of the face opposite to `a` covered by the faces opposite to the vertices `i ∈ I` is
the union of the faces with vertex sets `univ \ {i, a}`, `i ∈ I`. -/
theorem biUnion_stdSimplexFacet_inter_stdSimplexFacet (I : Set ι) (a : ι) :
    (⋃ i ∈ I, (stdSimplex ι).stratum ⁻¹' Iic (stdSimplexFacet i)) ∩
        (stdSimplex ι).stratum ⁻¹' Iic (stdSimplexFacet a) =
      ⋃ W ∈ {W : (stdSimplex ι).Idx | ∃ i ∈ I, W.val = (Finset.univ.erase i).erase a},
        (stdSimplex ι).stratum ⁻¹' Iic W := by
  ext x
  simp only [mem_inter_iff, mem_iUnion, mem_preimage, mem_Iic, stdSimplex_stratum_le_iff,
    coe_stdSimplexFacet, mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨⟨i, hi, hxi⟩, hxa⟩
    have hx : (Convexity.StdSimplex.weights x).support ⊆ (Finset.univ.erase i).erase a :=
      Finset.subset_erase.mpr ⟨hxi, fun h => Finset.notMem_erase a _ (hxa h)⟩
    exact ⟨⟨_, (Convexity.StdSimplex.support_weights_nonempty x).mono hx⟩, ⟨i, hi, rfl⟩, hx⟩
  · rintro ⟨W, ⟨i, hi, hW⟩, hxW⟩
    rw [hW] at hxW
    exact ⟨⟨i, hi, hxW.trans (Finset.erase_subset _ _)⟩,
      hxW.trans (Finset.erase_subset_erase a (Finset.erase_subset i _))⟩

/-- **The part of a face of codimension one of the standard simplex on `ι` covered by other faces
of codimension one is preconnected** when `ι` has at least four elements: it is the union of the
faces with vertex sets `univ \ {i, a}`, any two of which share a vertex outside a set of at most
three. -/
theorem isPreconnected_biUnion_stdSimplexFacet_inter_stdSimplexFacet (hι : 4 ≤ Fintype.card ι)
    (I : Set ι) (a : ι) :
    IsPreconnected ((⋃ i ∈ I, (stdSimplex ι).stratum ⁻¹' Iic (stdSimplexFacet i)) ∩
      (stdSimplex ι).stratum ⁻¹' Iic (stdSimplexFacet a)) := by
  classical
  rw [biUnion_stdSimplexFacet_inter_stdSimplexFacet]
  refine isPreconnected_biUnion_stdSimplex_preimage_Iic ?_
  rintro V ⟨i, -, hV⟩ W ⟨j, -, hW⟩
  -- A vertex `k` outside `{i, j, a}` lies on both faces.
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {i, j, a})
    (t := Finset.univ) (Finset.card_le_three.trans_lt (by rw [Finset.card_univ]; omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  exact ⟨k, by simp [hV, hW, hk.1, hk.2.1, hk.2.2]⟩

end Facet

/-- **A union of faces of codimension one of the standard `(n + 1)`-simplex, for `n ≥ 1`, is
preconnected**: the case `ι = ULift (Fin (n + 2))` of `isPreconnected_biUnion_stdSimplexFacet`. -/
theorem isPreconnected_biUnion_simplexFacet {n : ℕ} (hn : 1 ≤ n) (I : Set (Fin (n + 2))) :
    IsPreconnected (⋃ i ∈ I, (simplex.{u} (n + 1)).stratum ⁻¹' Iic (simplexFacet i)) := by
  have h := isPreconnected_biUnion_stdSimplexFacet (ι := ULift.{u} (Fin (n + 2)))
    (by rw [Fintype.card_ulift, Fintype.card_fin]; omega) (ULift.up '' I)
  simp only [biUnion_image, ← simplexFacet_def] at h
  -- `simplex (n + 1)` is the standard simplex on `ULift (Fin (n + 2))` by definition.
  exact h

end PLCell

end SymplecticGeometry

end
