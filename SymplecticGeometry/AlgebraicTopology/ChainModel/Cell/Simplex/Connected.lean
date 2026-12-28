/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Simplex.Basic

/-!
# Unions of faces of the standard simplex are preconnected

Each closed face of the standard simplex on a finite linearly ordered type `ι` is preconnected,
being the image of the standard simplex on its vertices (`PLCell.stdSimplexFaceIso`), which is
convex. Two faces whose sets of vertices meet share a vertex, so a union of faces whose sets of
vertices meet pairwise is preconnected (`IsPreconnected.biUnion_of_reflTransGen`). In particular,
in the standard `(n + 1)`-simplex with `n ≥ 1`, any two faces of codimension one meet, since they
miss at most two of its at least three vertices, and any union of such faces is preconnected.

## Main results

* `SymplecticGeometry.PLCell.isPreconnected_stdSimplex_preimage_Iic`: a closed face is
  preconnected.
* `SymplecticGeometry.PLCell.isPreconnected_biUnion_stdSimplex_preimage_Iic`: a union of closed
  faces whose sets of vertices meet pairwise is preconnected.
* `SymplecticGeometry.PLCell.isPreconnected_biUnion_simplexFacet`: a union of faces of
  codimension one of the standard `(n + 1)`-simplex, for `n ≥ 1`, is preconnected.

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

/-- A closed face of the standard simplex is preconnected. -/
theorem isPreconnected_stdSimplex_preimage_Iic (V : (stdSimplex ι).Idx) :
    IsPreconnected ((stdSimplex ι).stratum ⁻¹' Iic V) := by
  -- The face is the image of the standard simplex on `V`, which is connected.
  have hrange : (stdSimplex ι).stratum ⁻¹' Iic V =
      range (Convexity.StdSimplex.map (R := ℝ) (Subtype.val : V.val → ι)) := by
    ext x
    refine ⟨fun hx => ⟨stdSimplexFaceIso V ⟨x, hx⟩, ?_⟩, ?_⟩
    · rw [← coe_inv_stdSimplexFaceIso_apply]
      exact congrArg Subtype.val (CategoryTheory.IsIso.hom_inv_id_apply (stdSimplexFaceIso V)
        (⟨x, hx⟩ : (stdSimplex ι).face V))
    · rintro ⟨y, rfl⟩
      rw [← coe_inv_stdSimplexFaceIso_apply]
      exact (CategoryTheory.inv (stdSimplexFaceIso V) y).property
  rw [hrange]
  exact isPreconnected_range (Convexity.StdSimplex.continuous_map ℝ _)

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
    (fun V _ => isPreconnected_stdSimplex_preimage_Iic V)
    fun V hV W hW => Relation.ReflTransGen.single ⟨?_, hV⟩
  obtain ⟨i, hi⟩ := ht V hV W hW
  rw [Finset.mem_inter] at hi
  exact ⟨_, single_mem_stdSimplex_preimage_Iic hi.1, single_mem_stdSimplex_preimage_Iic hi.2⟩

/-- **A union of faces of codimension one of the standard `(n + 1)`-simplex, for `n ≥ 1`, is
preconnected.** Two such faces meet, since together they miss at most two of the `n + 2`
vertices. -/
theorem isPreconnected_biUnion_simplexFacet {n : ℕ} (hn : 1 ≤ n) (I : Set (Fin (n + 2))) :
    IsPreconnected (⋃ i ∈ I, (simplex.{u} (n + 1)).stratum ⁻¹' Iic (simplexFacet i)) := by
  have h := isPreconnected_biUnion_stdSimplex_preimage_Iic (ι := ULift.{u} (Fin (n + 2)))
    (t := simplexFacet '' I) ?_
  · rwa [biUnion_image] at h
  rintro - ⟨i, -, rfl⟩ - ⟨j, -, rfl⟩
  -- A third vertex `k`, other than `i` and `j`, lies on both faces.
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {i, j}) (t := Finset.univ)
    ((Finset.card_le_two).trans_lt (by rw [Finset.card_univ, Fintype.card_fin]; omega))
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  exact ⟨⟨k⟩, by simp [hk.1, hk.2]⟩

end PLCell

end SymplecticGeometry

end
