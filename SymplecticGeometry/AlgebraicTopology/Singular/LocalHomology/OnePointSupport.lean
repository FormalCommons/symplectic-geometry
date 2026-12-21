/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Category.TopCat.OnePoint
public import TauCeti.Topology.Compactification.OnePoint.Compacts
public import TauCeti.Topology.Sets.Compacts

/-!
# More on the trace on `M` of a compact subset of `OnePoint X`

For a subset `X` of a space `M`, Tau Ceti's `TauCeti.onePointPreimage X` is the monotone map
`K ↦ K ∩ X` from the compact subsets of the one-point compactification `OnePoint X` to the subsets
of `M`, with its values at `⊥`, `⊤`, singletons, `⊔` and `⊓`, and the closedness of its values
when `X` is closed. This file adds the facts about it that make the local chains along it a
homotopy K-sheaf and a pure K-presheaf on `OnePoint X`. It sends a singleton to a set with at most
one point (`SymplecticGeometry.subsingleton_onePointPreimage_singleton`). For `X` Hausdorff, weakly
locally compact and closed, a compact subset of `M` disjoint from its value at `K` is disjoint from
its value at some compact neighbourhood of `K`
(`SymplecticGeometry.exists_mem_compactNhds_disjoint_onePointPreimage`); this follows
`TauCeti.ImplicitAtlas.Core.exists_mem_compactNhds_disjoint_deformationSupport`.

Pulled back to the compact subsets of `X`, the map is the coercion of compact subsets of `X` to
subsets of `M`
(`SymplecticGeometry.coeOrderHom_comp_map_subtypeVal_eq_onePointPreimage_comp_map_coe`).

It is the support map of the local chains along `X` on `OnePoint X`, in
`SymplecticGeometry/AlgebraicTopology/Singular/LocalHomology/LocalChain/OnePoint.lean`, and of the
relative cone K-presheaf, in
`SymplecticGeometry/AlgebraicTopology/Singular/LocalHomology/RelativeCone/Basic.lean`, which
appear in the proof of [Pardon2016, Lemma A.6.4 (Lemma A.6.3 in arXiv:1309.2370v4)].

## Main results

* `SymplecticGeometry.subsingleton_onePointPreimage_singleton`: the trace of a singleton has at
  most one point.
* `SymplecticGeometry.exists_mem_compactNhds_disjoint_onePointPreimage`: disjointness from the
  trace persists on a compact neighbourhood.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Lemma A.6.4 (Lemma A.6.3 in arXiv:1309.2370v4).
-/

public section

open Set TopologicalSpace TauCeti

namespace SymplecticGeometry

variable {M : Type*} [TopologicalSpace M] {X : Set M}

/-- The trace `K ∩ X` of a singleton of `OnePoint X` has at most one point. -/
lemma subsingleton_onePointPreimage_singleton (x : OnePoint X) :
    (onePointPreimage X {x}).Subsingleton := by
  induction x using OnePoint.rec with
  | infty => simp
  | coe x => simp

/-- For a compact subset `K` of `X ⊆ M`, the trace `K' ∩ X` of its image `K'` in `OnePoint X`
is `K`, seen in `M`. -/
@[simp]
lemma onePointPreimage_map_coe (K : Compacts X) :
    onePointPreimage X (K.map ((↑) : X → OnePoint X) OnePoint.continuous_coe) =
      (↑) '' (K : Set X) := by
  rw [onePointPreimage_eq_image, Compacts.coe_map,
    preimage_image_eq _ OnePoint.coe_injective]

variable (X) in
/-- Pulled back to the compact subsets of `X ⊆ M`, the map `K ↦ K ∩ X` on `OnePoint X` is the
coercion of compact subsets to subsets of `M`: both composites send `K` to `K` seen in `M`, the
first through the inclusion `X → M`, the second through `X → OnePoint X` and
`onePointPreimage X`. -/
theorem coeOrderHom_comp_map_subtypeVal_eq_onePointPreimage_comp_map_coe :
    (Compacts.coeOrderHom (TopCat.of M)).comp
        ⟨Compacts.map (TopCat.ofHom (ContinuousMap.subtypeVal X))
          (TopCat.ofHom (ContinuousMap.subtypeVal X)).hom.continuous, Compacts.map_mono _ _⟩ =
      (onePointPreimage X).comp
        ⟨Compacts.map (OnePoint.coeHom X) (OnePoint.coeHom X).hom.continuous,
          Compacts.map_mono _ _⟩ := by
  ext K : 2
  simp

/-- A compact subset of `M` disjoint from `K ∩ X` is disjoint from `L ∩ X` for some compact
neighbourhood `L` of `K` in `OnePoint X`, when `X` is closed. -/
lemma exists_mem_compactNhds_disjoint_onePointPreimage [WeaklyLocallyCompactSpace X] [T2Space X]
    (hX : IsClosed X) (K : Compacts (OnePoint X)) {T : Set M} (hT : IsCompact T)
    (hTK : Disjoint T (onePointPreimage X K)) :
    ∃ L ∈ K.compactNhds, Disjoint T (onePointPreimage X L) := by
  have hT' : IsCompact (((↑) : X → OnePoint X) '' ((↑) ⁻¹' T)) :=
    (hX.isClosedEmbedding_subtypeVal.isCompact_preimage hT).image OnePoint.continuous_coe
  rw [onePointPreimage_eq_image] at hTK
  obtain ⟨L, hL, hLT⟩ := K.exists_mem_compactNhds_disjoint hT'.isClosed
    (disjoint_image_right.2 (disjoint_image_left.1 hTK.symm))
  refine ⟨L, hL, ?_⟩
  rw [onePointPreimage_eq_image]
  exact (disjoint_image_left.2 (disjoint_image_right.1 hLT)).symm

end SymplecticGeometry

end
