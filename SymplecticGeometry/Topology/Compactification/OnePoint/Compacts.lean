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

For a subset `X` of a space `M`, Tau Ceti's `TauCeti.onePointPreimage X` sends a compact subset
`K` of the one-point compactification `OnePoint X` to its trace `K ∩ X` in `M`. This file adds
the facts about it that Tau Ceti's file
`TauCeti/Topology/Compactification/OnePoint/Compacts.lean` does not state, which the relative cone
K-presheaf on `OnePoint X` uses
(`SymplecticGeometry/AlgebraicTopology/Singular/LocalHomology/RelativeCone/Basic.lean`):

* the trace of a singleton has at most one point
  (`TauCeti.subsingleton_onePointPreimage_singleton`);
* the trace of the image of a compact subset `K` of `X` is `K`, seen in `M`
  (`TauCeti.onePointPreimage_map_coe`), so that, pulled back to the compact subsets of `X`, the
  trace is the coercion of compact subsets of `X` to subsets of `M`
  (`TauCeti.coeOrderHom_comp_map_subtypeVal_eq_onePointPreimage_comp_map_coe`);
* for `X` closed, with `OnePoint X` Hausdorff, a compact subset of `M` disjoint from the trace
  of `K` is disjoint from the trace of some compact neighbourhood of `K`
  (`TauCeti.exists_mem_compactNhds_disjoint_onePointPreimage`).

The last one is the step that Tau Ceti proves inside
`TauCeti.isHomotopyKSheaf_localChainKPresheaf_onePointPreimage`, with the same proof, which
follows `TauCeti.ImplicitAtlas.Core.exists_mem_compactNhds_disjoint_deformationSupport`.

These facts appear in the proof of [Pardon2016, Lemma A.6.4 (Lemma A.6.3 in
arXiv:1309.2370v4)].

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Lemma A.6.4 (Lemma A.6.3 in arXiv:1309.2370v4).
-/

public section

open Set TopologicalSpace

namespace TauCeti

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
/-- Pulled back to the compact subsets of `X ⊆ M`, the trace `K ↦ K ∩ X` on `OnePoint X` is the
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

/-- A compact subset of `M` disjoint from the trace `K ∩ X` is disjoint from the trace `L ∩ X`
for some compact neighbourhood `L` of `K` in `OnePoint X`, when `X` is closed and `OnePoint X` is
Hausdorff. -/
lemma exists_mem_compactNhds_disjoint_onePointPreimage [T2Space (OnePoint X)]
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

end TauCeti

end
