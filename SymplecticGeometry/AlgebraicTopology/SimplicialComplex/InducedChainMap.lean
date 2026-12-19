/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.InducedChainMap
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Basic

/-!
# Chain maps of simplicial maps that are increasing on faces

Tau Ceti's `TauCeti.OrderedSimplicialChain.map` sends an increasingly enumerated cell to the
chain of the tuple of its image vertices, with the sign of the permutation that sorts them. When
the simplicial map is strictly increasing on every face, no sorting is needed, and the chain map
is the linear extension `Finsupp.lmapDomain` of the map on cells.

## Main results

* `TauCeti.OrderedSimplicialChain.map_eq_lmapDomain_of_strictMonoOn`: the chain map of a
  simplicial map that is strictly increasing on every face is `Finsupp.lmapDomain` of the map on
  cells. Tau Ceti's `TauCeti.OrderedSimplicialChain.map_inclusion_eq_lmapDomain`, for the
  inclusion of a subcomplex, is the case of the identity vertex map; the proof here is that of
  Tau Ceti's lemma, for an arbitrary such simplicial map.
* `PreAbstractSimplicialComplex.map_addSingletonsMap`: for a strictly monotone vertex map `f`,
  the chain map of `PreAbstractSimplicialComplex.addSingletonsMap K f` is `Finsupp.lmapDomain` of
  `PreAbstractSimplicialComplex.addSingletonsCellMap`.
-/

public section

noncomputable section

open Finsupp AbstractSimplicialComplex

namespace TauCeti.OrderedSimplicialChain

variable {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
  {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}

/-- The chain map of a simplicial map that is strictly increasing on every face sends each cell
to its image cell, without a sign: it is `Finsupp.lmapDomain` of the map on cells. -/
theorem map_eq_lmapDomain_of_strictMonoOn (R : Type*) [Ring R]
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hf : ∀ σ ∈ K, StrictMonoOn f (↑σ : Set ι)) (n : ℕ) :
    map R f n = lmapDomain R R fun c : RealizationCell K n ↦
      c.map f (hf _ c.val.property).injOn := by
  refine lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, lsingle_apply, lmapDomain_apply, mapDomain_single]
  exact map_single_of_strictMonoOn f c (hf _ c.val.property) 1

end TauCeti.OrderedSimplicialChain

namespace PreAbstractSimplicialComplex

variable {ι κ : Type*} [LinearOrder ι] [LinearOrder κ] {K : PreAbstractSimplicialComplex ι}
  {f : ι → κ}

/-- For a strictly monotone vertex map `f`, the chain map of `addSingletonsMap K f` sends each
cell to its image cell: it is `Finsupp.lmapDomain` of `addSingletonsCellMap`. -/
theorem map_addSingletonsMap (R : Type*) [Ring R] (hf : StrictMono f) (m : ℕ) :
    TauCeti.OrderedSimplicialChain.map R (addSingletonsMap K f) m =
      lmapDomain R R (addSingletonsCellMap hf.injective m) := by
  rw [TauCeti.OrderedSimplicialChain.map_eq_lmapDomain_of_strictMonoOn R _
    (fun σ _ ↦ by rw [coe_addSingletonsMap]; exact hf.strictMonoOn _)]
  exact congrArg _ (funext fun c ↦ (addSingletonsCellMap_apply hf.injective m c).symm)

end PreAbstractSimplicialComplex

end
