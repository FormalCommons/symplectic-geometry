/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedChainFinset
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.InducedChainMap

/-!
# Relative top cycles of the restriction to a set of vertices

Let `K` be a precomplex on a linearly ordered type `ι` and `S : Set ι` a set of vertices, with
the order induced from `ι`. The inclusion `Subtype.val : S → ι` is a simplicial map from
`addSingletons S (K.restrict S)` to `addSingletons ι K`, the case `f = Subtype.val` of
`PreAbstractSimplicialComplex.addSingletonsMap` (its hypothesis is
`PreAbstractSimplicialComplex.map_val_restrict_le`). It is strictly increasing, so its chain map
sends each cell to its image cell, without a sign. When `S` contains every vertex of `K`, this
chain map identifies the relative top cycles of `K.restrict S` with those of `K`, in every
dimension and for every coefficient ring: no pseudomanifold hypothesis is needed. On functions on
finite sets of vertices (`TauCeti.OrderedSimplicialChain.toFinsetFinsupp`) the identification is
`Finsupp.mapDomain` of the map `Finset.map (Function.Embedding.subtype _)`, which keeps the
coefficient of each simplex and moves its vertex set into `ι`.

## Main definitions

* `PreAbstractSimplicialComplex.relativeTopCyclesRestrictEquiv`: if `S` contains every vertex of
  `K`, the linear isomorphism between the relative top cycles of `K.restrict S` and of `K`.

## Main results

* `PreAbstractSimplicialComplex.toFinsetFinsupp_map_addSingletonsMap_val`: the chain map of the
  inclusion, on functions on finite sets of vertices.
* `PreAbstractSimplicialComplex.map_addSingletonsMap_val_mem_relativeTopCycles_iff`: a chain of
  `addSingletons S (K.restrict S)` is a relative top cycle of `K.restrict S` exactly when its
  image is a relative top cycle of `K`.
* `PreAbstractSimplicialComplex.toFinsetFinsupp_relativeTopCyclesRestrictEquiv_apply`: the
  isomorphism on functions on finite sets of vertices.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1,
  where the orientation modules of the strata of a cell are relative top cycles of subcomplexes.
-/

public section

noncomputable section

open Finsupp AbstractSimplicialComplex TauCeti

namespace PreAbstractSimplicialComplex

variable {ι : Type*} [LinearOrder ι] {K : PreAbstractSimplicialComplex ι} {S : Set ι}
  {R : Type*} [Ring R]

/-- On functions on finite sets of vertices, the chain map of the inclusion keeps the coefficient
of each simplex and maps its vertex set into `ι`. -/
theorem toFinsetFinsupp_map_addSingletonsMap_val {n : ℕ}
    (z : OrderedSimplicialChain (addSingletons S (K.restrict S)) R n) :
    OrderedSimplicialChain.toFinsetFinsupp R n
        (OrderedSimplicialChain.map R (addSingletonsMap Subtype.val (map_val_restrict_le K S)) n
          z) =
      mapDomain (Finset.map (Function.Embedding.subtype (· ∈ S)))
        (OrderedSimplicialChain.toFinsetFinsupp R n z) := by
  rw [OrderedSimplicialChain.toFinsetFinsupp_map_of_strictMonoOn R _ fun _ _ ↦
    (strictMono_addSingletonsMap (Set.subtypeVal_strictMono S) _).strictMonoOn _,
    coe_addSingletonsMap]
  congr 1
  funext s
  rw [Finset.map_eq_image, Function.Embedding.coe_subtype]

/-- If `S` contains every vertex of `K`, a chain of `addSingletons S (K.restrict S)` is a relative
top cycle of `K.restrict S` exactly when its image under the inclusion is a relative top cycle of
`K`. -/
theorem map_addSingletonsMap_val_mem_relativeTopCycles_iff
    (hS : K.vertices ⊆ S) {k : ℕ}
    {z : OrderedSimplicialChain (addSingletons S (K.restrict S)) R k} :
    OrderedSimplicialChain.map R (addSingletonsMap Subtype.val (map_val_restrict_le K S)) k z ∈
        K.relativeTopCycles R k ↔
      z ∈ (K.restrict S).relativeTopCycles R k := by
  have hsupp {m : ℕ} (x : OrderedSimplicialChain (addSingletons S (K.restrict S)) R m) :=
    OrderedSimplicialChain.support_map_of_injective
      (addSingletonsMap_injective Subtype.val_injective (map_val_restrict_le K S)) x
  cases k with
  | zero =>
    rw [mem_relativeTopCycles_zero_iff, mem_relativeTopCycles_zero_iff, hsupp,
      Finset.forall_mem_image]
    refine forall₂_congr fun c _ ↦ ?_
    rw [RealizationCell.val_val_map, coe_addSingletonsMap, mem_restrict_iff]
  | succ n =>
    rw [mem_relativeTopCycles_succ_iff, mem_relativeTopCycles_succ_iff, ← LinearMap.comp_apply,
      OrderedSimplicialChain.boundary_comp_map, LinearMap.comp_apply, hsupp,
      Finset.forall_mem_image]
    refine forall₂_congr fun c _ ↦ ?_
    rw [RealizationCell.val_val_map, coe_addSingletonsMap, pseudomanifoldBoundary_restrict hS,
      mem_restrict_iff]

/-- If `S` contains every vertex of `K`, every relative top cycle of `K` is the image under the
inclusion of a chain of `addSingletons S (K.restrict S)`: the simplices of its support are faces
of `K`, so their vertices lie in `S`. -/
theorem exists_map_addSingletonsMap_val_eq_of_mem_relativeTopCycles
    (hS : K.vertices ⊆ S) {k : ℕ}
    {y : OrderedSimplicialChain (addSingletons ι K) R k} (hy : y ∈ K.relativeTopCycles R k) :
    ∃ z, OrderedSimplicialChain.map R (addSingletonsMap Subtype.val (map_val_restrict_le K S)) k
      z = y := by
  have hK := OrderedSimplicialChain.mem_supportedOn_iff.mp (relativeTopCycles_le_supportedOn R k hy)
  have hc := RealizationCell.map_injective
    (addSingletonsMap_injective Subtype.val_injective (map_val_restrict_le K S)) (n := k)
  rw [OrderedSimplicialChain.map_eq_lmapDomain_of_strictMonoOn R _ fun _ _ ↦
    (strictMono_addSingletonsMap (Set.subtypeVal_strictMono S) _).strictMonoOn _]
  refine ⟨comapDomain _ y hc.injOn, mapDomain_comapDomain _ hc y fun c hcy ↦ ?_⟩
  obtain ⟨d, hd⟩ := exists_addSingletonsCellMap_eq Subtype.val_injective
    (map_val_restrict_le K S)
    (fun σ hσ hσS ↦ (mem_map_restrict_iff K S σ).mpr ⟨hσ, by rwa [Subtype.range_val] at hσS⟩) c
    fun v hv ↦ by
      rw [Subtype.range_val]
      exact hS (mem_vertices.mpr (singleton_mem_of_mem (hK c hcy) hv))
  exact ⟨d, (addSingletonsCellMap_apply _ _ _ d).symm.trans hd⟩

variable (K S R) in
/-- If `S` contains every vertex of `K`, the relative top cycles of `K.restrict S` and of `K`, as
pseudomanifolds of dimension `k`, are isomorphic, by the chain map of the inclusion
`Subtype.val : S → ι`. It keeps the coefficient of each simplex and moves its vertex set into `ι`
(`toFinsetFinsupp_relativeTopCyclesRestrictEquiv_apply`). -/
def relativeTopCyclesRestrictEquiv (hS : K.vertices ⊆ S) (k : ℕ) :
    (K.restrict S).relativeTopCycles R k ≃ₗ[R] K.relativeTopCycles R k :=
  LinearEquiv.ofBijective
    ((OrderedSimplicialChain.map R (addSingletonsMap Subtype.val (map_val_restrict_le K S))
        k).restrict fun _ hz ↦ (map_addSingletonsMap_val_mem_relativeTopCycles_iff hS).mpr hz)
    ⟨fun _ _ h ↦ Subtype.ext (OrderedSimplicialChain.map_injective_of_injective R k
        (addSingletonsMap_injective Subtype.val_injective _) (congrArg Subtype.val h)),
      fun y ↦ by
        obtain ⟨z, hz⟩ :=
          exists_map_addSingletonsMap_val_eq_of_mem_relativeTopCycles hS y.property
        exact ⟨⟨z, (map_addSingletonsMap_val_mem_relativeTopCycles_iff hS).mp
          (hz ▸ y.property)⟩, Subtype.ext hz⟩⟩

/-- The underlying chain of `relativeTopCyclesRestrictEquiv` is the image under the chain map of
the inclusion. -/
@[simp]
theorem coe_relativeTopCyclesRestrictEquiv_apply (hS : K.vertices ⊆ S) {k : ℕ}
    (z : (K.restrict S).relativeTopCycles R k) :
    (relativeTopCyclesRestrictEquiv K S R hS k z : OrderedSimplicialChain (addSingletons ι K) R k) =
      OrderedSimplicialChain.map R (addSingletonsMap Subtype.val (map_val_restrict_le K S)) k z :=
  (rfl)

/-- On functions on finite sets of vertices, `relativeTopCyclesRestrictEquiv` keeps the coefficient
of each simplex and maps its vertex set into `ι`. -/
theorem toFinsetFinsupp_relativeTopCyclesRestrictEquiv_apply (hS : K.vertices ⊆ S) {k : ℕ}
    (z : (K.restrict S).relativeTopCycles R k) :
    OrderedSimplicialChain.toFinsetFinsupp R k
        (relativeTopCyclesRestrictEquiv K S R hS k z :
          OrderedSimplicialChain (addSingletons ι K) R k) =
      mapDomain (Finset.map (Function.Embedding.subtype (· ∈ S)))
        (OrderedSimplicialChain.toFinsetFinsupp R k
          (z : OrderedSimplicialChain (addSingletons S (K.restrict S)) R k)) := by
  rw [coe_relativeTopCyclesRestrictEquiv_apply, toFinsetFinsupp_map_addSingletonsMap_val]

end PreAbstractSimplicialComplex

end
