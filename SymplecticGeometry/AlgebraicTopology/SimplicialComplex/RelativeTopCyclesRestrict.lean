/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.RelativeTopCyclesMap
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.InducedChainMap

/-!
# Relative top cycles of the restriction to a set of vertices

Let `K` be a precomplex on a linearly ordered type `ι` and `S : Set ι` a set of vertices, with
the order induced from `ι`. The inclusion `Subtype.val : S → ι` is a simplicial map from
`addSingletons S (K.restrict S)` to `addSingletons ι K`, the case `f = Subtype.val` of
`PreAbstractSimplicialComplex.addSingletonsMap` (its hypothesis is
`PreAbstractSimplicialComplex.map_val_restrict_le`). When `S` contains every vertex of `K`, it also
sends the boundary subcomplex of `K.restrict S` into that of `K`
(`PreAbstractSimplicialComplex.map_val_pseudomanifoldBoundary_restrict_le`), so
`PreAbstractSimplicialComplex.relativeTopCyclesMap` gives a linear map between their relative top
cycles. This file shows that this map is an isomorphism, in every dimension and for every
coefficient ring: no pseudomanifold hypothesis is needed. Since the inclusion is strictly
increasing, on functions on finite sets of vertices
(`TauCeti.OrderedSimplicialChain.toFinsetFinsupp`) the isomorphism keeps the coefficient of each
simplex and moves its vertex set into `ι`
(`PreAbstractSimplicialComplex.toFinsetFinsupp_relativeTopCyclesMap_apply`).

## Main definitions

* `PreAbstractSimplicialComplex.relativeTopCyclesRestrictEquiv`: if `S` contains every vertex of
  `K`, the linear isomorphism between the relative top cycles of `K.restrict S` and of `K`, whose
  underlying linear map is `relativeTopCyclesMap`.

## Main results

* `PreAbstractSimplicialComplex.map_addSingletonsMap_val_mem_relativeTopCycles_iff`: a chain of
  `addSingletons S (K.restrict S)` is a relative top cycle of `K.restrict S` exactly when its
  image is a relative top cycle of `K`.
* `PreAbstractSimplicialComplex.relativeTopCyclesRestrictEquiv_apply`: the isomorphism is
  `relativeTopCyclesMap`.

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

/-- If `S` contains every vertex of `K`, a chain of `addSingletons S (K.restrict S)` is a relative
top cycle of `K.restrict S` exactly when its image under the inclusion is a relative top cycle of
`K`. The forward direction is `map_addSingletonsMap_mem_relativeTopCycles`. -/
theorem map_addSingletonsMap_val_mem_relativeTopCycles_iff
    (hS : K.vertices ⊆ S) {k : ℕ}
    {z : OrderedSimplicialChain (addSingletons S (K.restrict S)) R k} :
    OrderedSimplicialChain.map R (addSingletonsMap Subtype.val (map_val_restrict_le K S)) k z ∈
        K.relativeTopCycles R k ↔
      z ∈ (K.restrict S).relativeTopCycles R k := by
  refine ⟨fun h ↦ ?_,
    map_addSingletonsMap_mem_relativeTopCycles _ (map_val_pseudomanifoldBoundary_restrict_le hS)⟩
  have hsupp {m : ℕ} (x : OrderedSimplicialChain (addSingletons S (K.restrict S)) R m) :=
    OrderedSimplicialChain.support_map_of_injective
      (addSingletonsMap_injective Subtype.val_injective (map_val_restrict_le K S)) x
  cases k with
  | zero =>
    rw [mem_relativeTopCycles_zero_iff, hsupp, Finset.forall_mem_image] at h
    refine mem_relativeTopCycles_zero_iff.mpr fun c hc ↦ ?_
    have := h hc
    rw [RealizationCell.val_val_map, coe_addSingletonsMap] at this
    rwa [mem_restrict_iff]
  | succ n =>
    rw [mem_relativeTopCycles_succ_iff, ← LinearMap.comp_apply,
      OrderedSimplicialChain.boundary_comp_map, LinearMap.comp_apply, hsupp,
      Finset.forall_mem_image] at h
    refine mem_relativeTopCycles_succ_iff.mpr fun c hc ↦ ?_
    have := h hc
    rw [RealizationCell.val_val_map, coe_addSingletonsMap] at this
    rwa [pseudomanifoldBoundary_restrict hS, mem_restrict_iff]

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
pseudomanifolds of dimension `k`, are isomorphic, by `relativeTopCyclesMap` of the inclusion
`Subtype.val : S → ι` (`relativeTopCyclesRestrictEquiv_apply`). -/
def relativeTopCyclesRestrictEquiv (hS : K.vertices ⊆ S) (k : ℕ) :
    (K.restrict S).relativeTopCycles R k ≃ₗ[R] K.relativeTopCycles R k :=
  LinearEquiv.ofBijective
    (relativeTopCyclesMap R (map_val_restrict_le K S)
      (map_val_pseudomanifoldBoundary_restrict_le hS))
    ⟨fun _ _ h ↦ Subtype.ext <| OrderedSimplicialChain.map_injective_of_injective R k
        (addSingletonsMap_injective Subtype.val_injective _) <| by
          simpa only [coe_relativeTopCyclesMap_apply] using congrArg Subtype.val h,
      fun y ↦ by
        obtain ⟨z, hz⟩ :=
          exists_map_addSingletonsMap_val_eq_of_mem_relativeTopCycles hS y.property
        exact ⟨⟨z, (map_addSingletonsMap_val_mem_relativeTopCycles_iff hS).mp
          (hz ▸ y.property)⟩, Subtype.ext ((coe_relativeTopCyclesMap_apply _ _ _).trans hz)⟩⟩

/-- `relativeTopCyclesRestrictEquiv` is `relativeTopCyclesMap` of the inclusion. -/
@[simp]
theorem relativeTopCyclesRestrictEquiv_apply (hS : K.vertices ⊆ S) {k : ℕ}
    (z : (K.restrict S).relativeTopCycles R k) :
    relativeTopCyclesRestrictEquiv K S R hS k z =
      relativeTopCyclesMap R (map_val_restrict_le K S)
        (map_val_pseudomanifoldBoundary_restrict_le hS) z :=
  LinearEquiv.ofBijective_apply _ _

/-- The inverse of `relativeTopCyclesRestrictEquiv` undoes `relativeTopCyclesMap` of the
inclusion. `simp` needs this form, since `relativeTopCyclesRestrictEquiv_apply` rewrites `e z`
inside `e.symm (e z)` before `LinearEquiv.symm_apply_apply` can apply. -/
@[simp]
theorem relativeTopCyclesRestrictEquiv_symm_relativeTopCyclesMap (hS : K.vertices ⊆ S) {k : ℕ}
    (z : (K.restrict S).relativeTopCycles R k) :
    (relativeTopCyclesRestrictEquiv K S R hS k).symm
        (relativeTopCyclesMap R (map_val_restrict_le K S)
          (map_val_pseudomanifoldBoundary_restrict_le hS) z) = z :=
  LinearEquiv.ofBijective_symm_apply_apply _ _

/-- `relativeTopCyclesMap` of the inclusion undoes the inverse of
`relativeTopCyclesRestrictEquiv`. `simp` needs this form, since
`relativeTopCyclesRestrictEquiv_apply` makes `relativeTopCyclesMap` of the inclusion the
simp-normal form of `e`, and `LinearEquiv.apply_symm_apply` does not match
`relativeTopCyclesMap … (e.symm y)`. -/
@[simp]
theorem relativeTopCyclesMap_relativeTopCyclesRestrictEquiv_symm (hS : K.vertices ⊆ S) {k : ℕ}
    (y : K.relativeTopCycles R k) :
    relativeTopCyclesMap R (map_val_restrict_le K S)
        (map_val_pseudomanifoldBoundary_restrict_le hS)
        ((relativeTopCyclesRestrictEquiv K S R hS k).symm y) = y :=
  LinearEquiv.apply_ofBijective_symm_apply _ _

end PreAbstractSimplicialComplex

end
