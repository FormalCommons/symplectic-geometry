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
`addSingletons S (K.restrict S)` to `addSingletons ι K`, strictly increasing, so its chain map
sends each cell to its image cell, without a sign. When `S` contains every vertex of `K`, this
chain map identifies the relative top cycles of `K.restrict S` with those of `K`, in every
dimension and for every coefficient ring: no pseudomanifold hypothesis is needed. On functions on
finite sets of vertices (`TauCeti.OrderedSimplicialChain.toFinsetFinsupp`) the identification is
`Finsupp.mapDomain` of the map `Finset.map (Function.Embedding.subtype _)`, which keeps the
coefficient of each simplex and moves its vertex set into `ι`.

## Main definitions

* `PreAbstractSimplicialComplex.addSingletonsRestrictInclusion`: `Subtype.val` as a simplicial
  map from `addSingletons S (K.restrict S)` to `addSingletons ι K`.
* `PreAbstractSimplicialComplex.relativeTopCyclesRestrictEquiv`: if `S` contains every vertex of
  `K`, the linear isomorphism between the relative top cycles of `K.restrict S` and of `K`.

## Main results

* `PreAbstractSimplicialComplex.toFinsetFinsupp_map_addSingletonsRestrictInclusion`: the chain
  map of the inclusion, on functions on finite sets of vertices.
* `PreAbstractSimplicialComplex.map_addSingletonsRestrictInclusion_mem_relativeTopCycles_iff`: a
  chain of `addSingletons S (K.restrict S)` is a relative top cycle of `K.restrict S` exactly
  when its image is a relative top cycle of `K`.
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

variable {ι : Type*} [LinearOrder ι] (K : PreAbstractSimplicialComplex ι) (S : Set ι)

/-- The image of `addSingletons S (K.restrict S)` under `Subtype.val` lies in
`addSingletons ι K`. -/
theorem map_addSingletons_restrict_le :
    (addSingletons S (K.restrict S)).toPreAbstractSimplicialComplex.map Subtype.val ≤
      (addSingletons ι K).toPreAbstractSimplicialComplex := by
  rintro _ ⟨σ, hσ, rfl⟩
  rcases (mem_addSingletons _).mp hσ with h | ⟨v, rfl⟩
  · exact (mem_addSingletons K).mpr (Or.inl ((mem_restrict_iff K S σ).mp h))
  · exact (mem_addSingletons K).mpr (Or.inr ⟨v, Finset.image_singleton _ _⟩)

/-- The inclusion `Subtype.val : S → ι`, as a simplicial map from `addSingletons S (K.restrict S)`
to `addSingletons ι K`. -/
def addSingletonsRestrictInclusion :
    SimplicialMap (addSingletons S (K.restrict S)).toPreAbstractSimplicialComplex
      (addSingletons ι K).toPreAbstractSimplicialComplex :=
  SimplicialMap.ofMapLE Subtype.val (map_addSingletons_restrict_le K S)

@[simp]
theorem coe_addSingletonsRestrictInclusion :
    ⇑(addSingletonsRestrictInclusion K S) = Subtype.val :=
  SimplicialMap.coe_ofMapLE _ _

variable {K S}

/-- The inclusion is injective on vertices. -/
theorem addSingletonsRestrictInclusion_injective :
    Function.Injective (addSingletonsRestrictInclusion K S) := by
  rw [coe_addSingletonsRestrictInclusion]
  exact Subtype.val_injective

/-- The inclusion is strictly increasing, for the order of `S` induced from `ι`. -/
theorem strictMono_addSingletonsRestrictInclusion :
    StrictMono (addSingletonsRestrictInclusion K S) := by
  rw [coe_addSingletonsRestrictInclusion]
  exact Set.subtypeVal_strictMono S

/-- The vertex set of the image of a cell under the inclusion is the vertex set of the cell,
mapped into `ι`. -/
theorem val_val_map_addSingletonsRestrictInclusion {n : ℕ}
    (c : RealizationCell (addSingletons S (K.restrict S)) n) :
    (c.map (addSingletonsRestrictInclusion K S)
        addSingletonsRestrictInclusion_injective.injOn).val.val =
      c.val.val.map (Function.Embedding.subtype (· ∈ S)) := by
  rw [RealizationCell.val_val_map, coe_addSingletonsRestrictInclusion, Finset.map_eq_image,
    Function.Embedding.coe_subtype]

/-- A cell of `addSingletons ι K` whose vertices lie in `S` is the image of a cell of
`addSingletons S (K.restrict S)` under the inclusion. -/
theorem exists_cell_map_addSingletonsRestrictInclusion_eq {n : ℕ}
    (c : RealizationCell (addSingletons ι K) n) (hc : ∀ v ∈ c.val.val, v ∈ S) :
    ∃ d : RealizationCell (addSingletons S (K.restrict S)) n,
      d.map (addSingletonsRestrictInclusion K S)
        addSingletonsRestrictInclusion_injective.injOn = c := by
  classical
  have hmap := Finset.subtype_map_of_mem hc
  have hmem : c.val.val.subtype (· ∈ S) ∈ addSingletons S (K.restrict S) := by
    rcases (mem_addSingletons K).mp c.val.property with h | ⟨v, hv⟩
    · exact (mem_addSingletons _).mpr (Or.inl ((mem_restrict_iff_map K S _).mpr (by rwa [hmap])))
    · refine (mem_addSingletons _).mpr (Or.inr ⟨⟨v, hc v (by simp [hv])⟩, ?_⟩)
      exact Finset.map_injective (Function.Embedding.subtype (· ∈ S)) (by simpa [hv] using hmap)
  refine ⟨⟨⟨_, hmem⟩, ?_⟩, RealizationCell.ext ?_⟩
  · rw [← Finset.card_map (Function.Embedding.subtype (· ∈ S)), hmap, c.property]
  · rw [val_val_map_addSingletonsRestrictInclusion]
    exact hmap

variable (R : Type*) [Ring R]

/-- The chain map of the inclusion sends each cell to its image cell: it is `Finsupp.lmapDomain`
of the map on cells. -/
theorem map_addSingletonsRestrictInclusion (n : ℕ) :
    OrderedSimplicialChain.map R (addSingletonsRestrictInclusion K S) n =
      lmapDomain R R fun c : RealizationCell (addSingletons S (K.restrict S)) n ↦
        c.map (addSingletonsRestrictInclusion K S)
          addSingletonsRestrictInclusion_injective.injOn :=
  OrderedSimplicialChain.map_eq_lmapDomain_of_strictMonoOn R _
    (fun _ _ ↦ strictMono_addSingletonsRestrictInclusion.strictMonoOn _) n

/-- The chain map of the inclusion is injective. -/
theorem map_addSingletonsRestrictInclusion_injective (n : ℕ) :
    Function.Injective
      (OrderedSimplicialChain.map R (addSingletonsRestrictInclusion K S) n) := by
  rw [map_addSingletonsRestrictInclusion]
  exact mapDomain_injective (RealizationCell.map_injective addSingletonsRestrictInclusion_injective)

variable {R}

/-- On functions on finite sets of vertices, the chain map of the inclusion keeps the coefficient
of each simplex and maps its vertex set into `ι`. -/
theorem toFinsetFinsupp_map_addSingletonsRestrictInclusion {n : ℕ}
    (z : OrderedSimplicialChain (addSingletons S (K.restrict S)) R n) :
    OrderedSimplicialChain.toFinsetFinsupp R n
        (OrderedSimplicialChain.map R (addSingletonsRestrictInclusion K S) n z) =
      mapDomain (Finset.map (Function.Embedding.subtype (· ∈ S)))
        (OrderedSimplicialChain.toFinsetFinsupp R n z) := by
  simp only [map_addSingletonsRestrictInclusion, OrderedSimplicialChain.toFinsetFinsupp_def,
    lmapDomain_apply, ← mapDomain_comp]
  congr 1
  funext c
  exact val_val_map_addSingletonsRestrictInclusion c

/-- If `S` contains every vertex of `K`, a chain of `addSingletons S (K.restrict S)` is a relative
top cycle of `K.restrict S` exactly when its image under the inclusion is a relative top cycle of
`K`. -/
theorem map_addSingletonsRestrictInclusion_mem_relativeTopCycles_iff
    (hS : ∀ v, {v} ∈ K → v ∈ S) {k : ℕ}
    {z : OrderedSimplicialChain (addSingletons S (K.restrict S)) R k} :
    OrderedSimplicialChain.map R (addSingletonsRestrictInclusion K S) k z ∈
        K.relativeTopCycles R k ↔
      z ∈ (K.restrict S).relativeTopCycles R k := by
  have hsupp {m : ℕ} (x : OrderedSimplicialChain (addSingletons S (K.restrict S)) R m) :=
    OrderedSimplicialChain.support_map_of_injective addSingletonsRestrictInclusion_injective x
  cases k with
  | zero =>
    rw [mem_relativeTopCycles_zero_iff, mem_relativeTopCycles_zero_iff, hsupp,
      Finset.forall_mem_image]
    refine forall₂_congr fun c _ ↦ ?_
    rw [val_val_map_addSingletonsRestrictInclusion, mem_restrict_iff_map]
  | succ n =>
    rw [mem_relativeTopCycles_succ_iff, mem_relativeTopCycles_succ_iff, ← LinearMap.comp_apply,
      OrderedSimplicialChain.boundary_comp_map, LinearMap.comp_apply, hsupp,
      Finset.forall_mem_image]
    refine forall₂_congr fun c _ ↦ ?_
    rw [val_val_map_addSingletonsRestrictInclusion, pseudomanifoldBoundary_restrict hS,
      mem_restrict_iff_map]

/-- If `S` contains every vertex of `K`, every relative top cycle of `K` is the image under the
inclusion of a chain of `addSingletons S (K.restrict S)`: the simplices of its support are faces
of `K`, so their vertices lie in `S`. -/
theorem exists_map_addSingletonsRestrictInclusion_eq_of_mem_relativeTopCycles
    (hS : ∀ v, {v} ∈ K → v ∈ S) {k : ℕ}
    {y : OrderedSimplicialChain (addSingletons ι K) R k} (hy : y ∈ K.relativeTopCycles R k) :
    ∃ z, OrderedSimplicialChain.map R (addSingletonsRestrictInclusion K S) k z = y := by
  have hK := OrderedSimplicialChain.mem_supportedOn_iff.mp (relativeTopCycles_le_supportedOn R k hy)
  rw [map_addSingletonsRestrictInclusion]
  refine ⟨comapDomain _ y (RealizationCell.map_injective
    addSingletonsRestrictInclusion_injective).injOn, mapDomain_comapDomain _
    (RealizationCell.map_injective addSingletonsRestrictInclusion_injective) y fun c hc ↦ ?_⟩
  exact exists_cell_map_addSingletonsRestrictInclusion_eq c fun v hv ↦
    hS v (singleton_mem_of_mem (hK c hc) hv)

variable (K S R) in
/-- If `S` contains every vertex of `K`, the relative top cycles of `K.restrict S` and of `K`, as
pseudomanifolds of dimension `k`, are isomorphic, by the chain map of the inclusion
`Subtype.val : S → ι`. It keeps the coefficient of each simplex and moves its vertex set into `ι`
(`toFinsetFinsupp_relativeTopCyclesRestrictEquiv_apply`). -/
def relativeTopCyclesRestrictEquiv (hS : ∀ v, {v} ∈ K → v ∈ S) (k : ℕ) :
    (K.restrict S).relativeTopCycles R k ≃ₗ[R] K.relativeTopCycles R k :=
  LinearEquiv.ofBijective
    ((OrderedSimplicialChain.map R (addSingletonsRestrictInclusion K S) k).restrict fun _ hz ↦
      (map_addSingletonsRestrictInclusion_mem_relativeTopCycles_iff hS).mpr hz)
    ⟨fun _ _ h ↦ Subtype.ext (map_addSingletonsRestrictInclusion_injective R k
        (congrArg Subtype.val h)),
      fun y ↦ by
        obtain ⟨z, hz⟩ :=
          exists_map_addSingletonsRestrictInclusion_eq_of_mem_relativeTopCycles hS y.property
        exact ⟨⟨z, (map_addSingletonsRestrictInclusion_mem_relativeTopCycles_iff hS).mp
          (hz ▸ y.property)⟩, Subtype.ext hz⟩⟩

/-- The underlying chain of `relativeTopCyclesRestrictEquiv` is the image under the chain map of
the inclusion. -/
@[simp]
theorem coe_relativeTopCyclesRestrictEquiv_apply (hS : ∀ v, {v} ∈ K → v ∈ S) {k : ℕ}
    (z : (K.restrict S).relativeTopCycles R k) :
    (relativeTopCyclesRestrictEquiv K S R hS k z : OrderedSimplicialChain (addSingletons ι K) R k) =
      OrderedSimplicialChain.map R (addSingletonsRestrictInclusion K S) k z :=
  (rfl)

/-- On functions on finite sets of vertices, `relativeTopCyclesRestrictEquiv` keeps the coefficient
of each simplex and maps its vertex set into `ι`. -/
theorem toFinsetFinsupp_relativeTopCyclesRestrictEquiv_apply (hS : ∀ v, {v} ∈ K → v ∈ S) {k : ℕ}
    (z : (K.restrict S).relativeTopCycles R k) :
    OrderedSimplicialChain.toFinsetFinsupp R k
        (relativeTopCyclesRestrictEquiv K S R hS k z :
          OrderedSimplicialChain (addSingletons ι K) R k) =
      mapDomain (Finset.map (Function.Embedding.subtype (· ∈ S)))
        (OrderedSimplicialChain.toFinsetFinsupp R k
          (z : OrderedSimplicialChain (addSingletons S (K.restrict S)) R k)) := by
  rw [coe_relativeTopCyclesRestrictEquiv_apply, toFinsetFinsupp_map_addSingletonsRestrictInclusion]

end PreAbstractSimplicialComplex

end
