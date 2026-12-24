/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedChainFinset
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedProd.StaircaseProd
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Pseudomanifold
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Product
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.TensorProduct.Finite
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedProd.Connected
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedProd.Orientation
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedProd.Pseudomanifold
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedProd.Pure

/-!
# Staircase products of pseudomanifolds

If `K` and `L` are oriented pseudomanifolds of dimensions `k` and `l`
(`PreAbstractSimplicialComplex.IsPseudomanifold`) on linearly ordered vertex types, their
staircase product `K.orderedProdLex L` on `α ×ₗ β` is an oriented pseudomanifold of dimension
`k + l`. Its boundary subcomplex consists of the faces whose first projection lies in the boundary
of `K` or whose second projection lies in the boundary of `L`
(`PreAbstractSimplicialComplex.mem_pseudomanifoldBoundary_orderedProdLex_iff`).

Each condition was proved for the product on its own:

* purity and a top simplex: `PreAbstractSimplicialComplex.IsPure.orderedProdLex` and
  `PreAbstractSimplicialComplex.exists_mem_orderedProdLex_card_eq`;
* one or two cofacets: `PreAbstractSimplicialComplex.ncard_cofacets_orderedProdLex_eq_one_or_two`;
* connectedness: `PreAbstractSimplicialComplex.reflTransGen_facetAdj_orderedProdLex`;
* a coherent orientation, the signed staircase product of those of the factors:
  `PreAbstractSimplicialComplex.IsCoherentOrientation.exists_orderedProdLex`. A factor of
  dimension `0` is a single vertex (`PreAbstractSimplicialComplex.isPseudomanifold_zero_iff`), so
  it has finitely many vertices
  (`PreAbstractSimplicialComplex.IsPseudomanifold.finite_vertices_of_zero`), and
  `PreAbstractSimplicialComplex.IsCoherentOrientation.exists_orderedProdLex_of_isPure_zero_left`
  and `_right` apply. When both dimensions are `0`, no orientation is asked.

The integral relative top cycles of the product are then the tensor product of those of `K` and
`L` (`PreAbstractSimplicialComplex.IsPseudomanifold.relativeTopCyclesTensorEquiv`): `z ⊗ w` goes
to the chain whose function on finite sets of vertices is the signed staircase product
`SymplecticGeometry.staircaseProd` of those of `z` and `w`, a relative top cycle by
`PreAbstractSimplicialComplex.mem_relativeTopCycles_orderedProdLex`. Generators with unit
coefficients have a product with unit coefficients
(`PreAbstractSimplicialComplex.isUnit_staircaseProd_apply`), which generates, and both sides have
rank one, so the map is bijective
(`PreAbstractSimplicialComplex.IsPseudomanifold.bijective_of_span_singleton_eq_relativeTopCycles`).

## Main results

* `PreAbstractSimplicialComplex.IsPseudomanifold.orderedProdLex`: the staircase product of
  pseudomanifolds of dimensions `k` and `l` is a pseudomanifold of dimension `k + l`.
* `PreAbstractSimplicialComplex.IsPseudomanifold.relativeTopCyclesTensorEquiv`: the relative top
  cycles of the staircase product as the tensor product of those of the factors.
* `PreAbstractSimplicialComplex.IsPseudomanifold.toFinsetFinsupp_relativeTopCyclesTensorEquiv_tmul`
  : its value on pure tensors.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1
* [S. Eilenberg, J. A. Zilber, *On products of complexes*, Amer. J. Math. 75 (1953),
  200–204][EilenbergZilber1953]
-/

public section

namespace PreAbstractSimplicialComplex

variable {α β : Type*} [LinearOrder α] [LinearOrder β]
  {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β} {k l : ℕ}

/-- The staircase product of oriented pseudomanifolds of dimensions `k` and `l` is an oriented
pseudomanifold of dimension `k + l`. Its boundary subcomplex is described by
`mem_pseudomanifoldBoundary_orderedProdLex_iff`. -/
theorem IsPseudomanifold.orderedProdLex (hK : K.IsPseudomanifold k)
    (hL : L.IsPseudomanifold l) : (K.orderedProdLex L).IsPseudomanifold (k + l) where
  isPure := hK.isPure.orderedProdLex hL.isPure
  exists_facet := by
    obtain ⟨s, hs, hsc⟩ := hK.exists_facet
    obtain ⟨t, ht, htc⟩ := hL.exists_facet
    exact exists_mem_orderedProdLex_card_eq hs hsc ht htc
  ncard_cofacets _ hτ hτc :=
    ncard_cofacets_orderedProdLex_eq_one_or_two (fun _ => hK.isPure.card_le)
      (fun _ => hL.isPure.card_le) hK.ncard_cofacets hL.ncard_cofacets hτ hτc
  facets_connected _ hσ hσc _ hσ' hσ'c :=
    reflTransGen_facetAdj_orderedProdLex (fun _ => hK.isPure.card_le)
      (fun _ => hL.isPure.card_le) hK.facets_connected hL.facets_connected hσ hσc hσ' hσ'c
  exists_isCoherentOrientation n hn := by
    match k, l, hK, hL with
    | 0, 0, _, _ => omega
    | 0, p + 1, hK, hL =>
      obtain rfl : n = p := by omega
      obtain ⟨cL, hcL⟩ := hL.exists_isCoherentOrientation _ rfl
      obtain ⟨c, hc, -⟩ := IsCoherentOrientation.exists_orderedProdLex_of_isPure_zero_left
        hK.isPure hK.finite_vertices_of_zero hL.isPure hcL
      exact ⟨c, hc⟩
    | m + 1, 0, hK, hL =>
      obtain rfl : n = m := by omega
      obtain ⟨cK, hcK⟩ := hK.exists_isCoherentOrientation _ rfl
      obtain ⟨c, hc, -⟩ := IsCoherentOrientation.exists_orderedProdLex_of_isPure_zero_right
        hK.isPure hcK hL.isPure hL.finite_vertices_of_zero
      exact ⟨c, hc⟩
    | m + 1, p + 1, hK, hL =>
      obtain rfl : n = m + p + 1 := by omega
      obtain ⟨cK, hcK⟩ := hK.exists_isCoherentOrientation _ rfl
      obtain ⟨cL, hcL⟩ := hL.exists_isCoherentOrientation _ rfl
      obtain ⟨c, hc, -⟩ :=
        IsCoherentOrientation.exists_orderedProdLex hK.isPure hL.isPure hcK hcL
      exact ⟨c, hc⟩

/-! ### Relative top cycles of the staircase product -/

section RelativeTopCycles

open TauCeti TauCeti.OrderedSimplicialChain TensorProduct SymplecticGeometry

/-- The signed staircase product of relative top cycles of `K` and `L`, as a bilinear map into
the `(k + l)`-chains of `K.orderedProdLex L`. -/
private noncomputable def relativeTopCyclesProdChain :
    K.relativeTopCycles ℤ k →ₗ[ℤ] L.relativeTopCycles ℤ l →ₗ[ℤ]
      OrderedSimplicialChain (addSingletons (α ×ₗ β) (K.orderedProdLex L)) ℤ (k + l) :=
  LinearMap.codRestrict₂
    (staircaseProd.compl₁₂ (toFinsetFinsupp ℤ k ∘ₗ (K.relativeTopCycles ℤ k).subtype)
      (toFinsetFinsupp ℤ l ∘ₗ (L.relativeTopCycles ℤ l).subtype)) _ toFinsetFinsupp_injective
    fun z w => by
      rw [LinearMap.compl₁₂_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        Submodule.subtype_apply, Submodule.subtype_apply]
      exact staircaseProd_mem_range_toFinsetFinsupp
        (fun _ hσ => mem_and_card_of_mem_support_of_mem_relativeTopCycles z.property hσ)
        (fun _ hσ => mem_and_card_of_mem_support_of_mem_relativeTopCycles w.property hσ)

private theorem toFinsetFinsupp_relativeTopCyclesProdChain (z : K.relativeTopCycles ℤ k)
    (w : L.relativeTopCycles ℤ l) :
    toFinsetFinsupp ℤ (k + l) (relativeTopCyclesProdChain z w) =
      staircaseProd (toFinsetFinsupp ℤ k z.val) (toFinsetFinsupp ℤ l w.val) := by
  rw [relativeTopCyclesProdChain, LinearMap.codRestrict₂_apply, LinearMap.compl₁₂_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply, Submodule.subtype_apply]

/-- The signed staircase product of relative top cycles of pure complexes `K` and `L`, as a
bilinear map into the relative top cycles of `K.orderedProdLex L`. -/
private noncomputable def relativeTopCyclesProdBilin (hK : K.IsPure k) (hL : L.IsPure l) :
    K.relativeTopCycles ℤ k →ₗ[ℤ] L.relativeTopCycles ℤ l →ₗ[ℤ]
      (K.orderedProdLex L).relativeTopCycles ℤ (k + l) :=
  LinearMap.codRestrict₂ relativeTopCyclesProdChain _ (Submodule.injective_subtype _)
    fun z w => by
      rw [Submodule.range_subtype]
      exact mem_relativeTopCycles_orderedProdLex hK hL z.property w.property
        (toFinsetFinsupp_relativeTopCyclesProdChain z w)

private theorem relativeTopCyclesProdBilin_apply (hK : K.IsPure k) (hL : L.IsPure l)
    (z : K.relativeTopCycles ℤ k) (w : L.relativeTopCycles ℤ l) :
    (relativeTopCyclesProdBilin hK hL z w).val = relativeTopCyclesProdChain z w :=
  LinearMap.codRestrict₂_apply relativeTopCyclesProdChain _ (Submodule.injective_subtype _) _ z w

/-- The product of generators with unit coefficients spans the relative top cycles of the
staircase product, and both sides have rank one, so the lift of the bilinear map to the tensor
product is bijective. -/
private theorem bijective_lift_relativeTopCyclesProdBilin (hK : K.IsPseudomanifold k)
    (hL : L.IsPseudomanifold l) :
    Function.Bijective (lift (relativeTopCyclesProdBilin hK.isPure hL.isPure)) := by
  obtain ⟨e, he, hspan⟩ := hK.exists_isUnit_span_singleton_eq_relativeTopCycles
  obtain ⟨e', he', hspan'⟩ := hL.exists_isUnit_span_singleton_eq_relativeTopCycles
  have heo : e ∈ K.relativeTopCycles ℤ k := hspan ▸ Submodule.mem_span_singleton_self e
  have heo' : e' ∈ L.relativeTopCycles ℤ l := hspan' ▸ Submodule.mem_span_singleton_self e'
  have := hK.free_relativeTopCycles
  have := hL.free_relativeTopCycles
  have := Module.finite_of_finrank_eq_succ hK.finrank_relativeTopCycles
  have := Module.finite_of_finrank_eq_succ hL.finrank_relativeTopCycles
  -- The tensor product carries two `ℤ`-module structures, `TensorProduct.instModule` and
  -- `AddCommGroup.toIntModule`; `lift` is linear for the first.
  refine (hK.orderedProdLex hL).bijective_of_span_singleton_eq_relativeTopCycles
    (M := K.relativeTopCycles ℤ k ⊗[ℤ] L.relativeTopCycles ℤ l) (instM := TensorProduct.instModule)
    (by rw [Module.finrank_tensorProduct, hK.finrank_relativeTopCycles,
      hL.finrank_relativeTopCycles]) (lift (relativeTopCyclesProdBilin hK.isPure hL.isPure))
    (m := ⟨e, heo⟩ ⊗ₜ ⟨e', heo'⟩) ?_
  rw [lift.tmul]
  refine ((hK.orderedProdLex hL).span_singleton_eq_relativeTopCycles_iff
    (relativeTopCyclesProdBilin hK.isPure hL.isPure ⟨e, heo⟩ ⟨e', heo'⟩).property).mpr ?_
  obtain ⟨ρ, hρ, hρc⟩ := (hK.orderedProdLex hL).exists_facet
  refine ⟨addSingletonsCell hρ hρc, by rwa [addSingletonsCell_val_val], ?_⟩
  rw [← toFinsetFinsupp_apply_val, addSingletonsCell_val_val, relativeTopCyclesProdBilin_apply,
    toFinsetFinsupp_relativeTopCyclesProdChain]
  refine isUnit_staircaseProd_apply (fun _ h => hK.isPure.card_le h)
    (fun _ h => hL.isPure.card_le h) (fun σ hσ hσc => ?_) (fun σ hσ hσc => ?_) hρ hρc
  · rw [← addSingletonsCell_val_val hσ hσc, toFinsetFinsupp_apply_val]
    exact he _ (by rwa [addSingletonsCell_val_val])
  · rw [← addSingletonsCell_val_val hσ hσc, toFinsetFinsupp_apply_val]
    exact he' _ (by rwa [addSingletonsCell_val_val])

/-- The integral relative top cycles of the staircase product of pseudomanifolds `K` and `L` of
dimensions `k` and `l` are the tensor product of those of `K` and `L`: the `ℤ`-linear isomorphism
that sends `z ⊗ w` to the Eilenberg–Zilber shuffle product of `z` and `w`, the chain whose
function on finite sets of vertices is the signed staircase product of theirs
(`IsPseudomanifold.toFinsetFinsupp_relativeTopCyclesTensorEquiv_tmul`). -/
noncomputable def IsPseudomanifold.relativeTopCyclesTensorEquiv (hK : K.IsPseudomanifold k)
    (hL : L.IsPseudomanifold l) :
    K.relativeTopCycles ℤ k ⊗[ℤ] L.relativeTopCycles ℤ l ≃ₗ[ℤ]
      (K.orderedProdLex L).relativeTopCycles ℤ (k + l) :=
  LinearEquiv.ofBijective (lift (relativeTopCyclesProdBilin hK.isPure hL.isPure))
    (bijective_lift_relativeTopCyclesProdBilin hK hL)

/-- As a function on finite sets of vertices, the image of `z ⊗ w` under
`IsPseudomanifold.relativeTopCyclesTensorEquiv` is the signed staircase product of the functions
of `z` and `w`. -/
theorem IsPseudomanifold.toFinsetFinsupp_relativeTopCyclesTensorEquiv_tmul
    (hK : K.IsPseudomanifold k) (hL : L.IsPseudomanifold l) (z : K.relativeTopCycles ℤ k)
    (w : L.relativeTopCycles ℤ l) :
    toFinsetFinsupp ℤ (k + l) (hK.relativeTopCyclesTensorEquiv hL (z ⊗ₜ w)).val =
      staircaseProd (toFinsetFinsupp ℤ k z.val) (toFinsetFinsupp ℤ l w.val) := by
  -- `LinearEquiv.ofBijective_apply` does not rewrite here: instance search fills its `ℤ`-module
  -- argument on the tensor product with `AddCommGroup.toIntModule`, not with
  -- `TensorProduct.instModule`. `lift.tmul` gives the equality up to unfolding `ofBijective`.
  have h : hK.relativeTopCyclesTensorEquiv hL (z ⊗ₜ w) =
      relativeTopCyclesProdBilin hK.isPure hL.isPure z w :=
    lift.tmul z w
  rw [h, relativeTopCyclesProdBilin_apply, toFinsetFinsupp_relativeTopCyclesProdChain]

end RelativeTopCycles

end PreAbstractSimplicialComplex

end
