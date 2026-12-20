/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Orientation
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedProd.Orientation
public import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# The orientation module of a product stratum

For strata `s` of a cell `X` and `t` of a cell `Y` (`SymplecticGeometry.PLCell`), the stratum
`(s, t)` of the product cell `X.prod Y` has as subcomplex the staircase product of the
subcomplexes of `s` and `t`. This file identifies its orientation module
(`SymplecticGeometry.PLCell.orientation`) with the tensor product of those of `s` and `t`, by the
`ℤ`-linear isomorphism `SymplecticGeometry.PLCell.orientationProd`.

The isomorphism sends `z ⊗ w` to the Eilenberg–Zilber shuffle product of the relative top cycles
`z` and `w`: the chain whose function on finite sets of vertices
(`TauCeti.OrderedSimplicialChain.toFinsetFinsupp`) is the signed staircase product
`SymplecticGeometry.staircaseProd` of those of `z` and `w`. That chain is a relative top cycle
of the product stratum (`PreAbstractSimplicialComplex.mem_relativeTopCycles_orderedProdLex`),
also when `X.dim s` or `Y.dim t` is `0`. A product of generators with unit coefficients has unit
coefficients on every top simplex of the product
(`PreAbstractSimplicialComplex.isUnit_staircaseProd_apply`), so it generates; both sides being
free of rank one, the map is bijective. The proof of bijectivity follows that of
`SymplecticGeometry.PLCell.incidence`.

## Main definitions

* `SymplecticGeometry.PLCell.orientationProd`: the orientation module of the stratum `(s, t)` of
  `X.prod Y` as the tensor product of those of `s` and `t`.

## Main results

* `SymplecticGeometry.PLCell.toFinsetFinsupp_orientationProd_tmul`: the value of the isomorphism
  on pure tensors, as a function on finite sets of vertices.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.2
* [S. Eilenberg, J. A. Zilber, *On products of complexes*, Amer. J. Math. 75 (1953),
  200–204][EilenbergZilber1953]
-/

public section

noncomputable section

open Finset PreAbstractSimplicialComplex TauCeti TauCeti.OrderedSimplicialChain
  AbstractSimplicialComplex TensorProduct

namespace SymplecticGeometry

namespace PLCell

universe u

variable {X Y : PLCell.{u}} {s : X.Idx} {t : Y.Idx}

/-- The signed staircase product of the functions on finite sets of vertices of elements of the
orientation modules of `s` and `t`, as a bilinear map. -/
private def orientationProdFinsupp (s : X.Idx) (t : Y.Idx) :
    X.orientation s →ₗ[ℤ] Y.orientation t →ₗ[ℤ]
      (Finset (X.triangulation.ι ×ₗ Y.triangulation.ι) →₀ ℤ) :=
  staircaseProd.compl₁₂ (toFinsetFinsupp ℤ (X.dim s) ∘ₗ (X.orientation s).subtype)
    (toFinsetFinsupp ℤ (Y.dim t) ∘ₗ (Y.orientation t).subtype)

private theorem orientationProdFinsupp_apply (z : X.orientation s) (w : Y.orientation t) :
    orientationProdFinsupp s t z w =
      staircaseProd (toFinsetFinsupp ℤ (X.dim s) z.val) (toFinsetFinsupp ℤ (Y.dim t) w.val) :=
  (rfl)

/-- Each set in the support of the function of an element of the orientation module of `s` is a
face of the subcomplex of `s` with `X.dim s + 1` elements. -/
private theorem mem_and_card_of_mem_support (z : X.orientation s) {σ : Finset X.triangulation.ι}
    (hσ : σ ∈ (toFinsetFinsupp ℤ (X.dim s) z.val).support) :
    σ ∈ X.subcomplex s ∧ #σ = X.dim s + 1 :=
  ⟨(mem_relativeTopCycles_iff_toFinsetFinsupp.mp ((orientation_def s).le z.property)).1 σ hσ,
    (mem_range_toFinsetFinsupp_iff.mp (LinearMap.mem_range_self _ z.val) σ hσ).2⟩

/-- The product of chains, as a bilinear map into the chains of the staircase product of the
subcomplexes of `s` and `t`. -/
private def orientationProdChain (s : X.Idx) (t : Y.Idx) :
    X.orientation s →ₗ[ℤ] Y.orientation t →ₗ[ℤ]
      OrderedSimplicialChain (addSingletons (X.triangulation.ι ×ₗ Y.triangulation.ι)
        ((X.subcomplex s).orderedProdLex (Y.subcomplex t))) ℤ (X.dim s + Y.dim t) :=
  LinearMap.codRestrict₂ (orientationProdFinsupp s t) _ toFinsetFinsupp_injective fun z w => by
    rw [orientationProdFinsupp_apply]
    exact staircaseProd_mem_range_toFinsetFinsupp (fun σ hσ => mem_and_card_of_mem_support z hσ)
      (fun σ hσ => mem_and_card_of_mem_support w hσ)

private theorem toFinsetFinsupp_orientationProdChain (z : X.orientation s)
    (w : Y.orientation t) :
    toFinsetFinsupp ℤ (X.dim s + Y.dim t) (orientationProdChain s t z w) =
      staircaseProd (toFinsetFinsupp ℤ (X.dim s) z.val) (toFinsetFinsupp ℤ (Y.dim t) w.val) := by
  rw [orientationProdChain, LinearMap.codRestrict₂_apply, orientationProdFinsupp_apply]

/-- The product of chains lands in the orientation module of the stratum `(s, t)`. -/
private theorem orientationProdChain_mem (z : X.orientation s) (w : Y.orientation t) :
    orientationProdChain s t z w ∈ (X.prod Y).orientation ((s, t) : (X.prod Y).Idx) := by
  rw [orientation_def]
  exact mem_relativeTopCycles_orderedProdLex (X.isPseudomanifold s).isPure
    (Y.isPseudomanifold t).isPure ((orientation_def s).le z.property)
    ((orientation_def t).le w.property) (toFinsetFinsupp_orientationProdChain z w)

/-- The product of chains, as a bilinear map into the orientation module of `(s, t)`. -/
private def orientationProdBilin (s : X.Idx) (t : Y.Idx) :
    X.orientation s →ₗ[ℤ] Y.orientation t →ₗ[ℤ]
      (X.prod Y).orientation ((s, t) : (X.prod Y).Idx) :=
  LinearMap.codRestrict₂ (orientationProdChain s t) _ (Submodule.injective_subtype _)
    fun z w => by
      rw [Submodule.range_subtype]
      exact orientationProdChain_mem z w

private theorem orientationProdBilin_apply (z : X.orientation s) (w : Y.orientation t) :
    (orientationProdBilin s t z w).val = orientationProdChain s t z w :=
  LinearMap.codRestrict₂_apply (orientationProdChain s t) _ (Submodule.injective_subtype _) _ z w

/-- The product of generators with unit coefficients generates the orientation module of
`(s, t)`. -/
private theorem span_orientationProdChain
    {e : OrderedSimplicialChain (addSingletons X.triangulation.ι (X.subcomplex s)) ℤ (X.dim s)}
    (he : ∀ σ : RealizationCell (addSingletons X.triangulation.ι (X.subcomplex s)) (X.dim s),
      σ.val.val ∈ X.subcomplex s → IsUnit (e σ)) (heo : e ∈ X.orientation s)
    {e' : OrderedSimplicialChain (addSingletons Y.triangulation.ι (Y.subcomplex t)) ℤ (Y.dim t)}
    (he' : ∀ σ : RealizationCell (addSingletons Y.triangulation.ι (Y.subcomplex t)) (Y.dim t),
      σ.val.val ∈ Y.subcomplex t → IsUnit (e' σ)) (heo' : e' ∈ Y.orientation t) :
    Submodule.span ℤ {orientationProdChain s t ⟨e, heo⟩ ⟨e', heo'⟩} =
      (X.prod Y).orientation ((s, t) : (X.prod Y).Idx) := by
  refine (span_singleton_eq_orientation_iff (orientationProdChain_mem _ _)).mpr ?_
  obtain ⟨ρ, hρ, hρc⟩ := ((X.prod Y).isPseudomanifold ((s, t) : (X.prod Y).Idx)).exists_facet
  refine ⟨addSingletonsCell hρ hρc, by rwa [addSingletonsCell_val_val], ?_⟩
  rw [← toFinsetFinsupp_apply_val, addSingletonsCell_val_val]
  rw [toFinsetFinsupp_orientationProdChain]
  refine isUnit_staircaseProd_apply (fun _ h => (X.isPseudomanifold s).isPure.card_le h)
    (fun _ h => (Y.isPseudomanifold t).isPure.card_le h) (fun σ hσ hσc => ?_)
    (fun σ hσ hσc => ?_) hρ hρc
  · rw [← addSingletonsCell_val_val hσ hσc, toFinsetFinsupp_apply_val]
    exact he _ (by rwa [addSingletonsCell_val_val])
  · rw [← addSingletonsCell_val_val hσ hσc, toFinsetFinsupp_apply_val]
    exact he' _ (by rwa [addSingletonsCell_val_val])

/-- The product of chains, on the tensor product, is bijective: it sends a pair of generators to
a generator, and both modules are free of rank one. -/
private theorem bijective_lift_orientationProdBilin (s : X.Idx) (t : Y.Idx) :
    Function.Bijective (lift (orientationProdBilin s t)) := by
  obtain ⟨e, he, hspan⟩ :=
    (X.isPseudomanifold s).exists_isUnit_span_singleton_eq_relativeTopCycles
  obtain ⟨e', he', hspan'⟩ :=
    (Y.isPseudomanifold t).exists_isUnit_span_singleton_eq_relativeTopCycles
  rw [← orientation_def] at hspan hspan'
  have heo : e ∈ X.orientation s := hspan ▸ Submodule.mem_span_singleton_self e
  have heo' : e' ∈ Y.orientation t := hspan' ▸ Submodule.mem_span_singleton_self e'
  have hgen := span_orientationProdChain he heo he' heo'
  refine OrzechProperty.bijective_of_surjective_of_finrank_le _ (fun y => ?_)
    (by simp [Module.finrank_tensorProduct])
  have hy : y.val ∈ Submodule.span ℤ {orientationProdChain s t ⟨e, heo⟩ ⟨e', heo'⟩} := by
    rw [hgen]; exact y.property
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hy
  refine ⟨c • (⟨e, heo⟩ ⊗ₜ ⟨e', heo'⟩), Subtype.ext ?_⟩
  rw [map_smul, lift.tmul, Submodule.coe_smul, orientationProdBilin_apply]
  exact hc

variable (X Y) in
/-- The orientation module of the stratum `(s, t)` of the product cell `X.prod Y` is the tensor
product of the orientation modules of `s` and `t`: the `ℤ`-linear isomorphism that sends `z ⊗ w`
to the Eilenberg–Zilber shuffle product of the relative top cycles `z` and `w`, the chain of the
staircase product of their subcomplexes whose function on finite sets of vertices is the signed
staircase product of theirs (`PLCell.toFinsetFinsupp_orientationProd_tmul`). -/
def orientationProd (s : X.Idx) (t : Y.Idx) :
    X.orientation s ⊗[ℤ] Y.orientation t ≃ₗ[ℤ]
      (X.prod Y).orientation ((s, t) : (X.prod Y).Idx) :=
  LinearEquiv.ofBijective (lift (orientationProdBilin s t))
    (bijective_lift_orientationProdBilin s t)

/-- As a function on finite sets of vertices, the image of `z ⊗ w` under `PLCell.orientationProd`
is the signed staircase product of the functions of `z` and `w`. -/
theorem toFinsetFinsupp_orientationProd_tmul (z : X.orientation s) (w : Y.orientation t) :
    toFinsetFinsupp ℤ (X.dim s + Y.dim t) (X.orientationProd Y s t (z ⊗ₜ w)).val =
      staircaseProd (toFinsetFinsupp ℤ (X.dim s) z.val) (toFinsetFinsupp ℤ (Y.dim t) w.val) := by
  -- `LinearEquiv.ofBijective_apply` does not rewrite here: instance search fills its `ℤ`-module
  -- argument on the tensor product with `AddCommGroup.toIntModule`, not with the module structure
  -- of the tensor product. `lift.tmul` gives the equality up to unfolding `ofBijective`.
  have h : X.orientationProd Y s t (z ⊗ₜ w) = orientationProdBilin s t z w := lift.tmul z w
  rw [h, orientationProdBilin_apply, toFinsetFinsupp_orientationProdChain]

end PLCell

end SymplecticGeometry

end
