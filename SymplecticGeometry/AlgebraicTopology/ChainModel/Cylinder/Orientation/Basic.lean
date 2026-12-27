/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Orientation.Basic

/-!
# The orientation modules of the strata `s × Δ¹` of the cylinder

Let `X` be a cell and `s` a stratum of `X`. The subcomplex of the stratum
`CylinderIdx.interval s` of the cylinder `X.cylinder` is the staircase product of the subcomplex
of `s` with the full complex `⊤` on `Fin 2`
(`SymplecticGeometry.PLCell.cylinder_subcomplex_interval`), and its dimension is `X.dim s + 1`.
So, as for products of cells (`SymplecticGeometry.PLCell.orientationProd`), its orientation module
is the tensor product of the orientation module of `s` with the module of integral relative top
cycles of `⊤` on `Fin 2`. The latter is free on the edge `[0, 1]` with coefficient `1`; fixing
this generator, the same for every `X` and `s`, identifies the orientation module of `s` with
that of `interval s` (`SymplecticGeometry.PLCell.orientationCylinderInterval`): an orientation
`z` of `s` goes to the Eilenberg–Zilber shuffle product of `z` with `[0, 1]`, the interval factor
second.

The incidence signs of the cylinder are read off the value of this isomorphism as a function on
finite sets of vertices (`SymplecticGeometry.PLCell.toFinsetFinsupp_orientationCylinderInterval`).

## Main definitions

* `SymplecticGeometry.PLCell.orientationCylinderInterval`: the orientation module of `s` as that
  of `interval s` in the cylinder.

## Main results

* `SymplecticGeometry.PLCell.orientationCylinderInterval_apply`: the isomorphism on an
  orientation `z`, as the image of `z ⊗ [0, 1]` under
  `PreAbstractSimplicialComplex.IsPseudomanifold.relativeTopCyclesTensorEquiv`.
* `SymplecticGeometry.PLCell.toFinsetFinsupp_orientationCylinderInterval`: as a function on finite
  sets of vertices, the image of `z` is the signed staircase product of the function of `z` with
  the single function at `univ : Finset (Fin 2)` of value `1`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1 and the
  proof of Lemma 8.7.7
* [S. Eilenberg, J. A. Zilber, *On products of complexes*, Amer. J. Math. 75 (1953),
  200–204][EilenbergZilber1953]
-/

public section

noncomputable section

open TauCeti AbstractSimplicialComplex TensorProduct

namespace SymplecticGeometry

namespace PLCell

open PreAbstractSimplicialComplex OrderedSimplicialChain

universe u

variable {X : PLCell.{u}}

/-- The **orientation module of `s × Δ¹`**: for a stratum `s` of a cell `X`, the `ℤ`-linear
isomorphism from the orientation module of `s` to that of the stratum `interval s` of the
cylinder `X.cylinder` that sends `z` to the Eilenberg–Zilber shuffle product of `z` with the edge
`[0, 1]` of `Fin 2`, with coefficient `1`
(`PLCell.toFinsetFinsupp_orientationCylinderInterval`). It is
`PreAbstractSimplicialComplex.IsPseudomanifold.relativeTopCyclesTensorEquiv` for the subcomplex of
`s` and the full complex on `Fin 2`, whose staircase product is the subcomplex of `interval s`,
applied to `z ⊗ [0, 1]` (`PLCell.orientationCylinderInterval_apply`). -/
def orientationCylinderInterval (s : X.Idx) :
    X.orientation s ≃ₗ[ℤ] X.cylinder.orientation (CylinderIdx.interval s) :=
  -- The subcomplex of `interval s` is that of `cylinder_subcomplex_interval` by definition, and
  -- is matched by unification; its dimension is `X.dim s + 1` only after
  -- `cylinder_dim_interval`, so the degree is changed by `LinearEquiv.cast`.
  LinearEquiv.ofEq _ _ (orientation_def s) ≪≫ₗ
    (TensorProduct.rid ℤ _).symm ≪≫ₗ
    TensorProduct.congr (LinearEquiv.refl ℤ _)
      (relativeTopCyclesTopEquiv (ι := Fin 2) (k := 1) (Fintype.card_fin 2)) ≪≫ₗ
    (X.isPseudomanifold s).relativeTopCyclesTensorEquiv
      (isPseudomanifold_top (ι := Fin 2) (k := 1) (Fintype.card_fin 2)) ≪≫ₗ
    LinearEquiv.cast (M := fun n => ((X.subcomplex s).orderedProdLex ⊤).relativeTopCycles ℤ n)
      (cylinder_dim_interval s).symm ≪≫ₗ
    LinearEquiv.ofEq _ _ (orientation_def (X := X.cylinder) (CylinderIdx.interval s)).symm

/-- `PLCell.orientationCylinderInterval` on an orientation `z` of `s`: the image of `z ⊗ [0, 1]`
under `PreAbstractSimplicialComplex.IsPseudomanifold.relativeTopCyclesTensorEquiv`, where `[0, 1]`
is the cell on all vertices of the full complex on `Fin 2` with coefficient `1`, read in degree
`X.cylinder.dim (interval s)` and in the orientation module of `interval s`. -/
theorem orientationCylinderInterval_apply (s : X.Idx) (z : X.orientation s) :
    X.orientationCylinderInterval s z =
      LinearEquiv.ofEq _ _ (orientation_def (X := X.cylinder) (CylinderIdx.interval s)).symm
        (LinearEquiv.cast (R := ℤ)
          (M := fun n => ((X.subcomplex s).orderedProdLex ⊤).relativeTopCycles ℤ n)
          (cylinder_dim_interval s).symm
          ((X.isPseudomanifold s).relativeTopCyclesTensorEquiv
            (isPseudomanifold_top (ι := Fin 2) (k := 1) (Fintype.card_fin 2))
            (LinearEquiv.ofEq _ _ (orientation_def s) z ⊗ₜ
              relativeTopCyclesTopEquiv (ι := Fin 2) (k := 1) (Fintype.card_fin 2) 1))) :=
  (rfl)

/-- **The orientation of `s × Δ¹`, on vertices.** As a function on finite sets of vertices, the
image of an orientation `z` of `s` under `PLCell.orientationCylinderInterval` is the signed
staircase product of the function of `z` with the indicator of the edge
`univ : Finset (Fin 2)`. -/
theorem toFinsetFinsupp_orientationCylinderInterval (s : X.Idx) (z : X.orientation s) :
    toFinsetFinsupp ℤ (X.cylinder.dim (CylinderIdx.interval s))
        (X.orientationCylinderInterval s z).val =
      staircaseProd (toFinsetFinsupp ℤ (X.dim s) z.val)
        (Finsupp.single (Finset.univ (α := Fin 2)) 1) := by
  rw [orientationCylinderInterval_apply]
  -- `LinearEquiv.ofEq` keeps the chain; the subcomplex of `interval s` is the staircase product
  -- only by definition, so the lemmas are matched by unification.
  exact (toFinsetFinsupp_cast_relativeTopCycles _ _).trans
    ((IsPseudomanifold.toFinsetFinsupp_relativeTopCyclesTensorEquiv_tmul _ _ _ _).trans
      (congrArg _ (toFinsetFinsupp_relativeTopCyclesTopEquiv_apply (ι := Fin 2) (k := 1)
        (Fintype.card_fin 2) 1)))

end PLCell

end SymplecticGeometry

end
