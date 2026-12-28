/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.FaceCoeff.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Prod
import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.Prod

/-!
# Coefficients of the faces of the product of MF-sets

The strata of codimension one of a product cell are the strata `(s, ⊤)` with `s` of codimension one
in the first factor and `(⊤, t)` with `t` of codimension one in the second
(`SymplecticGeometry.PLCell.prod_dim_top_eq_dim_add_one_iff`). The transport of orientations
`SymplecticGeometry.MFSet.faceOrientationEquiv` of `Y.prod Y'` at `(s, t)` is the product of those
of `Y` at `s` and of `Y'` at `t`, read through the product orientations `PLCell.orientationProd`,
since the face identification of `Y.prod Y'` is `PLCell.faceProdIso` followed by the product of the
face identifications. With the incidence maps of product cells
(`PLCell.incidence_orientationProd_tmul_left`, `PLCell.incidence_orientationProd_tmul_right`),
this gives the face coefficients of `Y.prod Y'`: at `(s, ⊤)` the coefficient of `z ⊗ w` is the
coefficient of `z` times `w`, and at `(⊤, t)` it is `(-1) ^ m` times `z` times the coefficient of
`w`, where `m` is the dimension of the greatest stratum of the first cell, with `w` transported to
the cell of `Y'.faceIdx j ⊤` in the first case and `z` to that of `Y.faceIdx i ⊤` in the second.
Like the face coefficients of any MF-set, they depend only on the MF-sets, so the Leibniz rule for
the chains of every family over `Y.prod Y'` can use them.

## Main results

* `SymplecticGeometry.MFSet.faceOrientationEquiv_prod_orientationProd_tmul`: the transport of
  orientations of the product of MF-sets on product orientations.
* `SymplecticGeometry.MFSet.faceCoeff_prod_left`, `SymplecticGeometry.MFSet.faceCoeff_prod_right`:
  the face coefficients of the product of MF-sets on product orientations.
* `SymplecticGeometry.MFSet.orientationEquiv_eqToHom_prod_orientationProd_tmul`: the transport of
  product orientations along an equality of indices of the product of MF-sets.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1
-/

public section

noncomputable section

open CategoryTheory TensorProduct

namespace SymplecticGeometry

universe u

namespace MFSet

variable {Y Y' : MFSet.{u}}

/-- The transport of orientations `SymplecticGeometry.MFSet.faceOrientationEquiv` of the product
of MF-sets at a stratum `(s, t)` of the cell of `(i, j)` sends the product orientation `z ⊗ w`
(`PLCell.orientationProd`) to the product orientation of the transports of `z` by `Y` at `s` and
of `w` by `Y'` at `t`. -/
theorem faceOrientationEquiv_prod_orientationProd_tmul (i : Y.ι) (j : Y'.ι)
    (s : (Y.cell i).Idx) (t : (Y'.cell j).Idx) (z : (Y.cell i).orientation s)
    (w : (Y'.cell j).orientation t) :
    (Y.prod Y').faceOrientationEquiv (i, j) ((s, t) : ((Y.cell i).prod (Y'.cell j)).Idx)
        ((Y.cell i).orientationProd (Y'.cell j) s t (z ⊗ₜ w)) =
      (Y.cell (Y.faceIdx i s)).orientationProd (Y'.cell (Y'.faceIdx j t)) ⊤ ⊤
        (Y.faceOrientationEquiv i s z ⊗ₜ Y'.faceOrientationEquiv j t w) := by
  rw [faceOrientationEquiv_apply, PLCell.Iso.orientationEquiv_congr
      (prod_faceIso Y Y' (i, j) (s, t)) _ (OrderIso.map_top _)]
  refine (PLCell.orientationEquiv_faceProdIso_comp_faceOrientationEquiv_symm_orientationProd_tmul
    _ _ _ _ _ (OrderIso.map_top _) _ z w).trans ?_
  exact (PLCell.Iso.orientationEquiv_prod_orientationProd_tmul (Y.faceIso i s)
    (Y'.faceIso j t) (OrderIso.map_top _) (OrderIso.map_top _) _ _).trans
    (by rw [faceOrientationEquiv_apply, faceOrientationEquiv_apply])

/-- The **face coefficient** of the product of MF-sets at a stratum `(s, ⊤)` of the cell of
`(i, j)`, with `s` of codimension one: on the product orientation `z ⊗ w`, it is the product
orientation of the face coefficient of `Y` at `s` applied to `z` and of `w`, transported to the
cell of `Y'.faceIdx j ⊤`. -/
theorem faceCoeff_prod_left (i : Y.ι) (j : Y'.ι) (s : (Y.cell i).Idx)
    (hs : (Y.cell i).dim ⊤ = (Y.cell i).dim s + 1) (z : (Y.cell i).orientation ⊤)
    (w : (Y'.cell j).orientation ⊤) :
    (Y.prod Y').faceCoeff (i, j) ((s, ⊤) : ((Y.cell i).prod (Y'.cell j)).Idx)
        ((PLCell.prod_dim_top_eq_dim_add_one_iff s ⊤).mpr (Or.inl ⟨hs, rfl⟩))
        ((Y.cell i).orientationProd (Y'.cell j) ⊤ ⊤ (z ⊗ₜ w)) =
      (Y.cell (Y.faceIdx i s)).orientationProd (Y'.cell (Y'.faceIdx j ⊤)) ⊤ ⊤
        (Y.faceCoeff i s hs z ⊗ₜ Y'.faceOrientationEquiv j ⊤ w) := by
  have hsl : s < ⊤ := lt_top_iff_ne_top.mpr (by rintro rfl; omega)
  refine (LinearEquiv.congr_fun (faceCoeff_def _ _ _) _).trans ?_
  refine (congrArg _ (PLCell.incidence_orientationProd_tmul_left hsl hs ⊤ z w)).trans ?_
  refine (faceOrientationEquiv_prod_orientationProd_tmul _ _ _ _ _ _).trans ?_
  rw [faceCoeff_def, LinearEquiv.trans_apply]

/-- The **face coefficient** of the product of MF-sets at a stratum `(⊤, t)` of the cell of
`(i, j)`, with `t` of codimension one: on the product orientation `z ⊗ w`, it is `(-1) ^ m`
times the product orientation of `z`, transported to the cell of `Y.faceIdx i ⊤`, and of the face
coefficient of `Y'` at `t` applied to `w`, where `m` is the dimension of the greatest stratum of
the cell of `i`. -/
theorem faceCoeff_prod_right (i : Y.ι) (j : Y'.ι) (t : (Y'.cell j).Idx)
    (ht : (Y'.cell j).dim ⊤ = (Y'.cell j).dim t + 1) (z : (Y.cell i).orientation ⊤)
    (w : (Y'.cell j).orientation ⊤) :
    (Y.prod Y').faceCoeff (i, j) ((⊤, t) : ((Y.cell i).prod (Y'.cell j)).Idx)
        ((PLCell.prod_dim_top_eq_dim_add_one_iff ⊤ t).mpr (Or.inr ⟨rfl, ht⟩))
        ((Y.cell i).orientationProd (Y'.cell j) ⊤ ⊤ (z ⊗ₜ w)) =
      (-1 : ℤ) ^ (Y.cell i).dim ⊤ •
        (Y.cell (Y.faceIdx i ⊤)).orientationProd (Y'.cell (Y'.faceIdx j t)) ⊤ ⊤
          (Y.faceOrientationEquiv i ⊤ z ⊗ₜ Y'.faceCoeff j t ht w) := by
  have htl : t < ⊤ := lt_top_iff_ne_top.mpr (by rintro rfl; omega)
  refine (LinearEquiv.congr_fun (faceCoeff_def _ _ _) _).trans ?_
  refine (congrArg _ (PLCell.incidence_orientationProd_tmul_right ⊤ htl ht z w)).trans ?_
  refine (map_zsmul ((Y.prod Y').faceOrientationEquiv (i, j)
    ((⊤, t) : ((Y.cell i).prod (Y'.cell j)).Idx)) _ _).trans (congrArg _ ?_)
  refine (faceOrientationEquiv_prod_orientationProd_tmul _ _ _ _ _ _).trans ?_
  rw [faceCoeff_def, LinearEquiv.trans_apply]

/-- The transport of orientations along the isomorphism `eqToHom` of cells of the product of
MF-sets along an equality `(i, j) = (i', j')` sends the product orientation `z ⊗ w` to the
product orientation of the transports of `z` and `w` along the isomorphisms `eqToHom` of cells of
`Y` and of `Y'`. -/
theorem orientationEquiv_eqToHom_prod_orientationProd_tmul {i i' : Y.ι} {j j' : Y'.ι}
    (hi : i = i') (hj : j = j') (z : (Y.cell i).orientation ⊤) (w : (Y'.cell j).orientation ⊤) :
    PLCell.Iso.orientationEquiv
        (eqToHom (congrArg (Y.prod Y').cell (Prod.ext hi hj : (i, j) = (i', j'))))
        (PLCell.Iso.idxIso _).map_top ((Y.cell i).orientationProd (Y'.cell j) ⊤ ⊤ (z ⊗ₜ w)) =
      (Y.cell i').orientationProd (Y'.cell j') ⊤ ⊤
        (PLCell.Iso.orientationEquiv (eqToHom (congrArg Y.cell hi))
            (PLCell.Iso.idxIso _).map_top z ⊗ₜ
          PLCell.Iso.orientationEquiv (eqToHom (congrArg Y'.cell hj))
            (PLCell.Iso.idxIso _).map_top w) := by
  subst hi hj
  simp only [eqToHom_refl, PLCell.Iso.orientationEquiv_id]
  -- `simp` does not close this: the identity is on the orientation module of `⊤`, and the product
  -- orientation lies in that of `(⊤, ⊤)`, which agree only by definition (`PLCell.prod_top`).
  exact LinearEquiv.refl_apply _

end MFSet

end SymplecticGeometry
