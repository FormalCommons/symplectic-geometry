/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Prod.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Orientation.Basic
import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.CircleShear
import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.Prod

/-!
# Transport of product orientations along the isomorphism of bases of the associator

For circle cells `X`, `X'`, `X''`, the isomorphism of bases of their associator
`SymplecticGeometry.CircleCell.prodAssocBaseIso X X' X''`,
`((n, n', u), n'', v) ↦ ((n, (n', n'', v)), u + v)`, is a reordering of the factors followed by
the shear `SymplecticGeometry.PLCell.circleShear` of the last circle coordinate. This file computes
the transport of product orientations (`SymplecticGeometry.PLCell.orientationProd`) along it.

The shear fixes product orientations
(`SymplecticGeometry.PLCell.orientationEquiv_circleShear_orientationProd_tmul`), and so do the
associators (`SymplecticGeometry.PLCell.orientationEquiv_prodAssoc_orientationProd_tmul`) and
products of isomorphisms
(`SymplecticGeometry.PLCell.Iso.orientationEquiv_prod_orientationProd_tmul`).
The only sign comes from the interchange `SymplecticGeometry.PLCell.prodRightComm`, which moves
the circle coordinate `u` of the first factor past the factor `X''.base × S¹` of dimension `r + 1`
(`SymplecticGeometry.PLCell.orientationEquiv_prodRightComm_orientationProd_tmul`), so the sign is
`(-1) ^ (r + 1)`, `r` being the dimension of the stratum of `X''.base`.

## Main results

* `SymplecticGeometry.CircleCell.orientationEquiv_prodAssocBaseIso_orientationProd_tmul`: the
  transport along `prodAssocBaseIso X X' X''` of the product orientation
  `(((z ⊗ z') ⊗ w) ⊗ z'') ⊗ w'` is `(-1) ^ (r + 1)` times `(z ⊗ ((z' ⊗ z'') ⊗ w')) ⊗ w`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

namespace SymplecticGeometry

namespace CircleCell

open CategoryTheory TensorProduct PLCell

variable {Y : Type*} [TopologicalSpace Y] {Y' : Type*} [TopologicalSpace Y']
  {Y'' : Type*} [TopologicalSpace Y'']

variable (X : CircleCell Y) (X' : CircleCell Y') (X'' : CircleCell Y'')

/-- **Product orientations and the isomorphism of bases of the associator of circle cells.** For
orientations `z`, `z'`, `z''` of strata `s`, `s'`, `s''` of `X.base`, `X'.base`, `X''.base`, and
orientations `w`, `w'` of the top stratum of the model circle, the transport along
`prodAssocBaseIso X X' X''` of the product orientation `(((z ⊗ z') ⊗ w) ⊗ z'') ⊗ w'` of
`((((s, s'), ⊤), s''), ⊤)` (`PLCell.orientationProd`, applied four times) is the product
orientation `(z ⊗ ((z' ⊗ z'') ⊗ w')) ⊗ w` of `((s, ((s', s''), ⊤)), ⊤)`, with the sign
`(-1) ^ (X''.base.dim s'' + 1)`: the circle coordinate of the first factor passes the factor
`X''.base × S¹`. -/
theorem orientationEquiv_prodAssocBaseIso_orientationProd_tmul (s : X.base.Idx)
    (s' : X'.base.Idx) (s'' : X''.base.Idx) (z : X.base.orientation s)
    (z' : X'.base.orientation s') (z'' : X''.base.orientation s'') (w w' : circle.orientation ⊤) :
    (prodAssocBaseIso X X' X'').orientationEquiv
        (prodAssocBaseIso_idxIso_apply_mk X X' X'' s s' s'' ⊤ ⊤)
        ((((X.base.prod X'.base).prod circle).prod X''.base).orientationProd circle
          ((((s, s'), ⊤), s'')) ⊤
          (((X.base.prod X'.base).prod circle).orientationProd X''.base ((s, s'), ⊤) s''
            ((X.base.prod X'.base).orientationProd circle (s, s') ⊤
              (X.base.orientationProd X'.base s s' (z ⊗ₜ z') ⊗ₜ w) ⊗ₜ z'') ⊗ₜ w')) =
      (-1 : ℤ) ^ (X''.base.dim s'' + 1) •
        (X.base.prod ((X'.base.prod X''.base).prod circle)).orientationProd circle
          (s, ((s', s''), ⊤)) ⊤
          (X.base.orientationProd ((X'.base.prod X''.base).prod circle) s ((s', s''), ⊤)
            (z ⊗ₜ (X'.base.prod X''.base).orientationProd circle (s', s'') ⊤
              (X'.base.orientationProd X''.base s' s'' (z' ⊗ₜ z'') ⊗ₜ w')) ⊗ₜ w) := by
  -- The indices of the strata along the four steps of `prodAssocBaseIso_def`.
  have hid : (𝟙 X.base : X.base ⟶ X.base).idxIso s = s := by
    rw [id_idxIso, OrderIso.refl_apply]
  have h₁ := PLCell.prodAssoc_idxIso_apply_mk (X := (X.base.prod X'.base).prod circle)
    (Y := X''.base) (Z := circle)
    ((((s, s') : (X.base.prod X'.base).Idx), ⊤) : ((X.base.prod X'.base).prod circle).Idx) s'' ⊤
  have h₂ := PLCell.prodRightComm_idxIso_apply_mk (X := X.base.prod X'.base) (Y := circle)
    (Z := X''.base.prod circle) ((s, s') : (X.base.prod X'.base).Idx) ⊤
    (((s'', ⊤) : (X''.base.prod circle).Idx))
  have hinv : PLCell.Iso.idxIso (inv (PLCell.prodAssoc X'.base X''.base circle))
      ((s', ((s'', ⊤) : (X''.base.prod circle).Idx)) : (X'.base.prod (X''.base.prod circle)).Idx) =
        ((((s', s'') : (X'.base.prod X''.base).Idx), ⊤) :
          ((X'.base.prod X''.base).prod circle).Idx) := by
    rw [inv_idxIso, OrderIso.symm_apply_eq, PLCell.prodAssoc_idxIso_apply_mk]
  have hf₁ := PLCell.prodAssoc_idxIso_apply_mk (Z := X''.base.prod circle) s s'
    (((s'', ⊤) : (X''.base.prod circle).Idx))
  -- the strata of `X'.base × X''.base × S¹` and of `X.base × (X'.base × X''.base) × S¹`
  -- reached after the interchange
  let t : ((X'.base.prod X''.base).prod circle).Idx := ((s', s''), ⊤)
  let u : (X.base.prod ((X'.base.prod X''.base).prod circle)).Idx := (s, t)
  have hf₂ : (PLCell.Iso.prod (𝟙 X.base) (inv (PLCell.prodAssoc X'.base X''.base circle))).idxIso
      ((s, ((s', ((s'', ⊤) : (X''.base.prod circle).Idx)) :
        (X'.base.prod (X''.base.prod circle)).Idx)) :
        (X.base.prod (X'.base.prod (X''.base.prod circle))).Idx) = u :=
    (PLCell.Iso.prod_idxIso_apply_mk _ _ _ _).trans (Prod.ext hid hinv)
  have hf : (PLCell.prodAssoc X.base X'.base (X''.base.prod circle) ≫
      PLCell.Iso.prod (𝟙 X.base) (inv (PLCell.prodAssoc X'.base X''.base circle))).idxIso
        ((((s, s') : (X.base.prod X'.base).Idx), ((s'', ⊤) : (X''.base.prod circle).Idx)) :
          ((X.base.prod X'.base).prod (X''.base.prod circle)).Idx) = u := by
    rw [comp_idxIso, OrderIso.trans_apply, hf₁, hf₂]
  have h₃ : (PLCell.Iso.prod (PLCell.prodAssoc X.base X'.base (X''.base.prod circle) ≫
      PLCell.Iso.prod (𝟙 X.base) (inv (PLCell.prodAssoc X'.base X''.base circle)))
        (𝟙 circle)).idxIso
      (((((s, s') : (X.base.prod X'.base).Idx), ((s'', ⊤) : (X''.base.prod circle).Idx)) :
        ((X.base.prod X'.base).prod (X''.base.prod circle)).Idx), ⊤) = (u, ⊤) :=
    (PLCell.Iso.prod_idxIso_apply_mk _ _ _ _).trans (Prod.ext hf (Subsingleton.elim _ _))
  have h₄ : (circleShear (X.base.prod ((X'.base.prod X''.base).prod circle))
      (isPLMap_prod_snd.comp isPLMap_prod_snd)).idxIso (u, ⊤) = (u, ⊤) := by
    rw [circleShear_idxIso, OrderIso.refl_apply]
  -- the dimension of `X''.base × S¹` at `(s'', ⊤)`, past which the first circle coordinate moves
  have hd : circle.dim ⊤ * (X''.base.prod circle).dim (s'', ⊤) = X''.base.dim s'' + 1 := by
    rw [PLCell.prod_dim, circle_dim, one_mul]
  -- In the two proofs of equalities of indices below that end in `rfl`, it unfolds the local `u`.
  rw [PLCell.Iso.orientationEquiv_congr (prodAssocBaseIso_def X X' X'') _
      (by rw [← prodAssocBaseIso_def, prodAssocBaseIso_idxIso_apply_mk]),
    PLCell.Iso.orientationEquiv_comp _ _ h₁
      (by simp only [comp_idxIso, OrderIso.trans_apply, h₂, h₃, h₄]; rfl),
    PLCell.Iso.orientationEquiv_comp _ _ h₂
      (by simp only [comp_idxIso, OrderIso.trans_apply, h₃, h₄]; rfl),
    PLCell.Iso.orientationEquiv_comp _ _ h₃ h₄, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, orientationEquiv_prodAssoc_orientationProd_tmul,
    orientationEquiv_prodRightComm_orientationProd_tmul, map_zsmul,
    PLCell.Iso.orientationEquiv_prod_orientationProd_tmul _ (𝟙 circle) hf (Subsingleton.elim _ _),
    PLCell.Iso.orientationEquiv_id, LinearEquiv.refl_apply, map_zsmul,
    orientationEquiv_circleShear_orientationProd_tmul,
    PLCell.Iso.orientationEquiv_comp _ _ hf₁ hf₂, LinearEquiv.trans_apply,
    orientationEquiv_prodAssoc_orientationProd_tmul,
    PLCell.Iso.orientationEquiv_prod_orientationProd_tmul _ _ hid hinv,
    PLCell.Iso.orientationEquiv_id, LinearEquiv.refl_apply,
    PLCell.Iso.orientationEquiv_inv _ (PLCell.prodAssoc_idxIso_apply_mk s' s'' ⊤),
    ← orientationEquiv_prodAssoc_orientationProd_tmul s' s'' ⊤, LinearEquiv.symm_apply_apply, hd]

end CircleCell

end SymplecticGeometry

end
