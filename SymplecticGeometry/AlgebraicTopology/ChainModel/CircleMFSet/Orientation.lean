/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Prod.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.FaceCoeff.Basic
import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.CircleShear
import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.Prod

/-!
# Product orientations of the total cells of circle MF-sets

The cells of the sheared product `SymplecticGeometry.MFSet.circleShear` of an MF-set `B` with the
circle, and so those of the MF-set of total cells `SymplecticGeometry.CircleMFSet.toMFSet` of a
circle MF-set, are products `(B.cell i) × S¹`, whose orientation modules are tensor products
through `SymplecticGeometry.PLCell.orientationProd`. This file computes, on these product
orientations, the two structure maps of the chains of the sheared product.

* Its face coefficients: at a stratum `(s, ⊤)`, with `s` of codimension one in `B.cell i`, the
  face coefficient sends `z ⊗ w` to the face coefficient of `B` at `s` applied to `z`, tensored
  with `w`. The face identification at `(s, ⊤)` is the identification of the face of the product
  with the product of the face and the circle (`SymplecticGeometry.PLCell.faceProdCircleIso`,
  which ends in `𝟙 × circle.faceTopIso`), followed by the shear and the face identification of
  `B` (`SymplecticGeometry.PLCell.circleShearProd`). Along `circleShearProd`, `z` is
  transported along the face identification of `B` and `w` is kept
  (`SymplecticGeometry.PLCell.orientationEquiv_circleShearProd_orientationProd_tmul`), and the
  transport along `circle.faceTopIso` cancels the face identification of orientations of the
  circle (`SymplecticGeometry.PLCell.orientationEquiv_faceTopIso`): together they leave `w`
  unchanged. As for `SymplecticGeometry.MFSet.faceOrientationEquiv_prod_orientationProd_tmul`
  for products of MF-sets, the computation starts from
  `PLCell.orientationEquiv_faceProdIso_comp_faceOrientationEquiv_symm_orientationProd_tmul`,
  with `𝟙 × circle.faceTopIso ≫ circleShearProd` in place of the product of two face
  identifications.
* The isomorphisms of total cells `SymplecticGeometry.CircleCell.Hom.totalIso` of morphisms of
  circle cells, which are the isomorphisms of cells of `CircleMFSet.Hom.toMFSet`: transporting
  `z ⊗ w` along them transports `z` along the isomorphism of bases and keeps `w`.

It also computes the transport of product orientations along the isomorphism
`SymplecticGeometry.CircleCell.prodTotalIso` from the total cell of a product of circle cells to
the product of their total cells, which are the isomorphisms of cells of
`SymplecticGeometry.CircleMFSet.forgetProdIso`: it sends `((z ⊗ z') ⊗ w) ⊗ w'` to
`(z ⊗ w) ⊗ (z' ⊗ w')`, with the sign of moving `w` past `z'`.

## Main results

* `SymplecticGeometry.MFSet.faceOrientationEquiv_circleShear_orientationProd_tmul`: the transport
  of orientations of the sheared product at `(s, ⊤)` on product orientations.
* `SymplecticGeometry.MFSet.faceCoeff_circleShear_orientationProd_tmul`: the face coefficients of
  the sheared product on product orientations.
* `SymplecticGeometry.CircleCell.Hom.orientationEquiv_totalIso_orientationProd_tmul`: the
  transport of product orientations along the isomorphism of total cells of a morphism of circle
  cells.
* `SymplecticGeometry.CircleCell.orientationEquiv_prodTotalIso_orientationProd_tmul`: the
  transport of product orientations along `CircleCell.prodTotalIso`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory TensorProduct

namespace SymplecticGeometry

namespace MFSet

variable {B : MFSet.{0}}
  {c : (i : B.ι) → (s : (B.cell i).Idx) → (B.cell i).face s → AddCircle (1 : ℝ)}
  {hc : ∀ i s, ((B.cell i).face s).triangulation.IsPLMap OrderedTriangulation.addCircle (c i s)}
  {hc_top : ∀ i x, c i ⊤ x = 0}
  {hc_add : ∀ {i : B.ι} {s : (B.cell i).Idx} {t : ((B.cell i).face s).Idx}
      (x : ((B.cell i).face s).face t) {u : (B.cell (B.faceIdx i s)).Idx}
      (_ : (B.faceIso i s).idxIso t = u) {w : (B.cell i).Idx} (_ : t.val = w)
      (y : (B.cell (B.faceIdx i s)).face u) (_ : y.val = B.faceIso i s x.val)
      (z : (B.cell i).face w) (_ : z.val = x.val.val),
      c i s x.val + c (B.faceIdx i s) u y = c i w z}

/-- The transport of orientations `SymplecticGeometry.MFSet.faceOrientationEquiv` of the sheared
product `MFSet.circleShear` at a stratum `(s, ⊤)` of `(B.cell i) × S¹` sends the product
orientation `z ⊗ w` to the product orientation of the transport of `z` by `B` at `s` and of
`w`. -/
theorem faceOrientationEquiv_circleShear_orientationProd_tmul (i : B.ι) (s : (B.cell i).Idx)
    (z : (B.cell i).orientation s) (w : PLCell.circle.orientation ⊤) :
    (B.circleShear c hc hc_top hc_add).faceOrientationEquiv i
        ((s, ⊤) : ((B.cell i).prod PLCell.circle).Idx)
        ((B.cell i).orientationProd PLCell.circle s ⊤ (z ⊗ₜ w)) =
      (B.cell (B.faceIdx i s)).orientationProd PLCell.circle ⊤ ⊤
        (B.faceOrientationEquiv i s z ⊗ₜ w) := by
  have hf : (B.circleShear c hc hc_top hc_add).faceIso i
      ((s, ⊤) : ((B.cell i).prod PLCell.circle).Idx) =
      PLCell.faceProdIso (B.cell i) PLCell.circle s ⊤ ≫
        (PLCell.Iso.prod (𝟙 ((B.cell i).face s)) PLCell.circle.faceTopIso ≫
          PLCell.circleShearProd (hc i s) (B.faceIso i s)) := by
    rw [circleShear_faceIso, circleShearFaceIso_def, eqToHom_refl, Category.id_comp,
      PLCell.faceProdCircleIso_def, Category.assoc]
  have h₁ : (PLCell.Iso.prod (𝟙 ((B.cell i).face s)) PLCell.circle.faceTopIso).idxIso
      ((⊤, ⊤) : ((B.cell i).face s).Idx × (PLCell.circle.face ⊤).Idx) =
      ((⊤, ⊤) : ((B.cell i).face s).Idx × PLCell.circle.Idx) :=
    (PLCell.Iso.prod_idxIso_apply_mk _ _ _ _).trans
      (Prod.ext (OrderIso.map_top _) (Subsingleton.elim _ _))
  have h₂ : (PLCell.circleShearProd (hc i s) (B.faceIso i s)).idxIso
      ((⊤, ⊤) : ((B.cell i).face s).Idx × PLCell.circle.Idx) =
      ((⊤, ⊤) : (B.cell (B.faceIdx i s)).Idx × PLCell.circle.Idx) := by
    rw [PLCell.circleShearProd_idxIso, OrderIso.prodCongr_apply, Prod.map, OrderIso.map_top,
      OrderIso.refl_apply]
  rw [faceOrientationEquiv_apply, PLCell.Iso.orientationEquiv_congr hf _ (OrderIso.map_top _)]
  -- The strata `(⊤, ⊤)` of products are `⊤` only by definition (`PLCell.prod_top`), so `rw`
  -- sees ill-typed goals at them, and the three steps below use `refine`.
  refine (PLCell.orientationEquiv_faceProdIso_comp_faceOrientationEquiv_symm_orientationProd_tmul
    _ _ _ _ _ (OrderIso.map_top _) _ z w).trans ?_
  refine (LinearEquiv.congr_fun (PLCell.Iso.orientationEquiv_comp _ _ h₁ h₂ _) _).trans ?_
  rw [LinearEquiv.trans_apply]
  refine (congrArg (PLCell.Iso.orientationEquiv _ h₂)
    (PLCell.Iso.orientationEquiv_prod_orientationProd_tmul _ _ (OrderIso.map_top _)
      (Subsingleton.elim _ _) _ _)).trans ?_
  rw [PLCell.Iso.orientationEquiv_id, LinearEquiv.refl_apply,
    PLCell.orientationEquiv_faceTopIso, LinearEquiv.apply_symm_apply,
    PLCell.orientationEquiv_circleShearProd_orientationProd_tmul _ _ _ (OrderIso.map_top _),
    faceOrientationEquiv_apply]

/-- The **face coefficient** of the sheared product `MFSet.circleShear` at a stratum `(s, ⊤)` of
`(B.cell i) × S¹`, with `s` of codimension one in `B.cell i`: on the product orientation `z ⊗ w`,
it is the product orientation of the face coefficient of `B` at `s` applied to `z` and of `w`.
Unlike `MFSet.faceCoeff_prod_left`, `w` is not transported, since the face identifications of the
sheared product end in the circle itself. -/
theorem faceCoeff_circleShear_orientationProd_tmul (i : B.ι) (s : (B.cell i).Idx)
    (hs : (B.cell i).dim ⊤ = (B.cell i).dim s + 1) (z : (B.cell i).orientation ⊤)
    (w : PLCell.circle.orientation ⊤) :
    (B.circleShear c hc hc_top hc_add).faceCoeff i
        ((s, ⊤) : ((B.cell i).prod PLCell.circle).Idx)
        ((PLCell.prod_dim_top_eq_dim_add_one_iff s ⊤).mpr (Or.inl ⟨hs, rfl⟩))
        ((B.cell i).orientationProd PLCell.circle ⊤ ⊤ (z ⊗ₜ w)) =
      (B.cell (B.faceIdx i s)).orientationProd PLCell.circle ⊤ ⊤ (B.faceCoeff i s hs z ⊗ₜ w) := by
  have hsl : s < ⊤ := lt_top_iff_ne_top.mpr (by rintro rfl; omega)
  refine (LinearEquiv.congr_fun (faceCoeff_def _ _ _) _).trans ?_
  refine (congrArg _ (PLCell.incidence_orientationProd_tmul_left hsl hs ⊤ z w)).trans ?_
  refine (faceOrientationEquiv_circleShear_orientationProd_tmul _ _ _ _).trans ?_
  rw [faceCoeff_def, LinearEquiv.trans_apply]

end MFSet

namespace CircleCell

variable {Y : Type*} [TopologicalSpace Y] [MulAction Circle Y] {X X' : CircleCell Y}

/-- The transport of orientations along the isomorphism of total cells `CircleCell.Hom.totalIso f`
of a morphism of circle cells, `(n, u) ↦ (φ n, h n + u)`, sends the product orientation `z ⊗ w`
of a stratum `(s, ⊤)` to the product orientation of the transport of `z` along the isomorphism of
bases `φ = CircleCell.Hom.baseIso f` and of `w`. -/
theorem Hom.orientationEquiv_totalIso_orientationProd_tmul (f : X ⟶ X') {s : X.base.Idx}
    {s' : X'.base.Idx} (hs : (Hom.baseIso f).idxIso s = s')
    (hs' : (Hom.totalIso f).idxIso (s, ⊤) = (s', ⊤)) (z : X.base.orientation s)
    (w : PLCell.circle.orientation ⊤) :
    (Hom.totalIso f).orientationEquiv hs' (X.base.orientationProd PLCell.circle s ⊤ (z ⊗ₜ w)) =
      X'.base.orientationProd PLCell.circle s' ⊤ ((Hom.baseIso f).orientationEquiv hs z ⊗ₜ w) := by
  rw [PLCell.Iso.orientationEquiv_congr (Hom.totalIso_def f) hs' hs']
  exact PLCell.orientationEquiv_circleShearProd_orientationProd_tmul _ _ _ hs hs' z w

variable {Y' : Type*} [TopologicalSpace Y'] [ContinuousSMul Circle Y]

/-- The transport of orientations along `CircleCell.prodTotalIso`,
`(n, n', u, v) ↦ ((n, u + v), (n', v))`, from the total cell of the product of the circle cells
`X` and `X'` to the product of their total cells, sends the product orientation
`((z ⊗ z') ⊗ w) ⊗ w'` of the stratum `(((s, s'), ⊤), ⊤)` to `(-1) ^ (X'.base.dim s')` times the
product orientation `(z ⊗ w) ⊗ (z' ⊗ w')` of `((s, ⊤), (s', ⊤))`. The shear of the two circle
coordinates fixes `w ⊗ w'` (`PLCell.orientationEquiv_circleProdShear_orientationProd_tmul`), and
the sign is that of moving `w` past `z'`
(`PLCell.orientationEquiv_prodProdProdComm_orientationProd_tmul`). -/
theorem orientationEquiv_prodTotalIso_orientationProd_tmul (X : CircleCell Y) (X' : CircleCell Y')
    (s : X.base.Idx) (s' : X'.base.Idx) (z : X.base.orientation s) (z' : X'.base.orientation s')
    (w w' : PLCell.circle.orientation ⊤) :
    (X.prodTotalIso X').orientationEquiv (prodTotalIso_idxIso_apply_mk X X' s s' ⊤ ⊤)
        (((X.base.prod X'.base).prod PLCell.circle).orientationProd PLCell.circle
          ((((s, s') : (X.base.prod X'.base).Idx), ⊤) :
            ((X.base.prod X'.base).prod PLCell.circle).Idx) ⊤
          ((X.base.prod X'.base).orientationProd PLCell.circle (s, s') ⊤
            (X.base.orientationProd X'.base s s' (z ⊗ₜ z') ⊗ₜ w) ⊗ₜ w')) =
      (-1 : ℤ) ^ X'.base.dim s' •
        (X.base.prod PLCell.circle).orientationProd (X'.base.prod PLCell.circle) (s, ⊤) (s', ⊤)
          (X.base.orientationProd PLCell.circle s ⊤ (z ⊗ₜ w) ⊗ₜ
            X'.base.orientationProd PLCell.circle s' ⊤ (z' ⊗ₜ w')) := by
  have h₁ := PLCell.prodAssoc_idxIso_apply_mk (X := X.base.prod X'.base) (s, s')
    (⊤ : PLCell.circle.Idx) (⊤ : PLCell.circle.Idx)
  have hsh : PLCell.circleProdShear.idxIso ((⊤, ⊤) : (PLCell.circle.prod PLCell.circle).Idx) =
      (⊤, ⊤) :=
    Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  have h₂ : (PLCell.Iso.prod (𝟙 (X.base.prod X'.base)) PLCell.circleProdShear).idxIso
      ((s, s'), (⊤, ⊤)) = ((s, s'), (⊤, ⊤)) :=
    (PLCell.Iso.prod_idxIso_apply_mk _ _ _ _).trans (Prod.ext (by simp) hsh)
  have h₃ := PLCell.prodProdProdComm_idxIso_apply_mk s s' (⊤ : PLCell.circle.Idx)
    (⊤ : PLCell.circle.Idx)
  have h₂₃ : (PLCell.Iso.prod (𝟙 (X.base.prod X'.base)) PLCell.circleProdShear ≫
      PLCell.prodProdProdComm X.base X'.base PLCell.circle PLCell.circle).idxIso
        ((s, s'), (⊤, ⊤)) = ((s, ⊤), (s', ⊤)) := by
    rw [PLCell.comp_idxIso, OrderIso.trans_apply, h₂, h₃]
  rw [PLCell.Iso.orientationEquiv_congr (prodTotalIso_def X X') _
      (by rw [PLCell.comp_idxIso, OrderIso.trans_apply, h₁, h₂₃]),
    PLCell.Iso.orientationEquiv_comp _ _ h₁ h₂₃, PLCell.Iso.orientationEquiv_comp _ _ h₂ h₃,
    LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    PLCell.orientationEquiv_prodAssoc_orientationProd_tmul,
    PLCell.Iso.orientationEquiv_prod_orientationProd_tmul _ _ (by simp) hsh,
    PLCell.Iso.orientationEquiv_id, LinearEquiv.refl_apply,
    PLCell.orientationEquiv_circleProdShear_orientationProd_tmul,
    PLCell.orientationEquiv_prodProdProdComm_orientationProd_tmul,
    show X'.base.dim s' * PLCell.circle.dim ⊤ = X'.base.dim s' by rw [PLCell.circle_dim, mul_one]]

end CircleCell

end SymplecticGeometry

end
