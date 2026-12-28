/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.FaceCoeff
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
  with the product of the face and the circle (`SymplecticGeometry.PLCell.faceProdCircleIso`),
  followed by the shear and the face identification of `B`
  (`SymplecticGeometry.PLCell.circleShearProd`); the shear fixes product orientations
  (`SymplecticGeometry.PLCell.orientationEquiv_circleShearProd_orientationProd_tmul`), so the
  circle factor is untouched. The computation of the transport of orientations follows that of
  `SymplecticGeometry.MFSet.faceOrientationEquiv_prod_orientationProd_tmul` for products of
  MF-sets, with the shear in place of the product of two face identifications.
* The isomorphisms of total cells `SymplecticGeometry.CircleCell.Hom.totalIso` of morphisms of
  circle cells, which are the isomorphisms of cells of `CircleMFSet.Hom.toMFSet`: transporting
  `z ⊗ w` along them transports `z` along the isomorphism of bases and keeps `w`.

## Main results

* `SymplecticGeometry.MFSet.faceOrientationEquiv_circleShear_orientationProd_tmul`: the transport
  of orientations of the sheared product at `(s, ⊤)` on product orientations.
* `SymplecticGeometry.MFSet.faceCoeff_circleShear_orientationProd_tmul`: the face coefficients of
  the sheared product on product orientations.
* `SymplecticGeometry.CircleCell.Hom.orientationEquiv_totalIso_orientationProd_tmul`: the
  transport of product orientations along the isomorphism of total cells of a morphism of circle
  cells.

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
  set z' := ((B.cell i).faceOrientationEquiv s ⊤).symm z
  set w' := (PLCell.circle.faceOrientationEquiv ⊤ ⊤).symm w
  have h : ((B.cell i).prod PLCell.circle).faceOrientationEquiv
      ((s, ⊤) : ((B.cell i).prod PLCell.circle).Idx) ⊤
        (((PLCell.faceProdIso (B.cell i) PLCell.circle s ⊤).orientationEquiv
          (OrderIso.map_top _)).symm
          (((B.cell i).face s).orientationProd (PLCell.circle.face ⊤) ⊤ ⊤ (z' ⊗ₜ w'))) =
        (B.cell i).orientationProd PLCell.circle s ⊤ (z ⊗ₜ w) := by
    refine (PLCell.faceOrientationEquiv_faceProdIso_orientationEquiv_symm_orientationProd_tmul
      _ _ s ⊤ ⊤ ⊤ z' w').trans ?_
    exact congrArg₂ (fun a b => (B.cell i).orientationProd PLCell.circle s ⊤ (a ⊗ₜ b))
      (LinearEquiv.apply_symm_apply _ z) (LinearEquiv.apply_symm_apply _ w)
  refine ((faceOrientationEquiv_apply _ _ _).trans
    (congrArg _ ((LinearEquiv.symm_apply_eq _).mpr h.symm))).trans ?_
  have hf : (B.circleShear c hc hc_top hc_add).faceIso i
      ((s, ⊤) : ((B.cell i).prod PLCell.circle).Idx) =
      PLCell.faceProdIso (B.cell i) PLCell.circle s ⊤ ≫
        (PLCell.Iso.prod (𝟙 ((B.cell i).face s)) PLCell.circle.faceTopIso ≫
          PLCell.circleShearProd (hc i s) (B.faceIso i s)) := by
    rw [circleShear_faceIso, circleShearFaceIso_def, eqToHom_refl, Category.id_comp,
      PLCell.faceProdCircleIso_def, Category.assoc]
  rw [PLCell.Iso.orientationEquiv_congr hf _ (OrderIso.map_top _),
    PLCell.Iso.orientationEquiv_comp _ _ (OrderIso.map_top _) (OrderIso.map_top _),
    LinearEquiv.trans_apply]
  -- As in `MFSet.faceOrientationEquiv_prod_orientationProd_tmul`, the transport along
  -- `faceProdIso` is cancelled by `congrArg`: `rw` does not find the pattern, since the stratum
  -- `⊤` of a product is `(⊤, ⊤)` only by definition (`PLCell.prod_top`).
  refine (congrArg (PLCell.Iso.orientationEquiv _ _) (LinearEquiv.apply_symm_apply _ _)).trans ?_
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
  -- For the same reason, the two steps below, at the strata `(⊤, ⊤)`, use `refine`.
  refine (LinearEquiv.congr_fun (PLCell.Iso.orientationEquiv_comp _ _ h₁ h₂ _) _).trans ?_
  rw [LinearEquiv.trans_apply]
  refine (congrArg (PLCell.Iso.orientationEquiv _ h₂)
    (PLCell.Iso.orientationEquiv_prod_orientationProd_tmul _ _ (OrderIso.map_top _)
      (Subsingleton.elim _ _) z' w')).trans ?_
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

end CircleCell

end SymplecticGeometry

end
