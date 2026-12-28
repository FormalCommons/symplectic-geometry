/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Incidence
public import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.StratumDim
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Orientation.Face.Basic
import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.Face

/-!
# Coefficients of the faces in the chains of an MF-set

The differential of the chains of an MF-set `Y` [Pardon2016, §8.7.1] sends the summand of a
generator over an index `i` to the summands of its faces at the strata `s` of codimension one of
`Y.cell i`. The coefficient of such a face is an isomorphism of orientation modules that depends
only on `Y`, not on what the chains are chains of: the incidence map `PLCell.incidence` from the
greatest stratum to `s`, read on the face at `s` through `PLCell.faceOrientationEquiv`, and
transported along the face identification `Y.faceIso i s` by `PLCell.Iso.orientationEquiv`.

This file defines these coefficients, and computes the composite of the coefficients of a face of
a face, which is what the proof that the differential squares to zero needs, and shows that the
coefficients are compatible with morphisms of MF-sets, which is what the maps of chains induced by
those morphisms need. They are used by the chains of every family over `Y`,
`SymplecticGeometry.MFSet.Family.chains`.

## Main definitions

* `SymplecticGeometry.MFSet.faceOrientationEquiv`: the transport of orientations from a stratum of
  a cell to the greatest stratum of the cell of its face.
* `SymplecticGeometry.MFSet.faceCoeff`: the coefficient of a face, an isomorphism of orientation
  modules.

## Main results

* `SymplecticGeometry.MFSet.orientationEquiv_eqToHom_faceOrientationEquiv_top`: the transport at
  the greatest stratum is the identity, up to the cast along `MFSet.faceIdx_top`.
* `SymplecticGeometry.MFSet.orientationEquiv_faceCoeff_faceCoeff`: the composite of the
  coefficients of a face of a face is the composite of the incidence maps, followed by the
  transport of orientations.
* `SymplecticGeometry.MFSet.faceCoeff_orientationEquiv_stdSimplexOrientation`: the coefficient of
  a face on the transport of the standard generator along an isomorphism from a standard simplex,
  by the incidence of the standard simplex.
* `SymplecticGeometry.MFSet.Hom.orientationEquiv_faceCoeff`: the coefficients of the faces are
  compatible with a morphism of MF-sets, through the transport of orientations along its
  isomorphisms of cells.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1
-/

public section

noncomputable section

open CategoryTheory

namespace SymplecticGeometry

universe u

namespace MFSet

variable {Y : MFSet.{u}}

/-- The transport of orientations from a stratum `t` of `Y.cell i` to the greatest stratum of
`Y.cell (Y.faceIdx i t)`: the inverse of `PLCell.faceOrientationEquiv` at the greatest stratum of
the face at `t`, followed by `PLCell.Iso.orientationEquiv` along `Y.faceIso i t`. -/
def faceOrientationEquiv (i : Y.ι) (t : (Y.cell i).Idx) :
    (Y.cell i).orientation t ≃ₗ[ℤ] (Y.cell (Y.faceIdx i t)).orientation ⊤ :=
  ((Y.cell i).faceOrientationEquiv t ⊤).symm.trans <|
    (Y.faceIso i t).orientationEquiv (Y.faceIso i t).idxIso.map_top

/-- `SymplecticGeometry.MFSet.faceOrientationEquiv` unfolded. -/
theorem faceOrientationEquiv_def (i : Y.ι) (t : (Y.cell i).Idx) :
    Y.faceOrientationEquiv i t =
      ((Y.cell i).faceOrientationEquiv t ⊤).symm.trans
        ((Y.faceIso i t).orientationEquiv (Y.faceIso i t).idxIso.map_top) :=
  (rfl)

/-- `SymplecticGeometry.MFSet.faceOrientationEquiv` evaluated: the inverse of the transport of
orientations from the face of `Y.cell i` at `t`, then the transport of orientations along the face
identification `Y.faceIso i t`. -/
theorem faceOrientationEquiv_apply (i : Y.ι) (t : (Y.cell i).Idx)
    (z : (Y.cell i).orientation t) :
    Y.faceOrientationEquiv i t z = (Y.faceIso i t).orientationEquiv
      (Y.faceIso i t).idxIso.map_top (((Y.cell i).faceOrientationEquiv t ⊤).symm z) := by
  rw [faceOrientationEquiv_def]
  exact LinearEquiv.trans_apply _

/-- The **coefficient of the face** of `Y.cell i` at a stratum `s` of codimension one: the
isomorphism from the orientation module of the greatest stratum of `Y.cell i` to that of
`Y.cell (Y.faceIdx i s)` that is the incidence map `PLCell.incidence` from `⊤` to `s`, followed
by the transport of orientations `SymplecticGeometry.MFSet.faceOrientationEquiv` at `s`. -/
def faceCoeff (i : Y.ι) (s : (Y.cell i).Idx) (hs : (Y.cell i).dim ⊤ = (Y.cell i).dim s + 1) :
    (Y.cell i).orientation ⊤ ≃ₗ[ℤ] (Y.cell (Y.faceIdx i s)).orientation ⊤ :=
  -- `s < ⊤`, since the dimensions differ.
  ((Y.cell i).incidence (lt_top_iff_ne_top.mpr (by rintro rfl; omega)) hs).trans
    (Y.faceOrientationEquiv i s)

/-- `SymplecticGeometry.MFSet.faceCoeff` unfolded: the incidence map followed by the transport of
orientations `SymplecticGeometry.MFSet.faceOrientationEquiv`. -/
theorem faceCoeff_def (i : Y.ι) (s : (Y.cell i).Idx)
    (hs : (Y.cell i).dim ⊤ = (Y.cell i).dim s + 1) :
    Y.faceCoeff i s hs =
      ((Y.cell i).incidence (lt_top_iff_ne_top.mpr (by rintro rfl; omega)) hs).trans
        (Y.faceOrientationEquiv i s) :=
  (rfl)

/-- `SymplecticGeometry.MFSet.faceCoeff` evaluated: the incidence map from `⊤` to `s`, then the
inverse of the transport of orientations from the face of `Y.cell i` at `s`, then the transport
of orientations along the face identification `Y.faceIso i s`. -/
theorem faceCoeff_apply (i : Y.ι) (s : (Y.cell i).Idx)
    (hs : (Y.cell i).dim ⊤ = (Y.cell i).dim s + 1) (hsl : s < ⊤)
    (z : (Y.cell i).orientation ⊤) :
    Y.faceCoeff i s hs z = PLCell.Iso.orientationEquiv (Y.faceIso i s)
      (Y.faceIso i s).idxIso.map_top
      (((Y.cell i).faceOrientationEquiv s ⊤).symm ((Y.cell i).incidence hsl hs z)) := by
  rw [faceCoeff_def, faceOrientationEquiv_def]
  exact (LinearEquiv.trans_apply _).trans (LinearEquiv.trans_apply _)

/-- The transport of orientations `SymplecticGeometry.MFSet.faceOrientationEquiv` at the greatest
stratum of `Y.cell i`, followed by the transport along the isomorphism `eqToHom` of cells along
`SymplecticGeometry.MFSet.faceIdx_top`, is the identity. -/
@[simp]
theorem orientationEquiv_eqToHom_faceOrientationEquiv_top (i : Y.ι)
    (z : (Y.cell i).orientation ⊤) :
    PLCell.Iso.orientationEquiv (eqToHom (congrArg Y.cell (Y.faceIdx_top i)))
        (PLCell.Iso.idxIso _).map_top (Y.faceOrientationEquiv i ⊤ z) = z := by
  have he : Y.faceIso i ⊤ ≫ eqToHom (congrArg Y.cell (Y.faceIdx_top i)) =
      (Y.cell i).faceTopIso := by
    simp
  rw [faceOrientationEquiv_apply, PLCell.Iso.orientationEquiv_comp_apply]
  refine (LinearEquiv.congr_fun (PLCell.Iso.orientationEquiv_congr he _
    ((Y.cell i).faceTopIso_idxIso_apply ⊤)) _).trans ?_
  refine (LinearEquiv.congr_fun (PLCell.orientationEquiv_faceTopIso (Y.cell i) ⊤) _).trans ?_
  exact LinearEquiv.apply_symm_apply _ z

/-! ### Faces of faces -/

/-- The **coefficient of a face of a face**: for a stratum `u` of codimension one of the face at
`s` of `Y.cell i`, where `s` has codimension one, the composite of the coefficients of the faces at
`s` and at the image of `u` under `Y.faceIso i s`, followed by the transport of orientations along
the isomorphism `eqToHom` of cells along `SymplecticGeometry.MFSet.faceIdx_faceIdx`, is the
composite of the incidence maps from `⊤` to `s` and from `s` to `u.val`, followed by
`SymplecticGeometry.MFSet.faceOrientationEquiv` at `u.val`. -/
theorem orientationEquiv_faceCoeff_faceCoeff (i : Y.ι) (s : (Y.cell i).Idx)
    (hs : (Y.cell i).dim ⊤ = (Y.cell i).dim s + 1) (u : ((Y.cell i).face s).Idx)
    (hut : u.val < s) (hdim : (Y.cell i).dim s = (Y.cell i).dim u.val + 1)
    (z : (Y.cell i).orientation ⊤) :
    PLCell.Iso.orientationEquiv (eqToHom (congrArg Y.cell (Y.faceIdx_faceIdx i s u)))
        (PLCell.Iso.idxIso _).map_top
        (Y.faceCoeff (Y.faceIdx i s) ((Y.faceIso i s).idxIso u)
          (by rw [dim_top_faceIdx, PLCell.Iso.dim_idxIso, PLCell.face_dim, hdim])
          (Y.faceCoeff i s hs z)) =
      Y.faceOrientationEquiv i u.val
        ((Y.cell i).incidence hut hdim
          ((Y.cell i).incidence (lt_top_iff_ne_top.mpr (by rintro rfl; omega)) hs z)) := by
  -- The strata `u < ⊤` of the face at `s`, and their images in `Y.cell (Y.faceIdx i s)`.
  have hsl : s < ⊤ := lt_top_iff_ne_top.mpr (by rintro rfl; omega)
  have hlt : u < ⊤ := lt_top_iff_ne_top.mpr (by rintro rfl; exact hut.ne rfl)
  have hd : ((Y.cell i).face s).dim ⊤ = ((Y.cell i).face s).dim u + 1 := by
    rw [PLCell.face_dim, PLCell.face_dim]; exact hdim
  have hlt' : (Y.faceIso i s).idxIso u < ⊤ :=
    ((Y.faceIso i s).idxIso.lt_iff_lt.mpr hlt).trans_eq (Y.faceIso i s).idxIso.map_top
  have hd' : (Y.cell (Y.faceIdx i s)).dim ⊤ =
      (Y.cell (Y.faceIdx i s)).dim ((Y.faceIso i s).idxIso u) + 1 := by
    rw [dim_top_faceIdx, PLCell.Iso.dim_idxIso, PLCell.face_dim, hdim]
  -- The incidence map of `Y.cell (Y.faceIdx i s)` is that of the face at `s`, transported.
  have hA := PLCell.Iso.orientationEquiv_incidence (Y.faceIso i s) rfl
    (Y.faceIso i s).idxIso.map_top hlt hd hlt' hd'
    (((Y.cell i).faceOrientationEquiv s ⊤).symm ((Y.cell i).incidence hsl hs z))
  -- The incidence map of the face at `s` is that of `Y.cell i`.
  have hB : ((Y.cell i).face s).incidence hlt hd
      (((Y.cell i).faceOrientationEquiv s ⊤).symm ((Y.cell i).incidence hsl hs z)) =
      ((Y.cell i).faceOrientationEquiv s u).symm
        ((Y.cell i).incidence hut hdim ((Y.cell i).incidence hsl hs z)) :=
    (LinearEquiv.eq_symm_apply _).mpr <|
      ((Y.cell i).faceOrientationEquiv_incidence hlt hd _).trans
        (congrArg _ (LinearEquiv.apply_symm_apply _ _))
  -- Faces of `Y.faceIso i s` and of `Y.cell (Y.faceIdx i s)`.
  have hC := LinearEquiv.congr_fun
    (PLCell.Iso.orientationEquiv_face_trans_faceOrientationEquiv (Y.faceIso i s) u
      (u := ⊤) (t := ⊤) (OrderIso.map_top _) rfl)
  -- Faces of faces of `Y.cell i`.
  have hD := LinearEquiv.congr_fun
    (PLCell.orientationEquiv_faceFaceIso_trans_faceOrientationEquiv (Y.cell i) s u ⊤)
  -- The orientation of the greatest stratum of the face at `u` of the face at `s` that both
  -- sides transport.
  set r := (Y.cell i).incidence hut hdim ((Y.cell i).incidence hsl hs z)
  set x := (((Y.cell i).face s).faceOrientationEquiv u ⊤).symm
    (((Y.cell i).faceOrientationEquiv s u).symm r)
  have h₁ : PLCell.Iso.orientationEquiv (Y.faceIso (Y.faceIdx i s) ((Y.faceIso i s).idxIso u))
      (OrderIso.map_top _)
      (((Y.cell (Y.faceIdx i s)).faceOrientationEquiv ((Y.faceIso i s).idxIso u) ⊤).symm
        ((Y.cell (Y.faceIdx i s)).incidence hlt' hd'
          ((Y.faceIso i s).orientationEquiv (OrderIso.map_top _)
            (((Y.cell i).faceOrientationEquiv s ⊤).symm ((Y.cell i).incidence hsl hs z))))) =
      PLCell.Iso.orientationEquiv (Y.faceIso (Y.faceIdx i s) ((Y.faceIso i s).idxIso u))
        (OrderIso.map_top _)
        (PLCell.Iso.orientationEquiv ((Y.faceIso i s).face u) (OrderIso.map_top _) x) := by
    refine congrArg _ ((LinearEquiv.symm_apply_eq _).mpr ?_)
    refine hA.symm.trans ?_
    refine (congrArg _ hB).trans ?_
    refine Eq.trans ?_ (hC x).symm
    exact congrArg _ (LinearEquiv.apply_symm_apply _ _).symm
  have h₂ : ((Y.cell i).faceOrientationEquiv u.val ⊤).symm r =
      PLCell.Iso.orientationEquiv ((Y.cell i).faceFaceIso s u) (t := ⊤)
        (Subtype.ext (PLCell.faceFaceIso_idxIso_apply_coe _ s u ⊤)) x := by
    refine (LinearEquiv.symm_apply_eq _).mpr ?_
    refine Eq.trans ?_ (hD x).symm
    exact ((congrArg _ (LinearEquiv.apply_symm_apply _ _)).trans
      (LinearEquiv.apply_symm_apply _ _)).symm
  refine (congrArg (PLCell.Iso.orientationEquiv
    (eqToHom (congrArg Y.cell (Y.faceIdx_faceIdx i s u))) (PLCell.Iso.idxIso _).map_top)
      h₁).trans ?_
  refine ((PLCell.Iso.orientationEquiv_comp_apply _ _ _ _ _).trans
    (PLCell.Iso.orientationEquiv_comp_apply _ _ _ _ x)).trans ?_
  refine (LinearEquiv.congr_fun (PLCell.Iso.orientationEquiv_congr (Y.faceIso_faceIso i s u) _
    (OrderIso.map_top _)) x).trans ?_
  exact (PLCell.Iso.orientationEquiv_comp_apply _ _
    (Subtype.ext (PLCell.faceFaceIso_idxIso_apply_coe _ s u ⊤)) (OrderIso.map_top _) x).symm.trans
    (congrArg _ h₂.symm)

open Finset in
/-- **The face coefficient of a transported standard orientation.** Let `f` be an isomorphism from
the standard simplex on `ι` to `Y.cell i`, and `V` a set of vertices with one vertex `v` fewer than
the set of all vertices. The coefficient of the face of `Y.cell i` at the image of `V` sends the
transport along `f` of the standard generator of the greatest stratum to `(-1) ^ #{j | j < v}`
times the transport, along the face of `f` at `V` followed by the face identification of `Y`, of
the standard generator of `V`, read on the face of the standard simplex at `V`. -/
theorem faceCoeff_orientationEquiv_stdSimplexOrientation {ι : Type u} [LinearOrder ι] [Fintype ι]
    [Nonempty ι] [DecidableEq ι] (i : Y.ι) (f : PLCell.stdSimplex ι ⟶ Y.cell i)
    {V : (PLCell.stdSimplex ι).Idx} {v : ι} (hv : v ∉ V.val)
    (hV : (⊤ : (PLCell.stdSimplex ι).Idx).val = insert v V.val)
    (hs : (Y.cell i).dim ⊤ = (Y.cell i).dim (f.idxIso V) + 1) :
    Y.faceCoeff i (f.idxIso V) hs
        (f.orientationEquiv f.idxIso.map_top (PLCell.stdSimplexOrientation ⊤)) =
      (-1 : ℤ) ^ #{j ∈ (⊤ : (PLCell.stdSimplex ι).Idx).val | j < v} •
        PLCell.Iso.orientationEquiv (f.face V ≫ Y.faceIso i (f.idxIso V)) (OrderIso.map_top _)
          (((PLCell.stdSimplex ι).faceOrientationEquiv V ⊤).symm
            (PLCell.stdSimplexOrientation V)) := by
  have hsl' : f.idxIso V < ⊤ := lt_top_iff_ne_top.mpr (by rintro h; rw [h] at hs; omega)
  have hsl : V < ⊤ := by rwa [← f.idxIso.lt_iff_lt, OrderIso.map_top]
  have hdim : (PLCell.stdSimplex ι).dim ⊤ = (PLCell.stdSimplex ι).dim V + 1 := by
    rwa [← PLCell.Iso.dim_idxIso f, ← PLCell.Iso.dim_idxIso f V, OrderIso.map_top]
  rw [faceCoeff_apply _ _ _ hsl', ← PLCell.Iso.orientationEquiv_incidence f rfl
      f.idxIso.map_top hsl hdim hsl' hs, PLCell.stdSimplex_incidence hsl hdim hv hV]
  refine (congrArg _ ((congrArg _ (map_zsmul _ _ _)).trans (map_zsmul _ _ _))).trans
    ((map_zsmul _ _ _).trans (congrArg (_ • ·) ?_))
  rw [← PLCell.Iso.orientationEquiv_comp_apply _ _ (OrderIso.map_top _) (OrderIso.map_top _)]
  refine congrArg _ ((LinearEquiv.symm_apply_eq _).mpr ?_)
  exact ((PLCell.Iso.faceOrientationEquiv_orientationEquiv_face f V (OrderIso.map_top _)
    rfl _).trans (congrArg _ (LinearEquiv.apply_symm_apply _ _))).symm

variable {Z : MFSet.{u}}

namespace Hom

/-- The coefficients of the faces are compatible with a morphism of MF-sets `f`: the coefficient
of the face of `Y.cell i` at `s`, transported along the isomorphism of cells of `f` at the face
index and then along the isomorphism `eqToHom` of cells along `MFSet.Hom.map_faceIdx`, is the
transport along `f.iso i` followed by the coefficient of the face of `Z.cell (f.map i)` at the
image of `s`. -/
theorem orientationEquiv_faceCoeff (f : Y ⟶ Z) (i : Y.ι) (s : (Y.cell i).Idx)
    (hs : (Y.cell i).dim ⊤ = (Y.cell i).dim s + 1)
    (hs' : (Z.cell (f.map i)).dim ⊤ = (Z.cell (f.map i)).dim ((f.iso i).idxIso s) + 1)
    (z : (Y.cell i).orientation ⊤) :
    PLCell.Iso.orientationEquiv (eqToHom (congrArg Z.cell (f.map_faceIdx i s)))
        (PLCell.Iso.idxIso _).map_top
      (PLCell.Iso.orientationEquiv (f.iso (Y.faceIdx i s)) (PLCell.Iso.idxIso _).map_top
        (Y.faceCoeff i s hs z)) =
      Z.faceCoeff (f.map i) ((f.iso i).idxIso s) hs'
        (PLCell.Iso.orientationEquiv (f.iso i) (PLCell.Iso.idxIso _).map_top z) := by
  have hsl : s < ⊤ := lt_top_iff_ne_top.mpr (by rintro rfl; omega)
  have hsl' : (f.iso i).idxIso s < ⊤ := lt_top_iff_ne_top.mpr (by rintro h; rw [h] at hs'; omega)
  rw [faceCoeff_apply _ _ _ hsl, faceCoeff_apply _ _ _ hsl',
    PLCell.Iso.orientationEquiv_comp_apply,
    PLCell.Iso.orientationEquiv_comp_apply,
    ← PLCell.Iso.orientationEquiv_incidence (f.iso i) rfl (PLCell.Iso.idxIso _).map_top hsl hs
      hsl' hs']
  -- The isomorphisms of cells along which both sides transport agree.
  have he : Y.faceIso i s ≫ f.iso (Y.faceIdx i s) ≫
      eqToHom (congrArg Z.cell (f.map_faceIdx i s)) =
      (f.iso i).face s ≫ Z.faceIso (f.map i) ((f.iso i).idxIso s) := by
    rw [reassoc_of% f.faceIso_comp_iso]
    simp
  rw [PLCell.Iso.orientationEquiv_congr he _
    (by rw [PLCell.comp_idxIso, OrderIso.trans_apply, OrderIso.map_top, OrderIso.map_top]),
    ← PLCell.Iso.orientationEquiv_comp_apply _ _ (OrderIso.map_top _) (OrderIso.map_top _)]
  refine congrArg _ ((LinearEquiv.eq_symm_apply _).mpr ?_)
  exact (PLCell.Iso.faceOrientationEquiv_orientationEquiv_face (f.iso i) s (OrderIso.map_top _)
    rfl _).trans (congrArg _ (LinearEquiv.apply_symm_apply _ _))

end Hom

end MFSet

end SymplecticGeometry

end
