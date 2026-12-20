/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Orientation.Homology

/-!
# Isomorphisms of cells keep the dimensions of strata

An isomorphism of cells `e : X.Iso Y` (`SymplecticGeometry.PLCell.Iso`) is a piecewise-linear
homeomorphism, not a simplicial isomorphism of the triangulations, so it is not clear from the
definition that it keeps the dimensions of the strata. This file proves that it does,
`Y.dim (e.idxIso s) = X.dim s`, through singular homology.

The homeomorphism of `e` carries the closed stratum of `s` onto that of `e.idxIso s`, and the
union of the closed strata below `s` onto the union of those below `e.idxIso s`, since `e.idxIso`
is an order isomorphism. So it gives an isomorphism of the pairs
`PLCell.closedStratumPair` (`SymplecticGeometry.PLCell.Iso.closedStratumPairIso`). The singular
homology of the pair of a stratum `s` is

* nonzero in degree `X.dim s`, where it is the orientation module, of rank one
  (`SymplecticGeometry.PLCell.orientationEquivSingularHomology`);
* zero above `X.dim s`, since it is the relative ordered simplicial homology of the subcomplex of
  `s` and its boundary subcomplex
  (`TauCeti.relativeOrderedSimplicialHomologyIsoSingularHomology`), and the subcomplex of `s` has
  no face with more than `X.dim s + 1` vertices.

So `X.dim s` is the greatest degree in which the singular homology of the pair is nonzero, and it
is the same for `X` at `s` and for `Y` at `e.idxIso s`.

## Main definitions

* `SymplecticGeometry.PLCell.Iso.closedStratumPairIso`: an isomorphism of cells `e` with
  `e.idxIso s = t` induces an isomorphism of the pairs `X.closedStratumPair s` and
  `Y.closedStratumPair t`; it is compatible with `Iso.refl`, `Iso.trans` and `Iso.symm`.
* `SymplecticGeometry.PLCell.Iso.closedStratumPairHom`: its underlying map of pairs, the
  homeomorphism of `e` restricted to the closed stratum.

## Main results

* `SymplecticGeometry.PLCell.Iso.dim_idxIso`: an isomorphism of cells keeps the dimensions of
  strata. The two facts on the singular homology of the pair that it uses,
  `SymplecticGeometry.PLCell.isZero_singularHomology_closedStratumPair` and
  `SymplecticGeometry.PLCell.nontrivial_singularHomology_closedStratumPair`, are in
  `ChainModel/Orientation/Homology.lean`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1
-/

public section

noncomputable section

open CategoryTheory Set

universe u

namespace SymplecticGeometry

namespace PLCell

open TauCeti

variable {X Y Z : PLCell.{u}}

namespace Iso

/-- The map of pairs `X.closedStratumPair s ⟶ Y.closedStratumPair t` induced by an isomorphism of
cells `e` with `e.idxIso s = t`: the homeomorphism of `e`, restricted to the closed stratum. -/
def closedStratumPairHom (e : X.Iso Y) {s : X.Idx} {t : Y.Idx} (h : e.idxIso s = t) :
    X.closedStratumPair s ⟶ Y.closedStratumPair t :=
  TopPair.ofInclusionMap _ _
    ⟨fun x ↦ ⟨e x, by
      simpa only [mem_preimage, mem_Iic, stratum_apply, ← h, OrderIso.le_iff_le] using x.property⟩,
      by fun_prop⟩
    fun x hx ↦ by
      simpa only [mem_preimage, mem_Iio, ContinuousMap.coe_mk, stratum_apply, ← h,
        OrderIso.lt_iff_lt] using hx

/-- On ambient spaces, `PLCell.Iso.closedStratumPairHom` is the homeomorphism of the isomorphism
of cells. -/
@[simp]
theorem closedStratumPairHom_fst_apply (e : X.Iso Y) {s : X.Idx} {t : Y.Idx}
    (h : e.idxIso s = t) (x : (X.closedStratumPair s).fst) :
    (TopPair.Hom.fst (e.closedStratumPairHom h) x).val = e x.val :=
  congrArg Subtype.val (TopPair.ofInclusionMap_fst_apply _ _ x)

/-- The map of pairs induced by the identity of a cell is the identity. -/
@[simp]
theorem closedStratumPairHom_refl (s : X.Idx) (h : (Iso.refl X).idxIso s = s) :
    (Iso.refl X).closedStratumPairHom h = 𝟙 _ := by
  rw [closedStratumPairHom, ← TopPair.ofInclusionMap_id]
  congr 1
  ext
  simp

/-- The composite of the maps of pairs induced by two isomorphisms of cells is the map of pairs
induced by their composite. -/
@[reassoc (attr := simp)]
theorem closedStratumPairHom_comp (e : X.Iso Y) (f : Y.Iso Z) {s : X.Idx} {t : Y.Idx}
    {r : Z.Idx} (h : e.idxIso s = t) (h' : f.idxIso t = r) :
    e.closedStratumPairHom h ≫ f.closedStratumPairHom h' =
      (e.trans f).closedStratumPairHom (by rw [trans_idxIso, OrderIso.trans_apply, h, h']) := by
  rw [closedStratumPairHom, closedStratumPairHom, closedStratumPairHom,
    ← TopPair.ofInclusionMap_comp]
  congr 1
  ext
  simp

/-- An isomorphism of cells `e` with `e.idxIso s = t` induces an isomorphism of the pair of the
closed stratum of `s` and the union of the closed strata below `s` with the same pair for `t`. On
ambient spaces it is the homeomorphism of `e`, and its inverse is that of `e.symm`. -/
def closedStratumPairIso (e : X.Iso Y) {s : X.Idx} {t : Y.Idx} (h : e.idxIso s = t) :
    X.closedStratumPair s ≅ Y.closedStratumPair t where
  hom := e.closedStratumPairHom h
  inv := e.symm.closedStratumPairHom (by rw [symm_idxIso, OrderIso.symm_apply_eq, h])
  hom_inv_id := by simp only [closedStratumPairHom_comp, self_trans_symm, closedStratumPairHom_refl]
  inv_hom_id := by simp only [closedStratumPairHom_comp, symm_trans_self, closedStratumPairHom_refl]

@[simp]
theorem closedStratumPairIso_hom (e : X.Iso Y) {s : X.Idx} {t : Y.Idx} (h : e.idxIso s = t) :
    (e.closedStratumPairIso h).hom = e.closedStratumPairHom h :=
  (rfl)

@[simp]
theorem closedStratumPairIso_inv (e : X.Iso Y) {s : X.Idx} {t : Y.Idx} (h : e.idxIso s = t) :
    (e.closedStratumPairIso h).inv =
      e.symm.closedStratumPairHom (by rw [symm_idxIso, OrderIso.symm_apply_eq, h]) :=
  (rfl)

/-- The isomorphism of pairs induced by the identity of a cell is the identity. -/
@[simp]
theorem closedStratumPairIso_refl (s : X.Idx) (h : (Iso.refl X).idxIso s = s) :
    (Iso.refl X).closedStratumPairIso h = CategoryTheory.Iso.refl _ :=
  CategoryTheory.Iso.ext (closedStratumPairHom_refl s h)

/-- The isomorphism of pairs induced by a composite of isomorphisms of cells is the composite of
the isomorphisms of pairs. -/
theorem closedStratumPairIso_trans (e : X.Iso Y) (f : Y.Iso Z) {s : X.Idx} {t : Y.Idx}
    {r : Z.Idx} (h : e.idxIso s = t) (h' : f.idxIso t = r) :
    (e.trans f).closedStratumPairIso (by rw [trans_idxIso, OrderIso.trans_apply, h, h']) =
      e.closedStratumPairIso h ≪≫ f.closedStratumPairIso h' :=
  CategoryTheory.Iso.ext (closedStratumPairHom_comp e f h h').symm

/-- The inverse of the isomorphism of pairs induced by an isomorphism of cells is the isomorphism
of pairs induced by its inverse. -/
@[simp]
theorem closedStratumPairIso_symm (e : X.Iso Y) {s : X.Idx} {t : Y.Idx} (h : e.idxIso s = t) :
    (e.closedStratumPairIso h).symm =
      e.symm.closedStratumPairIso (by rw [symm_idxIso, OrderIso.symm_apply_eq, h]) :=
  CategoryTheory.Iso.ext (rfl)

/-- The dimension of the image of a stratum under an isomorphism of cells is at most that of the
stratum. -/
theorem dim_idxIso_le (e : X.Iso Y) (s : X.Idx) : Y.dim (e.idxIso s) ≤ X.dim s := by
  by_contra! hlt
  have := Y.nontrivial_singularHomology_closedStratumPair (e.idxIso s)
  exact not_subsingleton _ <| ModuleCat.isZero_iff_subsingleton.mp <|
    (X.isZero_singularHomology_closedStratumPair (ULift.{u} ℤ) s hlt).of_iso
      (TopPair.singularHomologyMapIso _ (e.closedStratumPairIso rfl) _).symm

/-- **Isomorphisms of cells keep the dimensions of strata.** The stratum `e.idxIso s` of `Y` has
the dimension of the stratum `s` of `X`. -/
@[simp]
theorem dim_idxIso (e : X.Iso Y) (s : X.Idx) : Y.dim (e.idxIso s) = X.dim s :=
  (e.dim_idxIso_le s).antisymm <| by
    simpa only [symm_idxIso, OrderIso.symm_apply_apply] using e.symm.dim_idxIso_le (e.idxIso s)

end Iso

end PLCell

end SymplecticGeometry

end
