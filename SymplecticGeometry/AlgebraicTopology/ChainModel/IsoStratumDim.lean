/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Orientation.Homology

/-!
# Isomorphisms of cells keep the dimensions of strata

An isomorphism of cells `e : X ⟶ Y` (`SymplecticGeometry.PLCell.Iso`) is a piecewise-linear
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
  `Y.closedStratumPair t`; it is compatible with the identities, composites and inverses of the
  groupoid of cells.
* `SymplecticGeometry.PLCell.Iso.closedStratumPairHom`: its underlying map of pairs, the
  homeomorphism of `e` restricted to the closed stratum.

## Main results

* `SymplecticGeometry.PLCell.Iso.dim_idxIso`: an isomorphism of cells keeps the dimensions of
  strata. The two facts on the singular homology of the pair that it uses,
  `SymplecticGeometry.PLCell.isZero_singularHomology_closedStratumPair` and
  `SymplecticGeometry.PLCell.nontrivial_singularHomology_closedStratumPair`, are in
  `ChainModel/Orientation/Homology.lean`.
* `SymplecticGeometry.PLCell.Iso.codimOneEquiv`: hence an isomorphism of cells matches the strata
  of codimension one of its source with those of its target.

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
def closedStratumPairHom (e : X ⟶ Y) {s : X.Idx} {t : Y.Idx} (h : e.idxIso s = t) :
    X.closedStratumPair s ⟶ Y.closedStratumPair t :=
  TopPair.ofInclusionMap _ _
    ⟨fun x ↦ ⟨e x, by
      simpa only [mem_preimage, mem_Iic, stratum_apply, ← h, OrderIso.le_iff_le] using
        x.property⟩,
      by fun_prop⟩
    fun x hx ↦ by
      simpa only [mem_preimage, mem_Iio, ContinuousMap.coe_mk, stratum_apply, ← h,
        OrderIso.lt_iff_lt] using hx

/-- On ambient spaces, `PLCell.Iso.closedStratumPairHom` is the homeomorphism of the isomorphism
of cells. -/
@[simp]
theorem closedStratumPairHom_fst_apply (e : X ⟶ Y) {s : X.Idx} {t : Y.Idx}
    (h : e.idxIso s = t) (x : (X.closedStratumPair s).fst) :
    (TopPair.Hom.fst (e.closedStratumPairHom h) x).val = e x.val :=
  congrArg Subtype.val (TopPair.ofInclusionMap_fst_apply _ _ x)

/-- The map of pairs induced by the identity of a cell is the identity. -/
@[simp]
theorem closedStratumPairHom_id (s : X.Idx) (h : Iso.idxIso (𝟙 X) s = s) :
    Iso.closedStratumPairHom (𝟙 X) h = 𝟙 _ := by
  rw [closedStratumPairHom, ← TopPair.ofInclusionMap_id]
  congr 1
  ext
  simp

/-- The composite of the maps of pairs induced by two isomorphisms of cells is the map of pairs
induced by their composite. -/
@[reassoc (attr := simp)]
theorem closedStratumPairHom_comp (e : X ⟶ Y) (f : Y ⟶ Z) {s : X.Idx} {t : Y.Idx}
    {r : Z.Idx} (h : e.idxIso s = t) (h' : f.idxIso t = r) :
    e.closedStratumPairHom h ≫ f.closedStratumPairHom h' =
      Iso.closedStratumPairHom (e ≫ f) (by rw [comp_idxIso, OrderIso.trans_apply, h, h']) := by
  rw [closedStratumPairHom, closedStratumPairHom, closedStratumPairHom,
    ← TopPair.ofInclusionMap_comp]
  congr 1
  ext
  simp

/-- An isomorphism of cells `e` with `e.idxIso s = t` induces an isomorphism of the pair of the
closed stratum of `s` and the union of the closed strata below `s` with the same pair for `t`. On
ambient spaces it is the homeomorphism of `e`, and its inverse is that of `inv e`. -/
def closedStratumPairIso (e : X ⟶ Y) {s : X.Idx} {t : Y.Idx} (h : e.idxIso s = t) :
    X.closedStratumPair s ≅ Y.closedStratumPair t where
  hom := e.closedStratumPairHom h
  inv := Iso.closedStratumPairHom (inv e) (by rw [inv_idxIso, OrderIso.symm_apply_eq, h])
  hom_inv_id := by simp only [closedStratumPairHom_comp, IsIso.hom_inv_id, closedStratumPairHom_id]
  inv_hom_id := by simp only [closedStratumPairHom_comp, IsIso.inv_hom_id, closedStratumPairHom_id]

@[simp]
theorem closedStratumPairIso_hom (e : X ⟶ Y) {s : X.Idx} {t : Y.Idx} (h : e.idxIso s = t) :
    (e.closedStratumPairIso h).hom = e.closedStratumPairHom h :=
  (rfl)

@[simp]
theorem closedStratumPairIso_inv (e : X ⟶ Y) {s : X.Idx} {t : Y.Idx} (h : e.idxIso s = t) :
    (e.closedStratumPairIso h).inv =
      Iso.closedStratumPairHom (inv e) (by rw [inv_idxIso, OrderIso.symm_apply_eq, h]) :=
  (rfl)

/-- The isomorphism of pairs induced by the identity of a cell is the identity. -/
@[simp]
theorem closedStratumPairIso_id (s : X.Idx) (h : Iso.idxIso (𝟙 X) s = s) :
    Iso.closedStratumPairIso (𝟙 X) h = CategoryTheory.Iso.refl _ :=
  CategoryTheory.Iso.ext (closedStratumPairHom_id s h)

/-- The isomorphism of pairs induced by a composite of isomorphisms of cells is the composite of
the isomorphisms of pairs. -/
theorem closedStratumPairIso_comp (e : X ⟶ Y) (f : Y ⟶ Z) {s : X.Idx} {t : Y.Idx}
    {r : Z.Idx} (h : e.idxIso s = t) (h' : f.idxIso t = r) :
    Iso.closedStratumPairIso (e ≫ f) (by rw [comp_idxIso, OrderIso.trans_apply, h, h']) =
      e.closedStratumPairIso h ≪≫ f.closedStratumPairIso h' :=
  CategoryTheory.Iso.ext (closedStratumPairHom_comp e f h h').symm

/-- The inverse of the isomorphism of pairs induced by an isomorphism of cells is the isomorphism
of pairs induced by its inverse. -/
@[simp]
theorem closedStratumPairIso_symm (e : X ⟶ Y) {s : X.Idx} {t : Y.Idx} (h : e.idxIso s = t) :
    (e.closedStratumPairIso h).symm =
      Iso.closedStratumPairIso (inv e) (by rw [inv_idxIso, OrderIso.symm_apply_eq, h]) :=
  CategoryTheory.Iso.ext (rfl)

/-- The dimension of the image of a stratum under an isomorphism of cells is at most that of the
stratum. -/
theorem dim_idxIso_le (e : X ⟶ Y) (s : X.Idx) : Y.dim (e.idxIso s) ≤ X.dim s := by
  by_contra! hlt
  have := Y.nontrivial_singularHomology_closedStratumPair (e.idxIso s)
  exact not_subsingleton _ <| ModuleCat.isZero_iff_subsingleton.mp <|
    (X.isZero_singularHomology_closedStratumPair (ULift.{u} ℤ) s hlt).of_iso
      (TopPair.singularHomologyMapIso _ (e.closedStratumPairIso rfl) _).symm

/-- **Isomorphisms of cells keep the dimensions of strata.** The stratum `e.idxIso s` of `Y` has
the dimension of the stratum `s` of `X`. -/
@[simp]
theorem dim_idxIso (e : X ⟶ Y) (s : X.Idx) : Y.dim (e.idxIso s) = X.dim s :=
  (e.dim_idxIso_le s).antisymm <| by
    simpa only [inv_idxIso, OrderIso.symm_apply_apply] using
      dim_idxIso_le (inv e : Y ⟶ X) (e.idxIso s)

/-- **The strata of codimension one along an isomorphism of cells.** An isomorphism of cells
`e : X ⟶ Y` maps the strata of codimension one of `X` bijectively onto those of `Y`, through its
map of indices, since that map keeps dimensions and the top stratum. -/
def codimOneEquiv (e : X ⟶ Y) :
    {s : X.Idx // X.dim ⊤ = X.dim s + 1} ≃ {s : Y.Idx // Y.dim ⊤ = Y.dim s + 1} :=
  e.idxIso.toEquiv.subtypeEquiv fun s => by
    rw [OrderIso.coe_toEquiv, ← e.idxIso.map_top, dim_idxIso, dim_idxIso]

/-- The stratum given by `codimOneEquiv e` is the image under the map of indices of `e`. -/
@[simp]
theorem coe_codimOneEquiv_apply (e : X ⟶ Y) (s : {s : X.Idx // X.dim ⊤ = X.dim s + 1}) :
    (e.codimOneEquiv s).val = e.idxIso s.val :=
  (rfl)

/-- The stratum given by the inverse of `codimOneEquiv e` is the image under the inverse of the
map of indices of `e`. -/
@[simp]
theorem coe_codimOneEquiv_symm_apply (e : X ⟶ Y) (s : {s : Y.Idx // Y.dim ⊤ = Y.dim s + 1}) :
    (e.codimOneEquiv.symm s).val = e.idxIso.symm s.val :=
  (rfl)

end Iso

end PLCell

end SymplecticGeometry

end
