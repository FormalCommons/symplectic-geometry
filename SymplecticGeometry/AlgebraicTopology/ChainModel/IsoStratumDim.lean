/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.OrientationHomology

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

* `SymplecticGeometry.PLCell.isZero_singularHomology_closedStratumPair`: the singular homology of
  the pair of a stratum `s` vanishes in degrees above `X.dim s`.
* `SymplecticGeometry.PLCell.nontrivial_singularHomology_closedStratumPair`: it is nonzero in
  degree `X.dim s`.
* `SymplecticGeometry.PLCell.Iso.dim_idxIso`: an isomorphism of cells keeps the dimensions of
  strata.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1
-/

public section

noncomputable section

open CategoryTheory Limits Set

universe u

namespace SymplecticGeometry

namespace PLCell

open TauCeti

variable (X : PLCell.{u})

/-- The singular homology of the pair of a closed stratum `s` and the union of the closed strata
below it vanishes in every degree above `X.dim s`, with coefficients in any ring. -/
theorem isZero_singularHomology_closedStratumPair (R : Type u) [Ring R] (s : X.Idx) {n : ℕ}
    (hn : X.dim s < n) :
    IsZero ((X.closedStratumPair s).singularHomology (ModuleCat.of R R) n) :=
  (ShortComplex.isZero_homology_of_isZero_X₂ _ <|
    isZero_relativeOrderedSimplicialChainComplex_X R _ _ fun _ hσ ↦ by
      have := (X.isPseudomanifold s).isPure.card_le hσ
      omega).of_iso
    (relativeOrderedSimplicialHomologyIsoSingularHomology X.triangulation.K R
        ((X.subcomplex s).pseudomanifoldBoundary_le (k := X.dim s)) n ≪≫
      TopPair.singularHomologyMapIso _ (X.realizationPolyhedronPairIso s) _).symm

/-- The singular homology, with coefficients in `ULift ℤ`, of the pair of a closed stratum `s`
and the union of the closed strata below it is nonzero in degree `X.dim s`: it is the orientation
module of `s`, which is free of rank one. -/
theorem nontrivial_singularHomology_closedStratumPair (s : X.Idx) :
    Nontrivial ↥((X.closedStratumPair s).singularHomology
      (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (X.dim s) : ModuleCat.{u} (ULift.{u} ℤ)) :=
  have := Module.nontrivial_of_finrank_eq_succ (X.finrank_orientation s)
  (X.orientationEquivSingularHomology s).symm.nontrivial

variable {X} {Y Z : PLCell.{u}}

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

/-- The map of pairs induced by an isomorphism of a cell with itself that fixes every point is the
identity. -/
theorem closedStratumPairHom_eq_id (e : X.Iso X) {s : X.Idx} (h : e.idxIso s = s)
    (he : ∀ x, e x = x) : e.closedStratumPairHom h = 𝟙 _ :=
  TopPair.hom_ext_of_fst _ <| ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext <| by
    rw [closedStratumPairHom_fst_apply, he, TopPair.Hom.fst_id, TopCat.id_app]

/-- The map of pairs induced by the identity of a cell is the identity. -/
theorem closedStratumPairHom_refl (s : X.Idx) (h : (Iso.refl X).idxIso s = s) :
    (Iso.refl X).closedStratumPairHom h = 𝟙 _ :=
  closedStratumPairHom_eq_id _ h fun x ↦ by rw [coe_refl, id]

/-- The map of pairs induced by a composite of isomorphisms of cells is the composite of the maps
of pairs. -/
theorem closedStratumPairHom_comp (e : X.Iso Y) (f : Y.Iso Z) {s : X.Idx} {t : Y.Idx}
    {r : Z.Idx} (h : e.idxIso s = t) (h' : f.idxIso t = r) (h'' : (e.trans f).idxIso s = r) :
    e.closedStratumPairHom h ≫ f.closedStratumPairHom h' = (e.trans f).closedStratumPairHom h'' :=
  TopPair.hom_ext_of_fst _ <| ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext <| by
    rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply, closedStratumPairHom_fst_apply,
      closedStratumPairHom_fst_apply, closedStratumPairHom_fst_apply, trans_apply]

/-- If an isomorphism of cells `e` sends the stratum `s` to `t`, then `e.symm` sends `t` to `s`. -/
theorem symm_idxIso_apply_eq (e : X.Iso Y) {s : X.Idx} {t : Y.Idx} (h : e.idxIso s = t) :
    e.symm.idxIso t = s := by
  rw [symm_idxIso, OrderIso.symm_apply_eq, h]

/-- An isomorphism of cells `e` with `e.idxIso s = t` induces an isomorphism of the pair of the
closed stratum of `s` and the union of the closed strata below `s` with the same pair for `t`. On
ambient spaces it is the homeomorphism of `e`, and its inverse is that of `e.symm`. -/
def closedStratumPairIso (e : X.Iso Y) {s : X.Idx} {t : Y.Idx} (h : e.idxIso s = t) :
    X.closedStratumPair s ≅ Y.closedStratumPair t where
  hom := e.closedStratumPairHom h
  inv := e.symm.closedStratumPairHom (e.symm_idxIso_apply_eq h)
  hom_inv_id := by
    rw [closedStratumPairHom_comp _ _ _ _ (by rw [trans_idxIso, OrderIso.trans_apply, h,
      e.symm_idxIso_apply_eq h])]
    exact closedStratumPairHom_eq_id _ _ fun x ↦ by rw [trans_apply, symm_apply_apply]
  inv_hom_id := by
    rw [closedStratumPairHom_comp _ _ _ _ (by rw [trans_idxIso, OrderIso.trans_apply,
      e.symm_idxIso_apply_eq h, h])]
    exact closedStratumPairHom_eq_id _ _ fun x ↦ by rw [trans_apply, apply_symm_apply]

@[simp]
theorem closedStratumPairIso_hom (e : X.Iso Y) {s : X.Idx} {t : Y.Idx} (h : e.idxIso s = t) :
    (e.closedStratumPairIso h).hom = e.closedStratumPairHom h :=
  (rfl)

@[simp]
theorem closedStratumPairIso_inv (e : X.Iso Y) {s : X.Idx} {t : Y.Idx} (h : e.idxIso s = t) :
    (e.closedStratumPairIso h).inv = e.symm.closedStratumPairHom (e.symm_idxIso_apply_eq h) :=
  (rfl)

/-- The isomorphism of pairs induced by the identity of a cell is the identity. -/
@[simp]
theorem closedStratumPairIso_refl (s : X.Idx) (h : (Iso.refl X).idxIso s = s) :
    (Iso.refl X).closedStratumPairIso h = CategoryTheory.Iso.refl _ :=
  CategoryTheory.Iso.ext (closedStratumPairHom_refl s h)

/-- The isomorphism of pairs induced by a composite of isomorphisms of cells is the composite of
the isomorphisms of pairs. -/
theorem closedStratumPairIso_trans (e : X.Iso Y) (f : Y.Iso Z) {s : X.Idx} {t : Y.Idx}
    {r : Z.Idx} (h : e.idxIso s = t) (h' : f.idxIso t = r) (h'' : (e.trans f).idxIso s = r) :
    (e.trans f).closedStratumPairIso h'' = e.closedStratumPairIso h ≪≫ f.closedStratumPairIso h' :=
  CategoryTheory.Iso.ext (closedStratumPairHom_comp e f h h' h'').symm

/-- The isomorphism of pairs induced by the inverse of an isomorphism of cells is the inverse of
the isomorphism of pairs. -/
theorem closedStratumPairIso_symm (e : X.Iso Y) {s : X.Idx} {t : Y.Idx} (h : e.idxIso s = t)
    (h' : e.symm.idxIso t = s) :
    e.symm.closedStratumPairIso h' = (e.closedStratumPairIso h).symm :=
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
