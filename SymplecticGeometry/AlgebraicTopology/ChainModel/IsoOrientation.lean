/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoStratumDim

/-!
# Transport of orientation modules along isomorphisms of cells

An isomorphism of cells `e : X.Iso Y` (`SymplecticGeometry.PLCell.Iso`) is a piecewise-linear
homeomorphism that keeps the strata, not a simplicial isomorphism of the triangulations, so it
does not act on the simplicial chains that define the orientation modules. It does act on
singular homology, and the orientation module of a stratum `s` is the singular homology of the
pair `X.closedStratumPair s` in degree `X.dim s`
(`SymplecticGeometry.PLCell.orientationEquivSingularHomology`). This file transports orientation
modules along `e` through that identification: the transport from `X.orientation s` to
`Y.orientation t`, for `e.idxIso s = t`, is the composite of

* the identification of `X.orientation s` with singular homology;
* the map of singular homology induced by the isomorphism of pairs
  `SymplecticGeometry.PLCell.Iso.closedStratumPairIso`, followed by the change of degree from
  `X.dim s` to `Y.dim t` (`SymplecticGeometry.PLCell.Iso.dim_idxIso`);
* the inverse of the identification of `Y.orientation t` with singular homology.

The transport is a `ℤ`-linear isomorphism: an isomorphism of cells may reverse orientations, so it
need not send a chosen generator to a chosen generator.

The target stratum is given as `t` together with a proof of `e.idxIso s = t`, so that the
compatibility with `Iso.refl`, `Iso.trans` and `Iso.symm` holds without casts, although
`(Iso.refl X).idxIso s` and `(e.trans f).idxIso s` are `s` and `f.idxIso (e.idxIso s)` only after
unfolding.

## Main definitions

* `SymplecticGeometry.PLCell.Iso.orientationEquiv`: the transport of the orientation module of a
  stratum along an isomorphism of cells.

## Main results

* `SymplecticGeometry.PLCell.Iso.orientationEquivSingularHomology_orientationEquiv`: under the
  identifications with singular homology, in any degree equal to the dimensions of the strata,
  the transport is the map of singular homology induced by the isomorphism of pairs.
* `SymplecticGeometry.PLCell.Iso.orientationEquiv_refl`,
  `SymplecticGeometry.PLCell.Iso.orientationEquiv_trans`,
  `SymplecticGeometry.PLCell.Iso.orientationEquiv_symm`: the transport along the identity is the
  identity, along a composite it is the composite, and along the inverse it is the inverse.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1–8.7.2
-/

public section

noncomputable section

open CategoryTheory

universe u

namespace SymplecticGeometry

namespace PLCell

open TauCeti

variable {X Y Z : PLCell.{u}}

namespace Iso

/-- The **transport of orientation modules** along an isomorphism of cells `e` with
`e.idxIso s = t`: the `ℤ`-linear isomorphism from `X.orientation s` to `Y.orientation t` that,
under the identifications of both with relative singular homology
(`PLCell.orientationEquivSingularHomology`), is the map induced by the isomorphism of pairs
`PLCell.Iso.closedStratumPairIso`, in the common dimension of the two strata. -/
def orientationEquiv (e : X.Iso Y) {s : X.Idx} {t : Y.Idx} (h : e.idxIso s = t) :
    X.orientation s ≃ₗ[ℤ] Y.orientation t :=
  (X.orientationEquivSingularHomology s).trans <|
    (AddEquiv.toIntLinearEquiv
      (TopPair.singularHomologyMapIso _ (e.closedStratumPairIso h) (X.dim s) ≪≫
        (Y.closedStratumPair t).singularHomologyCongrDegreeIso _
          (by rw [← h, dim_idxIso])).toLinearEquiv.toAddEquiv).trans
      (Y.orientationEquivSingularHomology t).symm

/-- `PLCell.Iso.orientationEquiv` unfolded: the composite of the identification with singular
homology for `X`, the map of the isomorphism of pairs and the change of degree, and the inverse
identification for `Y`. -/
theorem orientationEquiv_def (e : X.Iso Y) {s : X.Idx} {t : Y.Idx} (h : e.idxIso s = t) :
    e.orientationEquiv h =
      (X.orientationEquivSingularHomology s).trans
        ((AddEquiv.toIntLinearEquiv
          (TopPair.singularHomologyMapIso _ (e.closedStratumPairIso h) (X.dim s) ≪≫
            (Y.closedStratumPair t).singularHomologyCongrDegreeIso _
              (by rw [← h, dim_idxIso])).toLinearEquiv.toAddEquiv).trans
          (Y.orientationEquivSingularHomology t).symm) :=
  (rfl)

/-- Under the identifications of the orientation modules with relative singular homology, moved
to any degree `n` equal to the dimensions of the strata, the transport of orientation modules
along an isomorphism of cells `e` is the map of singular homology induced by the map of pairs
`PLCell.Iso.closedStratumPairHom` of `e`. -/
theorem orientationEquivSingularHomology_orientationEquiv (e : X.Iso Y) {s : X.Idx} {t : Y.Idx}
    (h : e.idxIso s = t) {n : ℕ} (hs : X.dim s = n) (ht : Y.dim t = n) (z : X.orientation s) :
    Y.orientationEquivSingularHomology t (e.orientationEquiv h z) =
      ((Y.closedStratumPair t).singularHomologyCongrDegreeIso
          (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) ht).inv.hom
        ((TopPair.singularHomologyMap (e.closedStratumPairHom h)
            (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) n).hom
          (((X.closedStratumPair s).singularHomologyCongrDegreeIso
              (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) hs).hom.hom
            (X.orientationEquivSingularHomology s z))) := by
  subst hs
  simp [orientationEquiv_def]

/-- The transport of orientation modules along the identity of a cell is the identity. -/
@[simp]
theorem orientationEquiv_refl (s : X.Idx) (h : (Iso.refl X).idxIso s = s) :
    (Iso.refl X).orientationEquiv h = LinearEquiv.refl ℤ (X.orientation s) := by
  refine LinearEquiv.ext fun z ↦ ?_
  apply (X.orientationEquivSingularHomology s).injective
  rw [orientationEquivSingularHomology_orientationEquiv _ h rfl rfl]
  simp

/-- The transport of orientation modules along a composite of isomorphisms of cells is the
composite of the transports. -/
theorem orientationEquiv_trans (e : X.Iso Y) (f : Y.Iso Z) {s : X.Idx} {t : Y.Idx} {r : Z.Idx}
    (h : e.idxIso s = t) (h' : f.idxIso t = r) (h'' : (e.trans f).idxIso s = r) :
    (e.trans f).orientationEquiv h'' = (e.orientationEquiv h).trans (f.orientationEquiv h') := by
  refine LinearEquiv.ext fun z ↦ ?_
  apply (Z.orientationEquivSingularHomology r).injective
  have ht : Y.dim t = X.dim s := by rw [← h, dim_idxIso]
  have hr : Z.dim r = X.dim s := by rw [← h', dim_idxIso, ht]
  rw [LinearEquiv.trans_apply, orientationEquivSingularHomology_orientationEquiv _ h'' rfl hr,
    orientationEquivSingularHomology_orientationEquiv _ h' ht hr,
    orientationEquivSingularHomology_orientationEquiv _ h rfl ht,
    ← closedStratumPairHom_comp e f h h', TopPair.singularHomologyMap_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply, Iso.inv_hom_id_apply]

/-- Transporting an orientation along `e` and then along `f` is transporting it along the
composite `e.trans f`. This is the form of `orientationEquiv_trans` that `simp` uses. -/
@[simp]
theorem orientationEquiv_trans_apply (e : X.Iso Y) (f : Y.Iso Z) {s : X.Idx} {t : Y.Idx}
    {r : Z.Idx} (h : e.idxIso s = t) (h' : f.idxIso t = r) (z : X.orientation s) :
    f.orientationEquiv h' (e.orientationEquiv h z) =
      (e.trans f).orientationEquiv (by rw [trans_idxIso, OrderIso.trans_apply, h, h']) z := by
  rw [orientationEquiv_trans e f h h', LinearEquiv.trans_apply]

/-- The transport of orientation modules along the inverse of an isomorphism of cells is the
inverse of the transport. -/
theorem orientationEquiv_symm (e : X.Iso Y) {s : X.Idx} {t : Y.Idx} (h : e.idxIso s = t)
    (h' : e.symm.idxIso t = s) :
    e.symm.orientationEquiv h' = (e.orientationEquiv h).symm := by
  have hrefl : ∀ (g : Y.Iso Y), g = Iso.refl Y → ∀ hg : g.idxIso t = t,
      g.orientationEquiv hg = LinearEquiv.refl ℤ (Y.orientation t) := by
    rintro _ rfl hg
    exact orientationEquiv_refl t hg
  refine LinearEquiv.ext fun z ↦ ?_
  apply (e.orientationEquiv h).injective
  rw [LinearEquiv.apply_symm_apply, ← LinearEquiv.trans_apply,
    ← orientationEquiv_trans e.symm e h' h (by rw [trans_idxIso, OrderIso.trans_apply, h', h]),
    hrefl _ (symm_trans_self e), LinearEquiv.refl_apply]

/-- The inverse of the transport along `e` is the transport along `e.symm`. This is the form of
`orientationEquiv_symm` that `simp` uses. -/
@[simp]
theorem symm_orientationEquiv (e : X.Iso Y) {s : X.Idx} {t : Y.Idx} (h : e.idxIso s = t) :
    (e.orientationEquiv h).symm =
      e.symm.orientationEquiv (by rw [symm_idxIso, OrderIso.symm_apply_eq, h]) :=
  (orientationEquiv_symm e h _).symm

end Iso

end PLCell

end SymplecticGeometry

end
