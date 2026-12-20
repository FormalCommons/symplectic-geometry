/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.DiskBoundarySphere
import Mathlib.Analysis.Normed.Module.Ball.Action
import SymplecticGeometry.Algebra.Group.ULift
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.AlgebraicTopology.Singular.IntervalGenerator

/-!
# The orientation of the two-point boundary sphere of the interval

For `m = 0`, the boundary sphere `S = sphere (0 : EuclideanSpace ℝ (Fin 1)) 1` of the closed unit
interval has the two points `w` with `w 0 = 1` and `w 0 = -1`. This file computes the fundamental
class `TauCeti.diskBoundarySphereClass 0` and the orientation
`TauCeti.diskBoundarySphereOrientation 0` explicitly.

The class is the boundary of the disc generator `TauCeti.diskFundamentalClass 1`, which is, by its
definition, Tau Ceti's standard generator of the reduced homology of `S⁰`. Tau Ceti computes that
generator as `[-e₀] - [e₀]` (`TauCeti.reducedSingularHomologyTopCatSphereIso_zero_inv_ι`), so
`TauCeti.diskBoundarySphereClass 0` is the class of the point with coordinate `-1` minus the class
of the point with coordinate `1` (`TauCeti.diskBoundarySphereClass_zero`). In the local homology
at `w`, the class of the other point vanishes, so the local orientation at `w` is
`-sign (w 0)` times the class of the point `w`
(`TauCeti.coe_diskBoundarySphereOrientation_zero_apply`): the sign `s 0` is `-1`. As an
orientation, `TauCeti.diskBoundarySphereOrientation 0` is therefore Tau Ceti's zero-dimensional
orientation `TauCeti.HomologicalOrientation.ofUnits` of these signs
(`TauCeti.diskBoundarySphereOrientation_zero_eq_ofUnits`), so that the fundamental-class API of
`ZeroDim/FundamentalClass.lean` applies to it.

The proof adapts Tau Ceti's computation for the coordinate sphere `S⁰` in
`TauCeti/AlgebraicTopology/Singular/CoordinateSphere.lean` to this sphere, with the same steps: the
global step follows `TauCeti.reducedSingularHomologyι_coordinateSphereZeroClass`, and the local
step follows `TauCeti.singularHomologyToLocalHomology_spherePlus_coordinateSphereZeroClass` and
`TauCeti.singularHomologyToLocalHomology_sphereMinus_coordinateSphereZeroClass`.

This is the boundary of the singular `1`-simplex running from `1` to `-1`, which is the sign
that Tau Ceti records for the interval (`TauCeti.singularHomologyCubeBoundaryPairIso_one_inv`).

## Main results

* `TauCeti.diskBoundarySphereClass_zero`: `TauCeti.diskBoundarySphereClass 0` is `[-1] - [1]`
  in `H₀(S; ℤ)`.
* `TauCeti.coe_diskBoundarySphereOrientation_zero_apply`: the local orientation of
  `TauCeti.diskBoundarySphereOrientation 0` at `w` is `-sign (w 0)` times the class of `w`.
* `TauCeti.diskBoundarySphereOrientation_zero_eq_ofUnits`: the orientation
  `TauCeti.diskBoundarySphereOrientation 0` is `TauCeti.HomologicalOrientation.ofUnits` of the
  sign `-1` at `w 0 = 1` and `1` at `w 0 = -1`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.1 (the boundary of a
  `1`-simplex) and Section 3.3 (local orientations).
-/

public section

noncomputable section

open CategoryTheory Metric AlgebraicTopology

namespace TauCeti

/-- **The fundamental class of the boundary sphere of the interval.** For `m = 0`, the class
`TauCeti.diskBoundarySphereClass 0` of `S = sphere (0 : EuclideanSpace ℝ (Fin 1)) 1` is the class
of the point `w₋` with `w₋ 0 = -1` minus the class of the point `w₊` with `w₊ 0 = 1`, in
`H₀(S; ℤ)`. -/
theorem diskBoundarySphereClass_zero (wplus wminus : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)
    (hplus : (wplus : EuclideanSpace ℝ (Fin 1)) 0 = 1)
    (hminus : (wminus : EuclideanSpace ℝ (Fin 1)) 0 = -1) :
    diskBoundarySphereClass 0 =
      singularHomology₀Section (ModuleCat.of ℤ (ULift.{0} ℤ))
          (X := TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)) wminus (ULift.up 1) -
        singularHomology₀Section (ModuleCat.of ℤ (ULift.{0} ℤ))
          (X := TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)) wplus (ULift.up 1) := by
  -- Carried to `S`, the poles are the points with coordinates `1` and `-1`.
  have hp : (Homeomorph.ulift.{0, 0} (X := sphere (0 : EuclideanSpace ℝ (Fin 1)) 1))
      spherePlus = wplus :=
    congrArg ULift.down (diskBoundary_one_ext.{0} (q := ULift.up wplus)
      (spherePlus_down_apply_zero.{0}.trans hplus.symm))
  have hm : (Homeomorph.ulift.{0, 0} (X := sphere (0 : EuclideanSpace ℝ (Fin 1)) 1))
      sphereMinus = wminus :=
    congrArg ULift.down (diskBoundary_one_ext.{0} (q := ULift.up wminus)
      (sphereMinus_down_apply_zero.{0}.trans hminus.symm))
  -- The boundary of the disc generator is the standard generator of reduced `H₀(S⁰)`, which is
  -- `[-e₀] - [e₀]`; the homeomorphism `ULift S ≃ₜ S` carries the poles to `w₋` and `w₊`.
  have key : ((singularHomologyDiskBoundaryPairIso (ModuleCat.of ℤ (ULift.{0} ℤ)) 1).inv ≫
        (diskBoundaryPair.{0} 1).singularHomologyδ (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 0) ≫
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom (Homeomorph.ulift.{0, 0}
          (X := sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)).toContinuousMap) =
      singularHomology₀Section (ModuleCat.of ℤ (ULift.{0} ℤ))
          (X := TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)) wminus -
        singularHomology₀Section (ModuleCat.of ℤ (ULift.{0} ℤ))
          (X := TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)) wplus := by
    -- `erw` and the closing `rfl` are needed as in Tau Ceti's
    -- `TauCeti.reducedSingularHomologyTopCatSphereIso_zero_inv_ι`: `TopCat.sphere 0`, the poles'
    -- space `TopCat.diskBoundary 1` and `ULift S`, the source of the homeomorphism, are the same
    -- space only up to unfolding.
    erw [singularHomologyDiskBoundaryPairIso_inv_comp_singularHomologyδ,
      reducedSingularHomologyTopCatSphereIso_zero_inv_ι, Preadditive.sub_comp,
      singularHomology₀Section_naturality, singularHomology₀Section_naturality]
    rw [← hp, ← hm]
    rfl
  rw [diskBoundarySphereClass_def, diskFundamentalClass_def]
  exact ConcreteCategory.congr_hom key (ULift.up 1)

/-- **The orientation of the boundary sphere of the interval.** For `m = 0`, the local orientation
of `TauCeti.diskBoundarySphereOrientation 0` at a point `w` of
`S = sphere (0 : EuclideanSpace ℝ (Fin 1)) 1` is `-sign (w 0)` times the class of the point `w`
in `H₀(S, S ∖ {w}; ℤ)`: the class of `w` at `w = -1` and its negative at `w = 1`. -/
theorem coe_diskBoundarySphereOrientation_zero_apply
    (w : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    (diskBoundarySphereOrientation 0 w).val =
      (-(SignType.sign ((w : EuclideanSpace ℝ (Fin 1)) 0) : ℤ)) •
        localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) {w} w (ULift.up 1) := by
  -- For any two points with coordinates `1` and `-1`, the local orientation at `w` is the
  -- difference of their point classes.
  have key (wplus wminus : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)
      (hplus : (wplus : EuclideanSpace ℝ (Fin 1)) 0 = 1)
      (hminus : (wminus : EuclideanSpace ℝ (Fin 1)) 0 = -1) :
      (diskBoundarySphereOrientation 0 w).val =
        localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) {w} wminus (ULift.up 1) -
          localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) {w} wplus (ULift.up 1) := by
    rw [coe_diskBoundarySphereOrientation_apply, diskBoundarySphereClass_zero wplus wminus hplus
      hminus]
    -- As in `TauCeti.HomologicalOrientation.fundamentalClass_ofUnits`, the source of
    -- `singularHomologyToLocalHomology` is the target of `singularHomology₀Section` only up to
    -- unfolding `singularHomologyFunctor`, which `refine` sees through and `rw [map_sub]` does
    -- not.
    refine (map_sub (singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) w 0) _
      _).trans ?_
    rw [singularHomologyToLocalHomology_singularHomology₀Section,
      singularHomologyToLocalHomology_singularHomology₀Section]
  -- The two points of `S` are `w` and `-w`, whose coordinates are `±1` and of opposite signs, and
  -- the point class of `-w` vanishes in the local homology at `w`.
  have hneg : -w ∉ ({w} : Set (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)) :=
    Set.mem_singleton_iff.not.2 (ne_neg_of_mem_sphere ℝ one_ne_zero w).symm
  have hnegw : ((-w : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) : EuclideanSpace ℝ (Fin 1)) 0 =
      -(w : EuclideanSpace ℝ (Fin 1)) 0 := by
    rw [coe_neg_sphere, PiLp.neg_apply]
  obtain hw | hw :
      (w : EuclideanSpace ℝ (Fin 1)) 0 = -1 ∨ (w : EuclideanSpace ℝ (Fin 1)) 0 = 1 := by
    simpa only [PiLp.zero_apply, zero_sub, zero_add] using
      (EuclideanSpace.mem_sphere_fin_one zero_le_one).1 w.property
  · rw [key (-w) w (by rw [hnegw, hw, neg_neg]) hw,
      localHomologyPointClass_eq_zero_of_notMem _ hneg, hw]
    simp
  · rw [key w (-w) hw (by rw [hnegw, hw]), localHomologyPointClass_eq_zero_of_notMem _ hneg, hw]
    simp

/-- **The orientation of the boundary sphere of the interval, by signs.** For `m = 0`,
`TauCeti.diskBoundarySphereOrientation 0` is the zero-dimensional orientation
`TauCeti.HomologicalOrientation.ofUnits` with the sign `-1` at the point `w` with `w 0 = 1` and the
sign `1` at the point with `w 0 = -1`. -/
theorem diskBoundarySphereOrientation_zero_eq_ofUnits :
    diskBoundarySphereOrientation 0 = HomologicalOrientation.ofUnits finrank_euclideanSpace_fin
      fun w : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦
        if (w : EuclideanSpace ℝ (Fin 1)) 0 = 1 then -1 else 1 := by
  refine HomologicalOrientation.ext fun w ↦ Subtype.ext ?_
  -- The pointwise lemma evaluates the point class at `ULift.up 1`, and `coe_ofUnits_apply` at the
  -- unit `1` of `ULift ℤ`.
  rw [coe_diskBoundarySphereOrientation_zero_apply, HomologicalOrientation.coe_ofUnits_apply,
    ULift.up_one]
  -- The coordinate of `w` is `1` or `-1`.
  obtain hw | hw :
      (w : EuclideanSpace ℝ (Fin 1)) 0 = -1 ∨ (w : EuclideanSpace ℝ (Fin 1)) 0 = 1 := by
    simpa only [PiLp.zero_apply, zero_sub, zero_add] using
      (EuclideanSpace.mem_sphere_fin_one zero_le_one).1 w.property
  · rw [hw]
    norm_num
  · rw [hw]
    simp

end TauCeti

end
