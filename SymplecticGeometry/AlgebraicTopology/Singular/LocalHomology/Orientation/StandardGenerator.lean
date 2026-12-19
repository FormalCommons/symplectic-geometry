/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Cube
public import TauCeti.Topology.Category.TopPair.ContinuousLinearEquiv
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Euclidean
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth

/-!
# The standard local orientation of `ℝᵐ` at `0` and Tau Ceti's standard generator

The standard homological orientation `TauCeti.HomologicalOrientation.euclideanSpace m` of
`ℝᵐ = EuclideanSpace ℝ (Fin m)` has at `0` a local orientation, a generator of
`Hₘ(ℝᵐ, ℝᵐ ∖ {0}; ℤ)`. Tau Ceti states its computations of local homology at `0` instead on
`EuclideanSpace ℝ (ULift (Fin m))`, through the identification
`TauCeti.stdULiftLocalHomologyIso` selected by the standard orientation
`TauCeti.stdULiftOrientation` in the identity chart. This file compares the two, within one
universe, and finds no sign:

* for `m = n + 1`, the local orientation at `0` is the image of Tau Ceti's generator
  `(TauCeti.stdULiftLocalHomologyIso _ n).inv 1` under the map of pairs induced by the linear
  isometry `EuclideanSpace ℝ (ULift (Fin (n + 1))) ≃ EuclideanSpace ℝ (Fin (n + 1))` that relabels
  the coordinates by `Equiv.ulift`
  (`TauCeti.HomologicalOrientation.coe_euclideanSpace_succ_apply_zero`);
* for `m = 0`, the local orientation at `0` is the class of the point `0` of `ℝ⁰`
  (`TauCeti.HomologicalOrientation.coe_euclideanSpace_zero_apply_zero`), the form in which
  `TauCeti.MorseOrientation.BandCellChoice.normalSliceMap_bandCellClass_self_zero` gives the disc
  generator.

In positive dimension both orientations come from the standard basis in the order of
`Fin (n + 1)`, and the relabelling carries one basis to the other. The proof reads the local
orientation of `ℝⁿ⁺¹` in its identity chart
(`TauCeti.Manifold.Orientation.toHomologicalOrientation_model_apply`), as the local orientation
`Orientation.localOrientation` of the orientation of the standard basis, and moves it along the
relabelling by Tau Ceti's naturality `Orientation.localOrientation_map`.

## Main results

* `TauCeti.HomologicalOrientation.coe_euclideanSpace_succ_apply_zero`: in dimension `n + 1`, the
  local orientation at `0` is Tau Ceti's standard generator, relabelled, with sign `+1`.
* `TauCeti.HomologicalOrientation.coe_euclideanSpace_zero_apply_zero`: in dimension zero, it is the
  class of the point `0`, with sign `+1`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.2 and Section 3.3
  (local orientations).
-/

public section

noncomputable section

open CategoryTheory Module

namespace TauCeti.HomologicalOrientation

/-- **The standard local orientation of `ℝⁿ⁺¹` at `0` is Tau Ceti's standard generator.** The
local orientation at `0` of the standard homological orientation of `EuclideanSpace ℝ (Fin (n + 1))`
is the image of the generator `(TauCeti.stdULiftLocalHomologyIso _ n).inv 1` of
`Hₙ₊₁(ℝⁿ⁺¹, ℝⁿ⁺¹ ∖ {0}; ℤ)`, for `ℝⁿ⁺¹ = EuclideanSpace ℝ (ULift (Fin (n + 1)))`, under the map of
pairs induced by the linear isometry that relabels the coordinates by `Equiv.ulift`. The sign is
`+1`. -/
theorem coe_euclideanSpace_succ_apply_zero (n : ℕ) :
    (euclideanSpace (n + 1) 0 : localHomology (A := ModuleCat.{0} ℤ)
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ({0} : Set (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1)) =
      TopPair.singularHomologyMap
        (ContinuousLinearEquiv.complZeroPairIso (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
          (Equiv.ulift : ULift.{0} (Fin (n + 1)) ≃ Fin (n + 1))).toContinuousLinearEquiv).hom
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (n + 1)
        ((stdULiftLocalHomologyIso.{0} (ModuleCat.of ℤ (ULift.{0} ℤ)) n).inv 1) := by
  set e := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (Equiv.ulift : ULift.{0} (Fin (n + 1)) ≃ Fin (n + 1))).toContinuousLinearEquiv
  have hF := finrank_euclideanSpace_ulift_fin.{0} (n + 1)
  -- The relabelling carries the standard basis of `EuclideanSpace ℝ (ULift (Fin (n + 1)))`,
  -- indexed by `Fin (n + 1)`, to the standard basis of `EuclideanSpace ℝ (Fin (n + 1))`.
  have hω : (stdULiftOrientation.{0} n).map (Fin (n + 1)) e.toLinearEquiv =
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation := by
    rw [← Basis.orientation_map]
    refine congrArg Basis.orientation (Basis.eq_of_apply_eq fun i ↦ ?_)
    simp [e]
  rw [euclideanSpace_succ, Manifold.Orientation.euclideanSpace_eq_model,
    Manifold.Orientation.toHomologicalOrientation_model_apply,
    ← Orientation.localOrientation_eq_localOrientationOfOrientedChart_refl, ← hω,
    Orientation.localOrientation_map e _ hF, LocalOrientation.coe_map,
    Orientation.localOrientation_eq_localOrientationOfOrientedChart_refl,
    OpenPartialHomeomorph.coe_localOrientationOfOrientedChart]

/-- **The standard local orientation of `ℝ⁰` at `0` is the class of the point.** The local
orientation at `0` of the standard homological orientation of `EuclideanSpace ℝ (Fin 0)` is the
image in `H₀(ℝ⁰, ℝ⁰ ∖ {0}; ℤ)` of the class of the point `0` in `H₀(ℝ⁰; ℤ)`, with sign `+1`. -/
theorem coe_euclideanSpace_zero_apply_zero :
    (euclideanSpace 0 0 : localHomology (A := ModuleCat.{0} ℤ)
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ({0} : Set (EuclideanSpace ℝ (Fin 0))) 0) =
      (singularHomology₀Section (ModuleCat.of ℤ (ULift.{0} ℤ))
          (0 : TopCat.of (EuclideanSpace ℝ (Fin 0))) ≫
        (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (EuclideanSpace ℝ (Fin 0))))).singularHomologyπ
          (ModuleCat.of ℤ (ULift.{0} ℤ)) 0) (ULift.up 1) := by
  rw [euclideanSpace_zero_eq_ofUnits, coe_ofUnits_apply, Pi.one_apply, Units.val_one, one_smul,
    localHomologyPointClass_def]
  exact congrArg _ (ULift.down_injective ULift.one_down)

end TauCeti.HomologicalOrientation

end
