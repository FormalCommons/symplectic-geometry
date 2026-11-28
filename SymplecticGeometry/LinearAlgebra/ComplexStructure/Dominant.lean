/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Normed.Operator.ComplexLinearPart
public import SymplecticGeometry.Analysis.Normed.Operator.Perturbation
public import TauCeti.Geometry.Symplectic.Orientation
import TauCeti.Geometry.Symplectic.AlmostComplex.Topology

/-!
# Maps with dominant complex-linear part

Let `J`, `J'` be almost complex structures on finite-dimensional real normed spaces `V`, `W`, let
`A : V ≃L[ℝ] W` be complex-linear, and let `B : V →L[ℝ] W` satisfy `‖B‖ * ‖A⁻¹‖ < 1`. Then
`A + B` is an isomorphism (`ContinuousLinearEquiv.addOfNormLt`) that carries the complex
orientation of `J` to that of `J'`. No hypothesis on `B` beyond its norm is needed; in the
applications `B` is the antilinear part.

When `V` and `W` have the same dimension, this applies to any `F : V →L[ℝ] W` whose complex-linear
part `A` (`TauCeti.complexLinearPartContinuousLinearMap`) has a right inverse `g` with
`‖B‖ * ‖g‖ < 1`, `B` being its complex-antilinear part
(`TauCeti.complexAntilinearPartContinuousLinearMap`): `A` is then invertible with inverse `g`,
since a surjective linear map between spaces of the same finite dimension is injective, and
`F = A + B`.

## Main results

* `TauCeti.AlmostComplexStructure.orientation_map_add_of_norm_lt`: if `A` is complex-linear, then
  `A + B` carries the complex orientation of `J` to that of `J'`.
* `TauCeti.AlmostComplexStructure.exists_orientation_map_eq_of_comp_eq_id`: if `V` and `W` have
  the same dimension and the complex-linear part of `F` has a right inverse `g` with
  `‖B‖ * ‖g‖ < 1`, `B` being the complex-antilinear part, then `F` is an isomorphism carrying the
  complex orientation of `J` to that of `J'`.

The proof combines `Orientation.map_addOfNormLt`, from
`SymplecticGeometry.Analysis.Normed.Operator.Perturbation`, with Tau Ceti's
`TauCeti.AlmostComplexStructure.map_orientation`.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §7.4.
* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999].
-/

public section

noncomputable section

open Module

namespace TauCeti.AlmostComplexStructure

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {k : ℕ}

/-- **Maps with dominant complex-linear part preserve the complex orientation.** Let `J`, `J'` be
almost complex structures on `V`, `W`, let `A : V ≃L[ℝ] W` be complex-linear, and let
`B : V →L[ℝ] W` satisfy `‖B‖ * ‖A⁻¹‖ < 1`. Then the isomorphism `A + B`
(`ContinuousLinearEquiv.addOfNormLt`) carries the complex orientation of `J` to that of `J'`. -/
theorem orientation_map_add_of_norm_lt {J : AlmostComplexStructure V}
    {J' : AlmostComplexStructure W} {A : V ≃L[ℝ] W}
    (hA : IsComplexLinear J.toLinearMap J'.toLinearMap (A : V →ₗ[ℝ] W)) {B : V →L[ℝ] W}
    (h : ‖B‖ * ‖(A.symm : W →L[ℝ] V)‖ < 1) (hk : finrank ℝ V = k) (hk' : finrank ℝ W = k) :
    Orientation.map (Fin k) (A.addOfNormLt B h).toLinearEquiv (J.orientation hk) =
      J'.orientation hk' := by
  rw [Orientation.map_addOfNormLt _ ((Fintype.card_fin k).trans hk.symm),
    map_orientation ((isComplexLinearMap_iff_isComplexLinear _ _ _).2 hA) hk]

/-- **Maps with dominant complex-linear part are orientation-preserving isomorphisms.** Let `J`,
`J'` be almost complex structures on spaces `V`, `W` of the same dimension `k`, and let
`F : V →L[ℝ] W` have complex-linear part `A` and complex-antilinear part `B` for `J` and `J'`.
If `g : W →L[ℝ] V` is a right inverse of `A` with `‖B‖ * ‖g‖ < 1`, then `F` is an isomorphism
`e : V ≃L[ℝ] W` that carries the complex orientation of `J` to that of `J'`. -/
theorem exists_orientation_map_eq_of_comp_eq_id {J : AlmostComplexStructure V}
    {J' : AlmostComplexStructure W} {F : V →L[ℝ] W} {g : W →L[ℝ] V}
    (hg : complexLinearPartContinuousLinearMap (LinearMap.toContinuousLinearMap J.toLinearMap)
      (LinearMap.toContinuousLinearMap J'.toLinearMap) F ∘L g = .id ℝ W)
    (h : ‖complexAntilinearPartContinuousLinearMap (LinearMap.toContinuousLinearMap J.toLinearMap)
      (LinearMap.toContinuousLinearMap J'.toLinearMap) F‖ * ‖g‖ < 1)
    (hk : finrank ℝ V = k) (hk' : finrank ℝ W = k) :
    ∃ e : V ≃L[ℝ] W, (e : V →L[ℝ] W) = F ∧
      Orientation.map (Fin k) e.toLinearEquiv (J.orientation hk) = J'.orientation hk' := by
  set A := complexLinearPartContinuousLinearMap (LinearMap.toContinuousLinearMap J.toLinearMap)
    (LinearMap.toContinuousLinearMap J'.toLinearMap) F with hA_def
  have hA : Function.Injective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hk.trans hk'.symm)
      (f := (A : V →ₗ[ℝ] W))).2 fun w ↦ ⟨g w, by simpa using congr($hg w)⟩
  obtain ⟨eA, heA, heA'⟩ : ∃ eA : V ≃L[ℝ] W, (eA : V →L[ℝ] W) = A ∧ (eA.symm : W →L[ℝ] V) = g :=
    ⟨.ofContinuousLinearMap A g hg (by ext v; exact hA (by simpa using congr($hg (A v)))),
      ContinuousLinearEquiv.toContinuousLinearMap_ofContinuousLinearMap _ _ _ _,
      by rw [ContinuousLinearEquiv.symm_ofContinuousLinearMap,
        ContinuousLinearEquiv.toContinuousLinearMap_ofContinuousLinearMap]⟩
  rw [← heA'] at h
  refine ⟨eA.addOfNormLt _ h, ?_, orientation_map_add_of_norm_lt ?_ h hk hk'⟩
  · rw [ContinuousLinearEquiv.coe_addOfNormLt, heA,
      complexLinearPartContinuousLinearMap_add_complexAntilinearPartContinuousLinearMap_apply]
  · have hA' := isComplexLinear_complexLinearPartContinuousLinearMap
      J.toContinuousLinearMap_mul_self J'.toContinuousLinearMap_mul_self F
    rwa [LinearMap.coe_toContinuousLinearMap, LinearMap.coe_toContinuousLinearMap, ← hA_def, ← heA,
      ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap] at hA'

end TauCeti.AlmostComplexStructure
