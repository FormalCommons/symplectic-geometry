/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Cross.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.ZeroDim.Chart
public import SymplecticGeometry.Topology.Category.TopCat.Monoidal
import SymplecticGeometry.LinearAlgebra.Orientation.Prod
import SymplecticGeometry.Algebra.Category.ModuleCat.ULiftTensor
import SymplecticGeometry.Algebra.Group.ULift

/-!
# The cross product of local homology classes with the class of a point

This file computes the local cross product `SymplecticGeometry.localHomologyCrossAt` when one of
the two classes is the class of a point in degree zero, Tau Ceti's `localHomologyPointClass`.

* For any spaces, a class `a` of `Hₚ(X, X ∖ {x}; ℤ)` times the class of `y` in
  `H₀(Y, Y ∖ {y}; ℤ)` is the image of `a` under the inclusion `x' ↦ (x', y)`
  (`SymplecticGeometry.localHomologyCrossAt_tmul_localHomologyPointClass`), and the class of `x`
  in `H₀(X, X ∖ {x}; ℤ)` times a class `b` of `H_q(Y, Y ∖ {y}; ℤ)` is the image of `b` under the
  inclusion `y' ↦ (x, y')`
  (`SymplecticGeometry.localHomologyCrossAt_localHomologyPointClass_tmul`). The integral cross
  product is the cross product at points for the product `ULift ℤ ⊗ ULift ℤ ≅ ULift ℤ`
  (`SymplecticGeometry.localHomologyCrossAt_eq_localHomologyMulCrossAt`), which is the
  commutative multiplication of a monoid object with unit `1`
  (`ModuleCat.braiding_uliftTensorSelfIso_hom`,
  `ModuleCat.whiskerLeft_one_ulift_uliftTensorSelfIso_hom`), so both
  are the cases of `SymplecticGeometry.whiskerLeft_localHomologyPointClass_localHomologyMulCrossAt`
  and `SymplecticGeometry.localHomologyPointClass_whiskerRight_localHomologyMulCrossAt` for it.
* For a real normed space `P` with one point, the image of a local orientation `z` of `Q` under
  the inclusion `y ↦ (0, y)` is `z` carried by the continuous linear equivalence `Q ≃ P × Q`
  (`TauCeti.LocalOrientation.coe_map_uniqueProd_symm_complZeroPairIso`, and
  `TauCeti.LocalOrientation.coe_map_prodUnique_symm_complZeroPairIso` for a factor on the right).

In terms of orientations, a space of dimension zero has two orientations, `positiveOrientation`
and its negative, and an orientation `ω` of it selects the local orientation
`Orientation.localOrientationOfZeroDim`: the class of the origin, with the sign of `ω`. The
product orientation with the positive one is the image under the inclusion of the other factor
(`Orientation.prod_positiveOrientation_right`). Hence:

* the local orientation selected by `ω` on `P` times the local orientation of `ω'` is the local
  orientation of `ω'.prod ω`, carried to `P × Q` by the exchange of factors
  (`Orientation.localHomologyCrossAt_localOrientationOfZeroDim_tmul_localOrientation`);
* the local orientation of `ω` times the local orientation selected by `ω'` on `Q` is the local
  orientation of `ω.prod ω'`
  (`Orientation.localHomologyCrossAt_localOrientation_tmul_localOrientationOfZeroDim`);
* when both spaces have dimension zero, the product of the local orientations selected by `ω`
  and `ω'` is the one selected by `ω.prod ω'`, since the cross product of the classes of two
  points is the class of the pair and the product orientation is positive exactly when `ω` and
  `ω'` have the same sign
  (`Orientation.localHomologyCrossAt_localOrientationOfZeroDim_tmul_localOrientationOfZeroDim`).

## Main results

* `SymplecticGeometry.localHomologyCrossAt_tmul_localHomologyPointClass`: the cross product with
  the class of a point on the right.
* `SymplecticGeometry.localHomologyCrossAt_localHomologyPointClass_tmul`: the cross product with
  the class of a point on the left.
* `Orientation.localHomologyCrossAt_localOrientationOfZeroDim_tmul_localOrientation`,
  `Orientation.localHomologyCrossAt_localOrientation_tmul_localOrientationOfZeroDim`: the same
  for the local orientations selected by orientations.
* `Orientation.localHomologyCrossAt_localOrientationOfZeroDim_tmul_localOrientationOfZeroDim`:
  the cross product of two local orientations selected by orientations in dimension zero.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.B (the cross product) and
  Section 3.3 (local orientations).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Set Module TauCeti

namespace SymplecticGeometry

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- **The cross product with the class of a point.** For points `x` of `X` and `y` of `Y` and a
class `a` of `Hₚ(X, X ∖ {x}; ℤ)`, the cross product of `a` with the class of `y` in
`H₀(Y, Y ∖ {y}; ℤ)` is the image of `a` under the inclusion `X → X × Y`, `x' ↦ (x', y)`. -/
theorem localHomologyCrossAt_tmul_localHomologyPointClass (x : X) (y : Y) (p : ℕ)
    (a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set X) p) :
    (localHomologyCrossAt x y p 0 p (add_zero p)).hom
        (a ⊗ₜ localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ({y} : Set Y) y 1) =
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        ((ContinuousMap.id X).prodMk (ContinuousMap.const X y))
        (fun _ h ↦ congrArg Prod.fst (Set.mem_singleton_iff.1 h)) p a := by
  -- The product of `ULift ℤ` is the multiplication of a monoid object, with unit `η`.
  have h := ConcreteCategory.congr_hom (whiskerLeft_localHomologyPointClass_localHomologyMulCrossAt
    (ModuleCat.uliftTensorSelfIso ℤ).hom MonObj.one
    (ModuleCat.whiskerLeft_one_ulift_uliftTensorSelfIso_hom ℤ) x y p) a
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ModuleCat.MonoidalCategory.rightUnitor_inv_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply] at h
  rw [localHomologyCrossAt_eq_localHomologyMulCrossAt]
  -- `η` sends `1` to `ULift.up 1 = 1`.
  simpa using h

/-- **The cross product with the class of a point, on the left.** For points `x` of `X` and `y`
of `Y` and a class `b` of `H_q(Y, Y ∖ {y}; ℤ)`, the cross product of the class of `x` in
`H₀(X, X ∖ {x}; ℤ)` with `b` is the image of `b` under the inclusion `Y → X × Y`,
`y' ↦ (x, y')`. -/
theorem localHomologyCrossAt_localHomologyPointClass_tmul (x : X) (y : Y) (q : ℕ)
    (b : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({y} : Set Y) q) :
    (localHomologyCrossAt x y 0 q q (zero_add q)).hom
        (localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set X) x 1 ⊗ₜ b) =
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        ((ContinuousMap.const Y x).prodMk (ContinuousMap.id Y))
        (fun _ h ↦ congrArg Prod.snd (Set.mem_singleton_iff.1 h)) q b := by
  -- The product of `ULift ℤ` is a commutative multiplication, with unit `η`.
  have h := ConcreteCategory.congr_hom (localHomologyPointClass_whiskerRight_localHomologyMulCrossAt
    (ModuleCat.uliftTensorSelfIso ℤ).hom MonObj.one
    (ModuleCat.braiding_uliftTensorSelfIso_hom ℤ)
    (ModuleCat.whiskerLeft_one_ulift_uliftTensorSelfIso_hom ℤ) x y q) b
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply] at h
  rw [localHomologyCrossAt_eq_localHomologyMulCrossAt]
  -- `η` sends `1` to `ULift.up 1 = 1`.
  simpa using h

end SymplecticGeometry

namespace TauCeti.LocalOrientation

variable {P Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q]
  [NormedSpace ℝ Q]

/-- For a space `P` with one point, a local orientation `z` of `Q` at the origin carried to
`P × Q` by the continuous linear equivalence `y ↦ (0, y)` is the image of `z` under that
inclusion. -/
theorem coe_map_uniqueProd_symm_complZeroPairIso [Unique P] {d : ℕ}
    (z : LocalOrientation Q 0 d) :
    (z.map (ContinuousLinearEquiv.uniqueProd ℝ Q P).symm.complZeroPairIso).val =
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.zeroSectionProd P Q).hom
        (fun _ h ↦ TopCat.injective_zeroSectionProd P Q
          ((Set.mem_singleton_iff.1 h).trans (TopCat.zeroSectionProd_apply 0).symm)) d z.val := by
  rw [coe_map, ContinuousLinearEquiv.singularHomologyMap_complZeroPairIso_hom_eq_localHomologyMap]
  exact ConcreteCategory.congr_hom (localHomologyMap_congr (ModuleCat.of ℤ (ULift.{0} ℤ))
    (ContinuousMap.ext fun y ↦ by simp [Subsingleton.elim (α := P) _ 0]) _ _) _

/-- For a space `Q` with one point, a local orientation `z` of `P` at the origin carried to
`P × Q` by the continuous linear equivalence `x ↦ (x, 0)` is the image of `z` under that
inclusion. -/
theorem coe_map_prodUnique_symm_complZeroPairIso [Unique Q] {d : ℕ}
    (z : LocalOrientation P 0 d) :
    (z.map (ContinuousLinearEquiv.prodUnique ℝ P Q).symm.complZeroPairIso).val =
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        ((ContinuousMap.id P).prodMk (ContinuousMap.const P (0 : Q)))
        (fun _ h ↦ congrArg Prod.fst (Set.mem_singleton_iff.1 h)) d z.val := by
  rw [coe_map, ContinuousLinearEquiv.singularHomologyMap_complZeroPairIso_hom_eq_localHomologyMap]
  exact ConcreteCategory.congr_hom (localHomologyMap_congr (ModuleCat.of ℤ (ULift.{0} ℤ))
    (j₁ := ((ContinuousLinearEquiv.prodUnique ℝ P Q).symm : P →L[ℝ] P × Q).toContinuousMap)
    (j₂ := (ContinuousMap.id P).prodMk (ContinuousMap.const P (0 : Q)))
    (ContinuousMap.ext fun _ ↦ Prod.ext rfl (Subsingleton.elim (α := Q) _ _)) _ _) _

end TauCeti.LocalOrientation

namespace Orientation

open SymplecticGeometry

variable {P Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q]
  [NormedSpace ℝ Q] {m : ℕ}

/-- **The cross product with a zero-dimensional local orientation, on the left.** Let `P` have
dimension zero, with an orientation `ω`, and `Q` dimension `m + 1`, with an orientation `ω'`. The
cross product of the local orientation `ω.localOrientationOfZeroDim hP` with the local orientation
of `ω'` is the local orientation of the product orientation `ω'.prod ω` of `Q × P`, carried to
`P × Q` by the exchange of factors. -/
theorem localHomologyCrossAt_localOrientationOfZeroDim_tmul_localOrientation
    [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q] (hP : finrank ℝ P = 0)
    (hQ : finrank ℝ Q = m + 1) (ω : Orientation ℝ P (Fin 0)) (ω' : Orientation ℝ Q (Fin (m + 1))) :
    (localHomologyCrossAt (0 : P) (0 : Q) 0 (m + 1) (m + 1) (zero_add _)).hom
        ((ω.localOrientationOfZeroDim hP).val ⊗ₜ (ω'.localOrientation hQ).val) =
      (((ω'.prod ω hQ hP).map (Fin (m + 1)) (LinearEquiv.prodComm ℝ Q P)).localOrientation
        (by rw [Module.finrank_prod, hP, hQ, zero_add])).val := by
  have : Subsingleton P := Module.finrank_zero_iff.1 hP
  let := uniqueOfSubsingleton (0 : P)
  have hPQ : finrank ℝ (P × Q) = m + 1 := by rw [Module.finrank_prod, hP, hQ, zero_add]
  let J : Q ≃L[ℝ] P × Q := (ContinuousLinearEquiv.uniqueProd ℝ Q P).symm
  -- The class of the origin times `ω'` is the local orientation of `ω'` carried to `P × Q` by `J`.
  have hJω : (localHomologyCrossAt (0 : P) (0 : Q) 0 (m + 1) (m + 1) (zero_add _)).hom
      (((positiveOrientation : Orientation ℝ P (Fin 0)).localOrientationOfZeroDim hP).val ⊗ₜ
        (ω'.localOrientation hQ).val) =
      ((ω'.map (Fin (m + 1)) J.toLinearEquiv).localOrientation hPQ).val := by
    rw [localOrientationOfZeroDim_positiveOrientation, localOrientationOfZeroDimChart_coe,
      localHomologyCrossAt_localHomologyPointClass_tmul,
      localOrientation_map J ω' hQ hPQ, LocalOrientation.coe_map_uniqueProd_symm_complZeroPairIso]
    exact (ConcreteCategory.congr_hom
      (localHomologyMap_congr _ (TopCat.hom_zeroSectionProd P Q) _ _) _).symm
  -- Linear algebra: `J` is the inclusion `Q → Q × P` followed by the exchange of factors.
  have hlin : (ω'.prod positiveOrientation hQ hP).map (Fin (m + 1)) (LinearEquiv.prodComm ℝ Q P) =
      ω'.map (Fin (m + 1)) J.toLinearEquiv := by
    rw [prod_positiveOrientation_right, ← Orientation.map_trans]
    congr 1
  rcases eq_or_eq_neg_of_isEmpty ω with rfl | rfl
  · rw [hJω, hlin]
  · rw [localOrientationOfZeroDim_neg, LocalOrientation.coe_neg, TensorProduct.neg_tmul, map_neg,
      hJω, prod_neg_right, Orientation.map_neg, localOrientation_neg, LocalOrientation.coe_neg,
      hlin]

/-- **The cross product with a zero-dimensional local orientation, on the right.** Let `P` have
dimension `m + 1`, with an orientation `ω`, and `Q` dimension zero, with an orientation `ω'`. The
cross product of the local orientation of `ω` with the local orientation
`ω'.localOrientationOfZeroDim hQ` is the local orientation of the product orientation
`ω.prod ω'`. -/
theorem localHomologyCrossAt_localOrientation_tmul_localOrientationOfZeroDim
    [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q] (hP : finrank ℝ P = m + 1)
    (hQ : finrank ℝ Q = 0) (ω : Orientation ℝ P (Fin (m + 1))) (ω' : Orientation ℝ Q (Fin 0)) :
    (localHomologyCrossAt (0 : P) (0 : Q) (m + 1) 0 (m + 1) (add_zero _)).hom
        ((ω.localOrientation hP).val ⊗ₜ (ω'.localOrientationOfZeroDim hQ).val) =
      ((ω.prod ω' hP hQ).localOrientation (by rw [Module.finrank_prod, hP, hQ, add_zero])).val := by
  have : Subsingleton Q := Module.finrank_zero_iff.1 hQ
  let := uniqueOfSubsingleton (0 : Q)
  have hPQ : finrank ℝ (P × Q) = m + 1 := by rw [Module.finrank_prod, hP, hQ, add_zero]
  let J : P ≃L[ℝ] P × Q := (ContinuousLinearEquiv.prodUnique ℝ P Q).symm
  -- `ω` times the class of the origin is the local orientation of `ω` carried to `P × Q` by `J`.
  have hJω : (localHomologyCrossAt (0 : P) (0 : Q) (m + 1) 0 (m + 1) (add_zero _)).hom
      ((ω.localOrientation hP).val ⊗ₜ
        ((positiveOrientation : Orientation ℝ Q (Fin 0)).localOrientationOfZeroDim hQ).val) =
      ((ω.map (Fin (m + 1)) J.toLinearEquiv).localOrientation hPQ).val := by
    rw [localOrientationOfZeroDim_positiveOrientation, localOrientationOfZeroDimChart_coe,
      localHomologyCrossAt_tmul_localHomologyPointClass, localOrientation_map J ω hP hPQ]
    exact (LocalOrientation.coe_map_prodUnique_symm_complZeroPairIso _).symm
  -- `J` is `LinearEquiv.prodUnique` inverted, as a continuous linear equivalence.
  have hJ' : J.toLinearEquiv = (LinearEquiv.prodUnique (R := ℝ) (M := P) (M₂ := Q)).symm := rfl
  rcases eq_or_eq_neg_of_isEmpty ω' with rfl | rfl
  · rw [hJω, hJ', prod_positiveOrientation_right]
  · rw [localOrientationOfZeroDim_neg, LocalOrientation.coe_neg, TensorProduct.tmul_neg, map_neg,
      hJω, hJ', prod_neg_right, localOrientation_neg, LocalOrientation.coe_neg,
      prod_positiveOrientation_right]
/-- **The cross product of two zero-dimensional local orientations.** Let `P` and `Q` have
dimension zero, with orientations `ω` and `ω'`. The cross product of the local orientations
selected by `ω` and by `ω'` is the local orientation of `P × Q` selected by the product
orientation `ω.prod ω'`. -/
theorem localHomologyCrossAt_localOrientationOfZeroDim_tmul_localOrientationOfZeroDim
    [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q] (hP : finrank ℝ P = 0)
    (hQ : finrank ℝ Q = 0) (ω : Orientation ℝ P (Fin 0)) (ω' : Orientation ℝ Q (Fin 0)) :
    (localHomologyCrossAt (0 : P) (0 : Q) 0 0 0 rfl).hom
        ((ω.localOrientationOfZeroDim hP).val ⊗ₜ (ω'.localOrientationOfZeroDim hQ).val) =
      ((ω.prod ω' hP hQ).localOrientationOfZeroDim
        (by rw [Module.finrank_prod, hP, hQ])).val := by
  have hpt : (localHomologyCrossAt (0 : P) (0 : Q) 0 0 0 rfl).hom
      (localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) {(0 : P)} 0 1 ⊗ₜ
        localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) {(0 : Q)} 0 1) =
      localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) {(0 : P × Q)} 0 1 :=
    (localHomologyCrossAt_tmul_localHomologyPointClass _ _ 0 _).trans
      (localHomologyPointClass_map_apply _ _ _ _ _)
  -- The product orientation is indexed by `Fin (0 + 0)`, which instance search does not reduce.
  have : IsEmpty (Fin (0 + 0)) := inferInstanceAs (IsEmpty (Fin 0))
  rw [coe_localOrientationOfZeroDim, coe_localOrientationOfZeroDim, coe_localOrientationOfZeroDim,
    prod_eq_positiveOrientation_iff (m := 0) (n := 0)]
  by_cases hω : ω = positiveOrientation <;> by_cases hω' : ω' = positiveOrientation <;>
    simp only [hω, hω', iff_self, iff_true, iff_false,
      not_true_eq_false, ite_true, ite_false, TensorProduct.neg_tmul, TensorProduct.tmul_neg,
      map_neg, neg_neg, hpt]

end Orientation
