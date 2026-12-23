/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Torsor

/-!
# Concatenation of classes of cylinders and the action of the torus classes

The torus classes of the class of a loop `x` act on the classes of cylinders from `x`
(`SymplecticGeometry/AlgebraicTopology/Singular/CylinderClass/Torsor.lean`). This file shows how
that action meets the concatenation `SymplecticGeometry.CylinderClass.trans` of classes:

* `SymplecticGeometry.CylinderClass.trans_symm_rev`: reversing a concatenation concatenates the
  reversed classes in the other order.
* `SymplecticGeometry.CylinderClass.coe_trans_vsub_trans`: putting one class `δ` from `x'` to `x`
  before two classes from `x` to `y` keeps their difference, as a homology class.
* `SymplecticGeometry.CylinderClass.trans_vadd`: so the translation by a torus class commutes with
  putting `δ` in front, the torus class being read for `x'` in place of `x`.
* `SymplecticGeometry.CylinderClass.vadd_trans`: the translation commutes with putting a class
  after.

These are the steps by which a change of the reference loop of a free homotopy class of loops
commutes with the action of its torus classes on cappings.
-/

public section

namespace SymplecticGeometry.CylinderClass

variable {X : Type} [TopologicalSpace X] {x x' y z : C(AddCircle (1 : ℝ), X)}

/-- **Reversing a concatenation** of classes of cylinders concatenates the reversed classes in the
other order. -/
theorem trans_symm_rev (β : CylinderClass x y) (β' : CylinderClass y z) :
    (β.trans β').symm = β'.symm.trans β.symm := by
  induction β using ind with | h w =>
  induction β' using ind with | h w' =>
  rw [← mk_trans, ← mk_symm, ← mk_symm, ← mk_symm, ← mk_trans,
    ContinuousMap.Homotopy.symm_trans]

/-- **Concatenating in front keeps differences**: for a class `δ` of cylinders from `x'` to `x`
and classes `β β'` from `x` to `y`, the difference of `δ.trans β` and `δ.trans β'`, a torus class
of `x'`, is the homology class `β -ᵥ β'`. -/
@[simp]
theorem coe_trans_vsub_trans (δ : CylinderClass x' x) (β β' : CylinderClass x y) :
    (↑(δ.trans β -ᵥ δ.trans β' : torusClasses (ZerothHomotopy.mk x')) :
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) =
      ↑(β -ᵥ β' : torusClasses (ZerothHomotopy.mk x)) := by
  induction δ using ind with | h v =>
  induction β using ind with | h w =>
  induction β' using ind with | h w' =>
  rw [← mk_trans, ← mk_trans, coe_mk_vsub_mk, coe_mk_vsub_mk,
    ContinuousMap.Homotopy.cylinderHomologyClass_trans_trans,
    ContinuousMap.Homotopy.cylinderHomologyClass_self, zero_add]

/-- **Translation commutes with concatenating in front.** For a class `δ` of cylinders from `x'`
to `x`, a class `β` from `x` to `y`, and torus classes `h` of `x` and `h'` of `x'` that are the
same homology class, `δ.trans (h +ᵥ β) = h' +ᵥ δ.trans β`. -/
theorem trans_vadd (δ : CylinderClass x' x) {h : torusClasses (ZerothHomotopy.mk x)}
    {h' : torusClasses (ZerothHomotopy.mk x')}
    (hh : (h : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) = h') (β : CylinderClass x y) :
    δ.trans (h +ᵥ β) = h' +ᵥ δ.trans β := by
  rw [eq_vadd_iff_vsub_eq, Subtype.ext_iff, coe_trans_vsub_trans, vadd_vsub, hh]

/-- **Translation commutes with concatenating after**: for a torus class `h` of `x`, a class `β`
of cylinders from `x` to `y` and a class `γ` from `y` to `z`,
`(h +ᵥ β).trans γ = h +ᵥ β.trans γ`. -/
theorem vadd_trans (h : torusClasses (ZerothHomotopy.mk x)) (β : CylinderClass x y)
    (γ : CylinderClass y z) : (h +ᵥ β).trans γ = h +ᵥ β.trans γ := by
  rw [vadd_def, vadd_def, trans_assoc]

end SymplecticGeometry.CylinderClass

end
