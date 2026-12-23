/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Basic

/-!
# The torus classes act on classes of cylinders

For loops `x y : C(AddCircle 1, X)`, the class of two cylinders from `x` to `y` is a torus class of
the class of `x` (`SymplecticGeometry.cylinderHomologyClass_mem_torusClasses`, in
`SymplecticGeometry/AlgebraicTopology/Singular/CylinderClass/Basic.lean`). This file makes the
classes of cylinders from `x` to `y` a torsor under those torus classes.

* The difference `β -ᵥ β'` of two classes of cylinders is the class of
  `w.cylinderChain - w'.cylinderChain` for representatives `w`, `w'`
  (`SymplecticGeometry.CylinderClass.coe_mk_vsub_mk`).
* The translate `h +ᵥ β` by a torus class `h` puts a self-cylinder of `x` of class `h` in front
  of `β` (`SymplecticGeometry.CylinderClass.vadd_eq_mk_trans`), and its difference to `β` is `h`
  (`SymplecticGeometry.CylinderClass.vadd_vsub`).
* These give an `AddAction`, and an `AddTorsor` as soon as there is a class from `x` to `y`.
  For `y = x`, the difference with `CylinderClass.refl x` is a bijection
  `SymplecticGeometry.CylinderClass.equivTorusClasses` from the classes of self-cylinders of `x`
  onto the torus classes.

Differences are oriented with the homotopy parameter first, as in
`ContinuousMap.Homotopy.cylinderHomologyClass_eq_singularHomologyMap`.

## References

* [V. L. Ginzburg, B. Z. Gürel, *Non-contractible periodic orbits in Hamiltonian dynamics on
  closed symplectic manifolds*][GinzburgGurel2016], §2.1
-/

public section

noncomputable section

open CategoryTheory TauCeti

variable {X : Type} [TopologicalSpace X] {x y : C(AddCircle (1 : ℝ), X)}

namespace SymplecticGeometry

namespace CylinderClass

/-- The difference `β -ᵥ β'` of two classes of cylinders from `x` to `y`: the torus class of the
class of `x` that is the class of `w.cylinderChain - w'.cylinderChain` for cylinders `w` of `β`
and `w'` of `β'` (`CylinderClass.coe_mk_vsub_mk`). The torus carrying it is oriented as in
`ContinuousMap.Homotopy.cylinderHomologyClass_eq_singularHomologyMap`, with the homotopy parameter
as first coordinate. -/
instance : VSub (torusClasses (ZerothHomotopy.mk x)) (CylinderClass x y) where
  vsub := lift (fun w ↦ lift
      (fun w' ↦ ⟨w.cylinderHomologyClass w', cylinderHomologyClass_mem_torusClasses w w'⟩)
      fun w₁ w₂ h ↦ Subtype.ext (by
        rw [← ContinuousMap.Homotopy.cylinderHomologyClass_add_cylinderHomologyClass w w₁ w₂, h,
          add_zero] : w.cylinderHomologyClass w₁ = w.cylinderHomologyClass w₂))
    fun w₁ w₂ h ↦ funext fun β ↦ by
      induction β using ind with | h w =>
      rw [lift_mk, lift_mk]
      exact Subtype.ext (by
        rw [← ContinuousMap.Homotopy.cylinderHomologyClass_add_cylinderHomologyClass w₁ w₂ w, h,
          zero_add] : w₁.cylinderHomologyClass w = w₂.cylinderHomologyClass w)

/-- The difference of the classes of two cylinders `w w'` is the torus class
`w.cylinderHomologyClass w'`. -/
theorem mk_vsub_mk (w w' : ContinuousMap.Homotopy x y) :
    (mk w -ᵥ mk w' : torusClasses (ZerothHomotopy.mk x)) =
      ⟨w.cylinderHomologyClass w', cylinderHomologyClass_mem_torusClasses w w'⟩ :=
  (congrFun (lift_mk _ _ w) (mk w')).trans (lift_mk _ _ w')

/-- **The difference of the classes of two cylinders `w w'`** is the class of
`w.cylinderChain - w'.cylinderChain`. -/
@[simp]
theorem coe_mk_vsub_mk (w w' : ContinuousMap.Homotopy x y) :
    ↑(mk w -ᵥ mk w' : torusClasses (ZerothHomotopy.mk x)) = w.cylinderHomologyClass w' := by
  rw [mk_vsub_mk]

/-- **The differences of classes of cylinders add up along the middle one.** -/
@[simp]
theorem vsub_add_vsub_cancel (β β' β'' : CylinderClass x y) :
    (β -ᵥ β' : torusClasses (ZerothHomotopy.mk x)) + (β' -ᵥ β'') = β -ᵥ β'' := by
  induction β using ind with | h w =>
  induction β' using ind with | h w' =>
  induction β'' using ind with | h w'' =>
  refine Subtype.ext ?_
  rw [AddSubgroup.coe_add, coe_mk_vsub_mk, coe_mk_vsub_mk, coe_mk_vsub_mk,
    ContinuousMap.Homotopy.cylinderHomologyClass_add_cylinderHomologyClass]

/-- The difference of a class of cylinders with itself vanishes. -/
@[simp]
theorem vsub_self (β : CylinderClass x y) : (β -ᵥ β : torusClasses (ZerothHomotopy.mk x)) = 0 :=
  add_eq_left.1 (vsub_add_vsub_cancel β β β)

/-- Two classes of cylinders from `x` to `y` are equal exactly when their differences with a third
class `β` are equal. -/
@[simp]
theorem vsub_left_cancel_iff {β₁ β₂ β : CylinderClass x y} :
    (β₁ -ᵥ β : torusClasses (ZerothHomotopy.mk x)) = β₂ -ᵥ β ↔ β₁ = β₂ := by
  induction β₁ using ind with | h w₁ =>
  induction β₂ using ind with | h w₂ =>
  induction β using ind with | h w =>
  rw [mk_eq_mk_iff_cylinderHomologyClass_eq w, Subtype.ext_iff, coe_mk_vsub_mk, coe_mk_vsub_mk]

/-- The translate `h +ᵥ β` of a class of cylinders from `x` to `y` by a torus class `h` of the class
of `x`: the class `β'` with `β' -ᵥ β = h` (`CylinderClass.vadd_vsub`), obtained by putting a
cylinder from `x` to itself of class `h` before the cylinders of `β`
(`CylinderClass.vadd_eq_mk_trans`). The translation is written as a sum; the concatenation of
classes stays `CylinderClass.trans`. -/
instance : VAdd (torusClasses (ZerothHomotopy.mk x)) (CylinderClass x y) where
  vadd h β := (mk (mem_torusClasses_mk_iff.1 h.property).choose).trans β

/-- The translate `h +ᵥ β` is the concatenation of the class of a cylinder from `x` to itself of
class `h`, chosen by `mem_torusClasses_mk_iff`, with `β`. -/
theorem vadd_def (h : torusClasses (ZerothHomotopy.mk x)) (β : CylinderClass x y) :
    h +ᵥ β = (mk (mem_torusClasses_mk_iff.1 h.property).choose).trans β :=
  (rfl)

/-- **The translation adds its torus class**: the difference of `h +ᵥ β` with `β` is `h`. -/
@[simp]
theorem vadd_vsub (h : torusClasses (ZerothHomotopy.mk x)) (β : CylinderClass x y) :
    (h +ᵥ β) -ᵥ β = h := by
  induction β using ind with | h w =>
  rw [vadd_def, ← mk_trans]
  exact Subtype.ext ((coe_mk_vsub_mk _ _).trans
    ((ContinuousMap.Homotopy.cylinderHomologyClass_trans_self _ w).trans
      (mem_torusClasses_mk_iff.1 h.property).choose_spec))

/-- Translating `β'` by the difference `β -ᵥ β'` gives `β`. -/
@[simp]
theorem vsub_vadd (β β' : CylinderClass x y) :
    (β -ᵥ β' : torusClasses (ZerothHomotopy.mk x)) +ᵥ β' = β :=
  (vsub_left_cancel_iff (β := β')).1 (vadd_vsub _ β')

/-- A class `β₁` is the translate of `β₂` by `h` exactly when `β₁ -ᵥ β₂ = h`. -/
theorem eq_vadd_iff_vsub_eq (β₁ : CylinderClass x y) (h : torusClasses (ZerothHomotopy.mk x))
    (β₂ : CylinderClass x y) :
    β₁ = h +ᵥ β₂ ↔ β₁ -ᵥ β₂ = h := by
  rw [← vsub_left_cancel_iff (β := β₂), vadd_vsub]

/-- **The translation adds its torus class**, on cylinders: a cylinder `w''` has the class
`h +ᵥ mk w` exactly when the class of `w''.cylinderChain - w.cylinderChain` is `h`. -/
theorem vadd_mk_eq_mk_iff {h : torusClasses (ZerothHomotopy.mk x)}
    {w w'' : ContinuousMap.Homotopy x y} :
    h +ᵥ mk w = mk w'' ↔ w''.cylinderHomologyClass w = ↑h := by
  rw [eq_comm, eq_vadd_iff_vsub_eq, Subtype.ext_iff, coe_mk_vsub_mk]

/-- Translating a class `β` by the class of a cylinder `u` from `x` to itself against the
constant cylinder gives the concatenation of the class of `u` with `β`. -/
@[simp]
theorem vadd_eq_mk_trans (u : ContinuousMap.Homotopy x x) (β : CylinderClass x y) :
    (⟨u.cylinderHomologyClass (ContinuousMap.Homotopy.refl x),
        cylinderHomologyClass_mem_torusClasses _ _⟩ : torusClasses (ZerothHomotopy.mk x)) +ᵥ β =
      (mk u).trans β := by
  induction β using ind with | h w =>
  rw [← mk_trans, vadd_mk_eq_mk_iff, ContinuousMap.Homotopy.cylinderHomologyClass_trans_self]

/-- **Reversing two classes of cylinders reverses their difference**: as homology classes,
`β'.symm -ᵥ β.symm` is `β -ᵥ β'`. -/
@[simp]
theorem coe_symm_vsub_symm (β β' : CylinderClass x y) :
    (↑(β'.symm -ᵥ β.symm : torusClasses (ZerothHomotopy.mk y)) :
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) =
      ↑(β -ᵥ β' : torusClasses (ZerothHomotopy.mk x)) := by
  induction β using ind with | h w =>
  induction β' using ind with | h w' =>
  rw [← mk_symm, ← mk_symm, coe_mk_vsub_mk, coe_mk_vsub_mk,
    ContinuousMap.Homotopy.cylinderHomologyClass_symm_symm]

instance : AddAction (torusClasses (ZerothHomotopy.mk x)) (CylinderClass x y) where
  zero_vadd β := (vsub_left_cancel_iff (β := β)).1 (by rw [vadd_vsub, vsub_self])
  add_vadd g h β := (vsub_left_cancel_iff (β := β)).1 (by
    rw [vadd_vsub, ← vsub_add_vsub_cancel _ (h +ᵥ β), vadd_vsub, vadd_vsub])

/-- **The torus classes of the class of `x` act simply transitively on the classes of cylinders
from `x` to `y`**, by the translation `h +ᵥ β` whose difference to `β` is `h`
(`CylinderClass.vadd_vsub`). Mathlib's `AddTorsor` asks for a point, so the instance needs a class
from `x` to `y`, which exists exactly when `x` and `y` lie in one path component of the free loop
space (`CylinderClass.nonempty_iff`). The torus classes are indexed by the class of `x`;
`torusClasses_congr` moves them to any equal class. The differences are oriented as in
`ContinuousMap.Homotopy.cylinderHomologyClass_eq_singularHomologyMap`, with the homotopy parameter
as first coordinate. -/
instance [Nonempty (CylinderClass x y)] :
    AddTorsor (torusClasses (ZerothHomotopy.mk x)) (CylinderClass x y) where
  vsub_vadd' := vsub_vadd
  vadd_vsub' := vadd_vsub

instance : Nonempty (CylinderClass x x) :=
  ⟨refl x⟩

variable (x) in
/-- **The classes of cylinders from `x` to itself are the torus classes of the class of `x`**: the
bijection that sends the class `β` to its difference `β -ᵥ refl x` with the class of the constant
cylinder, the class of `w.cylinderChain - (Homotopy.refl x).cylinderChain` for a cylinder `w` of
`β` (`CylinderClass.coe_equivTorusClasses_mk`). The classes are oriented as in
`ContinuousMap.Homotopy.cylinderHomologyClass_eq_singularHomologyMap`, with the homotopy parameter
as first coordinate; Tau Ceti's `TauCeti.freeLoopTorusClassHom` has the opposite sign
(`ContinuousMap.Homotopy.freeLoopTorusClassHom_homeomorphEquiv_toHomotopyGroup`). -/
def equivTorusClasses : CylinderClass x x ≃ torusClasses (ZerothHomotopy.mk x) :=
  (Equiv.vaddConst (refl x)).symm

theorem equivTorusClasses_apply (β : CylinderClass x x) :
    equivTorusClasses x β = β -ᵥ refl x :=
  (rfl)

theorem equivTorusClasses_symm_apply (h : torusClasses (ZerothHomotopy.mk x)) :
    (equivTorusClasses x).symm h = h +ᵥ refl x :=
  (rfl)

/-- The bijection `equivTorusClasses x` sends the class of a cylinder `w` from `x` to itself to
the class of `w.cylinderChain - (Homotopy.refl x).cylinderChain`. -/
@[simp]
theorem coe_equivTorusClasses_mk (w : ContinuousMap.Homotopy x x) :
    ↑(equivTorusClasses x (mk w)) = w.cylinderHomologyClass (ContinuousMap.Homotopy.refl x) := by
  rw [equivTorusClasses_apply, ← mk_refl, coe_mk_vsub_mk]

end CylinderClass

end SymplecticGeometry

end
