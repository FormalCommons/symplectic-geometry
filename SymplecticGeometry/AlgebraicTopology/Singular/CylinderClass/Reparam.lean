/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Basic
public import TauCeti.Topology.Homotopy.TimeReparam

/-!
# Classes of reparametrized and reversed cylinders

Two identities for the class `ContinuousMap.Homotopy.cylinderHomologyClass` of two cylinders
between loops, which come up whenever two cylinders from one loop are glued along it into a
cylinder from the other loop to itself:

* `ContinuousMap.Homotopy.cylinderHomologyClass_reparamTime_left`: reparametrizing the homotopy
  parameter of a cylinder by a continuous self-map of the unit interval fixing `0` and `1`
  (Tau Ceti's `ContinuousMap.Homotopy.reparamTime`) does not change its class against any other
  cylinder. The reparametrized cylinder is homotopic to the original one relative to its ends
  (Tau Ceti's `ContinuousMap.Homotopy.Homotopic.of_reparam`).
* `ContinuousMap.Homotopy.cylinderHomologyClass_symm_trans_refl`: for cylinders `w w'` from `x`
  to `y`, the class of `w.symm.trans w'`, a cylinder from `y` to itself, against the constant
  cylinder at `y` is the class of `w'` against `w`. This is
  `ContinuousMap.Homotopy.cylinderHomologyClass_trans_symm_refl` for the reversed cylinders.
-/

public section

open unitInterval

namespace ContinuousMap.Homotopy

variable {X : Type} [TopologicalSpace X] {x y : C(AddCircle (1 : ℝ), X)}

/-- **A time reparametrization does not change the class of a cylinder**: for cylinders `w w'`
from `x` to `y` and a continuous map `r : I → I` with `r 0 = 0` and `r 1 = 1`, the class of the
reparametrized cylinder `w.reparamTime r` against `w'` is the class of `w` against `w'`. -/
@[simp]
theorem cylinderHomologyClass_reparamTime_left (w w' : Homotopy x y) {r : I → I}
    (hr : Continuous r) (hr₀ : r 0 = 0) (hr₁ : r 1 = 1) :
    (w.reparamTime r hr hr₀ hr₁).cylinderHomologyClass w' = w.cylinderHomologyClass w' := by
  rw [← cylinderHomologyClass_add_cylinderHomologyClass _ w,
    cylinderHomologyClass_eq_zero_of_homotopic
      (Homotopic.of_reparam r hr hr₀ hr₁ fun s t ↦ reparamTime_apply _ _ _ _ (s, t)).symm,
    zero_add]

/-- **The class of a cylinder glued at its start**: for cylinders `w w'` from `x` to `y`, the
class of `w` reversed followed by `w'`, a cylinder from `y` to itself, against the constant
cylinder at `y` is the class of `w'` against `w`. -/
theorem cylinderHomologyClass_symm_trans_refl (w w' : Homotopy x y) :
    (w.symm.trans w').cylinderHomologyClass (refl y) = w'.cylinderHomologyClass w := by
  simpa using (cylinderHomologyClass_trans_symm_refl w.symm w'.symm).trans
    (cylinderHomologyClass_symm_symm w w')

end ContinuousMap.Homotopy

end
