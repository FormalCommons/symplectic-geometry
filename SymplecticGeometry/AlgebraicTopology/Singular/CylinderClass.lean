/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.AlgebraicTopology.Singular.AddCircle
public import TauCeti.AlgebraicTopology.Singular.Cubical.Triangulation.Chains
public import TauCeti.Topology.Instances.AddCircle.UnitInterval
import TauCeti.Topology.Homotopy.Homotopic.With
import TauCeti.Topology.PathComponent

/-!
# Classes of cylinders between two loops

A cylinder from a loop `x : C(AddCircle 1, X)` to a loop `y` is a homotopy
`w : ContinuousMap.Homotopy x y`. This file attaches to it an integral singular `2`-chain whose
boundary is the difference of the circuits of `y` and `x`, and identifies two cylinders when the
difference of their chains is zero in `H₂(X; ℤ)`. The quotient is `CylinderClass x y`.

* `ContinuousMap.circuitChain x`: the singular `1`-chain of a loop, the push-forward along `x` of
  Tau Ceti's circuit simplex `AddCircle.circuitSimplex 1`; it is the chain of the path
  `t ↦ x [t]` (`ContinuousMap.circuitChain_eq_pathChain`) and a cycle
  (`ContinuousMap.d_circuitChain`).
* `ContinuousMap.Homotopy.cylinderSquare w`: the singular square `(s, t) ↦ w (s, [t])` of a
  cylinder, the homotopy parameter first and the loop coordinate second, and
  `ContinuousMap.Homotopy.cylinderChain w`, its ordered triangulation
  `TauCeti.SingularCube.orderedChain` with integral coefficients. Its boundary is
  `y.circuitChain - x.circuitChain` (`ContinuousMap.Homotopy.d_cylinderChain`), by Tau Ceti's
  `TauCeti.SingularCube.orderedChain_boundary`: the two faces at the seam `t = 0` and `t = 1`
  agree and cancel.
* `ContinuousMap.Homotopy.cylinderHomologyClass w w'`: the class of the cycle
  `w.cylinderChain - w'.cylinderChain` in `((singularChains ℤ).obj (TopCat.of X)).homology 2`,
  which is by definition the group `H₂(X; ℤ)` of `singularHomologyFunctor`
  (`TauCeti.singularHomologyFunctor_obj_obj`). It is additive in the sense of
  `ContinuousMap.Homotopy.cylinderHomologyClass_add_cylinderHomologyClass`.
  These chain-level declarations are about Mathlib's loops and homotopies, so they live in the
  namespaces of those types.
* `SymplecticGeometry.CylinderClass x y`: the quotient of the cylinders from `x` to `y` by the
  vanishing of `cylinderHomologyClass`, with `CylinderClass.mk`, `CylinderClass.mk_eq_mk_iff`,
  `CylinderClass.ind`, `CylinderClass.lift` and `CylinderClass.nonempty_iff`: there is a class
  from `x` to `y` exactly when the two loops lie in one path component of the free loop space,
  by Tau Ceti's `ContinuousMap.homotopic_iff_joined`.

Ginzburg–Gürel identify two cappings of a loop by cylinders from a reference loop when `c₁`
vanishes on the torus glued from them. Here two cylinders are identified when the cycle of their
chains is zero in `H₂(X; ℤ)`, a finer relation that needs no assumption on `X`.

## References

* [V. L. Ginzburg, B. Z. Gürel, *Conley conjecture revisited*][GinzburgGurel2016], §2.1
-/

public section

noncomputable section

open CategoryTheory TauCeti
open scoped unitInterval

variable {X : Type} [TopologicalSpace X] {x y : C(AddCircle (1 : ℝ), X)}

/-! ### The chains of a loop and of a cylinder -/

namespace ContinuousMap

/-- The circuit chain of a loop `x : C(AddCircle 1, X)`: the singular `1`-chain obtained by
pushing Tau Ceti's circuit simplex `AddCircle.circuitSimplex 1` forward along `x`. -/
def circuitChain (x : C(AddCircle (1 : ℝ), X)) : ((singularChains ℤ).obj (TopCat.of X)).X 1 :=
  ((singularChains ℤ).map (TopCat.ofHom x)).f 1 (simplexChain (AddCircle.circuitSimplex 1) 1)

theorem circuitChain_def (x : C(AddCircle (1 : ℝ), X)) :
    x.circuitChain =
      ((singularChains ℤ).map (TopCat.ofHom x)).f 1
        (simplexChain (AddCircle.circuitSimplex 1) 1) :=
  (rfl)

/-- The circuit chain of `x` is the chain of the path `t ↦ x [t]`. -/
theorem circuitChain_eq_pathChain (x : C(AddCircle (1 : ℝ), X)) :
    x.circuitChain = pathChain ℤ (x.comp (AddCircle.ofUnitInterval 1)) := by
  rw [circuitChain_def, AddCircle.circuitSimplex_def, singularChains_map_f_pathChain]
  congr 2
  ext t
  rw [Path.coe_toContinuousMap, AddCircle.zsmulLoop_zero_apply_eq_coe]
  simp

/-- The circuit chain of a loop is a cycle. -/
@[simp]
theorem d_circuitChain (x : C(AddCircle (1 : ℝ), X)) :
    ((singularChains ℤ).obj (TopCat.of X)).d 1 0 x.circuitChain = 0 := by
  rw [circuitChain_eq_pathChain, singularChains_d_pathChain]
  simp [AddCircle.coe_period]

namespace Homotopy

/-- The singular square of a cylinder `w` from `x` to `y`: `(s, t) ↦ w (s, [t])`, with the
homotopy parameter `s` as first coordinate and the loop coordinate `t` as second. -/
def cylinderSquare (w : Homotopy x y) : SingularCube X 2 :=
  w.toContinuousMap.comp
    ⟨fun v ↦ (v 0, AddCircle.ofUnitInterval 1 (v 1)), by fun_prop⟩

@[simp]
theorem cylinderSquare_apply (w : Homotopy x y) (v : Fin 2 → I) :
    w.cylinderSquare v = w (v 0, AddCircle.ofUnitInterval 1 (v 1)) :=
  (rfl)

/-- The singular `2`-chain of a cylinder `w`: the ordered triangulation of its square, the
square on its lower staircase triangle minus the square on its left one
(`TauCeti.SingularCube.orderedChain_two`). -/
def cylinderChain (w : Homotopy x y) : ((singularChains ℤ).obj (TopCat.of X)).X 2 :=
  (SingularCube.orderedChain (X := TopCat.of X) w.cylinderSquare (ModuleCat.of ℤ ℤ)).hom 1

theorem cylinderChain_def (w : Homotopy x y) :
    w.cylinderChain =
      (SingularCube.orderedChain (X := TopCat.of X) w.cylinderSquare (ModuleCat.of ℤ ℤ)).hom 1 :=
  (rfl)

/-- **The boundary of the chain of a cylinder** from `x` to `y` is the circuit chain of `y` minus
that of `x`. -/
@[simp]
theorem d_cylinderChain (w : Homotopy x y) :
    ((singularChains ℤ).obj (TopCat.of X)).d 2 1 w.cylinderChain =
      y.circuitChain - x.circuitChain := by
  have h := congrArg (fun g ↦ g.hom (1 : ℤ))
    (SingularCube.orderedChain_boundary (X := TopCat.of X) w.cylinderSquare (ModuleCat.of ℤ ℤ))
  -- The faces across the seam `t = 0`, `t = 1` of the square are the same path.
  have hseam : SingularCube.face 1 1 w.cylinderSquare = SingularCube.face 1 0 w.cylinderSquare := by
    ext v
    simp [AddCircle.coe_period, Fin.insertNth_apply_below]
  rw [Fin.sum_univ_two, hseam, sub_self, smul_zero, add_zero, Fin.val_zero, pow_zero, one_smul,
    ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sub, LinearMap.sub_apply] at h
  rw [cylinderChain_def]
  refine h.trans ?_
  rw [SingularCube.orderedChain_one, SingularCube.orderedChain_one, circuitChain_eq_pathChain,
    circuitChain_eq_pathChain]
  congr 5 <;> ext t <;> simp

/-! ### The homology class of two cylinders -/

/-- The cycle `w.cylinderChain - w'.cylinderChain` of two cylinders `w w'` from `x` to `y`, as an
element of the kernel of the boundary map. -/
def cylinderCycle (w w' : Homotopy x y) :
    LinearMap.ker (((singularChains ℤ).obj (TopCat.of X)).d 2 1).hom :=
  ⟨w.cylinderChain - w'.cylinderChain, by simp⟩

@[simp]
theorem coe_cylinderCycle (w w' : Homotopy x y) :
    (w.cylinderCycle w' : ((singularChains ℤ).obj (TopCat.of X)).X 2) =
      w.cylinderChain - w'.cylinderChain :=
  (rfl)

/-- The cycle of a cylinder and itself is zero. -/
@[simp]
theorem cylinderCycle_self (w : Homotopy x y) : w.cylinderCycle w = 0 :=
  Subtype.ext (by simp)

/-- The cycles of two pairs of cylinders add up along the middle one. -/
theorem cylinderCycle_add_cylinderCycle (w w' w'' : Homotopy x y) :
    w.cylinderCycle w' + w'.cylinderCycle w'' = w.cylinderCycle w'' :=
  Subtype.ext (by simp)

/-- The class in `H₂(X; ℤ)` of the cycle `w.cylinderChain - w'.cylinderChain` of two cylinders
from `x` to `y`. Its group is that of `singularHomologyFunctor`
(`TauCeti.singularHomologyFunctor_obj_obj`). -/
def cylinderHomologyClass (w w' : Homotopy x y) :
    ((singularChains ℤ).obj (TopCat.of X)).homology 2 :=
  ((singularChains ℤ).obj (TopCat.of X)).moduleCatKerHomologyClass (by simp) (w.cylinderCycle w')

theorem cylinderHomologyClass_def (w w' : Homotopy x y) :
    w.cylinderHomologyClass w' =
      ((singularChains ℤ).obj (TopCat.of X)).moduleCatKerHomologyClass (by simp)
        (w.cylinderCycle w') :=
  (rfl)

@[simp]
theorem cylinderHomologyClass_self (w : Homotopy x y) : w.cylinderHomologyClass w = 0 := by
  rw [cylinderHomologyClass_def, cylinderCycle_self, map_zero]

/-- The classes of two pairs of cylinders add up along the middle one. -/
theorem cylinderHomologyClass_add_cylinderHomologyClass (w w' w'' : Homotopy x y) :
    w.cylinderHomologyClass w' + w'.cylinderHomologyClass w'' = w.cylinderHomologyClass w'' := by
  rw [cylinderHomologyClass_def, cylinderHomologyClass_def, cylinderHomologyClass_def, ← map_add,
    cylinderCycle_add_cylinderCycle]

/-- Exchanging two cylinders negates their class. -/
theorem cylinderHomologyClass_swap (w w' : Homotopy x y) :
    w'.cylinderHomologyClass w = -w.cylinderHomologyClass w' := by
  rw [eq_neg_iff_add_eq_zero, add_comm, cylinderHomologyClass_add_cylinderHomologyClass,
    cylinderHomologyClass_self]

end Homotopy

end ContinuousMap

/-! ### The quotient -/

namespace SymplecticGeometry

namespace CylinderClass

variable (x y) in
/-- Two cylinders `w w'` from `x` to `y` are equivalent when the cycle
`w.cylinderChain - w'.cylinderChain` is zero in `H₂(X; ℤ)`. -/
def setoid : Setoid (ContinuousMap.Homotopy x y) where
  r w w' := w.cylinderHomologyClass w' = 0
  iseqv :=
    { refl := ContinuousMap.Homotopy.cylinderHomologyClass_self
      symm := fun h ↦ by rw [ContinuousMap.Homotopy.cylinderHomologyClass_swap, h, neg_zero]
      trans := fun h h' ↦ by
        rw [← ContinuousMap.Homotopy.cylinderHomologyClass_add_cylinderHomologyClass _ _ _, h, h',
          add_zero] }

/-- The relation of `setoid` is the vanishing of `cylinderHomologyClass`. -/
@[simp]
theorem setoid_r {w w' : ContinuousMap.Homotopy x y} :
    (setoid x y).r w w' ↔ w.cylinderHomologyClass w' = 0 :=
  Iff.rfl

end CylinderClass

/-- The classes of cylinders from a loop `x` to a loop `y` of `X`: cylinders `w` from `x` to `y`
(homotopies), up to the vanishing of the class of `w.cylinderChain - w'.cylinderChain` in
`H₂(X; ℤ)`. -/
def CylinderClass (x y : C(AddCircle (1 : ℝ), X)) : Type :=
  Quotient (CylinderClass.setoid x y)

namespace CylinderClass

/-- The class of a cylinder. -/
def mk (w : ContinuousMap.Homotopy x y) : CylinderClass x y :=
  Quotient.mk (setoid x y) w

theorem mk_surjective : Function.Surjective (mk : ContinuousMap.Homotopy x y → CylinderClass x y) :=
  Quotient.mk_surjective

/-- Two cylinders have the same class exactly when the class of
`w.cylinderChain - w'.cylinderChain` in `H₂(X; ℤ)` is zero. -/
@[simp]
theorem mk_eq_mk_iff {w w' : ContinuousMap.Homotopy x y} :
    mk w = mk w' ↔ w.cylinderHomologyClass w' = 0 :=
  Quotient.eq (r := setoid x y)

/-- To prove a property of all classes of cylinders, prove it for the class of each cylinder. -/
@[elab_as_elim]
theorem ind {p : CylinderClass x y → Prop} (h : ∀ w, p (mk w)) (c : CylinderClass x y) : p c :=
  Quotient.ind h c

/-- A function on cylinders that takes the same value on any two whose
`cylinderHomologyClass` vanishes, as a function on classes of cylinders. -/
def lift {α : Sort*} (f : ContinuousMap.Homotopy x y → α)
    (hf : ∀ w w', w.cylinderHomologyClass w' = 0 → f w = f w') : CylinderClass x y → α :=
  Quotient.lift (s := setoid x y) f hf

/-- The function `lift f hf` takes the value `f w` at the class of `w`. -/
@[simp]
theorem lift_mk {α : Sort*} (f : ContinuousMap.Homotopy x y → α)
    (hf : ∀ w w', w.cylinderHomologyClass w' = 0 → f w = f w') (w : ContinuousMap.Homotopy x y) :
    lift f hf (mk w) = f w :=
  (rfl)

/-- **A class of cylinders from `x` to `y` exists** exactly when `x` and `y` lie in one path
component of the free loop space `C(AddCircle 1, X)`. -/
theorem nonempty_iff :
    Nonempty (CylinderClass x y) ↔ ZerothHomotopy.mk x = ZerothHomotopy.mk y := by
  rw [ZerothHomotopy.mk_eq_mk_iff, ← ContinuousMap.homotopic_iff_joined]
  exact ⟨fun ⟨c⟩ ↦ ind (fun w ↦ ⟨w⟩) c, fun ⟨w⟩ ↦ ⟨mk w⟩⟩

end CylinderClass

end SymplecticGeometry

end
