/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import SymplecticGeometry.AlgebraicTopology.Homotopy.LoopSpace.ParameterTorus
public import SymplecticGeometry.Topology.Homotopy.Curry
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Basic
public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.TorusClass
public import TauCeti.AlgebraicTopology.Singular.AddCircle
public import TauCeti.AlgebraicTopology.Singular.Cubical.Triangulation.Chains
public import TauCeti.Topology.Instances.AddCircle.UnitInterval
public import TauCeti.Topology.Homotopy.Homotopic.Homotopy
public import TauCeti.Topology.Homotopy.HomotopyGroup.Homeomorph
import SymplecticGeometry.AlgebraicTopology.Singular.Cubical.Triangulation
import SymplecticGeometry.Topology.Homotopy.AddCircle
import TauCeti.AlgebraicTopology.Singular.Cubical.Prism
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
  cylinder, the homotopy parameter first and the loop coordinate second, which is the
  push-forward along `w` of the standard square `SymplecticGeometry.stdCylinderSquare` of
  `I × AddCircle 1`, and
  `ContinuousMap.Homotopy.cylinderChain w`, its ordered triangulation
  `TauCeti.SingularCube.orderedChain` with integral coefficients. Its boundary is
  `y.circuitChain - x.circuitChain` (`ContinuousMap.Homotopy.d_cylinderChain`), by Tau Ceti's
  `TauCeti.SingularCube.orderedChain_boundary`: the two faces at the seam `t = 0` and `t = 1`
  agree and cancel.
* `ContinuousMap.Homotopy.cylinderHomologyClass w w'`: the class of the cycle
  `w.cylinderChain - w'.cylinderChain` in the group `H₂(X; ℤ)` of `singularHomologyFunctor`,
  where `SymplecticGeometry.torusClasses` lives. That group is by definition
  `((singularChains ℤ).obj (TopCat.of X)).homology 2` (`TauCeti.singularHomologyFunctor_obj_obj`),
  where Tau Ceti's kernel classes land, and `ContinuousMap.Homotopy.cylinderHomologyClass_def`
  reads the class there. It is additive in the sense of
  `ContinuousMap.Homotopy.cylinderHomologyClass_add_cylinderHomologyClass`, and it vanishes for
  two cylinders that are homotopic relative to their ends
  (`ContinuousMap.Homotopy.cylinderHomologyClass_eq_zero_of_homotopic`): their chains differ
  by a boundary (`ContinuousMap.Homotopy.exists_d_eq_cylinderChain_sub_of_homotopyRel`). It
  vanishes exactly when the two chains differ by a boundary
  (`ContinuousMap.Homotopy.cylinderHomologyClass_eq_zero_iff`).
* Concatenation and constant cylinders, for cylinders with different ends: the chain of the
  constant cylinder `Homotopy.refl z` is a boundary
  (`ContinuousMap.Homotopy.exists_d_eq_cylinderChain_refl`), and the chain of `w.trans w'` is
  the sum of the chains of `w` and `w'` up to a boundary
  (`ContinuousMap.Homotopy.exists_d_eq_cylinderChain_trans_sub`), so that concatenation adds
  classes (`ContinuousMap.Homotopy.cylinderHomologyClass_trans_trans`).
  These chain-level declarations are about Mathlib's loops and homotopies, so they live in the
  namespaces of those types.
* Reversal: reversing two cylinders swaps their class
  (`ContinuousMap.Homotopy.cylinderHomologyClass_symm_symm`), by the additivity under
  concatenation and Tau Ceti's `ContinuousMap.Homotopy.Homotopic.trans_symm`, which says that a
  homotopy followed by its reverse is homotopic to the constant homotopy relative to the ends.
* `SymplecticGeometry.CylinderClass x y`: the quotient of the cylinders from `x` to `y` by the
  vanishing of `cylinderHomologyClass`, with `CylinderClass.mk`, `CylinderClass.mk_eq_mk_iff`,
  `CylinderClass.ind`, `CylinderClass.lift` and `CylinderClass.nonempty_iff`: there is a class
  from `x` to `y` exactly when the two loops lie in one path component of the free loop space,
  by Tau Ceti's `ContinuousMap.homotopic_iff_joined`. Two cylinders that are homotopic relative
  to their ends, in the sense of Tau Ceti's `ContinuousMap.Homotopy.Homotopic`, have one class
  (`CylinderClass.mk_eq_mk_of_homotopic`). The class
  `CylinderClass.refl x` of the constant cylinder and the concatenation `CylinderClass.trans`,
  induced by `ContinuousMap.Homotopy.trans`, are associative (`CylinderClass.trans_assoc`) with
  `refl` as unit (`CylinderClass.refl_trans`, `CylinderClass.trans_refl`). The reverse
  `CylinderClass.symm`, induced by `ContinuousMap.Homotopy.symm`, is an inverse for
  concatenation (`CylinderClass.trans_symm`, `CylinderClass.symm_trans`). These four laws are
  Tau Ceti's `Homotopic.trans_assoc`, `Homotopic.refl_trans`, `Homotopic.trans_refl` and
  `Homotopic.trans_symm`, passed to classes by `CylinderClass.mk_eq_mk_of_homotopic`.
* Push-forward and the glued torus: classes of cylinders are natural under continuous maps
  (`ContinuousMap.Homotopy.singularHomologyMap_cylinderHomologyClass`), and the class of two
  cylinders `w w'` from `x` to `y` is the push-forward of Tau Ceti's class
  `TauCeti.addCircleProdFundamentalClass 1 1` of the parameter torus along the torus
  `AddCircle 1 × AddCircle 1 → X` glued from `w` followed by `w'` reversed, with the homotopy
  parameter as first coordinate
  (`ContinuousMap.Homotopy.cylinderHomologyClass_eq_singularHomologyMap`).
  So the relation that defines `CylinderClass` compares two cylinders through the class of the
  torus glued from them.
* Cylinders from a loop to itself: such a cylinder `w` is a loop of free loops
  `s ↦ w (s, ·)`, whose class `ContinuousMap.Homotopy.toHomotopyGroup w` in the fundamental group
  of `C(AddCircle 1, X)` (`SymplecticGeometry/Topology/Homotopy/Curry.lean`) moves to the free
  loop space `C(Circle, X)` of Tau Ceti's torus API by Tau Ceti's `HomotopyGroup.homeomorphEquiv`
  of `AddCircle.freeLoopHomeomorphCircle X`; every element there arises so
  (`ContinuousMap.Homotopy.homeomorphEquiv_toHomotopyGroup_surjective`). The
  class of `w` against the constant cylinder is the push-forward of the parameter torus along the
  torus that `w` closes up to
  (`ContinuousMap.Homotopy.cylinderHomologyClass_refl_eq_singularHomologyMap`), and minus Tau
  Ceti's torus class `TauCeti.freeLoopTorusClassHom` of that element
  (`ContinuousMap.Homotopy.freeLoopTorusClassHom_homeomorphEquiv_toHomotopyGroup`): Tau Ceti's
  swept torus `TauCeti.freeLoopTorusMap` has the two circles in the other order, and
  `TauCeti.singularHomologyMap_prodSwap_addCircleProdFundamentalClass` gives the sign. The
  classes of cylinders keep the orientation with the homotopy parameter first.
* The torus classes of a class of loops: for a path component `c` of the free loop space,
  `SymplecticGeometry.torusClasses c` is the supremum, over the loops `γ` of `c`, of the ranges of
  `TauCeti.freeLoopTorusClassHom` at `γ` read on `Circle`, so that no loop of `c` is chosen. It is
  the range at each single loop of `c` (`SymplecticGeometry.torusClasses_eq_range`), and for the
  class of `x` it is the set of classes of cylinders from `x` to itself against the constant
  cylinder (`SymplecticGeometry.mem_torusClasses_mk_iff`, from the same statement for the range at
  one loop, `ContinuousMap.Homotopy.mem_range_freeLoopTorusClassHom_iff`). Tau Ceti has no lemma
  that moves the range along a path of free loops; here a self-cylinder `w` at `y`, conjugated by
  some `v` joining `x` to `y`, gives the self-cylinder `v.trans (w.trans v.symm)` at `x` of the
  same class (`ContinuousMap.Homotopy.cylinderHomologyClass_trans_trans_symm_refl`). For the
  class of a constant loop at `m`, the torus classes are the Hurewicz classes of `π₂(X, m)`
  (`SymplecticGeometry.torusClasses_const`, by Tau Ceti's
  `TauCeti.range_freeLoopTorusClassHom_const`), and in a path-connected space the spherical
  classes (`SymplecticGeometry.torusClasses_const_eq_sphericalClasses`). They vanish when
  `π₂(X, m)` is trivial (`SymplecticGeometry.torusClasses_const_eq_bot`), in particular when `X` is
  aspherical (`SymplecticGeometry.torusClasses_const_eq_bot_of_isAspherical`).
* Transposed cylinders and the Hurewicz classes at every loop: a cylinder `w` from a loop to
  itself closes up to a torus (`ContinuousMap.liftAddCircle`), and read with its two coordinates
  exchanged it is a cylinder from the loop `[s] ↦ w (s, 0)` traced by the
  base point to itself, of the opposite class
  (`ContinuousMap.Homotopy.cylinderHomologyClass_refl_eq_neg_of_transpose`,
  `ContinuousMap.Homotopy.exists_cylinderHomologyClass_refl_eq_neg`), by
  `TauCeti.singularHomologyMap_prodSwap_addCircleProdFundamentalClass` again. A Hurewicz class at
  `x 0` is the class of a cylinder `A` of the constant loop
  (`SymplecticGeometry.torusClasses_const`), whose base point traces a loop `ℓ`. Followed by the
  cylinder of constant loops along `ℓ⁻¹ · x`, whose transpose is a constant cylinder, and
  transposed, it gives a cylinder from a loop freely homotopic to `x` to itself with the Hurewicz
  class up to sign. So the Hurewicz classes at any point joined to the base point of `x` lie in
  the torus classes of the class of `x` (`SymplecticGeometry.range_hurewiczIntHom_le_torusClasses`).
* The torsor: the class of two cylinders from `x` to `y` is a torus class of the class of `x`
  (`SymplecticGeometry.cylinderHomologyClass_mem_torusClasses`), so two classes of cylinders have
  a difference `β -ᵥ β'` in `torusClasses (ZerothHomotopy.mk x)`
  (`SymplecticGeometry.CylinderClass.coe_mk_vsub_mk`), and a torus class `h` translates `β` to the
  class `h +ᵥ β` obtained by putting a cylinder from `x` to itself of class `h` before `β`
  (`SymplecticGeometry.CylinderClass.vadd_eq_mk_trans`), whose difference to `β` is `h`
  (`SymplecticGeometry.CylinderClass.vadd_vsub`). This makes the classes
  of cylinders from `x` to `y` an `AddTorsor` under the torus classes of the class of `x`, as soon
  as there is one; for `y = x` the difference with `CylinderClass.refl x` is a bijection
  `SymplecticGeometry.CylinderClass.equivTorusClasses` onto the torus classes. All of these keep
  the orientation with the homotopy parameter first.

The proof that homotopic cylinders have one class sweeps the standard square along the
homotopy into the singular `3`-cube
`TauCeti.SingularCube.prism F.toHomotopy SymplecticGeometry.stdCylinderSquare`, whose
two faces in the homotopy parameter are the squares of the cylinders, as Tau Ceti's
`GenLoop.cubicalHurewicz_eq_of_homotopic` does for generalized loops. The faces at the ends of
the cylinder are squares of constant cylinders, degenerate cycles whose triangulations are
boundaries (`TauCeti.orderedTriangulationNatTrans_app_f_eq_d_of_isDegenerate`).

The additivity under concatenation follows Tau Ceti's proof of `GenLoop.cubicalHurewicz_transAt`
(`TauCeti/AlgebraicTopology/Homotopy/Hurewicz/Cubical/Basic.lean`), which relates a concatenation
of generalized loops to its two halves by its `3`-cube `addCube`: here the concatenation
`w.trans w'` is pushed along the same reparametrization `(r, s) ↦ r / 2 + s (1 - r / 2)` of the
homotopy parameter, a `3`-cube whose faces are the squares of `w.trans w'`, `w'`, `w` and of
the constant cylinder at the far end; the two faces across the seam `t = 0`, `t = 1` cancel.
Both arguments go through `ContinuousMap.Homotopy.exists_d_eq_cylinderChain_of_face`.

The glued torus is reduced, by naturality, to one universal cylinder: the cylinder
`(s, t) ↦ ([s], t)` of the torus itself, whose square is the identity of the torus read on the unit
square. Its class is computed by Tau Ceti's `TauCeti.freeLoopTorusClassHom_ofMul_mk`, which reads
the torus class of a loop of free loops as the class of its triangulated square, and
`TauCeti.freeLoopTorusClassHom_ofMul_mk_eq_singularHomologyMap`, which identifies it with the
push-forward of the parameter torus. The reduction to the universal loop follows Tau Ceti's proof
of the latter, which reduces to the universal loop of free loops of the torus. For a cylinder
from a loop to itself, the loop of free loops is moved to `Circle` through
`AddCircle.freeLoopHomeomorphCircle`, and the torus it sweeps is evaluated by
`TauCeti.freeLoopTorusMap_comp_freeLoopHomeomorphCircle`.

Ginzburg–Gürel identify two cappings of a loop by cylinders from a reference loop when `c₁`
vanishes on the torus glued from them. Here two cylinders are identified when the cycle of their
chains is zero in `H₂(X; ℤ)`, a finer relation that needs no assumption on `X`.

## References

* [V. L. Ginzburg, B. Z. Gürel, *Non-contractible periodic orbits in Hamiltonian dynamics on
  closed symplectic manifolds*][GinzburgGurel2016], §2.1
-/

public section

noncomputable section

open CategoryTheory TauCeti
open scoped unitInterval

variable {X : Type} [TopologicalSpace X] {x y z : C(AddCircle (1 : ℝ), X)}

/-! ### The chains of a loop and of a cylinder -/

namespace SymplecticGeometry

/-- The standard square of the cylinder `I × AddCircle 1`: `(s, t) ↦ (s, [t])`, the singular
square of which the squares of all cylinders are push-forwards. -/
def stdCylinderSquare : SingularCube (I × AddCircle (1 : ℝ)) 2 :=
  ⟨fun v ↦ (v 0, AddCircle.ofUnitInterval 1 (v 1)), by fun_prop⟩

@[simp]
theorem stdCylinderSquare_apply (v : Fin 2 → I) :
    stdCylinderSquare v = (v 0, AddCircle.ofUnitInterval 1 (v 1)) :=
  (rfl)

/-- The two faces of the standard square across the seam `t = 0`, `t = 1` agree. -/
theorem face_one_one_stdCylinderSquare :
    SingularCube.face 1 1 stdCylinderSquare = SingularCube.face 1 0 stdCylinderSquare := by
  ext v
  · simp [Fin.insertNth_apply_below]
  · simp [AddCircle.coe_period, Fin.insertNth_apply_below]

/-- The faces of the standard square at the ends `s = 0`, `s = 1` lie in the end circles. -/
theorem face_zero_stdCylinderSquare_apply (t : I) (v : Fin 1 → I) :
    SingularCube.face 0 t stdCylinderSquare v = (t, AddCircle.ofUnitInterval 1 (v 0)) := by
  simp [Fin.insertNth_zero']

/-- The `3`-cube `(r, s, t) ↦ (r / 2 + s (1 - r / 2), [t])` of the cylinder `I × AddCircle 1`,
whose push-forward along a concatenation of two cylinders relates its chain to theirs. Its faces
are the standard square at `r = 0`, its upper half `s ↦ (1 + s) / 2` at `r = 1`, its lower half
`r ↦ r / 2` at `s = 0`, and the end circle `{1} × AddCircle 1` at `s = 1`. -/
private def stdTransCube : SingularCube (I × AddCircle (1 : ℝ)) 3 :=
  have hmem (v : Fin 3 → I) : (v 0 : ℝ) / 2 + v 1 * (1 - v 0 / 2) ∈ I := by
    constructor <;> nlinarith [(v 0).property.1, (v 0).property.2, (v 1).property.1,
      (v 1).property.2, mul_nonneg (v 1).property.1 (v 0).property.1]
  ⟨fun v ↦ (⟨_, hmem v⟩, AddCircle.ofUnitInterval 1 (v 2)),
    ((by fun_prop : Continuous fun v : Fin 3 → I ↦ (v 0 : ℝ) / 2 + v 1 * (1 - v 0 / 2)).subtype_mk
      hmem).prodMk (by fun_prop)⟩

@[simp]
private theorem coe_stdTransCube_apply_fst (v : Fin 3 → I) :
    ((stdTransCube v).1 : ℝ) = v 0 / 2 + v 1 * (1 - v 0 / 2) :=
  (rfl)

@[simp]
private theorem stdTransCube_apply_snd (v : Fin 3 → I) :
    (stdTransCube v).2 = AddCircle.ofUnitInterval 1 (v 2) :=
  (rfl)

/-- The two faces of `stdTransCube` across the seam `t = 0`, `t = 1` agree. -/
private theorem face_two_one_stdTransCube :
    SingularCube.face 2 1 stdTransCube = SingularCube.face 2 0 stdTransCube := by
  ext v
  · simp [Fin.insertNth_apply_below]
  · simp [AddCircle.coe_period]

end SymplecticGeometry

open SymplecticGeometry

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
homotopy parameter `s` as first coordinate and the loop coordinate `t` as second; the
push-forward of `stdCylinderSquare` along `w`. -/
def cylinderSquare (w : Homotopy x y) : SingularCube X 2 :=
  w.toContinuousMap.comp stdCylinderSquare

theorem cylinderSquare_def (w : Homotopy x y) :
    w.cylinderSquare = w.toContinuousMap.comp stdCylinderSquare :=
  (rfl)

@[simp]
theorem cylinderSquare_apply (w : Homotopy x y) (v : Fin 2 → I) :
    w.cylinderSquare v = w (v 0, AddCircle.ofUnitInterval 1 (v 1)) :=
  (rfl)

/-- The square of a cylinder pushed forward along `g : C(X, Y)` is the push-forward along `g` of
its square: if `V p = g (v p)` for every `p`, then `V.cylinderSquare = g ∘ v.cylinderSquare`. -/
theorem cylinderSquare_eq_comp {Y : Type} [TopologicalSpace Y] {x' y' : C(AddCircle (1 : ℝ), Y)}
    (g : C(X, Y)) {v : Homotopy x y} {V : Homotopy x' y'} (hV : ∀ p, V p = g (v p)) :
    V.cylinderSquare = g.comp v.cylinderSquare := by
  ext z
  simp [hV]

/-- The two faces of the square of a cylinder across the seam `t = 0`, `t = 1` are the same path. -/
theorem face_one_one_cylinderSquare (w : Homotopy x y) :
    SingularCube.face 1 1 w.cylinderSquare = SingularCube.face 1 0 w.cylinderSquare := by
  rw [cylinderSquare_def, SingularCube.face_comp, SingularCube.face_comp,
    face_one_one_stdCylinderSquare]

/-- The singular `2`-chain of a cylinder `w`: the ordered triangulation of its square, the
square on its lower staircase triangle minus the square on its left one
(`TauCeti.SingularCube.orderedChain_two`). -/
def cylinderChain (w : Homotopy x y) : ((singularChains ℤ).obj (TopCat.of X)).X 2 :=
  (SingularCube.orderedChain (X := TopCat.of X) w.cylinderSquare (ModuleCat.of ℤ ℤ)).hom 1

theorem cylinderChain_def (w : Homotopy x y) :
    w.cylinderChain =
      (SingularCube.orderedChain (X := TopCat.of X) w.cylinderSquare (ModuleCat.of ℤ ℤ)).hom 1 :=
  (rfl)

/-- The chain of a cylinder pushed forward along `g : C(X, Y)` is the push-forward along `g` of
its chain: if `V p = g (v p)` for every `p`, then `g` maps `v.cylinderChain` to
`V.cylinderChain`. -/
theorem singularChains_map_f_cylinderChain {Y : Type} [TopologicalSpace Y]
    {x' y' : C(AddCircle (1 : ℝ), Y)} (g : C(X, Y)) {v : Homotopy x y} {V : Homotopy x' y'}
    (hV : ∀ p, V p = g (v p)) :
    ((singularChains ℤ).map (TopCat.ofHom g)).f 2 v.cylinderChain = V.cylinderChain := by
  rw [cylinderChain_def, cylinderChain_def, cylinderSquare_eq_comp g hV]
  exact congrArg (fun φ ↦ φ.hom (1 : ℤ))
    (SingularCube.orderedChain_naturality (X := TopCat.of X) v.cylinderSquare
      (ModuleCat.of ℤ ℤ) (TopCat.ofHom g))

/-- **The boundary of the chain of a cylinder** from `x` to `y` is the circuit chain of `y` minus
that of `x`. -/
@[simp]
theorem d_cylinderChain (w : Homotopy x y) :
    ((singularChains ℤ).obj (TopCat.of X)).d 2 1 w.cylinderChain =
      y.circuitChain - x.circuitChain := by
  have h := congrArg (fun g ↦ g.hom (1 : ℤ))
    (SingularCube.orderedChain_boundary (X := TopCat.of X) w.cylinderSquare (ModuleCat.of ℤ ℤ))
  rw [Fin.sum_univ_two, face_one_one_cylinderSquare, sub_self, smul_zero, add_zero, Fin.val_zero,
    pow_zero, one_smul, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sub,
    LinearMap.sub_apply] at h
  rw [cylinderChain_def]
  refine h.trans ?_
  rw [SingularCube.orderedChain_one, SingularCube.orderedChain_one, circuitChain_eq_pathChain,
    circuitChain_eq_pathChain]
  congr 5 <;> ext t <;> simp

/-- The ordered triangulation of the raw chain of the square of a cylinder is its chain. -/
private theorem orderedTriangulation_cylinderSquare (w : Homotopy x y) :
    ((orderedTriangulationNatTrans ℤ).app (TopCat.of X)).f 2
      (rawCubicalChainOfCube (X := TopCat.of X) w.cylinderSquare) = w.cylinderChain :=
  orderedTriangulationNatTrans_app_f_rawCubicalChainOfCube_of_even (by decide) _

/-! ### The chain of a constant cylinder -/

/-- The square of the constant cylinder `Homotopy.refl z` does not depend on its first
coordinate. -/
private theorem isDegenerate_cylinderSquare_refl (z : C(AddCircle (1 : ℝ), X)) :
    (Homotopy.refl z).cylinderSquare.IsDegenerate :=
  SingularCube.isDegenerate_iff.2 ⟨0, SingularCube.isDegenerateAt_iff.2 fun v s ↦ by
    rw [cylinderSquare_apply, cylinderSquare_apply, refl_apply, refl_apply,
      Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]⟩

/-- The square of the constant cylinder `Homotopy.refl z` is a raw cubical cycle. -/
private theorem d_rawCubicalChainOfCube_cylinderSquare_refl (z : C(AddCircle (1 : ℝ), X)) :
    ((rawCubicalChainComplex ℤ).obj (TopCat.of X)).d 2 1
      (rawCubicalChainOfCube (X := TopCat.of X) (Homotopy.refl z).cylinderSquare) = 0 := by
  have h0 : SingularCube.face 0 0 (Homotopy.refl z).cylinderSquare =
      SingularCube.face 0 1 (Homotopy.refl z).cylinderSquare := by
    ext v
    simp [Fin.insertNth_zero']
  simp [Fin.sum_univ_two, h0, face_one_one_cylinderSquare]

/-- **The chain of a constant cylinder is a boundary**: the chain of `Homotopy.refl z`, whose
square does not depend on the homotopy parameter, is the boundary of a singular `3`-chain. -/
theorem exists_d_eq_cylinderChain_refl (z : C(AddCircle (1 : ℝ), X)) :
    ∃ b : ((singularChains ℤ).obj (TopCat.of X)).X 3,
      ((singularChains ℤ).obj (TopCat.of X)).d 3 2 b = (Homotopy.refl z).cylinderChain :=
  ⟨_, ((orderedTriangulationNatTrans_app_f_eq_d_of_isDegenerate (n := 1)
    (isDegenerate_cylinderSquare_refl z)
      (d_rawCubicalChainOfCube_cylinderSquare_refl z)).symm.trans
        (orderedTriangulation_cylinderSquare _))⟩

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
from `x` to `y`, in the group of `singularHomologyFunctor`, where `torusClasses` lives. -/
def cylinderHomologyClass (w w' : Homotopy x y) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X) :=
  ((singularChains ℤ).obj (TopCat.of X)).moduleCatKerHomologyClass (by simp) (w.cylinderCycle w')

/-- The class of two cylinders is the kernel class of their cycle, read in
`((singularChains ℤ).obj (TopCat.of X)).homology 2`, the group in which Tau Ceti's
`HomologicalComplex.moduleCatKerHomologyClass` lands; the two groups agree by definition
(`TauCeti.singularHomologyFunctor_obj_obj`). -/
theorem cylinderHomologyClass_def (w w' : Homotopy x y) :
    @Eq (((singularChains ℤ).obj (TopCat.of X)).homology 2) (w.cylinderHomologyClass w')
      (((singularChains ℤ).obj (TopCat.of X)).moduleCatKerHomologyClass (by simp)
        (w.cylinderCycle w')) :=
  (rfl)

-- The class lives in the group of `singularHomologyFunctor` and `cylinderHomologyClass_def` reads
-- it in `homology 2`, where Tau Ceti's kernel class map lands. The two groups agree by
-- definition (`TauCeti.singularHomologyFunctor_obj_obj`), so the closing `exact h` of the
-- proofs of `cylinderHomologyClass_self`, `cylinderHomologyClass_add_cylinderHomologyClass` and
-- `cylinderHomologyClass_eq_zero_iff` moves a statement proved in `homology 2` to that group.

@[simp]
theorem cylinderHomologyClass_self (w : Homotopy x y) : w.cylinderHomologyClass w = 0 := by
  have h := (cylinderHomologyClass_def w w).trans
    ((congrArg _ (cylinderCycle_self w)).trans (map_zero _))
  exact h

/-- The classes of two pairs of cylinders add up along the middle one. -/
theorem cylinderHomologyClass_add_cylinderHomologyClass (w w' w'' : Homotopy x y) :
    w.cylinderHomologyClass w' + w'.cylinderHomologyClass w'' = w.cylinderHomologyClass w'' := by
  have h := (map_add (((singularChains ℤ).obj (TopCat.of X)).moduleCatKerHomologyClass
    (ChainComplex.next_nat_succ 1)) (w.cylinderCycle w') (w'.cylinderCycle w'')).symm.trans
      (congrArg _ (cylinderCycle_add_cylinderCycle w w' w''))
  exact h

/-- Exchanging two cylinders negates their class. -/
theorem cylinderHomologyClass_swap (w w' : Homotopy x y) :
    w'.cylinderHomologyClass w = -w.cylinderHomologyClass w' := by
  rw [eq_neg_iff_add_eq_zero, add_comm, cylinderHomologyClass_add_cylinderHomologyClass,
    cylinderHomologyClass_self]

/-- **The class of two cylinders vanishes exactly when their chains differ by a boundary.** -/
theorem cylinderHomologyClass_eq_zero_iff {w w' : Homotopy x y} :
    w.cylinderHomologyClass w' = 0 ↔
      ∃ b : ((singularChains ℤ).obj (TopCat.of X)).X 3,
        ((singularChains ℤ).obj (TopCat.of X)).d 3 2 b = w.cylinderChain - w'.cylinderChain := by
  have h : ((singularChains ℤ).obj (TopCat.of X)).moduleCatKerHomologyClass
      (ChainComplex.next_nat_succ 1) (w.cylinderCycle w') = 0 ↔
      ∃ b : ((singularChains ℤ).obj (TopCat.of X)).X 3,
        ((singularChains ℤ).obj (TopCat.of X)).d 3 2 b = w.cylinderChain - w'.cylinderChain := by
    rw [HomologicalComplex.moduleCatKerHomologyClass_apply,
      HomologicalComplex.moduleCat_homologyπ_eq_zero_iff_exists_d_eq _ (m := 3)
        (ChainComplex.prev ℕ 2),
      HomologicalComplex.iCycles_moduleCatCyclesMk, coe_cylinderCycle]
  exact h

/-- **A singular `3`-cube whose faces are squares of cylinders gives a relation between their
chains**: if the faces of `K` at `0` and `1` in its first coordinate are the squares of `w₀₀`
and `w₀₁`, those in its second coordinate the squares of `w₁₀` and `w₁₁`, and its two faces in
its third coordinate agree, then the chain `w₀₀ - w₀₁ - w₁₀ + w₁₁` is the boundary of a singular
`3`-chain. The cylinders need not have common ends. -/
theorem exists_d_eq_cylinderChain_of_face
    {a₀₀ b₀₀ a₀₁ b₀₁ a₁₀ b₁₀ a₁₁ b₁₁ : C(AddCircle (1 : ℝ), X)}
    (K : SingularCube X 3) (w₀₀ : Homotopy a₀₀ b₀₀) (w₀₁ : Homotopy a₀₁ b₀₁)
    (w₁₀ : Homotopy a₁₀ b₁₀) (w₁₁ : Homotopy a₁₁ b₁₁)
    (h₀₀ : SingularCube.face 0 0 K = w₀₀.cylinderSquare)
    (h₀₁ : SingularCube.face 0 1 K = w₀₁.cylinderSquare)
    (h₁₀ : SingularCube.face 1 0 K = w₁₀.cylinderSquare)
    (h₁₁ : SingularCube.face 1 1 K = w₁₁.cylinderSquare)
    (hseam : SingularCube.face 2 1 K = SingularCube.face 2 0 K) :
    ∃ b : ((singularChains ℤ).obj (TopCat.of X)).X 3,
      ((singularChains ℤ).obj (TopCat.of X)).d 3 2 b =
        w₀₀.cylinderChain - w₀₁.cylinderChain - w₁₀.cylinderChain + w₁₁.cylinderChain := by
  refine ⟨((orderedTriangulationNatTrans ℤ).app (TopCat.of X)).f 3
    (rawCubicalChainOfCube (X := TopCat.of X) K), ?_⟩
  rw [← ConcreteCategory.comp_apply, HomologicalComplex.Hom.comm, ConcreteCategory.comp_apply,
    rawCubicalChainComplex_d_rawCubicalChainOfCube, ← orderedTriangulation_cylinderSquare w₀₀,
    ← orderedTriangulation_cylinderSquare w₀₁, ← orderedTriangulation_cylinderSquare w₁₀,
    ← orderedTriangulation_cylinderSquare w₁₁]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h₀₀,
    h₀₁, h₁₀, h₁₁, hseam, sub_self, smul_zero, add_zero, Fin.val_zero, Fin.val_one, pow_zero,
    pow_one, neg_one_smul, ← map_add, ← map_sub]
  congr 1
  abel

/-! ### Cylinders homotopic relative to their ends -/

section HomotopicRel

variable {w w' : Homotopy x y}
  (F : w.toContinuousMap.HomotopyRel w'.toContinuousMap ({0, 1} ×ˢ Set.univ))

/-- The faces of the cube `SingularCube.prism F.toHomotopy stdCylinderSquare` across the seam
`t = 0`, `t = 1` agree. -/
private theorem face_two_one_prism_stdCylinderSquare :
    SingularCube.face 2 1 (SingularCube.prism F.toHomotopy stdCylinderSquare) =
      SingularCube.face 2 0 (SingularCube.prism F.toHomotopy stdCylinderSquare) := by
  rw [show (2 : Fin 3) = (1 : Fin 2).succ from rfl, SingularCube.face_succ_prism,
    SingularCube.face_succ_prism, face_one_one_stdCylinderSquare]

/-- The faces of the cube at the ends `s = 0`, `s = 1` do not depend on `r`: they are the squares
of the constant cylinders at the loops `w.curry t`. -/
private theorem face_one_prism_stdCylinderSquare {t : I} (ht : t ∈ ({0, 1} : Set I)) :
    SingularCube.face 1 t (SingularCube.prism F.toHomotopy stdCylinderSquare) =
      (Homotopy.refl (w.curry t)).cylinderSquare := by
  ext v
  rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, SingularCube.face_succ_prism,
    SingularCube.prism_apply, face_zero_stdCylinderSquare_apply, cylinderSquare_apply, refl_apply,
    curry_apply]
  exact F.eq_fst (v 0) (x := (t, AddCircle.ofUnitInterval 1 (v 1)))
    (Set.mk_mem_prod ht (Set.mem_univ _))

include F in
/-- **The chains of two cylinders homotopic relative to their ends differ by a boundary.** -/
theorem exists_d_eq_cylinderChain_sub_of_homotopyRel :
    ∃ b : ((singularChains ℤ).obj (TopCat.of X)).X 3,
      ((singularChains ℤ).obj (TopCat.of X)).d 3 2 b = w.cylinderChain - w'.cylinderChain := by
  -- The end faces are squares of constant cylinders, whose chains are boundaries.
  obtain ⟨b₀, hb₀⟩ := exists_d_eq_cylinderChain_refl (w.curry 0)
  obtain ⟨b₁, hb₁⟩ := exists_d_eq_cylinderChain_refl (w.curry 1)
  obtain ⟨b, hb⟩ := exists_d_eq_cylinderChain_of_face
    (SingularCube.prism F.toHomotopy stdCylinderSquare) w w' (.refl (w.curry 0))
    (.refl (w.curry 1)) (by rw [SingularCube.face_zero_prism, cylinderSquare_def])
    (by rw [SingularCube.face_one_prism, cylinderSquare_def])
    (face_one_prism_stdCylinderSquare F (by simp)) (face_one_prism_stdCylinderSquare F (by simp))
    (face_two_one_prism_stdCylinderSquare F)
  refine ⟨b + b₀ - b₁, ?_⟩
  rw [map_sub, map_add, hb, hb₀, hb₁]
  abel

end HomotopicRel

/-- **Cylinders homotopic relative to their ends have one class in `H₂`**: if two cylinders `w w'`
from `x` to `y` are homotopic by a homotopy fixing the two ends `{0, 1} × AddCircle 1`, then
`w.cylinderHomologyClass w' = 0`. -/
theorem cylinderHomologyClass_eq_zero_of_homotopic {w w' : Homotopy x y}
    (h : w.Homotopic w') : w.cylinderHomologyClass w' = 0 :=
  let ⟨F⟩ := homotopic_def.1 h
  cylinderHomologyClass_eq_zero_iff.2 (exists_d_eq_cylinderChain_sub_of_homotopyRel F)

/-! ### Concatenation of cylinders -/

section Trans

variable (w : Homotopy x y) (w' : Homotopy y z)

/-- The value of the concatenation `w.trans w'` at the point of `stdTransCube` over `v`. -/
private theorem trans_comp_stdTransCube_apply (v : Fin 3 → I) :
    (w.trans w').toContinuousMap.comp stdTransCube v = w.trans w' (stdTransCube v) :=
  (rfl)

private theorem face_zero_zero_trans_comp_stdTransCube :
    SingularCube.face 0 0 ((w.trans w').toContinuousMap.comp stdTransCube) =
      (w.trans w').cylinderSquare := by
  ext v
  rw [SingularCube.face_apply, trans_comp_stdTransCube_apply, cylinderSquare_apply]
  congr 1
  refine Prod.ext (Subtype.ext ?_) ?_
  · simp [Fin.insertNth_zero']
  · rw [stdTransCube_apply_snd, Fin.insertNth_zero', ← Fin.succ_one_eq_two, Fin.cons_succ]

private theorem face_zero_one_trans_comp_stdTransCube :
    SingularCube.face 0 1 ((w.trans w').toContinuousMap.comp stdTransCube) = w'.cylinderSquare := by
  ext v
  rw [SingularCube.face_apply, trans_comp_stdTransCube_apply, cylinderSquare_apply, trans_apply]
  split_ifs with h
  · -- The point lies on the middle circle, where `w` ends and `w'` starts.
    have hv : v 0 = 0 := by
      simp [Fin.insertNth_zero'] at h
      exact Subtype.ext (by rw [Set.Icc.coe_zero]; linarith [(v 0).property.1])
    rw [hv, apply_zero, ← apply_one w]
    congr 2
    ext
    simp [Fin.insertNth_zero', hv]
  · congr 2
    ext
    simp [Fin.insertNth_zero']
    ring

private theorem face_one_zero_trans_comp_stdTransCube :
    SingularCube.face 1 0 ((w.trans w').toContinuousMap.comp stdTransCube) = w.cylinderSquare := by
  ext v
  rw [SingularCube.face_apply, trans_comp_stdTransCube_apply, cylinderSquare_apply, trans_apply]
  split_ifs with h
  · congr 2
    ext
    simp [Fin.insertNth_apply_below]
    ring
  · simp [Fin.insertNth_apply_below] at h
    linarith [(v 0).property.2]

private theorem face_one_one_trans_comp_stdTransCube :
    SingularCube.face 1 1 ((w.trans w').toContinuousMap.comp stdTransCube) =
      (Homotopy.refl z).cylinderSquare := by
  ext v
  rw [SingularCube.face_apply, trans_comp_stdTransCube_apply, cylinderSquare_apply, trans_apply]
  split_ifs with h
  · simp at h
    norm_num at h
  · rw [refl_apply, ← apply_one w']
    congr 2
    ext
    simp
    ring

/-- **The chain of a concatenation is the sum of the chains up to a boundary**: for cylinders `w`
from `x` to `y` and `w'` from `y` to `z`, the chain of `w.trans w'` minus those of `w` and `w'` is
the boundary of a singular `3`-chain. -/
theorem exists_d_eq_cylinderChain_trans_sub :
    ∃ b : ((singularChains ℤ).obj (TopCat.of X)).X 3,
      ((singularChains ℤ).obj (TopCat.of X)).d 3 2 b =
        (w.trans w').cylinderChain - w.cylinderChain - w'.cylinderChain := by
  -- The face at `s = 1` is the square of the constant cylinder at `z`, whose chain is a boundary.
  obtain ⟨b, hb⟩ := exists_d_eq_cylinderChain_refl z
  obtain ⟨c, hc⟩ := exists_d_eq_cylinderChain_of_face
    ((w.trans w').toContinuousMap.comp stdTransCube) (w.trans w') w' w (.refl z)
    (face_zero_zero_trans_comp_stdTransCube w w') (face_zero_one_trans_comp_stdTransCube w w')
    (face_one_zero_trans_comp_stdTransCube w w') (face_one_one_trans_comp_stdTransCube w w')
    (by rw [SingularCube.face_comp, SingularCube.face_comp, face_two_one_stdTransCube])
  refine ⟨c - b, ?_⟩
  rw [map_sub, hc, hb]
  abel

end Trans

/-- **Concatenation is additive on classes**: for cylinders `w₁ w₂` from `x` to `y` and `v₁ v₂`
from `y` to `z`, the class of the concatenations `w₁.trans v₁` and `w₂.trans v₂` is the sum of the
class of `w₁ w₂` and that of `v₁ v₂`. -/
theorem cylinderHomologyClass_trans_trans (w₁ w₂ : Homotopy x y) (v₁ v₂ : Homotopy y z) :
    (w₁.trans v₁).cylinderHomologyClass (w₂.trans v₂) =
      w₁.cylinderHomologyClass w₂ + v₁.cylinderHomologyClass v₂ := by
  obtain ⟨b₁, hb₁⟩ := exists_d_eq_cylinderChain_trans_sub w₁ v₁
  obtain ⟨b₂, hb₂⟩ := exists_d_eq_cylinderChain_trans_sub w₂ v₂
  set κ := ((singularChains ℤ).obj (TopCat.of X)).moduleCatKerHomologyClass
    (ChainComplex.next_nat_succ 1)
  have h : κ ((w₁.trans v₁).cylinderCycle (w₂.trans v₂)) =
      κ (w₁.cylinderCycle w₂) + κ (v₁.cylinderCycle v₂) := by
    rw [← sub_eq_zero, ← map_add, ← map_sub, HomologicalComplex.moduleCatKerHomologyClass_apply,
      HomologicalComplex.moduleCat_homologyπ_eq_zero_iff_exists_d_eq _ (m := 3)
        (ChainComplex.prev ℕ 2),
      HomologicalComplex.iCycles_moduleCatCyclesMk]
    refine ⟨b₁ - b₂, ?_⟩
    rw [map_sub, hb₁, hb₂, Submodule.coe_sub, Submodule.coe_add, coe_cylinderCycle,
      coe_cylinderCycle, coe_cylinderCycle]
    abel
  -- `h` is read in `homology 2`, the goal in the group of `singularHomologyFunctor`; the two
  -- agree by definition (`TauCeti.singularHomologyFunctor_obj_obj`).
  exact h

/-! ### Reversal of cylinders -/

/-- **Reversal is compatible with classes**: for cylinders `w w'` from `x` to `y`, the class of
the reversed cylinders `w.symm w'.symm` is that of `w' w`. -/
theorem cylinderHomologyClass_symm_symm (w w' : Homotopy x y) :
    w.symm.cylinderHomologyClass w'.symm = w'.cylinderHomologyClass w := by
  have h₀ (v : Homotopy x y) := cylinderHomologyClass_eq_zero_of_homotopic
    (Homotopic.trans_symm v)
  have h := cylinderHomologyClass_trans_trans w w' w.symm w'.symm
  rw [← cylinderHomologyClass_add_cylinderHomologyClass _ (Homotopy.refl x), h₀,
    cylinderHomologyClass_swap, h₀, neg_zero, add_zero, eq_comm] at h
  rw [cylinderHomologyClass_swap w w']
  exact eq_neg_of_add_eq_zero_right h

/-! ### Cylinders pushed forward along a map -/

/-- **Classes of cylinders are natural**: if the cylinders `W W'` of `Y` are the push-forwards
along `g : C(X, Y)` of the cylinders `w w'` of `X`, then the class of `W W'` is the push-forward
along `g` of the class of `w w'`. -/
theorem singularHomologyMap_cylinderHomologyClass {Y : Type} [TopologicalSpace Y]
    {x' y' : C(AddCircle (1 : ℝ), Y)} (g : C(X, Y)) {w w' : Homotopy x y}
    {W W' : Homotopy x' y'} (hW : ∀ p, W p = g (w p)) (hW' : ∀ p, W' p = g (w' p)) :
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom g)).hom (w.cylinderHomologyClass w') =
      W.cylinderHomologyClass W' := by
  -- `h` is read in `homology 2` with Tau Ceti's `singularHomologyMap`, where the kernel class map
  -- and its naturality live; the goal uses the functor's map on the functor's group. The two agree
  -- by definition (`TauCeti.singularHomologyFunctor_obj_obj`,
  -- `ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map`).
  have h : ContinuousMap.singularHomologyMap ℤ 2 g (w.cylinderHomologyClass w') =
      W.cylinderHomologyClass W' := by
    rw [cylinderHomologyClass_def, cylinderHomologyClass_def,
      HomologicalComplex.homologyMap_moduleCatKerHomologyClass]
    congr 1
    refine Subtype.ext ?_
    simp only [coe_cylinderCycle, map_sub, singularChains_map_f_cylinderChain g hW,
      singularChains_map_f_cylinderChain g hW']
  exact h

end Homotopy

end ContinuousMap

/-! ### The torus glued from two cylinders -/

namespace SymplecticGeometry

/-- The loop `t ↦ (0, t)` of the torus `AddCircle 1 × AddCircle 1`. -/
private def torusBaseLoop : C(AddCircle (1 : ℝ), AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) :=
  (ContinuousMap.const _ 0).prodMk (ContinuousMap.id _)

private theorem torusBaseLoop_apply (t : AddCircle (1 : ℝ)) : torusBaseLoop t = (0, t) :=
  (rfl)

/-- The cylinder `(s, t) ↦ ([s], t)` from `torusBaseLoop` to itself, which winds once around the
first circle of the torus `AddCircle 1 × AddCircle 1`. -/
private def torusCylinder : ContinuousMap.Homotopy torusBaseLoop torusBaseLoop where
  toFun p := (AddCircle.ofUnitInterval 1 p.1, p.2)
  map_zero_left t := by simp [torusBaseLoop]
  map_one_left t := by simp [torusBaseLoop]

private theorem torusCylinder_apply (p : I × AddCircle (1 : ℝ)) :
    torusCylinder p = (AddCircle.ofUnitInterval 1 p.1, p.2) :=
  (rfl)

/-- The circle `s ↦ (t ↦ (t, s))` of free loops of the torus, read on `Circle` through
`AddCircle.freeLoopHomeomorphCircle`. The torus that it sweeps out is the identity. -/
private def torusFreeLoop :
    C(UnitAddCircle, C(Circle, AddCircle (1 : ℝ) × AddCircle (1 : ℝ))) :=
  (AddCircle.freeLoopHomeomorphCircle _).toContinuousMap.comp
    (ContinuousMap.curry ContinuousMap.prodSwap)

/-- **The class of the winding cylinder is the class of the parameter torus.** -/
private theorem cylinderHomologyClass_torusCylinder :
    torusCylinder.cylinderHomologyClass (ContinuousMap.Homotopy.refl torusBaseLoop) =
      addCircleProdFundamentalClass 1 1 := by
  set Λ := (genLoopEquivOfUnique (Fin 1)).symm
    ((AddCircle.zsmulLoop 1 0 1).map torusFreeLoop.continuous)
  have hz (t : I) : AddCircle.zsmulLoop 1 0 1 t = ((t : ℝ) : UnitAddCircle) := by
    rw [AddCircle.zsmulLoop_zero_apply_eq_coe, Int.cast_one, one_mul, one_mul]
  have hΛ (t : I) : torusFreeLoop (t : ℝ) = Λ (fun _ ↦ t) := by
    simp [Λ, GenLoop.genLoopEquivOfUnique_symm_apply, Path.map_coe, hz]
  have hmap : freeLoopTorusMap torusFreeLoop = ContinuousMap.id _ := by
    ext ⟨t, s⟩ <;> simp [torusFreeLoop]
  have hcube :
      freeLoopTorusCube (Λ : SingularCube C(Circle, _) 1) = torusCylinder.cylinderSquare := by
    ext z <;> simp only [freeLoopTorusCube_apply, GenLoop.coe_coe, ← hΛ] <;>
      simp [torusFreeLoop, torusCylinder_apply, homeomorphCircle_symm_unitToCircle]
  have h := (freeLoopTorusClassHom_ofMul_mk Λ).symm.trans
    (freeLoopTorusClassHom_ofMul_mk_eq_singularHomologyMap Λ torusFreeLoop hΛ)
  simp only [hmap, ContinuousMap.singularHomologyMap_id, hcube,
    HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk,
    ContinuousMap.Homotopy.orderedTriangulation_cylinderSquare] at h
  have hu : torusCylinder.cylinderCycle (ContinuousMap.Homotopy.refl torusBaseLoop) =
      ⟨torusCylinder.cylinderChain, by simp⟩ -
        ⟨(ContinuousMap.Homotopy.refl torusBaseLoop).cylinderChain, by simp⟩ :=
    Subtype.ext (by simp)
  have hrefl : ((singularChains ℤ).obj (TopCat.of _)).moduleCatKerHomologyClass
      (ChainComplex.next_nat_succ 1)
      ⟨(ContinuousMap.Homotopy.refl torusBaseLoop).cylinderChain, by simp⟩ = 0 := by
    rw [HomologicalComplex.moduleCatKerHomologyClass_apply,
      HomologicalComplex.moduleCat_homologyπ_eq_zero_iff_exists_d_eq _ (m := 3)
        (ChainComplex.prev ℕ 2), HomologicalComplex.iCycles_moduleCatCyclesMk]
    exact ContinuousMap.Homotopy.exists_d_eq_cylinderChain_refl torusBaseLoop
  rw [ContinuousMap.Homotopy.cylinderHomologyClass_def, hu, map_sub, hrefl, sub_zero,
    HomologicalComplex.moduleCatKerHomologyClass_apply, ← h]

end SymplecticGeometry

namespace ContinuousMap.Homotopy

/-- **The class of a cylinder from a loop to itself is the class of its torus.** Let `w` be a
cylinder from `x` to itself and `f : AddCircle 1 × AddCircle 1 → X` the torus that it closes up
to, with the homotopy parameter as first coordinate and the loop coordinate as second:
`f ([s], t) = w (s, t)`. Then the class of the cycle `w.cylinderChain - (refl x).cylinderChain`
is the push-forward along `f` of the class `TauCeti.addCircleProdFundamentalClass 1 1` of the
parameter torus. -/
theorem cylinderHomologyClass_refl_eq_singularHomologyMap (w : Homotopy x x)
    (f : C(AddCircle (1 : ℝ) × AddCircle (1 : ℝ), X))
    (hf : ∀ (s : I) (t : AddCircle (1 : ℝ)), f (AddCircle.ofUnitInterval 1 s, t) = w (s, t)) :
    w.cylinderHomologyClass (refl x) =
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom f)).hom (addCircleProdFundamentalClass 1 1) := by
  rw [← SymplecticGeometry.cylinderHomologyClass_torusCylinder]
  refine (singularHomologyMap_cylinderHomologyClass f (fun p ↦ ?_) (fun p ↦ ?_)).symm
  · rw [SymplecticGeometry.torusCylinder_apply, hf]
  · have h0 := hf 0 p.2
    rw [AddCircle.ofUnitInterval_zero, apply_zero] at h0
    rw [refl_apply, refl_apply, SymplecticGeometry.torusBaseLoop_apply, h0]

/-- **The class of two cylinders is that of a cylinder from a loop to itself**: for cylinders
`w w'` from `x` to `y`, the class of `w` followed by `w'` reversed against the constant cylinder at
`x` is the class of `w w'`. -/
theorem cylinderHomologyClass_trans_symm_refl (w w' : Homotopy x y) :
    (w.trans w'.symm).cylinderHomologyClass (refl x) = w.cylinderHomologyClass w' := by
  have h := cylinderHomologyClass_trans_trans w w' w'.symm w'.symm
  rw [cylinderHomologyClass_self, add_zero] at h
  rw [← cylinderHomologyClass_add_cylinderHomologyClass _ (w'.trans w'.symm), h,
    cylinderHomologyClass_eq_zero_of_homotopic (Homotopic.trans_symm w'), add_zero]

/-- **Prefixing a cylinder from a loop to itself adds its class**: for a cylinder `u` from `x` to
itself and a cylinder `w` from `x` to `y`, the class of `u.trans w` against `w` is the class of `u`
against the constant cylinder at `x`. -/
theorem cylinderHomologyClass_trans_self (u : Homotopy x x) (w : Homotopy x y) :
    (u.trans w).cylinderHomologyClass w = u.cylinderHomologyClass (refl x) := by
  rw [← cylinderHomologyClass_add_cylinderHomologyClass _ ((refl x).trans w),
    cylinderHomologyClass_trans_trans, cylinderHomologyClass_self, add_zero,
    cylinderHomologyClass_eq_zero_of_homotopic (Homotopic.refl_trans w), add_zero]

/-- **The class of two cylinders is the class of the torus glued from them.** Let `w w'` be
cylinders from `x` to `y`, and let `f : AddCircle 1 × AddCircle 1 → X` be the torus glued from
`w` followed by `w'` reversed, with the homotopy parameter as first coordinate and the loop
coordinate as second: `f ([s], t) = (w.trans w'.symm) (s, t)`. Then the class of the cycle
`w.cylinderChain - w'.cylinderChain` is the push-forward along `f` of the class
`TauCeti.addCircleProdFundamentalClass 1 1` of the parameter torus, the cross product of the
circuit class of the first circle with that of the second, with no sign. -/
theorem cylinderHomologyClass_eq_singularHomologyMap (w w' : Homotopy x y)
    (f : C(AddCircle (1 : ℝ) × AddCircle (1 : ℝ), X))
    (hf : ∀ (s : I) (t : AddCircle (1 : ℝ)),
      f (AddCircle.ofUnitInterval 1 s, t) = w.trans w'.symm (s, t)) :
    w.cylinderHomologyClass w' =
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom f)).hom (addCircleProdFundamentalClass 1 1) := by
  rw [← cylinderHomologyClass_trans_symm_refl]
  exact cylinderHomologyClass_refl_eq_singularHomologyMap _ f hf

/-! ### Cylinders from a loop to itself and the torus classes of loops of free loops -/

/-- Every element of the fundamental group of the free loop space `C(Circle, X)` at the loop that
`x` gives there is the class of the loop of free loops `s ↦ w (s, ·)` of a cylinder `w` from `x`
to itself, moved from `AddCircle 1` to `Circle` through `AddCircle.freeLoopHomeomorphCircle`. -/
theorem homeomorphEquiv_toHomotopyGroup_surjective :
    Function.Surjective fun w : Homotopy x x ↦
      HomotopyGroup.homeomorphEquiv (AddCircle.freeLoopHomeomorphCircle X) x w.toHomotopyGroup :=
  (Equiv.surjective _).comp toHomotopyGroup_surjective

/-- **Cylinders from a loop to itself and Tau Ceti's torus classes.** For a cylinder `w` from `x`
to itself, the torus class `TauCeti.freeLoopTorusClassHom` of the loop of free loops
`s ↦ w (s, ·)`, moved to `Circle` through `AddCircle.freeLoopHomeomorphCircle`, is minus the
class of the cycle `w.cylinderChain - (refl x).cylinderChain`.

The sign comes from the orientations of the two tori. The classes of cylinders are oriented with
the homotopy parameter as first coordinate and the loop coordinate as second
(`ContinuousMap.Homotopy.cylinderHomologyClass_refl_eq_singularHomologyMap`), while Tau Ceti's
swept torus `TauCeti.freeLoopTorusMap` puts the loop coordinate first; swapping the two circles
negates the class of the parameter torus
(`TauCeti.singularHomologyMap_prodSwap_addCircleProdFundamentalClass`). -/
theorem freeLoopTorusClassHom_homeomorphEquiv_toHomotopyGroup (w : Homotopy x x) :
    freeLoopTorusClassHom X _ (Additive.ofMul (HomotopyGroup.homeomorphEquiv
        (AddCircle.freeLoopHomeomorphCircle X) x w.toHomotopyGroup)) =
      -w.cylinderHomologyClass (refl x) := by
  set e := AddCircle.freeLoopHomeomorphCircle X
  obtain ⟨ℓ, hℓ⟩ := GenLoop.exists_unitAddCircle_apply_eq (equivGenLoop w)
  rw [HomotopyGroup.homeomorphEquiv_apply, toHomotopyGroup_def, HomotopyGroup.map_mk]
  refine (freeLoopTorusClassHom_ofMul_mk_eq_singularHomologyMap _ (e.toContinuousMap.comp ℓ)
    fun t ↦ by simp [hℓ]).trans ?_
  -- Tau Ceti's `freeLoopTorusClassHom_ofMul_mk_eq_singularHomologyMap` and
  -- `singularHomologyMap_prodSwap_addCircleProdFundamentalClass` are equations in `homology 2`, so
  -- `h` is proved there; the closing `exact h` moves it to the group of `singularHomologyFunctor`,
  -- which agrees with `homology 2` by definition (`TauCeti.singularHomologyFunctor_obj_obj`).
  have h : ContinuousMap.singularHomologyMap ℤ 2 (freeLoopTorusMap (e.toContinuousMap.comp ℓ))
        (addCircleProdFundamentalClass 1 1) =
      -ContinuousMap.singularHomologyMap ℤ 2
        ((freeLoopTorusMap (e.toContinuousMap.comp ℓ)).comp prodSwap)
        (addCircleProdFundamentalClass 1 1) := by
    rw [ContinuousMap.singularHomologyMap_comp,
      singularHomologyMap_prodSwap_addCircleProdFundamentalClass, map_neg, neg_neg]
  rw [cylinderHomologyClass_refl_eq_singularHomologyMap w
    ((freeLoopTorusMap (e.toContinuousMap.comp ℓ)).comp prodSwap) fun s t ↦ ?_]
  · exact h
  rw [ContinuousMap.comp_apply, prodSwap_apply, freeLoopTorusMap_comp_freeLoopHomeomorphCircle]
  simp [hℓ]

/-- **Conjugating a cylinder from a loop to itself keeps its class.** For a cylinder `v` from `x`
to `y` and a cylinder `w` from `y` to itself, the cylinder `v` followed by `w` and then by `v`
reversed, from `x` to itself, has against the constant cylinder at `x` the class that `w` has
against the constant cylinder at `y`. -/
theorem cylinderHomologyClass_trans_trans_symm_refl (v : Homotopy x y) (w : Homotopy y y) :
    (v.trans (w.trans v.symm)).cylinderHomologyClass (refl x) =
      w.cylinderHomologyClass (refl y) := by
  have h₀ : (v.trans ((refl y).trans v.symm)).cylinderHomologyClass (refl x) = 0 :=
    cylinderHomologyClass_eq_zero_of_homotopic
      ((Homotopic.hcomp (Homotopic.refl v) (Homotopic.refl_trans v.symm)).trans
        (Homotopic.trans_symm v))
  rw [← cylinderHomologyClass_add_cylinderHomologyClass _ (v.trans ((refl y).trans v.symm)), h₀,
    add_zero, cylinderHomologyClass_trans_trans, cylinderHomologyClass_trans_trans,
    cylinderHomologyClass_self, cylinderHomologyClass_self, zero_add, add_zero]

/-- Reversing a cylinder from a loop to itself negates its class against the constant
cylinder. -/
theorem cylinderHomologyClass_symm_refl (w : Homotopy x x) :
    w.symm.cylinderHomologyClass (refl x) = -w.cylinderHomologyClass (refl x) :=
  calc w.symm.cylinderHomologyClass (refl x)
      _ = w.symm.cylinderHomologyClass (refl x).symm := by rw [Homotopy.symm_refl]
      _ = (refl x).cylinderHomologyClass w := cylinderHomologyClass_symm_symm _ _
      _ = -w.cylinderHomologyClass (refl x) := cylinderHomologyClass_swap _ _

/-- **The torus classes at a loop are the classes of its self-cylinders.** A class of `H₂(X; ℤ)`
is the torus class `TauCeti.freeLoopTorusClassHom` of a loop of free loops at `x`, read on
`Circle` through `AddCircle.freeLoopHomeomorphCircle`, exactly when it is the class of a cylinder
from `x` to itself against the constant cylinder at `x`. -/
theorem mem_range_freeLoopTorusClassHom_iff {h} :
    h ∈ (freeLoopTorusClassHom X (AddCircle.freeLoopHomeomorphCircle X x)).range ↔
      ∃ w : Homotopy x x, w.cylinderHomologyClass (refl x) = h := by
  refine ⟨?_, fun ⟨w, hw⟩ ↦ ?_⟩
  · rintro ⟨g, rfl⟩
    obtain ⟨w, hw⟩ := homeomorphEquiv_toHomotopyGroup_surjective (x := x) (Additive.toMul g)
    refine ⟨w.symm, ?_⟩
    rw [cylinderHomologyClass_symm_refl, ← freeLoopTorusClassHom_homeomorphEquiv_toHomotopyGroup]
    exact congrArg _ (congrArg Additive.ofMul hw)
  · refine ⟨Additive.ofMul (HomotopyGroup.homeomorphEquiv
      (AddCircle.freeLoopHomeomorphCircle X) x w.symm.toHomotopyGroup), ?_⟩
    rw [freeLoopTorusClassHom_homeomorphEquiv_toHomotopyGroup, cylinderHomologyClass_symm_refl,
      neg_neg, hw]

/-! ### Reading the torus of a cylinder in the other direction -/

/-- **Transposing a cylinder negates its class.** Let `w` be a cylinder from `x` to itself and `v`
a cylinder from `y` to itself that is `w` with its two coordinates exchanged:
`v (s, [t]) = w (t, [s])`. Then the class of `v` against the constant cylinder at `y` is minus
the class of `w` against the constant cylinder at `x`: the two tori differ by the swap of the
circles, which negates the class of the parameter torus
(`TauCeti.singularHomologyMap_prodSwap_addCircleProdFundamentalClass`). -/
theorem cylinderHomologyClass_refl_eq_neg_of_transpose (w : Homotopy x x) (v : Homotopy y y)
    (h : ∀ s t : I, v (s, AddCircle.ofUnitInterval 1 t) = w (t, AddCircle.ofUnitInterval 1 s)) :
    v.cylinderHomologyClass (refl y) = -w.cylinderHomologyClass (refl x) := by
  let f := w.toContinuousMap.liftAddCircle 1 (by simp)
  -- `ContinuousMap.singularHomologyMap_comp` and
  -- `singularHomologyMap_prodSwap_addCircleProdFundamentalClass` are equations in `homology 2`, so
  -- `key` is proved there; the `exact key` below moves it to the group of
  -- `singularHomologyFunctor`, which agrees with `homology 2` by definition
  -- (`TauCeti.singularHomologyFunctor_obj_obj`).
  have key : ContinuousMap.singularHomologyMap ℤ 2 (f.comp prodSwap)
        (addCircleProdFundamentalClass 1 1) =
      -ContinuousMap.singularHomologyMap ℤ 2 f (addCircleProdFundamentalClass 1 1) := by
    rw [ContinuousMap.singularHomologyMap_comp,
      singularHomologyMap_prodSwap_addCircleProdFundamentalClass, map_neg]
  rw [cylinderHomologyClass_refl_eq_singularHomologyMap w f
      fun s t ↦ ContinuousMap.liftAddCircle_apply_ofUnitInterval _ _ s t,
    cylinderHomologyClass_refl_eq_singularHomologyMap v (f.comp prodSwap) fun s t ↦ ?_]
  · exact key
  obtain ⟨r, rfl⟩ := AddCircle.surjective_ofUnitInterval t
  rw [ContinuousMap.comp_apply, prodSwap_apply, ContinuousMap.liftAddCircle_apply_ofUnitInterval,
    ContinuousMap.Homotopy.coe_toContinuousMap, h]

/-- **The transpose of a cylinder is a cylinder at the loop of its base point.** Let `w` be a
cylinder from `x` to itself, and `ℓ` the loop `[s] ↦ w (s, 0)` that the base point of the loops
traces. Then there is a cylinder from `ℓ` to itself whose class against the constant cylinder at
`ℓ` is minus the class of `w` against the constant cylinder at `x`: the transpose of `w`, by
`ContinuousMap.Homotopy.cylinderHomologyClass_refl_eq_neg_of_transpose`. -/
theorem exists_cylinderHomologyClass_refl_eq_neg (w : Homotopy x x)
    {ℓ : C(AddCircle (1 : ℝ), X)} (hℓ : ∀ s : I, ℓ (AddCircle.ofUnitInterval 1 s) = w (s, 0)) :
    ∃ v : Homotopy ℓ ℓ, v.cylinderHomologyClass (refl ℓ) = -w.cylinderHomologyClass (refl x) := by
  let f := w.toContinuousMap.liftAddCircle 1 (by simp)
  have h0 (t : AddCircle (1 : ℝ)) : f (t, 0) = ℓ t := by
    obtain ⟨r, rfl⟩ := AddCircle.surjective_ofUnitInterval t
    rw [ContinuousMap.liftAddCircle_apply_ofUnitInterval,
      ContinuousMap.Homotopy.coe_toContinuousMap, hℓ]
  let v : Homotopy ℓ ℓ :=
    { toFun := fun p ↦ f (p.2, AddCircle.ofUnitInterval 1 p.1)
      map_zero_left := fun t ↦ by simp only [AddCircle.ofUnitInterval_zero, h0]
      map_one_left := fun t ↦ by simp only [AddCircle.ofUnitInterval_one, h0] }
  exact ⟨v, cylinderHomologyClass_refl_eq_neg_of_transpose w v
    fun s t ↦ ContinuousMap.liftAddCircle_apply_ofUnitInterval _ _ t _⟩

/-- **A cylinder of constant loops has no class.** Let `γ` be a loop at `a` and `B` a cylinder
from the constant loop at `a` to itself that passes, at the time `s`, through the constant loop at
`γ s`. Then the class of `B` against the constant cylinder vanishes: its transpose is the constant
cylinder at the loop `γ.toAddCircle 1`
(`ContinuousMap.Homotopy.cylinderHomologyClass_refl_eq_neg_of_transpose`). -/
theorem cylinderHomologyClass_eq_zero_of_forall_eq_path {a : X} (γ : Path a a)
    (B : Homotopy (ContinuousMap.const (AddCircle (1 : ℝ)) a) (ContinuousMap.const _ a))
    (hB : ∀ p, B p = γ p.1) : B.cylinderHomologyClass (refl _) = 0 := by
  rw [cylinderHomologyClass_refl_eq_neg_of_transpose (refl (γ.toAddCircle 1)) B fun s t ↦ by
      simp only [hB, refl_apply, AddCircle.ofUnitInterval_apply, Path.toAddCircle_apply_mul],
    cylinderHomologyClass_self, neg_zero]

end ContinuousMap.Homotopy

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

/-- Two cylinders from `x` to `y` have one class exactly when their classes against a third
cylinder `w` are equal. -/
theorem mk_eq_mk_iff_cylinderHomologyClass_eq {w₁ w₂ : ContinuousMap.Homotopy x y}
    (w : ContinuousMap.Homotopy x y) :
    mk w₁ = mk w₂ ↔ w₁.cylinderHomologyClass w = w₂.cylinderHomologyClass w := by
  rw [mk_eq_mk_iff, ← ContinuousMap.Homotopy.cylinderHomologyClass_add_cylinderHomologyClass _ w,
    ContinuousMap.Homotopy.cylinderHomologyClass_swap w₂ w, ← sub_eq_add_neg, sub_eq_zero]

/-- **Cylinders homotopic relative to their ends have one class**: if two cylinders `w w'` from `x`
to `y` are homotopic by a homotopy fixing the two ends `{0, 1} × AddCircle 1`, then
`mk w = mk w'`. -/
theorem mk_eq_mk_of_homotopic {w w' : ContinuousMap.Homotopy x y} (h : w.Homotopic w') :
    mk w = mk w' :=
  mk_eq_mk_iff.2 (ContinuousMap.Homotopy.cylinderHomologyClass_eq_zero_of_homotopic h)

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

/-! ### Concatenation of classes -/

variable (x) in
/-- The class of the constant cylinder `Homotopy.refl x` from `x` to itself. -/
def refl : CylinderClass x x :=
  mk (ContinuousMap.Homotopy.refl x)

/-- The class of the constant cylinder at `x` is `refl x`. -/
@[simp]
theorem mk_refl : mk (ContinuousMap.Homotopy.refl x) = refl x :=
  (rfl)

/-- The concatenation of a class of cylinders from `x` to `y` with one from `y` to `z`, induced
by `ContinuousMap.Homotopy.trans`; it is well defined because the chain of a concatenation is the
sum of the chains up to a boundary
(`ContinuousMap.Homotopy.cylinderHomologyClass_trans_trans`). -/
def trans (c : CylinderClass x y) (c' : CylinderClass y z) : CylinderClass x z :=
  Quotient.map₂ (sa := setoid x y) (sb := setoid y z) (sc := setoid x z)
    ContinuousMap.Homotopy.trans (fun _ _ hw _ _ hv ↦ setoid_r.2 (by
      rw [ContinuousMap.Homotopy.cylinderHomologyClass_trans_trans, setoid_r.1 hw, setoid_r.1 hv,
        add_zero]))
    c c'

/-- The class of a concatenation of two cylinders is the concatenation of their classes. -/
@[simp]
theorem mk_trans (w : ContinuousMap.Homotopy x y) (w' : ContinuousMap.Homotopy y z) :
    mk (w.trans w') = (mk w).trans (mk w') :=
  (rfl)

/-- **Concatenation of classes of cylinders is associative.** -/
theorem trans_assoc {x' : C(AddCircle (1 : ℝ), X)} (c : CylinderClass x y) (c' : CylinderClass y z)
    (c'' : CylinderClass z x') : (c.trans c').trans c'' = c.trans (c'.trans c'') := by
  induction c using ind with | h w =>
  induction c' using ind with | h v =>
  induction c'' using ind with | h u =>
  rw [← mk_trans, ← mk_trans, ← mk_trans, ← mk_trans]
  exact mk_eq_mk_of_homotopic (ContinuousMap.Homotopy.Homotopic.trans_assoc w v u)

/-- **The class of the constant cylinder is a left unit** for concatenation. -/
@[simp]
theorem refl_trans (c : CylinderClass x y) : (refl x).trans c = c := by
  induction c using ind with | h w =>
  rw [← mk_refl, ← mk_trans]
  exact mk_eq_mk_of_homotopic (ContinuousMap.Homotopy.Homotopic.refl_trans w)

/-- **The class of the constant cylinder is a right unit** for concatenation. -/
@[simp]
theorem trans_refl (c : CylinderClass x y) : c.trans (refl y) = c := by
  induction c using ind with | h w =>
  rw [← mk_refl, ← mk_trans]
  exact mk_eq_mk_of_homotopic (ContinuousMap.Homotopy.Homotopic.trans_refl w)

/-! ### Reversal of classes -/

/-- The reverse of a class of cylinders from `x` to `y`, a class from `y` to `x`, induced by
`ContinuousMap.Homotopy.symm`; it is well defined by
`ContinuousMap.Homotopy.cylinderHomologyClass_symm_symm`. -/
def symm (c : CylinderClass x y) : CylinderClass y x :=
  Quotient.map (sa := setoid x y) (sb := setoid y x) ContinuousMap.Homotopy.symm
    (fun _ _ hw ↦ setoid_r.2 (by
      rw [ContinuousMap.Homotopy.cylinderHomologyClass_symm_symm,
        ContinuousMap.Homotopy.cylinderHomologyClass_swap, setoid_r.1 hw, neg_zero]))
    c

/-- The class of a reversed cylinder is the reverse of its class. -/
@[simp]
theorem mk_symm (w : ContinuousMap.Homotopy x y) : mk w.symm = (mk w).symm :=
  (rfl)

/-- Reversing a class twice gives it back. -/
@[simp]
theorem symm_symm (c : CylinderClass x y) : c.symm.symm = c := by
  induction c using ind with | h w =>
  rw [← mk_symm, ← mk_symm, ContinuousMap.Homotopy.symm_symm]

/-- The reverse of the class of the constant cylinder is itself. -/
@[simp]
theorem symm_refl : (refl x).symm = refl x := by
  rw [← mk_refl, ← mk_symm, ContinuousMap.Homotopy.symm_refl]

/-- **A class followed by its reverse is the class of the constant cylinder** at its start. -/
@[simp]
theorem trans_symm (c : CylinderClass x y) : c.trans c.symm = refl x := by
  induction c using ind with | h w =>
  rw [← mk_symm, ← mk_trans, ← mk_refl]
  exact mk_eq_mk_of_homotopic (ContinuousMap.Homotopy.Homotopic.trans_symm w)

/-- **The reverse of a class followed by the class is the class of the constant cylinder** at its
end. -/
@[simp]
theorem symm_trans (c : CylinderClass x y) : c.symm.trans c = refl y := by
  simpa using trans_symm c.symm

end CylinderClass

/-! ### The torus classes of a class of loops -/

/-- **The torus classes of a class of loops.** For a path component `c` of the free loop space
`C(AddCircle 1, X)`, the subgroup of `H₂(X; ℤ)` generated by the torus classes
`TauCeti.freeLoopTorusClassHom` of the loops of free loops at all the loops `γ` of `c`, each `γ`
read on `Circle` through `AddCircle.freeLoopHomeomorphCircle`. By `torusClasses_eq_range` it is
the range of `TauCeti.freeLoopTorusClassHom` at any one loop of `c`. -/
def torusClasses (c : ZerothHomotopy C(AddCircle (1 : ℝ), X)) :
    AddSubgroup
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of X)) :=
  ⨆ (γ : C(AddCircle (1 : ℝ), X)) (_ : ZerothHomotopy.mk γ = c),
    (freeLoopTorusClassHom X
      (AddCircle.freeLoopHomeomorphCircle X γ)).range

theorem torusClasses_def (c : ZerothHomotopy C(AddCircle (1 : ℝ), X)) :
    torusClasses c = ⨆ (γ : C(AddCircle (1 : ℝ), X)) (_ : ZerothHomotopy.mk γ = c),
      (freeLoopTorusClassHom X
        (AddCircle.freeLoopHomeomorphCircle X γ)).range :=
  (rfl)

/-- The torus classes at a loop `y` lie among those at any loop `x` of the same path component of
the free loop space. -/
private theorem range_freeLoopTorusClassHom_le (hxy : ZerothHomotopy.mk x = ZerothHomotopy.mk y) :
    (freeLoopTorusClassHom X (AddCircle.freeLoopHomeomorphCircle X y)).range ≤
      (freeLoopTorusClassHom X (AddCircle.freeLoopHomeomorphCircle X x)).range := by
  obtain ⟨c⟩ := CylinderClass.nonempty_iff.2 hxy
  obtain ⟨v, -⟩ := CylinderClass.mk_surjective c
  intro h hh
  obtain ⟨w, rfl⟩ := ContinuousMap.Homotopy.mem_range_freeLoopTorusClassHom_iff.1 hh
  exact ContinuousMap.Homotopy.mem_range_freeLoopTorusClassHom_iff.2
    ⟨_, ContinuousMap.Homotopy.cylinderHomologyClass_trans_trans_symm_refl v w⟩

/-- **The torus classes of a class of loops are those of any one of its loops.** For a loop `x` of
the class `c`, `torusClasses c` is the range of `TauCeti.freeLoopTorusClassHom` at `x`, read on
`Circle`. -/
theorem torusClasses_eq_range {c : ZerothHomotopy C(AddCircle (1 : ℝ), X)}
    (hx : ZerothHomotopy.mk x = c) :
    torusClasses c = (freeLoopTorusClassHom X (AddCircle.freeLoopHomeomorphCircle X x)).range :=
  le_antisymm (iSup₂_le fun _ hγ ↦ range_freeLoopTorusClassHom_le (hx.trans hγ.symm))
    (le_iSup₂_of_le x hx le_rfl)

/-- A class lies in `torusClasses c` exactly when it is the torus class of a loop of free loops at
some loop of `c`, read on `Circle`. -/
theorem mem_torusClasses_iff {c : ZerothHomotopy C(AddCircle (1 : ℝ), X)} {h} :
    h ∈ torusClasses c ↔ ∃ γ : C(AddCircle (1 : ℝ), X), ZerothHomotopy.mk γ = c ∧
      h ∈ (freeLoopTorusClassHom X
        (AddCircle.freeLoopHomeomorphCircle X γ)).range := by
  refine ⟨fun hh ↦ ?_, fun ⟨γ, hγ, hh⟩ ↦ torusClasses_eq_range hγ ▸ hh⟩
  obtain ⟨γ, rfl⟩ := ZerothHomotopy.mk_surjective c
  exact ⟨γ, rfl, (torusClasses_eq_range (x := γ) rfl) ▸ hh⟩

/-- **The torus classes of the class of `x` are the classes of the cylinders from `x` to itself**,
each taken against the constant cylinder at `x`. -/
theorem mem_torusClasses_mk_iff {h} :
    h ∈ torusClasses (ZerothHomotopy.mk x) ↔
      ∃ w : ContinuousMap.Homotopy x x,
        w.cylinderHomologyClass (ContinuousMap.Homotopy.refl x) = h := by
  rw [torusClasses_eq_range rfl, ContinuousMap.Homotopy.mem_range_freeLoopTorusClassHom_iff]

/-- Equal classes of loops have equal torus classes. This moves statements indexed by
`torusClasses (ZerothHomotopy.mk x)` to any class `c` with `ZerothHomotopy.mk x = c`. -/
theorem torusClasses_congr {c c' : ZerothHomotopy C(AddCircle (1 : ℝ), X)} (h : c = c') :
    torusClasses c = torusClasses c' :=
  congrArg torusClasses h

/-- **The torus classes of a constant loop are its Hurewicz classes.** For the class of the
constant loop at `m`, `torusClasses` is the range of the Hurewicz map
`HomotopyGroup.hurewiczIntHom X m 1` on `π₂(X, m)`. -/
theorem torusClasses_const (m : X) :
    torusClasses (ZerothHomotopy.mk (ContinuousMap.const (AddCircle (1 : ℝ)) m)) =
      (HomotopyGroup.hurewiczIntHom X m 1).range := by
  rw [torusClasses_eq_range rfl, AddCircle.freeLoopHomeomorphCircle_const,
    range_freeLoopTorusClassHom_const]

/-- **The torus classes of a constant loop are the spherical classes** of a path-connected
space: for the class of the constant loop at any point, `torusClasses` is
`TauCeti.sphericalClasses X 1`. -/
theorem torusClasses_const_eq_sphericalClasses [PathConnectedSpace X] (m : X) :
    torusClasses (ZerothHomotopy.mk (ContinuousMap.const (AddCircle (1 : ℝ)) m)) =
      sphericalClasses X 1 := by
  rw [torusClasses_const, sphericalClasses_eq_range m]

/-- **A space with trivial second homotopy group has no torus classes of constant loops.** If
`π₂(X, m)` is trivial, the torus classes of the class of the constant loop at `m` are zero. -/
theorem torusClasses_const_eq_bot (m : X) [Subsingleton (HomotopyGroup (Fin 2) X m)] :
    torusClasses (ZerothHomotopy.mk (ContinuousMap.const (AddCircle (1 : ℝ)) m)) = ⊥ := by
  rw [torusClasses_const, eq_bot_iff]
  rintro _ ⟨a, rfl⟩
  rw [Subsingleton.elim a 0, map_zero]
  exact zero_mem _

/-- **An aspherical space has no torus classes of constant loops.** If `X` is aspherical at `m`,
the torus classes of the class of the constant loop at `m` are zero. -/
theorem torusClasses_const_eq_bot_of_isAspherical {m : X} (h : IsAspherical X m) :
    torusClasses (ZerothHomotopy.mk (ContinuousMap.const (AddCircle (1 : ℝ)) m)) = ⊥ :=
  have := h.subsingleton_homotopyGroup 0
  torusClasses_const_eq_bot m

/-- **The Hurewicz classes lie among the torus classes of every loop.** If `m` is joined by a path
to the base point `x 0` of a loop `x`, then the image of the Hurewicz map
`HomotopyGroup.hurewiczIntHom X m 1` on `π₂(X, m)` lies in the torus classes of the class of `x`.

A Hurewicz class at `x 0` is the class of a cylinder `A` of the constant loop at `x 0`
(`SymplecticGeometry.torusClasses_const`), whose base point traces a loop `ℓ` at `x 0`. Followed
by the cylinder `(s, t) ↦ (ℓ⁻¹ · x) s` of constant loops, whose class vanishes since its transpose
is the constant cylinder, it is a cylinder of the constant loop whose base point traces
`ℓ · (ℓ⁻¹ · x)`, a loop freely homotopic to `x`. Its transpose is a cylinder from that loop to
itself (`ContinuousMap.Homotopy.exists_cylinderHomologyClass_refl_eq_neg`). -/
theorem range_hurewiczIntHom_le_torusClasses {m : X} (hm : Joined m (x 0)) :
    (HomotopyGroup.hurewiczIntHom X m 1).range ≤ torusClasses (ZerothHomotopy.mk x) := by
  rw [HomotopyGroup.range_hurewiczIntHom_eq_of_joined hm, ← torusClasses_const]
  intro h hh
  obtain ⟨A, hA⟩ := mem_torusClasses_mk_iff.1 (neg_mem hh)
  -- The loop traced by the base point of `A`.
  let ℓ : Path (x 0) (x 0) :=
    { toFun := fun s ↦ A (s, 0)
      source' := by simp
      target' := by simp }
  let γ := ℓ.symm.trans x.toLoop
  let B : ContinuousMap.Homotopy (ContinuousMap.const (AddCircle (1 : ℝ)) (x 0))
      (ContinuousMap.const _ (x 0)) :=
    { toFun := fun p ↦ γ p.1
      map_zero_left := fun _ ↦ by simp
      map_one_left := fun _ ↦ by simp }
  have hB (p : I × AddCircle (1 : ℝ)) : B p = γ p.1 := rfl
  have hB0 : B.cylinderHomologyClass (.refl _) = 0 :=
    ContinuousMap.Homotopy.cylinderHomologyClass_eq_zero_of_forall_eq_path γ B hB
  have hW : (A.trans B).cylinderHomologyClass (.refl _) = -h := by
    rw [← ContinuousMap.Homotopy.cylinderHomologyClass_add_cylinderHomologyClass _ B,
      ContinuousMap.Homotopy.cylinderHomologyClass_trans_self, hB0, add_zero, hA]
  -- The base point of `A.trans B` traces `ℓ` followed by `γ`.
  have hℓ (s : I) : (ℓ.trans γ).toAddCircle 1 (AddCircle.ofUnitInterval 1 s) =
      A.trans B (s, 0) := by
    rw [AddCircle.ofUnitInterval_apply, Path.toAddCircle_apply_mul, Path.trans_apply,
      ContinuousMap.Homotopy.trans_apply]
    split_ifs <;> simp [ℓ, hB]
  obtain ⟨v, hv⟩ := (A.trans B).exists_cylinderHomologyClass_refl_eq_neg hℓ
  have hx : ZerothHomotopy.mk ((ℓ.trans γ).toAddCircle 1) = ZerothHomotopy.mk x := by
    rw [ZerothHomotopy.mk_eq_mk_iff, ← ContinuousMap.homotopic_iff_joined]
    have hγ : (ℓ.trans γ).Homotopic x.toLoop :=
      ((Path.Homotopic.trans_assoc ℓ ℓ.symm x.toLoop).symm.trans
        ((Path.Homotopic.trans_symm ℓ).hcomp (.refl _))).trans (Path.Homotopic.refl_trans _)
    simpa using hγ.toAddCircle (p := 1)
  exact torusClasses_congr hx ▸
    mem_torusClasses_mk_iff.2 ⟨v, (hv.trans (congrArg _ hW)).trans (neg_neg _)⟩

/-- The class of two cylinders from `x` to `y` is a torus class of the class of `x`. -/
theorem cylinderHomologyClass_mem_torusClasses (w w' : ContinuousMap.Homotopy x y) :
    w.cylinderHomologyClass w' ∈ torusClasses (ZerothHomotopy.mk x) :=
  mem_torusClasses_mk_iff.2 ⟨_, w.cylinderHomologyClass_trans_symm_refl w'⟩

/-! ### The torus classes act on classes of cylinders -/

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
  (rfl)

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
