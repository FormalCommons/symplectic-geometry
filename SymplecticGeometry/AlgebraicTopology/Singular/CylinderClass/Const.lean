/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Basic
public import SymplecticGeometry.Topology.Homotopy.AsymptoticCylinderClass
import TauCeti.Topology.MappingSpace.HomotopyGroup

/-!
# Self-cylinders of a constant loop

Let `m` be a point of `X` and `F` a free homotopy of loops from the constant loop at `m` to
itself. Read as a cylinder of maps from `AddCircle 1`
(`ContinuousMap.HomotopyWith.toAddCircleHomotopy`), with its ends read as the constant map at `m`,
`F` is a loop in `C(AddCircle 1, X)` at the constant map, and has a class in `H₂(X; ℤ)` against
the constant cylinder (`ContinuousMap.Homotopy.cylinderHomologyClass`).

This file reduces such an `F` to one whose seam `s ↦ F (s, 0)` stays at `m`: in the fundamental
group of `C(AddCircle 1, X)` at the constant map, the class of `F` is that of a self-cylinder
with a fixed seam followed by the cylinder `ℓ.constLoopsHomotopy` of the constant loops along a
loop `ℓ` at `m`. The class in `H₂(X; ℤ)` of the latter vanishes, and the class in `H₂(X; ℤ)` of
a self-cylinder of any loop depends only on its class in the fundamental group of the free loop
space. The file `SymplecticGeometry/Geometry/Symplectic/Floer/Cap/Transport.lean` uses these
facts to compare the class of `F` with the Hurewicz classes of raw caps carried along `F`.

## Main definitions

* `Path.constLoopsHomotopy ℓ`: for a path `ℓ` from `a` to `b`, the free homotopy of loops from
  the constant loop at `a` to the constant loop at `b` through the constant loops at the points
  `ℓ s`.

## Main results

* `ContinuousMap.Homotopy.cylinderHomologyClass_refl_eq_of_toHomotopyGroup_eq`: two cylinders
  from a loop `x` to itself with the same class in the fundamental group of `C(AddCircle 1, X)`
  at `x` have the same class against the constant cylinder.
* `ContinuousMap.HomotopyWith.exists_toHomotopyGroup_eq_trans_constLoopsHomotopy`: every free
  homotopy `F` of loops from the constant loop at `m` to itself has, in the fundamental group of
  `C(AddCircle 1, X)` at the constant map, the class of `F₀.trans ℓ.constLoopsHomotopy` for a
  free homotopy `F₀` with a fixed seam at `m` and a loop `ℓ` at `m`.
* `Path.toHomotopyGroup_constLoopsHomotopy`: the class of the cylinder of `ℓ.constLoopsHomotopy`
  in that group is the image of the class of `ℓ` under the constant maps.
* `Path.cylinderHomologyClass_constLoopsHomotopy`: the cylinder of `ℓ.constLoopsHomotopy` has
  class `0` against the constant cylinder.
* `SymplecticGeometry.torusClasses_const_le_sphericalClasses`: the torus classes of a constant
  loop are spherical classes.
* `SymplecticGeometry.CylinderClass.nonempty_const_of_nullhomotopic`: on a path-connected space,
  there is a cylinder from any constant loop to a null-homotopic loop.

## Proofs

The class of a cylinder from `x` to itself against the constant cylinder is minus Tau Ceti's torus
class of its class in `π₁`
(`ContinuousMap.Homotopy.freeLoopTorusClassHom_homeomorphEquiv_toHomotopyGroup`), so it depends
only on that class.

For the reduction, the proof splits the class `a` of `F` as Tau Ceti's proof of
`TauCeti.range_cubicalFreeLoopTorusClassHom_const` does, on `AddCircle 1` in place of `Circle`.
Let `h` be the evaluation of `a` at `0` in `π₁(X, m)`, and `s` the class of the constant loops
over `h`. Evaluation undoes the constant loops
(`TauCeti.mapHom_mappingSpaceEval_comp_mapHom_const`), so `s⁻¹ * a` has trivial evaluation.
Evaluation at `0` is a Hurewicz fibration (`AddCircle.isHurewiczFibration_mappingSpaceEval_zero`),
so by Tau Ceti's `TauCeti.mem_range_homotopyGroupMap_basedMap_val_iff` the class `s⁻¹ * a` is
that of a loop of based loops, which uncurries to `F₀`. A loop `ℓ` representing `h` gives
`ℓ.constLoopsHomotopy`, of class `s`, and concatenation multiplies classes
(`ContinuousMap.Homotopy.toHomotopyGroup_trans`).

The transpose of the cylinder of `ℓ.constLoopsHomotopy` is the constant cylinder at
`ℓ.toAddCircle 1`, so its class vanishes by
`ContinuousMap.Homotopy.cylinderHomologyClass_eq_zero_of_forall_eq_path`, which the proof of
`SymplecticGeometry.range_hurewiczIntHom_le_torusClasses` also uses.

## References

* [V. L. Ginzburg, B. Z. Gürel, *Non-contractible periodic orbits in Hamiltonian dynamics on
  closed symplectic manifolds*][GinzburgGurel2016], §2.1
-/

public section

open CategoryTheory ContinuousMap HomotopyGroup TauCeti
open scoped Topology.Homotopy unitInterval

/-! ### Classes of self-cylinders -/

namespace ContinuousMap.Homotopy

variable {X : Type} [TopologicalSpace X] {x : C(AddCircle (1 : ℝ), X)}

/-- **Cylinders with the same class in `π₁` of the free loop space have the same class.** Let `w`
and `w'` be self-cylinders of the loop `x`. If `w.toHomotopyGroup = w'.toHomotopyGroup` in the
fundamental group of `C(AddCircle 1, X)` at `x`, then `w` and `w'` have the same class in
`H₂(X; ℤ)` against the constant cylinder at `x`. -/
theorem cylinderHomologyClass_refl_eq_of_toHomotopyGroup_eq {w w' : Homotopy x x}
    (h : w.toHomotopyGroup = w'.toHomotopyGroup) :
    w.cylinderHomologyClass (.refl x) = w'.cylinderHomologyClass (.refl x) := by
  rw [← neg_inj, ← w.freeLoopTorusClassHom_homeomorphEquiv_toHomotopyGroup,
    ← w'.freeLoopTorusClassHom_homeomorphEquiv_toHomotopyGroup, h]

end ContinuousMap.Homotopy

/-! ### Reduction to a fixed seam -/

namespace ContinuousMap.HomotopyWith

variable {X : Type*} [TopologicalSpace X] {m : X}

/-- **The loop of free loops of a self-cylinder of a constant loop.** Let `F` be a free homotopy
of loops from the constant loop at `m` to itself. The generalized loop in `C(AddCircle 1, X)` at
the constant map that represents the class of the cylinder `F.toAddCircleHomotopy 1`, with its
ends read as the constant map (`Path.toAddCircle_refl`), takes `v` and the point
`AddCircle.ofUnitInterval 1 t` to `F (v 0, t)`. -/
theorem equivGenLoop_cast_toAddCircleHomotopy_apply
    (F : HomotopyWith (Path.refl m).toContinuousMap (Path.refl m).toContinuousMap
      fun g ↦ g 0 = g 1) (v : Fin 1 → I) (t : I) :
    Homotopy.equivGenLoop ((F.toAddCircleHomotopy 1).cast (Path.toAddCircle_refl m)
        (Path.toAddCircle_refl m)) v (AddCircle.ofUnitInterval 1 t) = F (v 0, t) := by
  rw [Homotopy.equivGenLoop_apply, Homotopy.cast_apply,
    toAddCircleHomotopy_apply_ofUnitInterval]

end ContinuousMap.HomotopyWith

namespace Path

variable {X : Type*} [TopologicalSpace X] {a b m : X}

/-- **The cylinder of constant loops along a path.** For a path `ℓ` from `a` to `b`, the free
homotopy of loops from the constant loop at `a` to the constant loop at `b` that passes, at the
time `s`, through the constant loop at `ℓ s`. -/
def constLoopsHomotopy (ℓ : Path a b) :
    HomotopyWith (Path.refl a).toContinuousMap (Path.refl b).toContinuousMap
      fun g ↦ g 0 = g 1 :=
  { ℓ.toHomotopyConst with prop' := fun _ ↦ rfl }

@[simp]
theorem constLoopsHomotopy_apply (ℓ : Path a b) (q : I × I) : ℓ.constLoopsHomotopy q = ℓ q.1 :=
  (rfl)

/-- **The class of a cylinder of constant loops.** In the fundamental group of
`C(AddCircle 1, X)` at the constant map at `m`, the cylinder of `ℓ.constLoopsHomotopy`, with its
ends read as the constant map (`Path.toAddCircle_refl`), has the image of the class of `ℓ` in
`π₁(X, m)` under the constant maps `ContinuousMap.const'`. -/
theorem toHomotopyGroup_constLoopsHomotopy (ℓ : Path m m) :
    ((ℓ.constLoopsHomotopy.toAddCircleHomotopy 1).cast (Path.toAddCircle_refl m)
        (Path.toAddCircle_refl m)).toHomotopyGroup =
      HomotopyGroup.map (ContinuousMap.const' : C(X, C(AddCircle (1 : ℝ), X)))
        (congrFun ContinuousMap.coe_const' m) ⟦(genLoopEquivOfUnique (Fin 1)).symm ℓ⟧ := by
  rw [HomotopyGroup.map_mk, ContinuousMap.Homotopy.toHomotopyGroup_def]
  congr 1
  ext v z
  obtain ⟨t, rfl⟩ := AddCircle.surjective_ofUnitInterval z
  rw [HomotopyWith.equivGenLoop_cast_toAddCircleHomotopy_apply, constLoopsHomotopy_apply]
  simp

end Path

namespace ContinuousMap.HomotopyWith

variable {X : Type*} [TopologicalSpace X] {m : X}

/-- **A self-cylinder of a constant loop is one with a fixed seam followed by constant loops.**
Let `F` be a free homotopy of loops from the constant loop at `m` to itself. Then there are a free
homotopy `F₀` of the same kind whose seam stays at `m`, `F₀ (s, 0) = m`, and a loop `ℓ` at `m`
such that `F` and `F₀.trans ℓ.constLoopsHomotopy`, read as cylinders of maps from `AddCircle 1`
with their ends read as the constant map at `m` (`Path.toAddCircle_refl`), have the same class in
the fundamental group of `C(AddCircle 1, X)` at the constant map. -/
theorem exists_toHomotopyGroup_eq_trans_constLoopsHomotopy
    (F : HomotopyWith (Path.refl m).toContinuousMap (Path.refl m).toContinuousMap
      fun g ↦ g 0 = g 1) :
    ∃ (F₀ : HomotopyWith (Path.refl m).toContinuousMap (Path.refl m).toContinuousMap
      fun g ↦ g 0 = g 1) (ℓ : Path m m), (∀ s, F₀ (s, 0) = m) ∧
      ((F.toAddCircleHomotopy 1).cast (Path.toAddCircle_refl m)
          (Path.toAddCircle_refl m)).toHomotopyGroup =
        (((F₀.trans ℓ.constLoopsHomotopy).toAddCircleHomotopy 1).cast (Path.toAddCircle_refl m)
          (Path.toAddCircle_refl m)).toHomotopyGroup := by
  set A := ((F.toAddCircleHomotopy 1).cast (Path.toAddCircle_refl m)
    (Path.toAddCircle_refl m)).toHomotopyGroup
  -- Split `A` into the class `s` of constant loops over its evaluation `h` at `0`, and the rest,
  -- whose evaluation is trivial, so that it is a class of loops of based loops.
  set h := HomotopyGroup.mapHom (N := Fin 1) (mappingSpaceEval (X := X) (0 : AddCircle (1 : ℝ)))
    (leftInverse_mappingSpaceEval_const 0 m) A with hh
  set s : HomotopyGroup (Fin 1) C(AddCircle (1 : ℝ), X) (ContinuousMap.const _ m) :=
    HomotopyGroup.mapHom (N := Fin 1) (x := m) (y := ContinuousMap.const _ m)
      (ContinuousMap.const' : C(X, C(AddCircle (1 : ℝ), X))) (congrFun ContinuousMap.coe_const' m)
      h with hs
  have hes : HomotopyGroup.mapHom (mappingSpaceEval (X := X) (0 : AddCircle (1 : ℝ)))
      (leftInverse_mappingSpaceEval_const 0 m) s = h :=
    DFunLike.congr_fun (mapHom_mappingSpaceEval_comp_mapHom_const (Q := X) (N := Fin 1) _ m) h
  obtain ⟨b, hb⟩ := (mem_range_homotopyGroupMap_basedMap_val_iff m
    (AddCircle.isHurewiczFibration_mappingSpaceEval_zero (X := X) :
      IsHurewiczFibration.{0} _).mem_serreFibrations
      (a := s⁻¹ * A)).2 (by
      rw [← HomotopyGroup.mapHom_apply, _root_.map_mul, _root_.map_inv, hes, ← hh, inv_mul_cancel,
        HomotopyGroup.one_def])
  induction b using Quotient.inductionOn with | h β => ?_
  obtain ⟨p, hp⟩ : ∃ p, (⟦p⟧ : HomotopyGroup (Fin 1) X m) = h := Quotient.exists_rep h
  obtain ⟨ℓ, rfl⟩ := (genLoopEquivOfUnique (Fin 1)).symm.surjective p
  -- The loop of based loops `β`, uncurried.
  let F₀ : HomotopyWith (Path.refl m).toContinuousMap (Path.refl m).toContinuousMap
      fun g ↦ g 0 = g 1 :=
    { toFun := fun q ↦ (β fun _ ↦ q.1).val (AddCircle.ofUnitInterval 1 q.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun t ↦ by
        rw [GenLoop.boundary β _ ⟨0, Or.inl rfl⟩]
        simp
      map_one_left := fun t ↦ by
        rw [GenLoop.boundary β _ ⟨0, Or.inr rfl⟩]
        simp
      prop' := fun t ↦ congrArg (β fun _ ↦ t).val
        (AddCircle.ofUnitInterval_zero.trans AddCircle.ofUnitInterval_one.symm) }
  have hF₀ (q : I × I) : F₀ q = (β fun _ ↦ q.1).val (AddCircle.ofUnitInterval 1 q.2) := rfl
  refine ⟨F₀, ℓ, fun r ↦ by rw [hF₀, AddCircle.ofUnitInterval_zero]; exact (β _).property, ?_⟩
  have h₀ : ((F₀.toAddCircleHomotopy 1).cast (Path.toAddCircle_refl m)
      (Path.toAddCircle_refl m)).toHomotopyGroup = s⁻¹ * A := by
    rw [← hb, HomotopyGroup.map_mk, Homotopy.toHomotopyGroup_def]
    congr 1
    ext v z
    obtain ⟨t, rfl⟩ := AddCircle.surjective_ofUnitInterval z
    rw [equivGenLoop_cast_toAddCircleHomotopy_apply, hF₀,
      show (fun _ ↦ v 0) = v from funext fun i ↦ by rw [Subsingleton.elim i 0],
      GenLoop.map_apply]
    simp
  have h₁ : ((ℓ.constLoopsHomotopy.toAddCircleHomotopy 1).cast (Path.toAddCircle_refl m)
      (Path.toAddCircle_refl m)).toHomotopyGroup = s := by
    rw [hs, HomotopyGroup.mapHom_apply, ← hp, Path.toHomotopyGroup_constLoopsHomotopy]
  rw [toAddCircleHomotopy_trans_cast _ _ _ (Path.toAddCircle_refl m),
    Homotopy.toHomotopyGroup_trans, h₀, h₁, mul_inv_cancel_left]

end ContinuousMap.HomotopyWith

/-! ### Cylinders of constant loops -/

namespace Path

variable {X : Type} [TopologicalSpace X] {m : X}

/-- **A cylinder of constant loops has no class.** For a loop `ℓ` at `m`, the cylinder
`ℓ.constLoopsHomotopy.toAddCircleHomotopy 1`, with its ends read as the constant map at `m`
(`Path.toAddCircle_refl`), has class `0` in `H₂(X; ℤ)` against the constant cylinder: its
transpose is the constant cylinder at `ℓ.toAddCircle 1`
(`ContinuousMap.Homotopy.cylinderHomologyClass_eq_zero_of_forall_eq_path`). -/
theorem cylinderHomologyClass_constLoopsHomotopy (ℓ : Path m m) :
    ((ℓ.constLoopsHomotopy.toAddCircleHomotopy 1).cast (Path.toAddCircle_refl m)
      (Path.toAddCircle_refl m)).cylinderHomologyClass (.refl _) = 0 := by
  refine ContinuousMap.Homotopy.cylinderHomologyClass_eq_zero_of_forall_eq_path ℓ _
    fun ⟨s, z⟩ ↦ ?_
  obtain ⟨t, rfl⟩ := AddCircle.surjective_ofUnitInterval z
  rw [ContinuousMap.Homotopy.cast_apply,
    HomotopyWith.toAddCircleHomotopy_apply_ofUnitInterval, constLoopsHomotopy_apply]

end Path

/-! ### Torus classes of a constant loop -/

namespace SymplecticGeometry

variable {X : Type} [TopologicalSpace X]

/-- **The torus classes of a constant loop are spherical classes**: for the class of the constant
loop at `m`, `torusClasses` lies in `TauCeti.sphericalClasses X 1`, since it is the range of the
Hurewicz map at `m` (`SymplecticGeometry.torusClasses_const`). -/
theorem torusClasses_const_le_sphericalClasses (m : X) :
    torusClasses (ZerothHomotopy.mk (ContinuousMap.const (AddCircle (1 : ℝ)) m)) ≤
      sphericalClasses X 1 :=
  (torusClasses_const m).trans_le (range_hurewiczIntHom_le_sphericalClasses m 1)

/-- **On a path-connected space there is a cylinder from a constant loop to any null-homotopic
loop**: a path from `m` to the point `c` of a constant loop homotopic to `y` gives a cylinder from
the constant loop at `m` to the constant loop at `c`, followed by the reverse of the homotopy. -/
theorem CylinderClass.nonempty_const_of_nullhomotopic [PathConnectedSpace X] (m : X)
    {y : C(AddCircle (1 : ℝ), X)} (hy : y.Nullhomotopic) :
    Nonempty (CylinderClass (ContinuousMap.const (AddCircle (1 : ℝ)) m) y) :=
  let ⟨c, ⟨w⟩⟩ := hy
  ⟨CylinderClass.mk ((PathConnectedSpace.somePath m c).toHomotopyConst.trans w.symm)⟩

end SymplecticGeometry

end
