/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Basic
public import SymplecticGeometry.Topology.Homotopy.AsymptoticCylinderClass
public import TauCeti.Geometry.Symplectic.Floer.Cap.Transport
import SymplecticGeometry.Geometry.Symplectic.Floer.Cap.Transport
import TauCeti.Topology.Circle.Loop
import TauCeti.Topology.MappingSpace.HomotopyGroup

/-!
# Carrying a raw cap along a self-cylinder of a constant loop

Let `m` be a point of `X` and `F` a free homotopy of loops from the constant loop at `m` to
itself whose seam does not move: `F (s, 0) = m` for every `s`. Tau Ceti carries a raw cap `D` of
the constant loop along `F` (`TauCeti.Floer.RawCap.transportAlong`), and the result differs from
`D` by an element of `π₂(X, m)`. Read as a cylinder of maps from `AddCircle 1`
(`ContinuousMap.HomotopyWith.toAddCircleHomotopy`), `F` also has a class in `H₂(X; ℤ)` against
the constant cylinder (`ContinuousMap.Homotopy.cylinderHomologyClass`). This file shows that the
Hurewicz image of that element of `π₂(X, m)` is this class, with the sign `+1`.

A self-cylinder of the constant loop whose seam moves reduces to this case: in the fundamental
group of the free loops `C(AddCircle 1, X)` at the constant map, its class is that of a
self-cylinder with a fixed seam followed by the cylinder `ℓ.constLoopsHomotopy` of the constant
loops along a loop `ℓ` at `m`, and the class in `H₂(X; ℤ)` of the latter vanishes. Both sides
of the equation above add up under this concatenation, so it holds for every seam, with the same
sign.

For two free homotopies `F` and `F'` from the constant loop at `m` to a loop `γ` at `y`, the two
caps carried along them differ by an element of `π₂(X, y)`, whose Hurewicz image is, with the
same sign, the class of the two cylinders of `F'` and `F`.

## Main definitions

* `Path.constLoopsHomotopy ℓ`: for a path `ℓ` from `a` to `b`, the free homotopy of loops from
  the constant loop at `a` to the constant loop at `b` through the constant loops at the points
  `ℓ s`.

## Main results

* `TauCeti.Floer.RawCap.transportAlong_vsub_of_forall_eq`: for `F` with a fixed seam at `m`,
  `transportAlong F D -ᵥ D` is minus the element of `π₂(X, m)` given by the loop of based loops
  `F.loopPath h`.
* `TauCeti.Floer.RawCap.hurewiczIntHom_transportAlong_vsub_of_forall_eq`: for `F` with a fixed
  seam at `m` and a raw cap `D` of the constant loop at `m`, the Hurewicz class of
  `transportAlong F D -ᵥ D` is the class of the cylinder of `F` against the constant cylinder.
* `ContinuousMap.HomotopyWith.exists_toHomotopyGroup_eq_trans_constLoopsHomotopy`: every free
  homotopy `F` of loops from the constant loop at `m` to itself has, in the fundamental group of
  `C(AddCircle 1, X)` at the constant map, the class of `F₀.trans ℓ.constLoopsHomotopy` for a
  free homotopy `F₀` with a fixed seam at `m` and a loop `ℓ` at `m`.
* `Path.toHomotopyGroup_constLoopsHomotopy`: the class of the cylinder of `ℓ.constLoopsHomotopy`
  in that group is the image of the class of `ℓ` under the constant maps.
* `Path.cylinderHomologyClass_constLoopsHomotopy`: the cylinder of `ℓ.constLoopsHomotopy` has
  class `0` against the constant cylinder.
* `TauCeti.Floer.RawCap.hurewiczIntHom_transportAlong_vsub_eq_cylinderHomologyClass`: for any
  free homotopy `F` of loops from the constant loop at `m` to itself and a raw cap `D` of it,
  the Hurewicz class of `transportAlong F D -ᵥ D` is the class of the cylinder of `F` against
  the constant cylinder.
* `TauCeti.Floer.RawCap.hurewiczIntHom_transportAlong_vsub_transportAlong_eq_cylinderHomologyClass`
  (two cylinders): for free homotopies `F` and `F'` of loops from the constant loop at `m` to a
  loop `γ` and a raw cap `D` of the constant loop, the Hurewicz class of
  `transportAlong F' D -ᵥ transportAlong F D` is the class of the cylinders of `F'` and `F`.

## Proofs

On the side of caps, Tau Ceti's `TauCeti.Floer.RawCap.transportAlong_of_forall_eq` writes the
carried cap as the class `P` of the loop of based loops `F.loopPath h`, run backwards and followed
by `D`. Since `D` is itself a loop at the constant loop, the difference `transportAlong F D -ᵥ D`
is the conjugate of `P⁻¹` by `D` in `π₁(Ω X m, refl m) ≅ π₂(X, m)`, a commutative group, so it is
minus the element of `π₂(X, m)` given by `P`.

On the side of cylinders, the class of the cylinder against the constant cylinder is minus Tau
Ceti's torus class of the loop of free loops that it traces
(`ContinuousMap.Homotopy.freeLoopTorusClassHom_homeomorphEquiv_toHomotopyGroup`).
That loop of free loops is `F.loopPath h` read on `Circle`, so Tau Ceti's
`TauCeti.freeLoopTorusClassHom_eq_hurewiczIntHom` makes its torus class the Hurewicz class of `P`.
The two signs cancel.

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

For any seam, write the class of `F` as that of `F₀.trans ℓ.constLoopsHomotopy`. On the side of
caps, the transport depends only on this class
(`TauCeti.Floer.RawCap.transportAlong_eq_of_toHomotopyGroup_eq`), its Hurewicz class adds up
under concatenation (`TauCeti.Floer.RawCap.hurewiczIntHom_transportAlong_trans_vsub`) and
vanishes for the constant loops
(`TauCeti.Floer.RawCap.hurewiczIntHom_transportAlong_vsub_eq_zero_of_forall_apply_eq`). On the
side of cylinders, the class against the constant cylinder is minus a torus class of the class in
`π₁`, so it is that of the concatenation, which splits as the class of `F₀` plus that of
`ℓ.constLoopsHomotopy` (`ContinuousMap.Homotopy.cylinderHomologyClass_trans_self`), which is `0`.

For two cylinders `F` and `F'` from the constant loop, carrying a cap along `F'` is carrying it
along the self-cylinder `F'.trans F.symm` of the constant loop and then along `F`, by Tau Ceti's
`TauCeti.Floer.RawCap.transportAlong_trans` and
`TauCeti.Floer.RawCap.transportAlong_symm_transportAlong`.
Carrying two caps along `F` keeps the Hurewicz class of their difference
(`TauCeti.Floer.RawCap.hurewiczIntHom_transportAlong_vsub_transportAlong`), so the case of any
seam applies, and `ContinuousMap.Homotopy.cylinderHomologyClass_trans_symm_refl` turns the class of
`F'.trans F.symm` against the constant cylinder into the class of `F'` and `F`.

## References

* [V. L. Ginzburg, B. Z. Gürel, *Non-contractible periodic orbits in Hamiltonian dynamics on
  closed symplectic manifolds*][GinzburgGurel2016], §2.1
-/

public section

open CategoryTheory ContinuousMap HomotopyGroup TauCeti
open scoped Topology.Homotopy unitInterval

namespace TauCeti.Floer.RawCap

variable {X : Type} [TopologicalSpace X] {m : X}

/-- **The difference made by carrying a raw cap along a self-cylinder of a constant loop with a
fixed seam.** Let `F` be a free homotopy of loops from the constant loop at `m` to itself whose
seam stays at `m`, and `D` a raw cap of the constant loop at `m`. Then `transportAlong F D -ᵥ D`
is minus the element of `π₂(X, m)` that `fundamentalGroupLoopSpaceMulEquiv` gives to the class
of the loop of based loops `F.loopPath h`. -/
theorem transportAlong_vsub_of_forall_eq
    (F : HomotopyWith (Path.refl m).toContinuousMap (Path.refl m).toContinuousMap
      fun g ↦ g 0 = g 1)
    (h : ∀ s, F (s, 0) = m) (D : RawCap (Path.refl m)) :
    transportAlong F D -ᵥ D = -Additive.ofMul (fundamentalGroupLoopSpaceMulEquiv
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (F.loopPath h)))) := by
  set P : FundamentalGroup (Ω X m) (Path.refl m) :=
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (F.loopPath h))
  have h₁ : (transportAlong F D /ₛ D : FundamentalGroup (Ω X m) (Path.refl m)) * End.of D * P =
      End.of D := by
    rw [transportAlong_of_forall_eq F h]
    ext1
    simp [End.mul_asHom, P]
  have h₂ := congrArg fundamentalGroupLoopSpaceMulEquiv h₁
  rw [_root_.map_mul, _root_.map_mul, mul_right_comm, mul_eq_right] at h₂
  rw [vsub_def, eq_neg_iff_add_eq_zero, ← ofMul_mul, h₂, ofMul_one]

/-- **Carrying a raw cap along a self-cylinder of a constant loop with a fixed seam.** Let `F` be
a free homotopy of loops from the constant loop at `m` to itself whose seam stays at `m`, and `D`
a raw cap of the constant loop at `m`. Then the Hurewicz class of the element
`transportAlong F D -ᵥ D` of `π₂(X, m)` is, with the sign `+1`, the class in `H₂(X; ℤ)` of the
cylinder `F.toAddCircleHomotopy 1`, with its ends read as the constant map at `m`
(`Path.toAddCircle_refl`), against the constant cylinder. -/
theorem hurewiczIntHom_transportAlong_vsub_of_forall_eq
    (F : HomotopyWith (Path.refl m).toContinuousMap (Path.refl m).toContinuousMap
      fun g ↦ g 0 = g 1)
    (h : ∀ s, F (s, 0) = m) (D : RawCap (Path.refl m)) :
    hurewiczIntHom X m 1 (transportAlong F D -ᵥ D) =
      ((F.toAddCircleHomotopy 1).cast (Path.toAddCircle_refl m) (Path.toAddCircle_refl m)
        ).cylinderHomologyClass (.refl _) := by
  set W := (F.toAddCircleHomotopy 1).cast (Path.toAddCircle_refl m) (Path.toAddCircle_refl m)
  -- The side of cylinders: the class is minus the torus class of the loop of free loops of `W`,
  -- stated at any base point equal to the image of the constant loop, so that it applies at the
  -- constant loop of `Circle`.
  set e := AddCircle.freeLoopHomeomorphCircle X
  have htorus : ∀ (c) (hc : e (const _ m) = c),
      freeLoopTorusClassHom X c (Additive.ofMul (homeomorphEquivOfEq e hc W.toHomotopyGroup)) =
        -W.cylinderHomologyClass (.refl _) := by
    rintro c rfl
    rw [homeomorphEquivOfEq_apply, ← homeomorphEquiv_apply]
    exact W.freeLoopTorusClassHom_homeomorphEquiv_toHomotopyGroup
  rw [transportAlong_vsub_of_forall_eq F h D, map_neg, neg_eq_iff_eq_neg,
    ← htorus _ (AddCircle.freeLoopHomeomorphCircle_const m), homeomorphEquivOfEq_apply,
    ContinuousMap.Homotopy.toHomotopyGroup_def, HomotopyGroup.map_mk]
  refine (freeLoopTorusClassHom_eq_hurewiczIntHom (F.loopPath h) _ fun t ↦ ?_).symm
  ext z
  obtain ⟨s, rfl⟩ := unitToCircle_surjective z
  simpa [e, W, homeomorphCircle_symm_unitToCircle] using
    F.toAddCircleHomotopy_apply_mul (p := 1) (t 0) s

end TauCeti.Floer.RawCap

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
  rw [toAddCircleHomotopy_trans, Homotopy.cast_trans _ _ _ (Path.toAddCircle_refl m),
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


/-! ### Any seam -/

namespace TauCeti.Floer.RawCap

variable {X : Type} [TopologicalSpace X] {m : X}

/-- **Carrying a raw cap along a self-cylinder of a constant loop.** Let `F` be a free homotopy of
loops from the constant loop at `m` to itself, whose seam `s ↦ F (s, 0)` may be any loop at `m`,
and `D` a raw cap of the constant loop at `m`. Then the Hurewicz class of the element
`transportAlong F D -ᵥ D` of `π₂(X, m)` is, with the sign `+1`, the class in `H₂(X; ℤ)` of the
cylinder `F.toAddCircleHomotopy 1`, with its ends read as the constant map at `m`
(`Path.toAddCircle_refl`), against the constant cylinder. -/
theorem hurewiczIntHom_transportAlong_vsub_eq_cylinderHomologyClass
    (F : HomotopyWith (Path.refl m).toContinuousMap (Path.refl m).toContinuousMap
      fun g ↦ g 0 = g 1)
    (D : RawCap (Path.refl m)) :
    hurewiczIntHom X m 1 (transportAlong F D -ᵥ D) =
      ((F.toAddCircleHomotopy 1).cast (Path.toAddCircle_refl m) (Path.toAddCircle_refl m)
        ).cylinderHomologyClass (.refl _) := by
  obtain ⟨F₀, ℓ, h₀, hF⟩ := F.exists_toHomotopyGroup_eq_trans_constLoopsHomotopy
  set W₀ := (F₀.toAddCircleHomotopy 1).cast (Path.toAddCircle_refl m) (Path.toAddCircle_refl m)
  set Wℓ := (ℓ.constLoopsHomotopy.toAddCircleHomotopy 1).cast (Path.toAddCircle_refl m)
    (Path.toAddCircle_refl m)
  have htrans : ((F₀.trans ℓ.constLoopsHomotopy).toAddCircleHomotopy 1).cast
      (Path.toAddCircle_refl m) (Path.toAddCircle_refl m) = W₀.trans Wℓ := by
    rw [HomotopyWith.toAddCircleHomotopy_trans,
      Homotopy.cast_trans _ _ _ (Path.toAddCircle_refl m)]
  -- The side of cylinders: the class against the constant cylinder is minus the torus class of
  -- the class in `π₁` of the free loops, so it is that of `W₀.trans Wℓ`.
  have hcyl : ((F.toAddCircleHomotopy 1).cast (Path.toAddCircle_refl m)
      (Path.toAddCircle_refl m)).cylinderHomologyClass (.refl _) =
      (W₀.trans Wℓ).cylinderHomologyClass (.refl _) := by
    rw [← neg_inj, ← Homotopy.freeLoopTorusClassHom_homeomorphEquiv_toHomotopyGroup,
      ← Homotopy.freeLoopTorusClassHom_homeomorphEquiv_toHomotopyGroup, hF, htrans]
  rw [hcyl, ← Homotopy.cylinderHomologyClass_add_cylinderHomologyClass _ Wℓ,
    Homotopy.cylinderHomologyClass_trans_self, Path.cylinderHomologyClass_constLoopsHomotopy,
    add_zero, transportAlong_eq_of_toHomotopyGroup_eq (Path.toAddCircle_refl m)
      (F' := F₀.trans ℓ.constLoopsHomotopy) hF D,
    hurewiczIntHom_transportAlong_trans_vsub,
    hurewiczIntHom_transportAlong_vsub_eq_zero_of_forall_apply_eq ℓ.constLoopsHomotopy
      (fun s t ↦ by simp) D,
    add_zero, hurewiczIntHom_transportAlong_vsub_of_forall_eq F₀ h₀ D]

end TauCeti.Floer.RawCap
/-! ### Two cylinders from a constant loop -/

namespace TauCeti.Floer.RawCap

variable {X : Type} [TopologicalSpace X] {m : X}

/-- **Carrying a raw cap along two cylinders from a constant loop.** Let `F` and `F'` be free
homotopies of loops from the constant loop at `m` to a loop `γ` at `y`, and `D` a raw cap of the
constant loop at `m`. Then the Hurewicz class of the element
`transportAlong F' D -ᵥ transportAlong F D` of `π₂(X, y)` is, with the sign `+1`, the class in
`H₂(X; ℤ)` of the cylinders `F'.toAddCircleHomotopy 1` and `F.toAddCircleHomotopy 1`, with
their starts read as the constant map at `m` (`Path.toAddCircle_refl`). -/
theorem hurewiczIntHom_transportAlong_vsub_transportAlong_eq_cylinderHomologyClass {y : X}
    {γ : Ω X y}
    (F F' : HomotopyWith (Path.refl m).toContinuousMap γ.toContinuousMap fun g ↦ g 0 = g 1)
    (D : RawCap (Path.refl m)) :
    hurewiczIntHom X y 1 (transportAlong F' D -ᵥ transportAlong F D) =
      ((F'.toAddCircleHomotopy 1).cast (Path.toAddCircle_refl m) rfl).cylinderHomologyClass
        ((F.toAddCircleHomotopy 1).cast (Path.toAddCircle_refl m) rfl) := by
  -- Carrying `D` along `F'` is carrying it along the self-cylinder `F'.trans F.symm` of the
  -- constant loop, and then along `F`.
  have hF' : transportAlong F' D = transportAlong F (transportAlong (F'.trans F.symm) D) := by
    rw [transportAlong_trans]
    nth_rw 1 [← HomotopyWith.symm_symm F]
    exact (transportAlong_symm_transportAlong F.symm _).symm
  rw [hF', hurewiczIntHom_transportAlong_vsub_transportAlong,
    hurewiczIntHom_transportAlong_vsub_eq_cylinderHomologyClass,
    HomotopyWith.toAddCircleHomotopy_trans, HomotopyWith.toAddCircleHomotopy_symm,
    Homotopy.cast_trans _ _ _ rfl, Homotopy.cast_symm,
    Homotopy.cylinderHomologyClass_trans_symm_refl]

end TauCeti.Floer.RawCap

end
