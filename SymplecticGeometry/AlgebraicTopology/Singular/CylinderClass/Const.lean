/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Basic
public import SymplecticGeometry.Topology.Homotopy.AsymptoticCylinderClass
public import TauCeti.Geometry.Symplectic.Floer.Cap.Transport
import TauCeti.Topology.Circle.Loop

/-!
# Carrying a raw cap along a self-cylinder of a constant loop

Let `m` be a point of `X` and `F` a free homotopy of loops from the constant loop at `m` to
itself whose seam does not move: `F (s, 0) = m` for every `s`. Tau Ceti carries a raw cap `D` of
the constant loop along `F` (`TauCeti.Floer.RawCap.transportAlong`), and the result differs from
`D` by an element of `π₂(X, m)`. Read as a cylinder of maps from `AddCircle 1`
(`ContinuousMap.HomotopyWith.toAddCircleHomotopy`), `F` also has a class in `H₂(X; ℤ)` against
the constant cylinder (`ContinuousMap.Homotopy.cylinderHomologyClass`). This file shows that the
Hurewicz image of that element of `π₂(X, m)` is this class, with the sign `+1`.

For a free homotopy `F` from any based loop `γ` at `m` to itself, the file also shows that the
Hurewicz class of `transportAlong F D -ᵥ D` does not depend on the raw cap `D`, and that it adds
up when such homotopies are concatenated.

## Main results

* `TauCeti.Floer.RawCap.transportAlong_vsub_of_forall_eq`: for `F` with a fixed seam at `m`,
  `transportAlong F D -ᵥ D` is minus the element of `π₂(X, m)` given by the loop of based loops
  `F.loopPath h`.
* `TauCeti.Floer.RawCap.hurewiczIntHom_transportAlong_vsub_of_forall_eq`: for `F` with a fixed
  seam at `m` and a raw cap `D` of the constant loop at `m`, the Hurewicz class of
  `transportAlong F D -ᵥ D` is the class of the cylinder of `F` against the constant cylinder.
* `TauCeti.Floer.RawCap.hurewiczIntHom_transportAlong_vsub_eq`: for a self-homotopy `F` of a
  based loop, the Hurewicz class of `transportAlong F D -ᵥ D` is the same for every raw cap `D`.
* `TauCeti.Floer.RawCap.hurewiczIntHom_transportAlong_trans_vsub`: that class for `F.trans G`
  is the sum of the classes for `F` and for `G`.

## Proof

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

That the class does not depend on the cap follows from Tau Ceti's
`TauCeti.Floer.RawCap.transportAlong_vsub_transportAlong`: the difference of two carried caps is the
difference of the caps moved along the seam of `F`, a change of base point that the Hurewicz
homomorphism does not see
(`HomotopyGroup.hurewiczIntHom_homotopyGroupTransport`). Additivity then follows from
`TauCeti.Floer.RawCap.transportAlong_trans`, splitting the difference at `transportAlong F D`.

## References

* [V. L. Ginzburg, B. Z. Gürel, *Non-contractible periodic orbits in Hamiltonian dynamics on
  closed symplectic manifolds*][GinzburgGurel2016], §2.1
-/

public section

open CategoryTheory ContinuousMap HomotopyGroup
open scoped Topology.Homotopy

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

/-- **The Hurewicz class of carrying a raw cap along a self-homotopy does not depend on the
cap.** Let `F` be a free homotopy of loops from a based loop `γ` at `m` to itself, and `D`, `D'`
two raw caps of `γ`. Then the Hurewicz classes in `H₂(X; ℤ)` of `transportAlong F D -ᵥ D` and of
`transportAlong F D' -ᵥ D'` agree. -/
theorem hurewiczIntHom_transportAlong_vsub_eq {γ : Ω X m}
    (F : HomotopyWith γ.toContinuousMap γ.toContinuousMap fun g ↦ g 0 = g 1)
    (D D' : RawCap γ) :
    hurewiczIntHom X m 1 (transportAlong F D -ᵥ D) =
      hurewiczIntHom X m 1 (transportAlong F D' -ᵥ D') := by
  have : Nonempty (RawCap γ) := ⟨D⟩
  have hc := vsub_add_vsub_cancel (G := Additive (HomotopyGroup (Fin 2) X m)) (P := RawCap γ)
  rw [← hc (transportAlong F D') (transportAlong F D) D', ← hc (transportAlong F D) D D',
    transportAlong_vsub_transportAlong, map_add, map_add, hurewiczIntHom_homotopyGroupTransport,
    ofMul_toMul, add_left_comm, ← map_add, hc, vsub_self, map_zero, add_zero]

/-- **The Hurewicz class of carrying a raw cap along a self-homotopy is additive under
concatenation.** Let `F` and `G` be free homotopies of loops from a based loop `γ` at `m` to
itself, and `D` a raw cap of `γ`. Then the Hurewicz class in `H₂(X; ℤ)` of
`transportAlong (F.trans G) D -ᵥ D` is the sum of those of `transportAlong F D -ᵥ D` and of
`transportAlong G D -ᵥ D`. -/
theorem hurewiczIntHom_transportAlong_trans_vsub {γ : Ω X m}
    (F G : HomotopyWith γ.toContinuousMap γ.toContinuousMap fun g ↦ g 0 = g 1)
    (D : RawCap γ) :
    hurewiczIntHom X m 1 (transportAlong (F.trans G) D -ᵥ D) =
      hurewiczIntHom X m 1 (transportAlong F D -ᵥ D) +
        hurewiczIntHom X m 1 (transportAlong G D -ᵥ D) := by
  have : Nonempty (RawCap γ) := ⟨D⟩
  rw [transportAlong_trans, ← vsub_add_vsub_cancel (G := Additive (HomotopyGroup (Fin 2) X m)) _
    (transportAlong F D) D, map_add, hurewiczIntHom_transportAlong_vsub_eq G (transportAlong F D) D]
  exact add_comm _ _

end TauCeti.Floer.RawCap

end
