/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Homotopy.AsymptoticCylinderClass
public import SymplecticGeometry.Topology.Homotopy.Curry
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Sphere
public import TauCeti.Geometry.Symplectic.Floer.Cap.Transport
import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Const

/-!
# Transport of raw caps along free homotopies of loops

Tau Ceti carries a raw cap `D` of a based loop `γ₀` along a free homotopy of loops `F` from `γ₀`
to `γ₁` (`TauCeti.Floer.RawCap.transportAlong`). This file studies it.

For `F` from a loop `γ` to itself: read on the circle
(`ContinuousMap.HomotopyWith.toAddCircleHomotopy`), `F` is a loop in the space
`C(AddCircle 1, X)` of free loops, so it has a class in the fundamental group of that space
(`ContinuousMap.Homotopy.toHomotopyGroup`), and the transport depends only on this class.

Two raw caps of the same loop differ by an element of `π₂`, and the file also studies the image
of such differences under the Hurewicz homomorphism `hurewiczIntHom` to `H₂(X; ℤ)`.

Along a free homotopy from the constant loop at `m` to the constant loop at `m'` through constant
loops, the trivial cap is carried to the trivial cap. For `m' = m`, that image then vanishes.

For a free homotopy `F` from the constant loop at `m` to itself, with any seam, the Hurewicz
image of `transportAlong F D -ᵥ D` is, with the sign `+1`, the class in `H₂(X; ℤ)` of the cylinder
of `F` against the constant cylinder (`ContinuousMap.Homotopy.cylinderHomologyClass`). Last, for
two free homotopies `F` and `F'` from the constant loop at `m` to a loop `γ` at `y`, the caps
carried along them differ by an element of `π₂(X, y)`, whose Hurewicz image is, with the same
sign, the class of the two cylinders of `F'` and `F`. The same holds for two homotopies of circle
maps from the constant map at `m`, read as free homotopies of loops
(`ContinuousMap.Homotopy.toLoopHomotopy`).

## Main results

* `TauCeti.Floer.RawCap.transportAlong_eq_of_toHomotopyGroup_eq`: for free homotopies `F` and
  `F'` of a loop `γ` to itself whose loops of circle maps have the same class in `π₁` of the free
  loop space, `transportAlong F D = transportAlong F' D` for every raw cap `D` of `γ`. The case
  of the constant loop at `m` is `hf := Path.toAddCircle_refl m`.
* `TauCeti.Floer.RawCap.transportAlong_id_of_forall_apply_eq`: along a free homotopy from the
  constant loop at `m` to the constant loop at `m'` through constant loops, the trivial cap is
  carried to the trivial cap.
* `TauCeti.Floer.RawCap.hurewiczIntHom_transportAlong_vsub_transportAlong`: carrying two raw caps
  along `F` does not change the Hurewicz class of their difference.
* `TauCeti.Floer.RawCap.hurewiczIntHom_transportAlong_vsub_eq`: for a free homotopy `F` from a
  based loop to itself, the Hurewicz class of `transportAlong F D -ᵥ D` is the same for every raw
  cap `D`.
* `TauCeti.Floer.RawCap.hurewiczIntHom_transportAlong_trans_vsub`: that class for `F.trans G` is
  the sum of the classes for `F` and for `G`.
* `TauCeti.Floer.RawCap.hurewiczIntHom_transportAlong_vsub_eq_zero_of_forall_apply_eq`: that class
  is `0` for a free homotopy from the constant loop at `m` to itself through constant loops.
* `TauCeti.Floer.RawCap.transportAlong_vsub_of_forall_eq`: for `F` from the constant loop at `m`
  to itself with a fixed seam at `m`, `transportAlong F D -ᵥ D` is minus the element of
  `π₂(X, m)` given by the loop of based loops `F.loopPath h`.
* `TauCeti.Floer.RawCap.hurewiczIntHom_transportAlong_vsub_of_forall_eq`: for such `F` and a raw
  cap `D` of the constant loop at `m`, the Hurewicz class of `transportAlong F D -ᵥ D` is the
  class of the cylinder of `F` against the constant cylinder.
* `TauCeti.Floer.RawCap.hurewiczIntHom_transportAlong_vsub_eq_cylinderHomologyClass`: the same
  for any free homotopy `F` from the constant loop at `m` to itself, whatever its seam.
* `TauCeti.Floer.RawCap.hurewiczIntHom_transportAlong_vsub_transportAlong_eq_cylinderHomologyClass`
  (two cylinders): for free homotopies `F` and `F'` from the constant loop at `m` to a loop `γ`
  and a raw cap `D` of the constant loop, the Hurewicz class of
  `transportAlong F' D -ᵥ transportAlong F D` is the class of the cylinders of `F'` and `F`.
* `TauCeti.Floer.RawCap.hurewiczIntHom_transportAlong_toLoopHomotopy_vsub`: the same for two
  homotopies `w` and `w'` of circle maps from the constant map at `m`, as the class
  `w'.cylinderHomologyClass w`.

## Proofs

Equal classes give a homotopy, rel the boundary, between the two loops of circle maps. For each
value `μ` of its homotopy parameter, it gives a free homotopy of loops from `γ` to itself, with
the circle as the loop coordinate. These free homotopies form a continuous family that runs from
`F` to `F'`, along which Tau Ceti's `TauCeti.Floer.RawCap.transportAlong_eq_of_continuous` keeps
the transport constant.

Tau Ceti's `TauCeti.Floer.RawCap.transportAlong_vsub_transportAlong` writes the difference of two
carried caps as the difference of the caps moved along the seam of `F`, a change of base point
that the Hurewicz homomorphism does not see (`HomotopyGroup.hurewiczIntHom_homotopyGroupTransport`).
For a self-homotopy, independence of the cap follows by splitting differences of caps, and
additivity follows from `TauCeti.Floer.RawCap.transportAlong_trans`, splitting the difference at
`transportAlong F D`.

A free homotopy `F` through constant loops runs along the path `ℓ s = F (s, 0)` from `m` to `m'`.
The cylinders `(s, t) ↦ ℓ (μ ⊔ s)` form a continuous family from `F` to a constant cylinder, so
Tau Ceti's `TauCeti.Floer.RawCap.transportAlong_id_eq_of_continuous` and
`TauCeti.Floer.RawCap.transportAlong_refl` carry the trivial cap along `F` to the trivial cap. By
independence of the cap, the Hurewicz class is then that of `𝟙 _ -ᵥ 𝟙 _ = 0`.

For a fixed seam, Tau Ceti's `TauCeti.Floer.RawCap.transportAlong_of_forall_eq` writes the
carried cap as the class `P` of the loop of based loops `F.loopPath h`, run backwards and followed
by `D`. Since `D` is itself a loop at the constant loop, the difference `transportAlong F D -ᵥ D`
is the conjugate of `P⁻¹` by `D` in `π₁(Ω X m, refl m) ≅ π₂(X, m)`, a commutative group, so it is
minus the element of `π₂(X, m)` given by `P`. On the side of cylinders, the class of the cylinder
against the constant cylinder is minus Tau Ceti's torus class of the loop of free loops that it
traces (`ContinuousMap.Homotopy.freeLoopTorusClassHom_homeomorphEquiv_toHomotopyGroup`). That
loop of free loops is `F.loopPath h` read on `Circle`, so Tau Ceti's
`TauCeti.freeLoopTorusClassHom_eq_hurewiczIntHom` makes its torus class the Hurewicz class of `P`.
The two signs cancel.

For any seam, `ContinuousMap.HomotopyWith.exists_toHomotopyGroup_eq_trans_constLoopsHomotopy`
writes the class of `F` in `π₁` of the free loop space as that of `F₀.trans ℓ.constLoopsHomotopy`,
with `F₀` of fixed seam. On the side of caps, the transport depends only on this class, its
Hurewicz class adds up under concatenation and vanishes for the constant loops. On the side of
cylinders, the class depends only on the class in `π₁`
(`ContinuousMap.Homotopy.cylinderHomologyClass_refl_eq_of_toHomotopyGroup_eq`), and that of the
concatenation splits as the class of `F₀` plus that of `ℓ.constLoopsHomotopy`
(`ContinuousMap.Homotopy.cylinderHomologyClass_trans_self`), which is `0`
(`Path.cylinderHomologyClass_constLoopsHomotopy`).

For two cylinders `F` and `F'` from the constant loop, carrying a cap along `F'` is carrying it
along the self-cylinder `F'.trans F.symm` of the constant loop and then along `F`, by Tau Ceti's
`TauCeti.Floer.RawCap.transportAlong_trans` and
`TauCeti.Floer.RawCap.transportAlong_symm_transportAlong`. Carrying two caps along `F` keeps the
Hurewicz class of their difference, so the case of any seam applies, and
`ContinuousMap.Homotopy.cylinderHomologyClass_trans_symm_refl` turns the class of
`F'.trans F.symm` against the constant cylinder into the class of `F'` and `F`. For two
homotopies of circle maps, reading them as free homotopies of loops and back gives them again
(`ContinuousMap.Homotopy.toAddCircleHomotopy_toLoopHomotopy`), so this case applies.

## References

* [V. L. Ginzburg, B. Z. Gürel, *Non-contractible periodic orbits in Hamiltonian dynamics on
  closed symplectic manifolds*][GinzburgGurel2016], §2.1
-/

public section

open CategoryTheory ContinuousMap HomotopyGroup
open scoped Topology.Homotopy unitInterval

namespace TauCeti.Floer.RawCap

section Class

variable {X : Type*} [TopologicalSpace X]

/-- **Transport depends only on the class of the cylinder in the fundamental group of the free
loop space.** Let `F` and `F'` be free homotopies of a loop `γ` at `x` to itself. Read on the
circle, each is a loop at `γ.toAddCircle 1` in `C(AddCircle 1, X)`, written here at a map `f`
equal to it. If these two loops have the same class in `π₁(C(AddCircle 1, X), f)`, then carrying
any raw cap of `γ` along `F` gives the same raw cap as carrying it along `F'`. For `γ` the
constant loop at `m`, take for `f` the constant map at `m` and for `hf` `Path.toAddCircle_refl m`.
-/
theorem transportAlong_eq_of_toHomotopyGroup_eq {x : X} {γ : Ω X x}
    {f : C(AddCircle (1 : ℝ), X)} (hf : γ.toAddCircle 1 = f)
    {F F' : HomotopyWith γ.toContinuousMap γ.toContinuousMap fun g ↦ g 0 = g 1}
    (h : ((F.toAddCircleHomotopy 1).cast hf hf).toHomotopyGroup =
      ((F'.toAddCircleHomotopy 1).cast hf hf).toHomotopyGroup)
    (D : RawCap γ) : transportAlong F D = transportAlong F' D := by
  rw [Homotopy.toHomotopyGroup_def, Homotopy.toHomotopyGroup_def] at h
  obtain ⟨H⟩ := Quotient.exact h
  -- `H` is a homotopy rel boundary from the loop of circle maps of `F` to that of `F'`. For each
  -- value `μ` of its parameter, with the time `s` of the loop and the point `t` of the circle as
  -- loop coordinate, it is a free homotopy of loops from `γ` to itself.
  have hH₀ (s t : I) : H (0, fun _ ↦ s) ((t : ℝ) : AddCircle (1 : ℝ)) = F (s, t) := by
    simpa using F.toAddCircleHomotopy_apply_mul (p := 1) s t
  have hH₁ (s t : I) : H (1, fun _ ↦ s) ((t : ℝ) : AddCircle (1 : ℝ)) = F' (s, t) := by
    simpa using F'.toAddCircleHomotopy_apply_mul (p := 1) s t
  have hHb (μ : I) {s : I} (hs : s = 0 ∨ s = 1) (t : I) :
      H (μ, fun _ ↦ s) ((t : ℝ) : AddCircle (1 : ℝ)) = γ t := by
    rw [H.eq_fst μ ⟨0, hs⟩]
    rcases hs with rfl | rfl <;> simpa [← hf] using γ.toAddCircle_apply_mul (p := 1) t
  let Φ : I → HomotopyWith γ.toContinuousMap γ.toContinuousMap fun g ↦ g 0 = g 1 := fun μ ↦
    { toFun := fun q ↦ H (μ, fun _ ↦ q.1) ((q.2 : ℝ) : AddCircle (1 : ℝ))
      continuous_toFun := by fun_prop
      map_zero_left := hHb μ (.inl rfl)
      map_one_left := hHb μ (.inr rfl)
      prop' := fun s ↦ by simp [AddCircle.coe_period (p := (1 : ℝ))] }
  have hΦ (μ : I) (q : I × I) : Φ μ q = H (μ, fun _ ↦ q.1) ((q.2 : ℝ) : AddCircle (1 : ℝ)) :=
    (rfl)
  have h₀ : Φ 0 = F := HomotopyWith.ext fun q ↦ by rw [hΦ, hH₀]
  have h₁ : Φ 1 = F' := HomotopyWith.ext fun q ↦ by rw [hΦ, hH₁]
  rw [← h₀, ← h₁]
  exact transportAlong_eq_of_continuous Φ (by simp only [hΦ]; fun_prop) D

/-- **Carrying the trivial cap along a cylinder of constant loops.** Let `F` be a free homotopy
of loops from the constant loop at `m` to the constant loop at `m'` that runs through constant
loops: `F (s, t) = F (s, 0)` for all `s` and `t`. Then carrying the trivial raw cap `𝟙 _` of the
constant loop at `m` along `F` gives the trivial raw cap `𝟙 _` of the constant loop at `m'`. -/
theorem transportAlong_id_of_forall_apply_eq {m m' : X}
    (F : HomotopyWith (Path.refl m).toContinuousMap (Path.refl m').toContinuousMap
      fun g ↦ g 0 = g 1)
    (hF : ∀ s t, F (s, t) = F (s, 0)) :
    transportAlong F (𝟙 _) = 𝟙 _ := by
  -- The path `ℓ` from `m` to `m'` along which `F` runs, and the family `Φ μ` of cylinders of
  -- constant loops along `ℓ` from time `μ` on, from `Φ 0`, which is `F` up to the equality
  -- `ℓ 0 = m` of its start, to the constant cylinder `Φ 1` at `ℓ 1`, which is `m'` up to
  -- equality.
  set ℓ : I → X := fun s ↦ F (s, 0)
  have hℓ : Continuous ℓ := by fun_prop
  have hℓ₀ : ℓ 0 = m := by simp [ℓ]
  have hℓ₁ : ℓ 1 = m' := by simp [ℓ]
  let Φ : ∀ μ : I, HomotopyWith (Path.refl (ℓ μ)).toContinuousMap
      (Path.refl m').toContinuousMap fun g ↦ g 0 = g 1 := fun μ ↦
    { toFun := fun q ↦ ℓ (μ ⊔ q.1)
      continuous_toFun := hℓ.comp (continuous_const.sup continuous_fst)
      map_zero_left := fun _ ↦ by simp
      map_one_left := fun _ ↦ by simpa [sup_eq_right.2 unitInterval.le_one'] using hℓ₁
      prop' := fun _ ↦ rfl }
  have hΦ (μ : I) (q : I × I) : Φ μ q = ℓ (μ ⊔ q.1) := (rfl)
  have hc : Continuous fun q : I × I × I ↦ Φ q.1 q.2 := by
    simp only [hΦ]
    exact hℓ.comp (continuous_fst.sup (continuous_fst.comp continuous_snd))
  rw [← transportAlong_id_congr hℓ₀ (F' := Φ 0) fun ρ t _ ↦ by
      rw [hΦ, sup_eq_right.2 unitInterval.nonneg', hF],
    transportAlong_id_eq_of_continuous Φ hc,
    transportAlong_id_congr hℓ₁ (F := HomotopyWith.refl (P := fun g : C(I, X) ↦ g 0 = g 1)
      (Path.refl m').toContinuousMap ((Path.refl m').source.trans (Path.refl m').target.symm))
      fun ρ t _ ↦ by simp [hΦ, sup_eq_left.2 unitInterval.le_one', hℓ₁]]
  exact transportAlong_refl _

end Class

section Hurewicz

variable {X : Type} [TopologicalSpace X]

/-- **Carrying two raw caps does not change the Hurewicz class of their difference.** Let `F` be
a free homotopy of loops from a based loop `γ₀` at `x` to a based loop `γ₁` at `y`, and `D'`, `D`
two raw caps of `γ₀`. Then the Hurewicz class in `H₂(X; ℤ)` of
`transportAlong F D' -ᵥ transportAlong F D` is that of `D' -ᵥ D`. -/
theorem hurewiczIntHom_transportAlong_vsub_transportAlong {x y : X} {γ₀ : Ω X x} {γ₁ : Ω X y}
    (F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g ↦ g 0 = g 1)
    (D' D : RawCap γ₀) :
    hurewiczIntHom X y 1 (transportAlong F D' -ᵥ transportAlong F D) =
      hurewiczIntHom X x 1 (D' -ᵥ D) := by
  rw [transportAlong_vsub_transportAlong, hurewiczIntHom_homotopyGroupTransport, ofMul_toMul]

/-- **The Hurewicz class of carrying a raw cap along a self-homotopy does not depend on the
cap.** Let `F` be a free homotopy of loops from a based loop `γ` at `m` to itself, and `D`, `D'`
two raw caps of `γ`. Then the Hurewicz classes in `H₂(X; ℤ)` of `transportAlong F D -ᵥ D` and of
`transportAlong F D' -ᵥ D'` agree. -/
theorem hurewiczIntHom_transportAlong_vsub_eq {m : X} {γ : Ω X m}
    (F : HomotopyWith γ.toContinuousMap γ.toContinuousMap fun g ↦ g 0 = g 1)
    (D D' : RawCap γ) :
    hurewiczIntHom X m 1 (transportAlong F D -ᵥ D) =
      hurewiczIntHom X m 1 (transportAlong F D' -ᵥ D') := by
  have : Nonempty (RawCap γ) := ⟨D⟩
  have hc := vsub_add_vsub_cancel (G := Additive (HomotopyGroup (Fin 2) X m)) (P := RawCap γ)
  rw [← hc (transportAlong F D') (transportAlong F D) D', ← hc (transportAlong F D) D D',
    map_add, map_add, hurewiczIntHom_transportAlong_vsub_transportAlong, add_left_comm,
    ← map_add, hc, vsub_self, map_zero, add_zero]

/-- **The Hurewicz class of carrying a raw cap along a self-homotopy is additive under
concatenation.** Let `F` and `G` be free homotopies of loops from a based loop `γ` at `m` to
itself, and `D` a raw cap of `γ`. Then the Hurewicz class in `H₂(X; ℤ)` of
`transportAlong (F.trans G) D -ᵥ D` is the sum of those of `transportAlong F D -ᵥ D` and of
`transportAlong G D -ᵥ D`. -/
theorem hurewiczIntHom_transportAlong_trans_vsub {m : X} {γ : Ω X m}
    (F G : HomotopyWith γ.toContinuousMap γ.toContinuousMap fun g ↦ g 0 = g 1)
    (D : RawCap γ) :
    hurewiczIntHom X m 1 (transportAlong (F.trans G) D -ᵥ D) =
      hurewiczIntHom X m 1 (transportAlong F D -ᵥ D) +
        hurewiczIntHom X m 1 (transportAlong G D -ᵥ D) := by
  have : Nonempty (RawCap γ) := ⟨D⟩
  rw [transportAlong_trans, ← vsub_add_vsub_cancel (G := Additive (HomotopyGroup (Fin 2) X m)) _
    (transportAlong F D) D, map_add, hurewiczIntHom_transportAlong_vsub_eq G (transportAlong F D) D]
  exact add_comm _ _

/-- **The Hurewicz class of carrying a raw cap along a cylinder of constant loops is zero.** Let
`F` be a free homotopy of loops from the constant loop at `m` to itself that runs through constant
loops, `F (s, t) = F (s, 0)` for all `s` and `t`, so that `F` is the cylinder of constant loops
along the loop `s ↦ F (s, 0)` at `m`, such as `Path.constLoopsHomotopy ℓ` for a loop `ℓ` at `m`.
Then for every raw cap `D` of the constant loop, the Hurewicz class in `H₂(X; ℤ)` of
`transportAlong F D -ᵥ D` is `0`. -/
theorem hurewiczIntHom_transportAlong_vsub_eq_zero_of_forall_apply_eq {m : X}
    (F : HomotopyWith (Path.refl m).toContinuousMap (Path.refl m).toContinuousMap
      fun g ↦ g 0 = g 1)
    (hF : ∀ s t, F (s, t) = F (s, 0)) (D : RawCap (Path.refl m)) :
    hurewiczIntHom X m 1 (transportAlong F D -ᵥ D) = 0 := by
  rw [hurewiczIntHom_transportAlong_vsub_eq F D (𝟙 _), transportAlong_id_of_forall_apply_eq F hF,
    vsub_self, map_zero]

end Hurewicz

/-! ### Self-cylinders of a constant loop -/

section Const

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
  -- The side of cylinders: the class of `F` is that of `F₀.trans ℓ.constLoopsHomotopy`, which
  -- splits as the class of `F₀` plus that of `ℓ.constLoopsHomotopy`, which is `0`.
  rw [Homotopy.cylinderHomologyClass_refl_eq_of_toHomotopyGroup_eq hF,
    HomotopyWith.toAddCircleHomotopy_trans_cast _ _ _ (Path.toAddCircle_refl m),
    ← Homotopy.cylinderHomologyClass_add_cylinderHomologyClass _
      ((ℓ.constLoopsHomotopy.toAddCircleHomotopy 1).cast (Path.toAddCircle_refl m)
        (Path.toAddCircle_refl m)),
    Homotopy.cylinderHomologyClass_trans_self, Path.cylinderHomologyClass_constLoopsHomotopy,
    add_zero, transportAlong_eq_of_toHomotopyGroup_eq (Path.toAddCircle_refl m)
      (F' := F₀.trans ℓ.constLoopsHomotopy) hF D,
    hurewiczIntHom_transportAlong_trans_vsub,
    hurewiczIntHom_transportAlong_vsub_eq_zero_of_forall_apply_eq ℓ.constLoopsHomotopy
      (fun s t ↦ by simp) D,
    add_zero, hurewiczIntHom_transportAlong_vsub_of_forall_eq F₀ h₀ D]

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
    HomotopyWith.toAddCircleHomotopy_trans_cast _ _ _ rfl, HomotopyWith.toAddCircleHomotopy_symm,
    Homotopy.cast_symm, Homotopy.cylinderHomologyClass_trans_symm_refl]

/-- **Carrying a raw cap along two cylinders of circle maps from a constant loop.** Let `w` and
`w'` be homotopies of circle maps from the constant map at `m` to a map `g` of `AddCircle 1`
that is the circle map of a loop `γ` at `y`, and `D` a raw cap of the constant loop at `m`. Read
`w` and `w'` as free homotopies of loops from the constant loop to `γ`
(`ContinuousMap.Homotopy.toLoopHomotopy`). Then the Hurewicz class of the difference of the caps
carried along them is, with the sign `+1`, the class `w'.cylinderHomologyClass w` in
`H₂(X; ℤ)`. -/
theorem hurewiczIntHom_transportAlong_toLoopHomotopy_vsub {y : X} {γ : Ω X y}
    {g : C(AddCircle (1 : ℝ), X)} (hg : γ.toAddCircle 1 = g)
    (w w' : Homotopy (ContinuousMap.const _ m) g) (D : RawCap (Path.refl m)) :
    hurewiczIntHom X y 1 (transportAlong (w'.toLoopHomotopy (Path.toAddCircle_refl m) hg) D -ᵥ
        transportAlong (w.toLoopHomotopy (Path.toAddCircle_refl m) hg) D) =
      w'.cylinderHomologyClass w := by
  subst hg
  rw [hurewiczIntHom_transportAlong_vsub_transportAlong_eq_cylinderHomologyClass,
    Homotopy.toAddCircleHomotopy_toLoopHomotopy, Homotopy.toAddCircleHomotopy_toLoopHomotopy]

end Const

end TauCeti.Floer.RawCap

end
