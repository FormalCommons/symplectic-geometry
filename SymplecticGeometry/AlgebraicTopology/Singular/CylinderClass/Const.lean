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

## Main results

* `TauCeti.Floer.RawCap.transportAlong_vsub_of_forall_eq`: for `F` with a fixed seam at `m`,
  `transportAlong F D -ᵥ D` is minus the element of `π₂(X, m)` given by the loop of based loops
  `F.loopPath h`.
* `TauCeti.Floer.RawCap.hurewiczIntHom_transportAlong_vsub_of_forall_eq`: for `F` with a fixed
  seam at `m` and a raw cap `D` of the constant loop at `m`, the Hurewicz class of
  `transportAlong F D -ᵥ D` is the class of the cylinder of `F` against the constant cylinder.
* `TauCeti.Floer.RawCap.transportAlong_eq_of_toHomotopyGroup_eq`: for free homotopies `F` and
  `F'` of a loop to itself, stated for any loop and used here for the constant one, transport of
  raw caps along `F` and along `F'` agree as soon as their cylinders, read as loops of circle
  maps, have the same class in the fundamental group of the free loop space.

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

For the dependence on the class only: equal classes give a homotopy, rel the boundary, between
the two loops of circle maps. Evaluated at each point of the circle, it is a continuous family of
free homotopies of loops from `F` to `F'`, along which Tau Ceti's
`TauCeti.Floer.RawCap.transportAlong_eq_of_continuous` keeps transport constant.

## References

* [V. L. Ginzburg, B. Z. Gürel, *Non-contractible periodic orbits in Hamiltonian dynamics on
  closed symplectic manifolds*][GinzburgGurel2016], §2.1
-/

public section

open CategoryTheory ContinuousMap HomotopyGroup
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
  -- `H` is a homotopy rel boundary from the loop of circle maps of `F` to that of `F'`. Read at
  -- the point `t` of the circle, with the time `s` of the loop, it is a continuous family of free
  -- homotopies of loops from `γ` to itself, running from `F` to `F'`.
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

end TauCeti.Floer.RawCap

end
