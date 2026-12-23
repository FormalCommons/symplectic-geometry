/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.TorusClass

/-!
# Spheres as double loops and as loops of free loops

A class `a ∈ π₂(X, x)` can be read in two ways: as a double loop `β`, a loop at the constant loop
of the based loops `Ω X x`, and as a loop of free loops at the constant loop
(`TauCeti.freeLoopHomotopyGroupHom x 0 a`). This file relates the two readings and the squares
they sweep out, so that a statement about torus classes of loops of free loops can be moved to
spheres without unfolding these identifications again.

## Main results

* `GenLoop.coe_congr_swap`: as a map of the square, the sphere `GenLoop.congr x (swap 0 1) p` is
  `p` composed with the transposition `SingularCube.squareSwap`;
* `GenLoop.freeLoopTorus_eq_congr_swap_fromDoubleLoop`: the torus swept out by the loop of free
  loops `t ↦ β t` of a double loop `β` is the square of `β` with its coordinates exchanged;
* `TauCeti.exists_doubleLoop_freeLoopHomotopyGroupHom`: every `a ∈ π₂(X, x)` is the class of a
  double loop `β` such that `freeLoopHomotopyGroupHom x 0 a` is the class of `t ↦ β t`.

The last two are steps of the proofs of Tau Ceti's `TauCeti.freeLoopTorusClassHom_eq_hurewiczIntHom`
and `TauCeti.freeLoopTorusClassHom_freeLoopHomotopyGroupHom`, which prove them inline; the first is
proved inline in Tau Ceti's `GenLoop.cubicalHurewicz_congr_swap`.
-/

public section

open scoped unitInterval Topology.Homotopy

variable {X : Type*} [TopologicalSpace X] {x : X}

namespace GenLoop

/-- **Exchanging the coordinates of a sphere is composition with the transposition.** As a map
of the square, `GenLoop.congr x (swap 0 1) p` is `p ∘ SingularCube.squareSwap`. -/
theorem coe_congr_swap (p : Ω^ (Fin 2) X x) :
    ((GenLoop.congr x (Equiv.swap 0 1) p : Ω^ (Fin 2) X x) : C(Fin 2 → I, X)) =
      (p : C(Fin 2 → I, X)).comp TauCeti.SingularCube.squareSwap := by
  ext z
  rw [ContinuousMap.comp_apply, TauCeti.SingularCube.squareSwap_apply]
  exact GenLoop.congr_apply _ p z

/-- **The torus of a double loop is its transposed square.** For a double loop `β` at the
constant loop of `Ω X x` and a loop `Λ` of free loops with `Λ t = β (t 0)` read on the circle,
the torus that `Λ` sweeps out is the square of `β` with its two coordinates exchanged. -/
theorem freeLoopTorus_eq_congr_swap_fromDoubleLoop (β : Ω (Ω X x) (Path.refl x))
    (Λ : Ω^ (Fin 1) C(Circle, X) (ContinuousMap.const Circle x))
    (hβ : ∀ t, Λ t = (β (t 0)).toCircle) (hΛ : ∀ t, Λ t 1 = x) :
    GenLoop.freeLoopTorus Λ hΛ = GenLoop.congr x (Equiv.swap 0 1) (GenLoop.fromDoubleLoop β) :=
  GenLoop.ext _ _ fun z ↦ by
    rw [GenLoop.freeLoopTorus_apply, hβ, Path.toCircle_unitToCircle, GenLoop.congr_apply,
      GenLoop.fromDoubleLoop_apply]
    simp

end GenLoop

namespace TauCeti

/-- **A sphere as a double loop and as a loop of free loops.** Every `a ∈ π₂(X, x)` is the class
(`HomotopyGroup.fundamentalGroupLoopSpaceMulEquiv`) of a double loop `β` at the constant loop of
`Ω X x`, and the class of the loop `Λ` of free loops `t ↦ β t`, read on the circle, is
`freeLoopHomotopyGroupHom x 0 a`. -/
theorem exists_doubleLoop_freeLoopHomotopyGroupHom (x : X) (a : HomotopyGroup (Fin 2) X x) :
    ∃ (β : Ω (Ω X x) (Path.refl x)) (Λ : Ω^ (Fin 1) C(Circle, X) (ContinuousMap.const Circle x)),
      (∀ t, Λ t = (β (t 0)).toCircle) ∧ freeLoopHomotopyGroupHom x 0 a = ⟦Λ⟧ ∧
        HomotopyGroup.fundamentalGroupLoopSpaceMulEquiv
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β)) = a := by
  obtain ⟨b, rfl⟩ := (basedMapCircleHomotopyGroupMulEquiv x 0).surjective a
  rw [freeLoopHomotopyGroupHom_basedMapCircleHomotopyGroupMulEquiv,
    basedMapCircleHomotopyGroupMulEquiv_apply]
  induction b using Quotient.inductionOn with | h β => ?_
  -- `β`, read in the loops at `x`, is a double loop `β'` at the constant loop
  let β' : Ω (Ω X x) (Path.refl x) := genLoopEquivOfUnique (Fin 1)
    (GenLoop.map ⟨basedMapCircleOneHomeomorphPath x, (basedMapCircleOneHomeomorphPath x).continuous⟩
      ((Homeomorph.symm_apply_eq _).1 (basedMapCircleOneHomeomorphPath_symm_refl x)).symm β)
  have h : HomotopyGroup.fundamentalGroupLoopSpaceMulEquiv
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β')) =
        HomotopyGroup.pathLoopSpaceMulEquiv 0 ⟦(genLoopEquivOfUnique (Fin 1)).symm β'⟧ := by
    rw [HomotopyGroup.fundamentalGroupLoopSpaceMulEquiv_apply,
      HomotopyGroup.pi1MulEquivFundamentalGroup_symm_fromPath_mk]
  rw [Equiv.symm_apply_apply] at h
  rw [HomotopyGroup.map_mk, HomotopyGroup.map_mk, ← h]
  refine ⟨β', _, fun t ↦ ?_, rfl, rfl⟩
  have ht : (fun _ : Fin 1 ↦ t 0) = t := funext fun i ↦ by rw [Subsingleton.elim i 0]
  ext z
  obtain ⟨s, rfl⟩ := unitToCircle_surjective z
  rw [Path.toCircle_unitToCircle]
  simp [β', basedMapCircleOneHomeomorphPath_apply, ht]

end TauCeti

end
