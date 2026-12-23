/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.VectorBundle.Complex.FreeLoop

/-!
# The Chern transgression of loops of based loops

Throughout, `E` is a complex vector bundle on `X` whose model fibre `F` is finite-dimensional. A
class `a ∈ π₂(X, x)` is a loop of based loops at the constant loop
(`TauCeti.freeLoopHomotopyGroupHom x 0 a`), and Tau Ceti's Chern transgression
`TauCeti.freeLoopClutchingNumberHom` evaluates the first Chern number of `E` on the torus it sweeps
out. That torus is the sphere of `a` with its two coordinates exchanged, so the transgression is
minus the clutching number of `a`:

* `TauCeti.clutchingNumber_congr_swap`: exchanging the two coordinates of a sphere negates its
  clutching number;
* `TauCeti.freeLoopClutchingNumberHom_ofMul_mk_eq_neg`: the Chern transgression of a double loop
  `β` read as a loop of free loops is minus the clutching number of its class in `π₂(X, x)`;
* `TauCeti.freeLoopClutchingNumberHom_freeLoopHomotopyGroupHom`: the Chern transgression of
  `freeLoopHomotopyGroupHom x 0 a` is `-clutchingNumberHom F E x a`.

The last two follow the proofs of Tau Ceti's `TauCeti.freeLoopTorusClassHom_eq_hurewiczIntHom` and
`TauCeti.freeLoopTorusClassHom_freeLoopHomotopyGroupHom`, which compute the torus class of the same
loops in singular homology; there the exchange of coordinates is
`GenLoop.cubicalHurewicz_congr_swap`, here it is `TauCeti.torusClutchingNumber_comp_squareSwap`.

## References

* J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §14 (Chern classes of complex vector bundles, and clutching).
-/

public section

open Bundle
open scoped unitInterval Topology.Homotopy

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
  [FiniteDimensional ℂ F] (E : X → Type*) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  [VectorBundle ℂ F E] [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℂ (E x)]

/-- **Exchanging the coordinates of a sphere negates its clutching number.** The sphere
`(s, t) ↦ p (t, s)` has clutching number minus that of `p`. -/
@[simp]
theorem clutchingNumber_congr_swap {x : X} (p : Ω^ (Fin 2) X x) :
    clutchingNumber F E (_root_.GenLoop.congr x (Equiv.swap 0 1) p) = -clutchingNumber F E p := by
  have h : ((_root_.GenLoop.congr x (Equiv.swap 0 1) p : Ω^ (Fin 2) X x) : C(Fin 2 → I, X)) =
      (p : C(Fin 2 → I, X)).comp SingularCube.squareSwap := by
    ext z
    rw [ContinuousMap.comp_apply, SingularCube.squareSwap_apply]
    exact GenLoop.congr_apply _ p z
  rw [← torusClutchingNumber_eq_clutchingNumber, ← torusClutchingNumber_eq_clutchingNumber, h,
    torusClutchingNumber_comp_squareSwap]

/-- **The Chern transgression of a double loop read as a loop of free loops.** A double loop `β`
at the constant loop of `Ω X x`, read as the loop `Λ` of free loops `t ↦ β t`, has Chern
transgression minus the clutching number of `E` on the element of `π₂(X, x)` that `β` represents
(`HomotopyGroup.fundamentalGroupLoopSpaceMulEquiv`): the torus of `Λ` is the square of `β` with
its two coordinates exchanged. -/
theorem freeLoopClutchingNumberHom_ofMul_mk_eq_neg {x : X} (β : Ω (Ω X x) (Path.refl x))
    (Λ : Ω^ (Fin 1) C(Circle, X) (ContinuousMap.const Circle x))
    (hβ : ∀ t, Λ t = (β (t 0)).toCircle) :
    freeLoopClutchingNumberHom F E _ (Additive.ofMul ⟦Λ⟧) =
      -clutchingNumberHom F E x (Additive.ofMul (HomotopyGroup.fundamentalGroupLoopSpaceMulEquiv
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β)))) := by
  have hΛ (t : Fin 1 → I) : Λ t 1 = x := by rw [hβ, Path.toCircle_one]
  -- The torus swept out by `Λ` is the transposed square of `β`.
  have htorus : GenLoop.freeLoopTorus Λ hΛ =
      _root_.GenLoop.congr x (Equiv.swap 0 1) (GenLoop.fromDoubleLoop β) :=
    GenLoop.ext _ _ fun z ↦ by
      rw [GenLoop.freeLoopTorus_apply, hβ, Path.toCircle_unitToCircle, GenLoop.congr_apply,
        GenLoop.fromDoubleLoop_apply]
      simp
  rw [freeLoopClutchingNumberHom_ofMul_mk_eq_clutchingNumber Λ hΛ, htorus,
    clutchingNumber_congr_swap, HomotopyGroup.fundamentalGroupLoopSpaceMulEquiv_fromPath_mk,
    clutchingNumberHom_apply_mk]

/-- **The Chern transgression of a sphere read as a loop of based loops.** A class
`a ∈ π₂(X, x)` is a loop at the constant loop of based loops at `x`
(`TauCeti.freeLoopHomotopyGroupHom`); the Chern transgression of `E` on that loop is minus the
clutching number of `E` on `a`. -/
@[simp]
theorem freeLoopClutchingNumberHom_freeLoopHomotopyGroupHom (x : X)
    (a : HomotopyGroup (Fin 2) X x) :
    freeLoopClutchingNumberHom F E (ContinuousMap.const Circle x)
        (Additive.ofMul (freeLoopHomotopyGroupHom x 0 a)) =
      -clutchingNumberHom F E x (Additive.ofMul a) := by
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
  refine freeLoopClutchingNumberHom_ofMul_mk_eq_neg F E β' _ fun t ↦ ?_
  have ht : (fun _ : Fin 1 ↦ t 0) = t := funext fun i ↦ by rw [Subsingleton.elim i 0]
  ext z
  obtain ⟨s, rfl⟩ := unitToCircle_surjective z
  rw [Path.toCircle_unitToCircle]
  simp [β', basedMapCircleOneHomeomorphPath_apply, ht]

end TauCeti
