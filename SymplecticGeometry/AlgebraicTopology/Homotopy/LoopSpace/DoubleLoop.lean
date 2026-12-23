/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.AddCircle
public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.TorusClass
import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.ParameterTorus
import TauCeti.Topology.Instances.AddCircle.UnitInterval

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
  double loop `β` such that `freeLoopHomotopyGroupHom x 0 a` is the class of `t ↦ β t`;
* `HomotopyGroup.hurewiczIntHom_ofMul_mk_eq_singularHomologyMap`: the Hurewicz class of a
  generalized loop `p : I² → X` is the push-forward of the class `[S¹] × [S¹]` of the torus
  `ℝ / ℤ × ℝ / ℤ` along any map `f` with `f ([t], [s]) = p (s, t)`, and
  `HomotopyGroup.exists_hurewiczIntHom_ofMul_mk_eq_singularHomologyMap` gives such an `f`.

The last of these reads `p` as the double loop `s ↦ p (s, ·)` and as the loop of free loops it
gives, and combines Tau Ceti's `TauCeti.freeLoopTorusClassHom_eq_hurewiczIntHom`, the torus class
of that loop is the Hurewicz class of `p`, with
`TauCeti.freeLoopTorusClassHom_ofMul_mk_eq_singularHomologyMap`, that torus class is the
push-forward of `[S¹] × [S¹]` along the swept torus.

The second and third results above are steps of the proofs of Tau Ceti's
`TauCeti.freeLoopTorusClassHom_eq_hurewiczIntHom` and
`TauCeti.freeLoopTorusClassHom_freeLoopHomotopyGroupHom`, which prove them inline; the first is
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

namespace HomotopyGroup

/-- **The Hurewicz class of a sphere as a swept torus.** For a generalized loop `p : I² → X` at
`x`, there is a map `f` of the torus `ℝ / ℤ × ℝ / ℤ` with `f ([t], [s]) = p (s, t)` on the unit
square, whose push-forward of the class `[S¹] × [S¹]` of the torus is the Hurewicz class of
`[p] ∈ π₂(X, x)`. The two coordinates of the square are exchanged: the first coordinate of the
torus is the second of `p`. `HomotopyGroup.hurewiczIntHom_ofMul_mk_eq_singularHomologyMap` gives
the same for every such `f`. -/
theorem exists_hurewiczIntHom_ofMul_mk_eq_singularHomologyMap {X : Type} [TopologicalSpace X]
    {x : X} (p : Ω^ (Fin 2) X x) :
    ∃ f : C(AddCircle (1 : ℝ) × AddCircle (1 : ℝ), X),
      (∀ s t : I, f ((t : ℝ), (s : ℝ)) = p ![s, t]) ∧
      hurewiczIntHom X x 1 (Additive.ofMul ⟦p⟧) =
        ContinuousMap.singularHomologyMap ℤ 2 f (TauCeti.addCircleProdFundamentalClass 1 1) := by
  -- The double loop `β` of `p`, and the loop `Λ` of free loops at the constant loop that it gives.
  set q := (GenLoop.genLoopLoopHomeomorph x 1).symm p
  set β : Ω (Ω X x) (Path.refl x) := genLoopEquivOfUnique (Fin 1) q
  set Λ : Ω^ (Fin 1) C(Circle, X) (ContinuousMap.const Circle x) :=
    GenLoop.map ⟨fun γ : Path x x ↦ γ.toCircle, Path.continuous_toCircle x⟩ (Path.toCircle_refl x) q
  have hβ (t : Fin 1 → I) : Λ t = (β (t 0)).toCircle := by
    have ht : (fun _ : Fin 1 ↦ t 0) = t := funext fun i ↦ by rw [Subsingleton.elim i 0]
    simp [Λ, β, GenLoop.genLoopEquivOfUnique_apply, ht]
  have hβp (s t : I) : β s t = p ![s, t] := by
    simp only [β, q, GenLoop.genLoopEquivOfUnique_apply, GenLoop.genLoopLoopHomeomorph_symm_apply]
    exact congrArg p (funext fun i ↦ by fin_cases i <;> rfl)
  have hp : GenLoop.fromDoubleLoop β = p := GenLoop.ext _ _ fun z ↦ by
    rw [GenLoop.fromDoubleLoop_apply, hβp]
    exact congrArg p (funext fun i ↦ by fin_cases i <;> rfl)
  -- The torus swept out by `Λ` has the Hurewicz class of `p`, and is the push-forward of the
  -- parameter torus along `([t], [s]) ↦ Λ s t = p (s, t)`.
  have h := TauCeti.freeLoopTorusClassHom_eq_hurewiczIntHom β Λ hβ
  rw [fundamentalGroupLoopSpaceMulEquiv_fromPath_mk, hp] at h
  obtain ⟨ℓ, hℓ⟩ := GenLoop.exists_unitAddCircle_apply_eq Λ
  refine ⟨TauCeti.freeLoopTorusMap ℓ, fun s t ↦ ?_, ?_⟩
  · rw [TauCeti.freeLoopTorusMap_apply, hℓ s, ← TauCeti.homeomorphCircle_symm_unitToCircle t,
      Homeomorph.apply_symm_apply, hβ, Path.toCircle_unitToCircle, hβp]
  · rw [← h, TauCeti.freeLoopTorusClassHom_ofMul_mk_eq_singularHomologyMap Λ ℓ hℓ]

/-- **The Hurewicz class of a sphere is the class of its transposed torus.** Let `p : I² → X` be a
generalized loop at `x`, and `f` a map of the torus `ℝ / ℤ × ℝ / ℤ` with `f ([t], [s]) = p (s, t)`
on the unit square. Then the Hurewicz class of `[p] ∈ π₂(X, x)` is the push-forward along `f` of
the class `[S¹] × [S¹]` of the torus. The first coordinate of the torus is the second coordinate
of `p`. -/
theorem hurewiczIntHom_ofMul_mk_eq_singularHomologyMap {X : Type} [TopologicalSpace X] {x : X}
    (p : Ω^ (Fin 2) X x) (f : C(AddCircle (1 : ℝ) × AddCircle (1 : ℝ), X))
    (hf : ∀ s t : I, f ((t : ℝ), (s : ℝ)) = p ![s, t]) :
    hurewiczIntHom X x 1 (Additive.ofMul ⟦p⟧) =
      ContinuousMap.singularHomologyMap ℤ 2 f (TauCeti.addCircleProdFundamentalClass 1 1) := by
  obtain ⟨g, hg, h⟩ := exists_hurewiczIntHom_ofMul_mk_eq_singularHomologyMap p
  -- `f` and `g` agree on the image of the unit square, which is the whole torus.
  have hgf : g = f := by
    ext ⟨t, s⟩
    obtain ⟨t, rfl⟩ := AddCircle.surjective_ofUnitInterval (p := 1) t
    obtain ⟨s, rfl⟩ := AddCircle.surjective_ofUnitInterval (p := 1) s
    simp only [AddCircle.ofUnitInterval_apply, mul_one, hf, hg]
  rw [h, hgf]

end HomotopyGroup

end
