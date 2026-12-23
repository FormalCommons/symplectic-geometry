/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Countable
public import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Sphere
public import TauCeti.Geometry.Manifold.Morse.CWModel
public import TauCeti.Geometry.Manifold.SmoothSingular.Period
import SymplecticGeometry.Geometry.Manifold.SmoothSingular.Rectangle
import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.ParameterTorus
import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.TorusClass
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Cylinder.Reflection
import TauCeti.Topology.MappingSpace.FreeLoop

/-!
# Periods of closed forms on compact manifolds

This file adds to Tau Ceti's `TauCeti.closedFormHomologyPeriod`, the periods
`H_p(M; ℤ) →+ ℝ` of a closed smooth real `p`-form `φ`, a statement about their size and their
values on the Hurewicz classes of spheres.

## Main results

* `TauCeti.countable_range_closedFormHomologyPeriod`: on a compact boundaryless manifold, the
  periods of a closed form form a countable subset of `ℝ`.
* `TauCeti.closedFormHomologyPeriod_hurewiczIntHom`: on the Hurewicz class of `a ∈ π₂(M, x)`, the
  period of a closed two-form is minus its integral `TauCeti.sphereIntegralHom` over `a`.

The manifold has the homotopy type of a finite CW complex (`TauCeti.FiniteCWType.of_isManifold`),
so `H_p(M; ℤ)` is a finitely generated abelian group
(`TauCeti.finite_singularHomology_of_finiteCWType`), hence countable, and so is the image of the
additive map `closedFormHomologyPeriod φ`. The passage from the finiteness of the singular
homology module to the homology of `singularChains ℤ` follows the proof of the instance
`FiniteDimensional ℝ (deRhamCohomology I M 1)` in Tau Ceti's
`Geometry/Manifold/DeRham/FiniteDimensional.lean`.

For the Hurewicz classes, represent `a` by a smooth sphere `v` (`TauCeti.exists_isSmoothSphere`),
whose integral is `∫_{[0,1]²} v^* φ` (`TauCeti.sphereIntegral_mk`). Read the square of `v` as the
loop `s ↦ v (s, ·)` of free loops at the constant loop. Tau Ceti's
`TauCeti.freeLoopTorusClassHom_eq_hurewiczIntHom` says that the torus that loop sweeps out has the
Hurewicz class of `a`, and `TauCeti.freeLoopTorusClassHom_ofMul_mk_eq_singularHomologyMap` writes
that class as the push-forward of the class of the parameter torus along
`([t], [s]) ↦ v (s, t)`, with the loop coordinate first. So the period is the rectangle integral of
`v ∘ Prod.swap` (`TauCeti.rectangleIntegral_eq_closedFormHomologyPeriod`), which is minus that of
`v` (`TauCeti.rectangleIntegral_comp_prod_swap`).

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017]
-/

public section

open CategoryTheory Set
open scoped Manifold ContDiff Topology Topology.Homotopy

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M]
  {p : ℕ}
/-- On a compact boundaryless manifold, the periods of a closed smooth real form on integral
singular homology `H_p(M; ℤ)` form a countable set. -/
theorem countable_range_closedFormHomologyPeriod (φ : closedForms I M p) :
    (Set.range (closedFormHomologyPeriod φ)).Countable := by
  have := FiniteCWType.of_isManifold (I := I) M
  have h := finite_singularHomology_of_finiteCWType (k := ℤ) M (ModuleCat.of ℤ ℤ) p
  rw [singularHomologyFunctor_obj_obj] at h
  -- `h` uses the `ℤ`-module structure of `ModuleCat ℤ`; the two `ℤ`-module structures agree.
  have : Module.Finite ℤ (((singularChains ℤ).obj (TopCat.of M)).homology p) := by
    convert h
  have := Countable.of_moduleFinite (R := ℤ)
    (M := ((singularChains ℤ).obj (TopCat.of M)).homology p)
  exact Set.countable_range _


/-- **The period of a closed two-form on the Hurewicz class of a sphere.** On a compact
boundaryless manifold, the period of a closed two-form `φ` on the Hurewicz class in `H₂(M; ℤ)` of
`a ∈ π₂(M, x)` is minus the integral `TauCeti.sphereIntegralHom` of `φ` over `a`. The sign comes
from the orientation of the square: the Hurewicz class of a sphere `v` is the class of the torus
`([t], [s]) ↦ v (s, t)`, with the coordinates of the square exchanged. -/
@[simp]
theorem closedFormHomologyPeriod_hurewiczIntHom (φ : closedForms I M 2) (x : M)
    (a : Additive (π_ 2 M x)) :
    closedFormHomologyPeriod φ (HomotopyGroup.hurewiczIntHom M x 1 a) =
      -sphereIntegralHom x (SmoothForm.isSmoothForm_of_leInfty φ.val 1)
        ((mem_closedForms I _).mp φ.property) a := by
  obtain ⟨a, rfl⟩ := Additive.ofMul.surjective a
  obtain ⟨v, hv, ha⟩ := exists_isSmoothSphere (I := I) a
  -- The double loop `β` of the square of `v`, and the loop `Λ` of free loops at the constant loop
  -- that it gives.
  set q := (GenLoop.genLoopLoopHomeomorph x 1).symm hv.genLoop
  set β : Ω (Ω M x) (Path.refl x) := genLoopEquivOfUnique (Fin 1) q
  set Λ : Ω^ (Fin 1) C(Circle, M) (ContinuousMap.const Circle x) :=
    GenLoop.map ⟨fun γ : Path x x ↦ γ.toCircle, Path.continuous_toCircle x⟩ (Path.toCircle_refl x) q
  have hβ (t : Fin 1 → unitInterval) : Λ t = (β (t 0)).toCircle := by
    have ht : (fun _ : Fin 1 ↦ t 0) = t := funext fun i ↦ by rw [Subsingleton.elim i 0]
    simp [Λ, β, GenLoop.genLoopEquivOfUnique_apply, ht]
  have hβv (s t : unitInterval) : β s t = v (s, t) := by
    simp [β, q, GenLoop.genLoopEquivOfUnique_apply, Fin.snoc]
  have hp : GenLoop.fromDoubleLoop β = hv.genLoop := GenLoop.ext _ _ fun z ↦ by
    rw [GenLoop.fromDoubleLoop_apply, hβv, IsSmoothSphere.genLoop_apply]
  -- The torus swept out by `Λ` has the Hurewicz class of `a`.
  have h := freeLoopTorusClassHom_eq_hurewiczIntHom β Λ hβ
  rw [HomotopyGroup.fundamentalGroupLoopSpaceMulEquiv_fromPath_mk, hp, ha] at h
  obtain ⟨ℓ, hℓ⟩ := GenLoop.exists_unitAddCircle_apply_eq Λ
  have hsw := rectangleIntegral_comp_prod_swap (φ.val.isSmoothForm.of_le (by simp))
    (hv.contMDiff.of_le (by simp)) (0, 0) (1, 1)
  rw [Prod.swap_prod_mk, Prod.swap_prod_mk] at hsw
  rw [← h, freeLoopTorusClassHom_ofMul_mk_eq_singularHomologyMap Λ ℓ hℓ, sphereIntegralHom_apply,
    toMul_ofMul, ← ha, sphereIntegral_mk (SmoothForm.isSmoothForm_of_leInfty φ.val 1)
      ((mem_closedForms I _).mp φ.property) hv, ← hsw]
  -- The swept torus is `([t], [s]) ↦ v (s, t)` on the unit square.
  refine (rectangleIntegral_eq_closedFormHomologyPeriod φ
    (hv.contMDiff.comp (contDiff_snd.prodMk contDiff_fst).contMDiff) _ fun t ht s hs ↦ ?_).symm
  lift t to unitInterval using ht
  lift s to unitInterval using hs
  rw [freeLoopTorusMap_apply, Function.comp_apply, hℓ s, ← homeomorphCircle_symm_unitToCircle t,
    Homeomorph.apply_symm_apply, hβ, Path.toCircle_unitToCircle, hβv]

end TauCeti

end
