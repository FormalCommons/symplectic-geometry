/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Square
import SymplecticGeometry.Geometry.Manifold.SmoothSingular.Period
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.FubiniStudySphere
import TauCeti.Geometry.Manifold.SmoothSingular.Sphere

/-!
# The sign of the square class of a sphere

Tau Ceti cuts the unit square along its diagonal into two affine triangles and so attaches to a
generalized loop `p : I² → X` at `x` an integral singular `2`-cycle, whose class is
`GenLoop.squareClass p ∈ H₂(X; ℤ)`. It shows that there is one integer `k` with
`squareClass p = k • p_*[I²]` for every `p` in every space
(`GenLoop.exists_forall_squareClass_eq_zsmul_hurewicz`), without computing `k`. This file shows
that `k = -1`:

* `GenLoop.squareClass_eq_neg_hurewicz`: the square class of `p` is minus its Hurewicz class.

The integer is found by evaluating periods of one closed two-form on both classes. For a closed
two-form `φ` on a compact manifold and a smooth sphere `v`, the period of `φ` on the square class
of `v` is the integral of `φ` over `v` on the unit square
(`TauCeti.IsSmoothSphere.smoothHomologyPeriodHom_smoothSingularHomologyIso_inv_squareClass`),
while its period on the Hurewicz class is minus that integral
(`TauCeti.closedFormHomologyPeriod_hurewiczIntHom`). So `k` times minus the integral is the
integral. On the Riemann sphere `OnePoint ℂ`, the Fubini–Study form has integral `1` over the
standard sphere (`OnePoint.sphereIntegral_fubiniStudyForm_riemannSphereSquare`), which forces
`k = -1`.

The sign depends on how `[I²]` is oriented. Both triangles of the square class are positively
oriented in the coordinate order `(z₀, z₁)` of the square, while `GenLoop.hurewicz` uses Tau
Ceti's generator `singularHomologyCubeBoundaryPairIso`, which orients the square with its two
coordinates exchanged; this exchange is the sign (see
`TauCeti.closedFormHomologyPeriod_hurewiczIntHom`).

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 4.2, for the Hurewicz map.
-/

public section

open TauCeti
open scoped Manifold OnePoint Topology Topology.Homotopy TauCeti.ComplexManifold

namespace GenLoop

/-- **The square class is minus the Hurewicz class.** For a generalized loop `p : I² → X` at `x`,
the class in `H₂(X; ℤ)` of the triangulated cycle of `p`, made of the affine triangles of the
unit square with vertices `(0, 0), (1, 0), (1, 1)` and `(0, 0), (1, 1), (0, 1)`, is minus the
Hurewicz class `p_*[I²]` of `[p] ∈ π₂(X, x)`. Here `[I²]` is the generator that
`GenLoop.hurewicz` uses, which orients the square with its two coordinates exchanged, the opposite
of the orientation of the two triangles (see `TauCeti.closedFormHomologyPeriod_hurewiczIntHom`). -/
theorem squareClass_eq_neg_hurewicz {X : Type} [TopologicalSpace X] {x : X}
    (p : Ω^ (Fin 2) X x) :
    squareClass p = -(hurewicz (ModuleCat.of ℤ ℤ) p).hom 1 := by
  obtain ⟨k, hk⟩ := exists_forall_squareClass_eq_zsmul_hurewicz
  suffices hk₁ : k = -1 by rw [hk, hk₁, neg_one_zsmul]
  -- The Fubini–Study form of the Riemann sphere, as a closed form, and a smooth sphere `v` in the
  -- class of the standard sphere, over which it has integral `1`.
  let φ : closedForms 𝓘(ℝ, ℂ) (OnePoint ℂ) 2 :=
    ⟨_, OnePoint.isSymplectic_fubiniStudyForm.isClosed.mem_closedForms⟩
  have hφ := SmoothForm.isSmoothForm_of_leInfty φ.val 1
  have hdφ := (mem_closedForms _ _).mp φ.property
  obtain ⟨v, hv, ha⟩ := exists_isSmoothSphere (I := 𝓘(ℝ, ℂ))
    (⟦riemannSphereSquare⟧ : π_ 2 (OnePoint ℂ) ∞)
  have h₁ :
      rectangleIntegral (φ.val : RoughForm 𝓘(ℝ, ℂ) (OnePoint ℂ) ℝ 2) v (0, 0) (1, 1) = 1 := by
    rw [← sphereIntegral_mk hφ hdφ hv, ha]
    -- `φ` is the Fubini–Study form by its definition above.
    exact OnePoint.sphereIntegral_fubiniStudyForm_riemannSphereSquare
  -- The period of `φ` is `1` on the square class of `v` and `-1` on its Hurewicz class.
  have hsq : closedFormHomologyPeriod φ (squareClass hv.genLoop) = 1 := by
    rw [closedFormHomologyPeriod_apply,
      hv.smoothHomologyPeriodHom_smoothSingularHomologyIso_inv_squareClass hφ hdφ, h₁]
  have hhur :
      closedFormHomologyPeriod φ ((hurewicz (ModuleCat.of ℤ ℤ) hv.genLoop).hom 1) = -1 := by
    rw [← HomotopyGroup.hurewiczIntHom_mk, closedFormHomologyPeriod_hurewiczIntHom,
      sphereIntegralHom_apply]
    -- `toMul (ofMul ⟦v⟧)` is `⟦v⟧`, in `π₂` spelled with `Fin (1 + 1)` rather than `Fin 2`, so
    -- `toMul_ofMul` does not rewrite it.
    exact congrArg Neg.neg ((sphereIntegral_mk hφ hdφ hv).trans h₁)
  have h : closedFormHomologyPeriod φ (squareClass hv.genLoop) =
      k • closedFormHomologyPeriod φ ((hurewicz (ModuleCat.of ℤ ℤ) hv.genLoop).hom 1) := by
    rw [hk]
    -- The two sides differ only in the spelling of `H₂`, as the homology of `singularChains ℤ` in
    -- degree `2` or as the singular homology functor in degree `1 + 1`, so `rw` does not apply.
    exact map_zsmul (closedFormHomologyPeriod φ) k _
  rw [hsq, hhur, zsmul_eq_mul] at h
  exact_mod_cast (by linarith : (k : ℝ) = -1)

end GenLoop

end
