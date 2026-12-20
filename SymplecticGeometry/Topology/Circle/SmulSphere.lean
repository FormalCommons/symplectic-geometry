/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import TauCeti.Analysis.Normed.Group.BallSphere
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Orbit maps of the circle on unit spheres

The circle acts simply transitively on the unit sphere of a normed group that it identifies with
its own unit circle. `Circle.isHomeomorph_smul_sphere_of_injective` says that, when `Circle` acts
distributively, continuously and by isometries on a normed group `F`, and an injective,
norm-preserving map `F → ℂ` turns the action of `g` into multiplication by `g`, the orbit map
`g ↦ g • v` of every unit vector `v` is a homeomorphism from `Circle` onto the unit sphere of `F`,
for Tau Ceti's action by isometries `TauCeti.Sphere.instMulActionOfIsIsometricSMul`.

The case of `ℂ` lifted to any universe, with Mathlib's action `g • up w = up (g * w)`, is
`Circle.isHomeomorph_smul_sphere_ulift`: the unit circle of `ULift ℂ` is the model fibre of the
circle bundle of a line bundle associated with a principal `Circle`-bundle over a base in that
universe.
-/

public section

namespace Circle

/-- **The circle acts simply transitively on a unit sphere that it identifies with its own.**
Let `Circle` act distributively, continuously and by isometries on a normed group `F`, and let
`e : F → ℂ` be injective, preserve the norm and send the action of `g` to multiplication by `g`.
Then for every unit vector `v` of `F`, the orbit map `g ↦ g • v` is a homeomorphism from `Circle`
onto the unit sphere of `F`, for the action by isometries
`TauCeti.Sphere.instMulActionOfIsIsometricSMul`. -/
theorem isHomeomorph_smul_sphere_of_injective {F : Type*} [NormedAddGroup F]
    [DistribMulAction Circle F] [IsIsometricSMul Circle F] [ContinuousSMul Circle F]
    {e : F → ℂ} (he : Function.Injective e) (norm_e : ∀ x, ‖e x‖ = ‖x‖)
    (e_smul : ∀ (g : Circle) x, e (g • x) = g * e x) (v : Metric.sphere (0 : F) 1) :
    IsHomeomorph fun g : Circle ↦ g • v := by
  have hv : e v ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_e, norm_eq_of_mem_sphere]
    exact one_ne_zero
  have hsmul (g : Circle) : e ((g • v : Metric.sphere (0 : F) 1) : F) = g * e v := by
    rw [TauCeti.Sphere.coe_smul_of_isIsometricSMul, e_smul]
  refine isHomeomorph_iff_continuous_bijective.2 ⟨continuous_id.smul continuous_const,
    fun g h hgh ↦ Circle.ext (mul_right_cancel₀ hv ?_), fun w ↦ ?_⟩
  · rw [← hsmul, ← hsmul]
    exact congrArg (fun u : Metric.sphere (0 : F) 1 ↦ e u) hgh
  · have hw : ‖e w‖ = 1 := by rw [norm_e, norm_eq_of_mem_sphere]
    refine ⟨⟨e w / e v, mem_sphere_zero_iff_norm.2 ?_⟩, Subtype.ext (he ?_)⟩
    · rw [norm_div, hw, norm_e, norm_eq_of_mem_sphere, div_one]
    · exact (hsmul _).trans (div_mul_cancel₀ _ hv)

universe u

-- The action of `Circle` on the unit sphere of `ULift ℂ` is the one that Tau Ceti's
-- `TauCeti.AssociatedBundle.sphereBundleHomeomorph` uses: the action by isometries
-- `TauCeti.Sphere.instMulActionOfIsIsometricSMul` of `Circle.instDistribMulAction`. With
-- `TauCeti.Sphere.instSMulOfIsIsometricSMul`, `g • v` would elaborate to the action on the sphere
-- of the lift `ULift.smulZeroClass'` of the action on `ℂ`, which the elaborator does not unify
-- with it.
attribute [local instance high] TauCeti.Sphere.instMulActionOfIsIsometricSMul
attribute [-instance] TauCeti.Sphere.instSMulOfIsIsometricSMul

/-- **The circle acts simply transitively on the unit circle of `ℂ` lifted to any universe.** For
every unit vector `v` of `ULift ℂ`, the orbit map `g ↦ g • v` is a homeomorphism from `Circle`
onto the unit sphere. The action on the sphere is the one by isometries
`TauCeti.Sphere.instMulActionOfIsIsometricSMul`, of Mathlib's action `g • up w = up (g * w)`. -/
theorem isHomeomorph_smul_sphere_ulift (v : Metric.sphere (0 : ULift.{u} ℂ) 1) :
    IsHomeomorph fun g : Circle ↦ g • v :=
  isHomeomorph_smul_sphere_of_injective ULift.down_injective ULift.norm_down
    (fun g x ↦ by rw [Circle.smul_def, ULift.smul_down, smul_eq_mul]) v

end Circle

end
