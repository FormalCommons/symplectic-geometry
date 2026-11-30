/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Projectivization
public import Mathlib.Geometry.Manifold.Diffeomorph
public import SymplecticGeometry.Topology.ComplexProjectiveSpace.Homeomorph
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Basic
public import TauCeti.Geometry.Manifold.Instances.Projectivization
import SymplecticGeometry.Geometry.Manifold.ContMDiff.RestrictScalars

/-!
# The sphere-quotient model of `CPⁿ` and `ℙ ℂ (Fin (n + 1) → ℂ)` as manifolds

Tau Ceti's homeomorphism `TauCeti.ComplexProjectiveSpace.homeomorphProjectivization n` from the
circle quotient of the unit sphere to the space of complex lines in `ℂⁿ⁺¹` is a diffeomorphism
(Tau Ceti's `TauCeti.ComplexProjectiveSpace.diffeomorphProjectivization`, for the complex
models). This file gives it as an analytic diffeomorphism of the underlying real manifolds.
Both spaces are charted by their standard affine charts, and in these charts the homeomorphism and
its inverse are the identity
(`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization_eq_affineChart_symm_affineChart` and
`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization_symm_eq_affineParam_affineChart`, in
`SymplecticGeometry.Topology.ComplexProjectiveSpace.Homeomorph`), so both are holomorphic. The
diffeomorphism is equivariant for the unitary group `U(n + 1)`, as the homeomorphism is
(`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization_smul`).

## Main declarations

* `TauCeti.ComplexProjectiveSpace.realDiffeomorphProjectivization n`: the analytic diffeomorphism
  `ComplexProjectiveSpace n ≃ₘ^ω⟮𝓘(ℝ, Fin n → ℂ), 𝓘(ℝ, Fin n → ℂ)⟯ ℙ ℂ (Fin (n + 1) → ℂ)` of the
  underlying real manifolds, whose map is `homeomorphProjectivization n`.
* `TauCeti.ComplexProjectiveSpace.realDiffeomorphProjectivization_smul` and
  `TauCeti.ComplexProjectiveSpace.realDiffeomorphProjectivization_symm_smul`: the diffeomorphism and
  its inverse commute with the actions of `Matrix.unitaryGroup (Fin (n + 1)) ℂ`.

## References

* [P. Griffiths and J. Harris, *Principles of Algebraic Geometry*][GriffithsHarris1978], §0.2.
-/

public section

open Matrix Metric
open scoped ContDiff Manifold LinearAlgebra.Projectivization

namespace TauCeti.ComplexProjectiveSpace

variable (n : ℕ)

/-- The sphere-quotient model `CPⁿ` and the projectivization `ℙ ℂ (Fin (n + 1) → ℂ)` are
analytically diffeomorphic as real manifolds, by the map sending the class of a unit vector to the
line it spans. -/
noncomputable def realDiffeomorphProjectivization :
    ComplexProjectiveSpace n ≃ₘ^ω⟮𝓘(ℝ, Fin n → ℂ), 𝓘(ℝ, Fin n → ℂ)⟯ ℙ ℂ (Fin (n + 1) → ℂ) where
  toEquiv := (homeomorphProjectivization n).toEquiv
  contMDiff_toFun := (contMDiff_homeomorphProjectivization (n := n) ω).restrictScalars' ℝ
  contMDiff_invFun := (contMDiff_homeomorphProjectivization_symm (n := n) ω).restrictScalars' ℝ

/-- The map of the diffeomorphism `CPⁿ ≃ ℙ ℂ (Fin (n + 1) → ℂ)` is the homeomorphism
`homeomorphProjectivization n`. -/
@[simp]
theorem coe_realDiffeomorphProjectivization :
    ⇑(realDiffeomorphProjectivization n) = homeomorphProjectivization n :=
  (rfl)

/-- The inverse of the diffeomorphism `CPⁿ ≃ ℙ ℂ (Fin (n + 1) → ℂ)` is the inverse of the
homeomorphism `homeomorphProjectivization n`. -/
@[simp]
theorem coe_realDiffeomorphProjectivization_symm :
    ⇑(realDiffeomorphProjectivization n).symm = (homeomorphProjectivization n).symm :=
  (rfl)

/-- The homeomorphism underlying the diffeomorphism `CPⁿ ≃ ℙ ℂ (Fin (n + 1) → ℂ)` is
`homeomorphProjectivization n`. -/
@[simp]
theorem realDiffeomorphProjectivization_toHomeomorph :
    (realDiffeomorphProjectivization n).toHomeomorph = homeomorphProjectivization n :=
  (rfl)

/-- The diffeomorphism `CPⁿ ≃ ℙ ℂ (Fin (n + 1) → ℂ)` sends the class of a unit vector to the line
it spans. -/
theorem realDiffeomorphProjectivization_mk
    (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    realDiffeomorphProjectivization n (mk n x) =
      Projectivization.mk ℂ (WithLp.ofLp (x : EuclideanSpace ℂ (Fin (n + 1))))
        ((WithLp.ofLp_eq_zero _).not.2 (ne_zero_of_mem_sphere one_ne_zero x)) := by
  rw [coe_realDiffeomorphProjectivization, homeomorphProjectivization_mk]

/-- The inverse of the diffeomorphism `CPⁿ ≃ ℙ ℂ (Fin (n + 1) → ℂ)` sends the line spanned by a
unit vector to its class. -/
theorem realDiffeomorphProjectivization_symm_mk
    (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)
    (hx : WithLp.ofLp (x : EuclideanSpace ℂ (Fin (n + 1))) ≠ 0) :
    (realDiffeomorphProjectivization n).symm (Projectivization.mk ℂ (WithLp.ofLp
      (x : EuclideanSpace ℂ (Fin (n + 1)))) hx) = mk n x := by
  rw [coe_realDiffeomorphProjectivization_symm, homeomorphProjectivization_symm_mk]

/-- The diffeomorphism `CPⁿ ≃ ℙ ℂ (Fin (n + 1) → ℂ)` is equivariant for the unitary group. -/
theorem realDiffeomorphProjectivization_smul (A : unitaryGroup (Fin (n + 1)) ℂ)
    (p : ComplexProjectiveSpace n) :
    realDiffeomorphProjectivization n (A • p) = A • realDiffeomorphProjectivization n p := by
  rw [coe_realDiffeomorphProjectivization, homeomorphProjectivization_smul]

/-- The inverse of the diffeomorphism `CPⁿ ≃ ℙ ℂ (Fin (n + 1) → ℂ)` is equivariant for the
unitary group. -/
theorem realDiffeomorphProjectivization_symm_smul (A : unitaryGroup (Fin (n + 1)) ℂ)
    (x : ℙ ℂ (Fin (n + 1) → ℂ)) :
    (realDiffeomorphProjectivization n).symm (A • x) =
      A • (realDiffeomorphProjectivization n).symm x := by
  rw [coe_realDiffeomorphProjectivization_symm, homeomorphProjectivization_symm_smul]

end TauCeti.ComplexProjectiveSpace

end
