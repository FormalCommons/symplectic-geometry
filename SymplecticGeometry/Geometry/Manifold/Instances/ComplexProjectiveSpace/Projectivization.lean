/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Projectivization
public import SymplecticGeometry.Topology.ComplexProjectiveSpace.Homeomorph
import TauCeti.Geometry.Manifold.Diffeomorph.RestrictScalars

/-!
# The sphere-quotient model of `CPⁿ` and `ℙ ℂ (Fin (n + 1) → ℂ)` as real manifolds

Tau Ceti's homeomorphism `TauCeti.ComplexProjectiveSpace.homeomorphProjectivization n`, from the
circle quotient of the unit sphere to the space of complex lines in `ℂⁿ⁺¹`, is a biholomorphism
`TauCeti.ComplexProjectiveSpace.diffeomorphProjectivization n r` for the complex models
`𝓘(ℂ, Fin n → ℂ)`. Its restriction of scalars `Diffeomorph.restrictScalars ℝ` is a
diffeomorphism for the models `𝓘(ℂ, Fin n → ℂ).restrictScalars ℝ`. These equal
`𝓘(ℝ, Fin n → ℂ)` (`modelWithCornersSelf_restrictScalars`), but not by unfolding in other
modules, since Tau Ceti does not expose the body of `ModelWithCorners.restrictScalars`. The
library's real manifolds, their forms and their tangent maps use `𝓘(ℝ, Fin n → ℂ)`, so this file
bundles Tau Ceti's biholomorphism as an analytic diffeomorphism for those models, from Tau Ceti's
`Diffeomorph.contMDiff_modelWithCornersSelf_restrictScalars`. The diffeomorphism is equivariant for
the unitary group `U(n + 1)`, as the homeomorphism is
(`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization_smul`).

## Main declarations

* `TauCeti.ComplexProjectiveSpace.realDiffeomorphProjectivization n`: the analytic diffeomorphism
  `ComplexProjectiveSpace n ≃ₘ^ω⟮𝓘(ℝ, Fin n → ℂ), 𝓘(ℝ, Fin n → ℂ)⟯ ℙ ℂ (Fin (n + 1) → ℂ)` of the
  underlying real manifolds, with the equivalence of `diffeomorphProjectivization n ω`, whose map
  is `homeomorphProjectivization n`.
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
line it spans: Tau Ceti's biholomorphism `diffeomorphProjectivization n ω`, for the real models
`𝓘(ℝ, Fin n → ℂ)`. -/
noncomputable def realDiffeomorphProjectivization :
    ComplexProjectiveSpace n ≃ₘ^ω⟮𝓘(ℝ, Fin n → ℂ), 𝓘(ℝ, Fin n → ℂ)⟯ ℙ ℂ (Fin (n + 1) → ℂ) where
  toEquiv := (diffeomorphProjectivization n ω).toEquiv
  contMDiff_toFun :=
    Diffeomorph.contMDiff_modelWithCornersSelf_restrictScalars ℝ (diffeomorphProjectivization n ω)
  contMDiff_invFun :=
    Diffeomorph.contMDiff_modelWithCornersSelf_restrictScalars ℝ
      (diffeomorphProjectivization n ω).symm

/-- The map of the diffeomorphism `CPⁿ ≃ ℙ ℂ (Fin (n + 1) → ℂ)` is the homeomorphism
`homeomorphProjectivization n`. -/
@[simp]
theorem coe_realDiffeomorphProjectivization :
    ⇑(realDiffeomorphProjectivization n) = homeomorphProjectivization n :=
  coe_diffeomorphProjectivization ω

/-- The inverse of the diffeomorphism `CPⁿ ≃ ℙ ℂ (Fin (n + 1) → ℂ)` is the inverse of the
homeomorphism `homeomorphProjectivization n`. -/
@[simp]
theorem coe_realDiffeomorphProjectivization_symm :
    ⇑(realDiffeomorphProjectivization n).symm = (homeomorphProjectivization n).symm :=
  coe_diffeomorphProjectivization_symm ω

/-- The homeomorphism underlying the diffeomorphism `CPⁿ ≃ ℙ ℂ (Fin (n + 1) → ℂ)` is
`homeomorphProjectivization n`. -/
@[simp]
theorem realDiffeomorphProjectivization_toHomeomorph :
    (realDiffeomorphProjectivization n).toHomeomorph = homeomorphProjectivization n :=
  toHomeomorph_diffeomorphProjectivization ω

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
