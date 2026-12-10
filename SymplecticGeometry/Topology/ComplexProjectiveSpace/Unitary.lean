/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.ComplexProjectiveSpace.Projectivization.Unitary
import SymplecticGeometry.LinearAlgebra.Projectivization.Action

/-!
# The unitary action and the projectivization model of `ℂPⁿ`

Tau Ceti's homeomorphism `TauCeti.ComplexProjectiveSpace.homeomorphProjectivization n` from its
sphere-quotient model `CPⁿ` to `ℙ ℂ (Fin (n + 1) → ℂ)` commutes with the unitary group, which acts
on `ℙ ℂ (Fin (n + 1) → ℂ)` through its image in `GL_{n+1}(ℂ)`
(`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization_symm_toGL_smul`). This file restates
that equivariance for Mathlib's action `U • [v] = [U v]` of the unitary matrices on the
projectivization, with which the library writes it.

## Main results

* `TauCeti.ComplexProjectiveSpace.homeomorphProjectivization_symm_smul`: the inverse
  `ℙ ℂ (Fin (n + 1) → ℂ) ≃ₜ CPⁿ` commutes with the action of each unitary matrix. It follows from
  Tau Ceti's lemma and `Matrix.UnitaryGroup.toGL_smul_projectivization`.

## References

* [P. Griffiths, J. Harris, *Principles of Algebraic Geometry*][GriffithsHarris1978], Chapter 0,
  §2.
-/

public section

open Matrix
open scoped LinearAlgebra.Projectivization

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ}

/-- The inverse of the identification `CPⁿ ≃ₜ ℙ ℂ (Fin (n + 1) → ℂ)` commutes with the action of
a unitary matrix `U`, acting on `ℙ ℂ (Fin (n + 1) → ℂ)` by `U • [v] = [U v]` and on `CPⁿ` as in
Tau Ceti. -/
theorem homeomorphProjectivization_symm_smul (U : unitaryGroup (Fin (n + 1)) ℂ)
    (x : ℙ ℂ (Fin (n + 1) → ℂ)) :
    (homeomorphProjectivization n).symm (U • x) = U • (homeomorphProjectivization n).symm x := by
  rw [← UnitaryGroup.toGL_smul_projectivization, homeomorphProjectivization_symm_toGL_smul]

end TauCeti.ComplexProjectiveSpace

end
