/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Action
public import Mathlib.LinearAlgebra.UnitaryGroup
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

/-!
# Matrix groups acting on a projective space, and the projective line

Algebraic facts about projective spaces of coordinate vector spaces that complement Mathlib's
`Mathlib/LinearAlgebra/Projectivization/Action.lean` and
`Mathlib/LinearAlgebra/Projectivization/Cardinality.lean`.

## Main results

* `Matrix.SpecialLinearGroup.toGL_smul_projectivization`: `SL_n(K)` acts on `ℙ K (n → K)`
  through its image in `GL_n(K)`.
* `Matrix.UnitaryGroup.toGL_smul_projectivization`: a unitary group acts on `ℙ K (n → K)`
  through its image in `GL_n(K)`.
* `Matrix.UnitaryGroup.map_toLinearEquiv_projectivization`: the map of `ℙ K (n → K)` induced by
  a unitary matrix, seen as a linear equivalence, is the action of that matrix.
* `Projectivization.infinite_projectiveLine`: the projective line `ℙ K (Fin 2 → K)` over an
  infinite division ring is infinite.
-/

public section

open scoped LinearAlgebra.Projectivization

namespace Matrix.SpecialLinearGroup

/-- A special linear matrix acts on the projective space `ℙ K (n → K)` as its image in the general
linear group does. -/
@[simp]
theorem toGL_smul_projectivization {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (g : SpecialLinearGroup n K) (x : ℙ K (n → K)) : toGL g • x = g • x := by
  induction x using Projectivization.ind with
  | h v hv => simp [Projectivization.smul_mk, SpecialLinearGroup.smul_def, Units.smul_def]

end Matrix.SpecialLinearGroup

namespace Matrix.UnitaryGroup

/-- A unitary matrix acts on the projective space `ℙ K (n → K)` as its image in the general linear
group does. -/
@[simp]
theorem toGL_smul_projectivization {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    [StarRing K] (U : unitaryGroup n K) (x : ℙ K (n → K)) : toGL U • x = U • x := by
  induction x using Projectivization.ind with
  | h v hv =>
    simp only [Projectivization.smul_mk, toGL_smul, Submonoid.smul_def, smul_eq_mulVec]

/-- The map of the projective space `ℙ K (n → K)` induced by the linear equivalence of a unitary
matrix `U` is the action `x ↦ U • x` of `U`. -/
@[simp]
theorem map_toLinearEquiv_projectivization {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    [StarRing K] (U : unitaryGroup n K) (x : ℙ K (n → K)) :
    Projectivization.map (toLinearEquiv U : (n → K) →ₗ[K] (n → K)) (toLinearEquiv U).injective x =
      U • x := by
  induction x using Projectivization.ind with
  | h v hv =>
    simp [Projectivization.map_mk, Projectivization.smul_mk, toLinearEquiv, Submonoid.smul_def,
      smul_eq_mulVec]
    congr 1

end Matrix.UnitaryGroup

namespace Projectivization

/-- The projective line `ℙ K (Fin 2 → K)` over an infinite division ring `K` is infinite: the
affine coordinate `t ↦ [1 : t]` is injective. -/
instance infinite_projectiveLine {K : Type*} [DivisionRing K] [Infinite K] :
    Infinite (ℙ K (Fin 2 → K)) :=
  Infinite.of_injective (fun t : K ↦ mk K ![1, t] (by simp)) fun s t hst ↦ by
    obtain ⟨a, ha⟩ := (mk_eq_mk_iff' K _ _ _ _).1 hst
    have h0 := congrFun ha 0
    have h1 := congrFun ha 1
    simp at h0 h1
    simpa [h0] using h1.symm

end Projectivization

end
