/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# The dilations of the projective line as matrices

This file is a part of Tau Ceti's
`TauCeti/Geometry/Manifold/Instances/OnePoint/FixingSubgroup.lean`, copied from commit
`9417c6f053b8881b189573ee368b2d9a9610d05a`. It holds the dilation `z ↦ c * z` of the projective
line `OnePoint 𝕜`, for `c ≠ 0`, as the element `diag(c, 1)` of `GL (Fin 2) 𝕜`, with how it acts
on the points of `𝕜` and on `∞`.

Changes from Tau Ceti's file: `Diffeomorph.dilation`, `Diffeomorph.dilation_smul_coe` and
`Diffeomorph.dilation_smul_infty` are `private` there and public here, under the same names and
namespace. Only these three declarations are taken, so the module docstring is this one, the
imports are the two Mathlib modules that they use, and of the file's variables only those of `𝕜`
are kept.

## References

* Otto Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §2, for the Möbius transformations of the Riemann sphere.
-/

public section

open Set

namespace Diffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

section Dilation

variable [DecidableEq 𝕜]

/-- The dilation `z ↦ c * z` of the projective line, for `c ≠ 0`. -/
def dilation (c : ({0}ᶜ : Set 𝕜)) : GL (Fin 2) 𝕜 :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(c : 𝕜), 0; 0, 1]
    (by simpa using mem_compl_singleton_iff.mp c.property)

theorem dilation_smul_coe (c : ({0}ᶜ : Set 𝕜)) (z : 𝕜) :
    dilation c • (z : OnePoint 𝕜) = ((c * z : 𝕜) : OnePoint 𝕜) := by
  rw [OnePoint.smul_some_eq_ite]
  simp [dilation, Matrix.GeneralLinearGroup.mkOfDetNeZero]

theorem dilation_smul_infty (c : ({0}ᶜ : Set 𝕜)) :
    dilation c • (OnePoint.infty : OnePoint 𝕜) = OnePoint.infty :=
  OnePoint.smul_infty_eq_self_iff.mpr (by simp [dilation, Matrix.GeneralLinearGroup.mkOfDetNeZero])

end Dilation

end Diffeomorph

end
