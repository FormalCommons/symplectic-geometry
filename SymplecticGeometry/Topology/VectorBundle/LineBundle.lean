/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.VectorBundle.Basic

/-!
# Fibres of line bundles

Let `E → B` be a vector bundle over a nontrivially normed field `𝕜` whose model fibre `F` has
dimension one. Then every fibre `E x` has dimension one (`VectorBundle.finrank_eq_one`). The
coordinate along a nonzero vector of such a fibre, with inverse `c ↦ c • v`, is Tau Ceti's
`TauCeti.VectorBundle.lineCoord` (`TauCeti.VectorBundle.lineCoord_symm_apply`).

## Main results

* `VectorBundle.finrank_eq_one`: if the model fibre has dimension one, so does every fibre.
-/

public section

noncomputable section

open Bundle Module

namespace VectorBundle

variable {𝕜 B F : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : B → Type*}
  [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜 (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E]

variable (𝕜 F E) in
/-- If the model fibre `F` of a vector bundle `E` has dimension one, then so does every fibre
`E x`. -/
theorem finrank_eq_one (hF : finrank 𝕜 F = 1) (x : B) : finrank 𝕜 (E x) = 1 :=
  (continuousLinearEquivAt 𝕜 F E x).toLinearEquiv.finrank_eq.trans hF

end VectorBundle
