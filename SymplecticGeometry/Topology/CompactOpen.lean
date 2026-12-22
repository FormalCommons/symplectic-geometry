/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.CompactOpen

/-!
# Transport of continuous maps along homeomorphisms

Mathlib's `Homeomorph.arrowCongr φ ψ : C(X, Y) ≃ₜ C(Z, T)`, for homeomorphisms `φ : X ≃ₜ Z` and
`ψ : Y ≃ₜ T`, sends `f` to `ψ ∘ f ∘ φ⁻¹`. This file states how it evaluates and what its inverse
is.

For instance, with `φ := AddCircle.homeomorphCircle one_ne_zero` and `ψ := Homeomorph.refl X`,
it moves a free loop on `AddCircle (1 : ℝ)` to one on `Circle`, and back by its inverse; Tau
Ceti's `Homeomorph.zerothHomotopyCongr` then moves their path components.

## Main results

* `Homeomorph.arrowCongr_apply`: `φ.arrowCongr ψ f z = ψ (f (φ.symm z))`.
* `Homeomorph.arrowCongr_symm`: the inverse of `φ.arrowCongr ψ` is `φ.symm.arrowCongr ψ.symm`.
-/

public section

variable {X Y Z T : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace T]

namespace Homeomorph

/-- The map `φ.arrowCongr ψ f` is `ψ ∘ f ∘ φ⁻¹`. -/
@[simp]
theorem arrowCongr_apply (φ : X ≃ₜ Z) (ψ : Y ≃ₜ T) (f : C(X, Y)) (z : Z) :
    φ.arrowCongr ψ f z = ψ (f (φ.symm z)) :=
  (rfl)

/-- The inverse of `φ.arrowCongr ψ` is `φ.symm.arrowCongr ψ.symm`. -/
@[simp]
theorem arrowCongr_symm (φ : X ≃ₜ Z) (ψ : Y ≃ₜ T) :
    (φ.arrowCongr ψ).symm = φ.symm.arrowCongr ψ.symm :=
  (rfl)

end Homeomorph

end
