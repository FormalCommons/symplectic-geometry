/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.Monoid
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra

/-!
# Homomorphisms into the units of a complete normed algebra

For a `C^n` monoid homomorphism `ρ` from a manifold `G` into the units `Rˣ` of a complete normed
algebra `R`, this file states the smoothness of the composite `g ↦ (ρ g : R)` with the inclusion
`Units.val`.

## Main results

* `ContMDiffMonoidMorphism.contMDiff_val`, `ContMDiffMonoidMorphism.mdifferentiableAt_val`: for
  a `C^n` homomorphism `ρ` into `Rˣ`, over any nontrivially normed field, the map
  `g ↦ (ρ g : R)` is `C^n`, and differentiable at every point when `n ≠ 0`.

Both are compositions with Mathlib's `Units.contMDiff_val`.
-/

public section

open scoped Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Monoid G]
  {R : Type*} [NormedRing R] [NormedAlgebra 𝕜 R] [CompleteSpace R] {n : ℕ∞ω}

/-- For a `C^n` homomorphism `ρ : G → Rˣ`, the map `g ↦ (ρ g : R)` is `C^n`. -/
theorem ContMDiffMonoidMorphism.contMDiff_val (ρ : ContMDiffMonoidMorphism I 𝓘(𝕜, R) n G Rˣ) :
    ContMDiff I 𝓘(𝕜, R) n (fun g ↦ (ρ g : R)) :=
  Units.contMDiff_val.comp ρ.contMDiff_toFun

/-- For a `C^n` homomorphism `ρ : G → Rˣ` with `n ≠ 0`, the map `g ↦ (ρ g : R)` is
differentiable at every point. -/
theorem ContMDiffMonoidMorphism.mdifferentiableAt_val
    (ρ : ContMDiffMonoidMorphism I 𝓘(𝕜, R) n G Rˣ) (hn : n ≠ 0) {g : G} :
    MDifferentiableAt I 𝓘(𝕜, R) (fun g ↦ (ρ g : R)) g :=
  ρ.contMDiff_val.mdifferentiableAt hn

end
