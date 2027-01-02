/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Differentials of maps into a finite product of normed spaces

For a map `G : M → ι → F` into the normed space `ι → F`, with `ι` finite and the self model on
the target, `MDifferentiableAt.mfderiv_apply_pi_apply` says that the `i`-th component of the
differential of `G` is the differential of the component `fun y ↦ G y i`. It is the chain rule
for `G` followed by the projection `ContinuousLinearMap.proj i`.

Mathlib has the differentiability statements `mdifferentiableAt_pi_space` and
`mdifferentiableOn_pi_space_iff`; Tau Ceti's `TauCeti.mfderiv_pi` computes the differential for
the product model `ModelWithCorners.pi` rather than the self model of `ι → F`.
-/

public section

open scoped Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {ι : Type*} [Fintype ι]
  {G : M → ι → F} {x : M}

/-- The `i`-th component of the differential of a map `G : M → ι → F`, differentiable at `x`, is
the differential at `x` of its `i`-th component `fun y ↦ G y i`. -/
theorem MDifferentiableAt.mfderiv_apply_pi_apply (hG : MDifferentiableAt I 𝓘(𝕜, ι → F) G x)
    (v : TangentSpace I x) (i : ι) :
    (mfderiv I 𝓘(𝕜, ι → F) G x v : ι → F) i = mfderiv I 𝓘(𝕜, F) (fun y ↦ G y i) x v := by
  have hi : (fun y ↦ G y i) = ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : ι ↦ F) i ∘ G := rfl
  rw [hi, mfderiv_comp x (ContinuousLinearMap.proj i).mdifferentiableAt hG,
    ContinuousLinearMap.mfderiv_eq]
  -- `proj_apply` does not rewrite here: the vector lies in a tangent space of `ι → F`, and
  -- `TangentSpace 𝓘(𝕜, ι → F) _` is `ι → F` only up to unfolding.
  exact (ContinuousLinearMap.proj_apply (R := 𝕜) i _).symm

end
