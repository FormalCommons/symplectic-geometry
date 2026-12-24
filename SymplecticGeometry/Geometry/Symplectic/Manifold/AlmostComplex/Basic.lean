/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic

/-!
# Basic facts on smooth almost complex structures

A smooth almost complex structure `J` on `M` (Tau Ceti's `TauCeti.SmoothAlmostComplexStructure`)
squares to `-1` at every point, as composition of endomorphisms of the tangent space. This file
states that identity as a product in the ring `T_x M →L[ℝ] T_x M`, the form in which algebraic
lemmas about elements `j` with `j * j = -1` apply to `J x`. It is the pointwise form of Tau Ceti's
`TauCeti.ContMDiffAlmostComplexStructure.toEndomorphism_mul_self`, with the same proof. The file
imports only Tau Ceti's definition of the structure, so that files which need nothing more than
this identity can use it.

## Main results

* `TauCeti.SmoothAlmostComplexStructure.toEndomorphism_mul_self`: `J x * J x = -1`.
-/

public section

namespace TauCeti.SmoothAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]

/-- The defining identity `J² = -1` of a smooth almost complex structure, as a product in the ring
of endomorphisms of the tangent space at `x`. -/
@[simp]
theorem toEndomorphism_mul_self (J : SmoothAlmostComplexStructure I M) (x : M) :
    J.toEndomorphism x * J.toEndomorphism x = -1 := by
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def]
  exact J.square_neg x

end TauCeti.SmoothAlmostComplexStructure

end
