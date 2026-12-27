/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Fields of functionals on a Hilbert space as fields of vectors in `Lᵖ`

On a Hilbert space `E`, the Fréchet–Riesz map `InnerProductSpace.toDual 𝕜 E` is a conjugate-linear
isometric equivalence of `E` with its dual. So a field `u : α → StrongDual 𝕜 E` of functionals lies
in `Lᵖ(μ)` exactly when the field of vectors that represent them does.

## Main results

* `MeasureTheory.memLp_toDual_symm_comp_iff`: `(toDual 𝕜 E).symm ∘ u` lies in `Lᵖ(μ)` exactly
  when `u` does.
-/

public section

namespace MeasureTheory

variable {α 𝕜 E : Type*} [MeasurableSpace α] {μ : Measure α} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- A field of continuous functionals on a Hilbert space lies in `Lᵖ` exactly when the field of
the vectors that represent them, by the Fréchet–Riesz theorem, does. -/
theorem memLp_toDual_symm_comp_iff {u : α → StrongDual 𝕜 E} {s : ENNReal} :
    MemLp (fun z ↦ (InnerProductSpace.toDual 𝕜 E).symm (u z)) s μ ↔ MemLp u s μ :=
  let e := (InnerProductSpace.toDual 𝕜 E).symm
  e.isometry.lipschitzWith.memLp_comp_iff_of_antilipschitz e.isometry.antilipschitzWith
    (map_zero e)

end MeasureTheory

end
