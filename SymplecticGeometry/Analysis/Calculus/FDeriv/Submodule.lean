/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# The submodule of differentiable maps

The differentiable maps `E → F` form a submodule of the space of all maps,
`SymplecticGeometry.differentiableSubmodule 𝕜 E F`.
-/

public section

namespace SymplecticGeometry

variable (𝕜 E F : Type*) [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The differentiable maps `E → F`, as a submodule of all maps. -/
def differentiableSubmodule : Submodule 𝕜 (E → F) where
  carrier := {f | Differentiable 𝕜 f}
  add_mem' hf hg := hf.add hg
  zero_mem' := differentiable_const 0
  smul_mem' c _ hf := hf.const_smul c

variable {𝕜 E F}

@[simp]
theorem mem_differentiableSubmodule {f : E → F} :
    f ∈ differentiableSubmodule 𝕜 E F ↔ Differentiable 𝕜 f :=
  Iff.rfl

end SymplecticGeometry

end
