/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# The submodule of continuous maps differentiable almost everywhere

For a measure `μ` on `E`, the continuous maps `E → F` that are differentiable at `μ`-almost every
point form a submodule of the space of all maps,
`SymplecticGeometry.continuousAEDifferentiableSubmodule 𝕜 μ F`. Continuous Sobolev maps of
class `W^{1,r}`, `r` larger than the dimension, are of this kind, while they need not be
differentiable at every point.
-/

public section

namespace SymplecticGeometry

variable (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [MeasurableSpace E] (μ : MeasureTheory.Measure E) (F : Type*)
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The continuous maps `E → F` that are differentiable at `μ`-almost every point, as a submodule
of all maps. -/
def continuousAEDifferentiableSubmodule : Submodule 𝕜 (E → F) where
  carrier := {f | Continuous f ∧ ∀ᵐ x ∂μ, DifferentiableAt 𝕜 f x}
  add_mem' hf hg :=
    ⟨hf.1.add hg.1, by filter_upwards [hf.2, hg.2] with x hfx hgx using hfx.add hgx⟩
  zero_mem' := ⟨continuous_const, .of_forall fun _ ↦ differentiableAt_const 0⟩
  smul_mem' c _ hf := ⟨hf.1.const_smul c, hf.2.mono fun _ hx ↦ hx.const_smul c⟩

variable {𝕜 μ F}

@[simp]
theorem mem_continuousAEDifferentiableSubmodule {f : E → F} :
    f ∈ continuousAEDifferentiableSubmodule 𝕜 μ F ↔
      Continuous f ∧ ∀ᵐ x ∂μ, DifferentiableAt 𝕜 f x :=
  Iff.rfl

end SymplecticGeometry

end
