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
`SymplecticGeometry.continuousAEDifferentiableSubmodule 𝕜 μ F`. Which maps lie in it depends on
`μ`. When `E` is a finite-dimensional real space and `μ` is absolutely continuous with respect to
Lebesgue measure, it contains the continuous maps of class `W^{1,r}` with `r` larger than the
dimension of `E`, by Calderón's theorem that such maps are differentiable almost everywhere, even
though they need not be differentiable at every point. For other measures it need not: for a
Dirac mass at `z₁`, a continuous `W^{1,r}` map that is not differentiable at `z₁` is not in it.

## References

* [L. C. Evans and R. F. Gariepy,
  *Measure theory and fine properties of functions*][EvansGariepy2015], §6.2, for the
  almost-everywhere differentiability of `W^{1,p}` maps with `p` larger than the dimension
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
