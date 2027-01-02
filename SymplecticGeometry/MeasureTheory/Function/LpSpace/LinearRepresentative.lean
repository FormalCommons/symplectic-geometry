/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# A linear choice of representatives of `Lᵖ` classes

The coercion of `MeasureTheory.Lp E p μ` to functions picks a representative of each class, but
this choice is additive and homogeneous only almost everywhere. Over a field `𝕜`, a linear choice
exists: send the vectors of a basis of `Lp E p μ` to their representatives and extend linearly.
This is what is needed to build maps into a space of plain functions, such as a submodule of
functions cut out by a seminorm, that are linear on the nose.

## Main declarations

* `MeasureTheory.Lp.linearRepr`: a `𝕜`-linear map from `Lp E p μ` to functions `α → E`;
* `MeasureTheory.Lp.linearRepr_ae_eq`: its value at each `f` agrees with `f` almost everywhere.
-/

public section

open scoped ENNReal

namespace MeasureTheory

namespace Lp

variable {α 𝕜 E : Type*} [MeasurableSpace α] {p : ℝ≥0∞} {μ : Measure α} [NormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

variable (𝕜) in
/-- **A linear choice of representatives of `Lᵖ` classes.** A `𝕜`-linear map from `Lp E p μ` to
functions `α → E` whose value at each class `f` agrees with `f` almost everywhere
(`MeasureTheory.Lp.linearRepr_ae_eq`). It sends the vectors of a basis of `Lp E p μ` over `𝕜` to
their representatives, and extends linearly. -/
noncomputable def linearRepr : Lp E p μ →ₗ[𝕜] α → E :=
  (Module.Basis.ofVectorSpace 𝕜 (Lp E p μ)).constr 𝕜 fun j ↦
    ⇑(Module.Basis.ofVectorSpace 𝕜 (Lp E p μ) j)

variable (𝕜) in
theorem linearRepr_def :
    linearRepr 𝕜 = (Module.Basis.ofVectorSpace 𝕜 (Lp E p μ)).constr 𝕜 fun j ↦
      ⇑(Module.Basis.ofVectorSpace 𝕜 (Lp E p μ) j) :=
  (rfl)

variable (𝕜) in
/-- The linear representative `linearRepr 𝕜 f` of an `Lᵖ` class `f` agrees with `f` almost
everywhere. -/
theorem linearRepr_ae_eq (f : Lp E p μ) : linearRepr 𝕜 f =ᵐ[μ] f := by
  set b := Module.Basis.ofVectorSpace 𝕜 (Lp E p μ)
  have hf : f ∈ Submodule.span 𝕜 (Set.range b) := by
    rw [b.span_eq]
    exact Submodule.mem_top
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨j, rfl⟩ := hg
    rw [linearRepr_def, b.constr_basis]
  | zero => rw [map_zero]; exact (coeFn_zero E p μ).symm
  | add g h _ _ hg hh => rw [map_add]; exact (hg.add hh).trans (coeFn_add g h).symm
  | smul c g _ hg => rw [map_smul]; exact (hg.const_smul c).trans (coeFn_smul c g).symm

end Lp

end MeasureTheory

end
