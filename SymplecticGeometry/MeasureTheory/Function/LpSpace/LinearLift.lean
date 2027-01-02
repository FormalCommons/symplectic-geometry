/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# A linear choice of representatives of the elements of `Lᵖ`

The coercion of `Lp E p μ` to functions is additive and homogeneous only almost everywhere
(`MeasureTheory.Lp.coeFn_add`, `MeasureTheory.Lp.coeFn_smul`). Over a field `𝕜`, a choice of a
basis of `Lp E p μ` gives a map to functions that is linear on the nose and sends each `u` to a
representative of `u`: it sends each vector of the basis to its coercion, and the set of `u`
whose image represents `u` is closed under the operations of a submodule.

This is for constructions that take a function where the space has a class, and that must be
linear, such as maps into a submodule of functions defined by a finite seminorm.

## Main definitions

* `MeasureTheory.Lp.linearLift`: a linear map `Lp E p μ →ₗ[𝕜] α → E` whose value at each `u` is
  almost everywhere equal to `u`.

## Main results

* `MeasureTheory.Lp.exists_linearMap_ae_eq`: such a linear map exists.
* `MeasureTheory.Lp.linearLift_ae_eq`: the value of `MeasureTheory.Lp.linearLift` at `u` is almost
  everywhere equal to `u`.
-/

public section

open scoped ENNReal

namespace MeasureTheory

namespace Lp

variable {α 𝕜 E : Type*} {m : MeasurableSpace α} {p : ℝ≥0∞} {μ : Measure α}
  [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

variable (𝕜 E p μ) in
/-- **The elements of `Lᵖ` have a linear choice of representatives**: over a field `𝕜`, there is
a linear map from `Lp E p μ` to the functions `α → E` whose value at each `u` is almost everywhere
equal to `u`. -/
theorem exists_linearMap_ae_eq :
    ∃ L : Lp E p μ →ₗ[𝕜] α → E, ∀ u, L u =ᵐ[μ] u := by
  classical
  let b := Module.Basis.ofVectorSpace 𝕜 (Lp E p μ)
  refine ⟨b.constr 𝕜 fun i ↦ ((b i : Lp E p μ) : α → E), fun u ↦ ?_⟩
  have hu : u ∈ Submodule.span 𝕜 (Set.range b) := b.span_eq ▸ Submodule.mem_top
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i, rfl⟩ := hv
    rw [b.constr_basis]
  | zero => simpa using (coeFn_zero E p μ).symm
  | add v w _ _ hv hw =>
    rw [map_add]
    exact (hv.add hw).trans (coeFn_add v w).symm
  | smul c v _ hv =>
    rw [map_smul]
    exact (hv.const_smul c).trans (coeFn_smul c v).symm

variable (𝕜) in
/-- **A linear choice of representatives of the elements of `Lᵖ`**: a linear map from
`Lp E p μ` to the functions `α → E` whose value at each `u` is almost everywhere equal to `u`
(`MeasureTheory.Lp.linearLift_ae_eq`). It is chosen, through a basis of `Lp E p μ` over `𝕜`. -/
noncomputable def linearLift : Lp E p μ →ₗ[𝕜] α → E :=
  Classical.choose (exists_linearMap_ae_eq 𝕜 E p μ)

variable (𝕜) in
/-- The value of `MeasureTheory.Lp.linearLift` at `u` is almost everywhere equal to `u`. -/
theorem linearLift_ae_eq (u : Lp E p μ) : linearLift 𝕜 u =ᵐ[μ] u :=
  Classical.choose_spec (exists_linearMap_ae_eq 𝕜 E p μ) u

variable (𝕜) in
/-- The value of `MeasureTheory.Lp.linearLift` at `u` is almost everywhere strongly measurable. -/
theorem aestronglyMeasurable_linearLift (u : Lp E p μ) :
    AEStronglyMeasurable (linearLift 𝕜 u) μ :=
  (Lp.aestronglyMeasurable u).congr (linearLift_ae_eq 𝕜 u).symm

variable (𝕜) in
/-- The `Lᵖ` seminorm of the value of `MeasureTheory.Lp.linearLift` at `u` is that of `u`. -/
theorem eLpNorm_linearLift (u : Lp E p μ) : eLpNorm (linearLift 𝕜 u) p μ = eLpNorm u p μ :=
  eLpNorm_congr_ae (linearLift_ae_eq 𝕜 u)

end Lp

end MeasureTheory

end
