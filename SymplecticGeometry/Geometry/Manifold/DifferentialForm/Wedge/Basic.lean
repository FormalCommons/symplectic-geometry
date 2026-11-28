/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Basic

/-!
# Wedge products of rough forms and finite sums

Facts about the wedge product `TauCeti.RoughForm.wedge` of real rough forms that Tau Ceti does
not state. The wedge distributes over finite sums in each factor
(`TauCeti.RoughForm.sum_wedge`, `TauCeti.RoughForm.wedge_sum`), as `Finset.sum_mul` and
`Finset.mul_sum` say for multiplication; both follow from Tau Ceti's
`TauCeti.RoughForm.wedge_add_left` and `TauCeti.RoughForm.wedge_add_right`.

## Main results

* `TauCeti.RoughForm.sum_wedge`: `(∑ i ∈ s, φ i) ∧ ψ = ∑ i ∈ s, φ i ∧ ψ`.
* `TauCeti.RoughForm.wedge_sum`: `φ ∧ ∑ i ∈ s, ψ i = ∑ i ∈ s, φ ∧ ψ i`.
-/

public section

open scoped Manifold

namespace TauCeti.RoughForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} {k l : ℕ}
  {ι : Type*}

/-- The real wedge distributes over a finite sum in its first form. -/
@[simp]
theorem sum_wedge (s : Finset ι) (φ : ι → RoughForm I M ℝ k) (ψ : RoughForm I M ℝ l) :
    (∑ i ∈ s, φ i).wedge ψ = ∑ i ∈ s, (φ i).wedge ψ :=
  map_sum (AddMonoidHom.mk' (fun χ : RoughForm I M ℝ k ↦ χ.wedge ψ)
    fun χ χ' ↦ wedge_add_left χ χ' ψ) φ s

/-- The real wedge distributes over a finite sum in its second form. -/
@[simp]
theorem wedge_sum (s : Finset ι) (φ : RoughForm I M ℝ k) (ψ : ι → RoughForm I M ℝ l) :
    φ.wedge (∑ i ∈ s, ψ i) = ∑ i ∈ s, φ.wedge (ψ i) :=
  map_sum (AddMonoidHom.mk' (fun χ : RoughForm I M ℝ l ↦ φ.wedge χ)
    fun χ χ' ↦ wedge_add_right φ χ χ') ψ s

end TauCeti.RoughForm

end
