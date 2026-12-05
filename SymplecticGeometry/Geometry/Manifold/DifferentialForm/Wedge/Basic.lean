/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Basic

/-!
# Wedge products of rough forms: finite sums, pointwise values and pullbacks

Facts about the wedge product `TauCeti.RoughForm.wedge` of real rough forms that Tau Ceti does
not state. The wedge distributes over finite sums in each factor
(`TauCeti.RoughForm.sum_wedge`, `TauCeti.RoughForm.wedge_sum`), as `Finset.sum_mul` and
`Finset.mul_sum` say for multiplication; both follow from Tau Ceti's
`TauCeti.RoughForm.wedge_add_left` and `TauCeti.RoughForm.wedge_add_right`. The value of a
wedge at a point depends only on the values of its factors there
(`TauCeti.RoughForm.wedge_apply_congr`), by Tau Ceti's `TauCeti.RoughForm.wedgeWith_apply'`.

Pullback along a map `f` within a set `s` preserves the paired wedge
`TauCeti.RoughForm.wedgeWith μ` of fixed-coefficient rough forms
(`TauCeti.mpullbackWithin_wedgeWith`). Tau Ceti defines `TauCeti.mpullbackWithin` as the
bundle-valued pullback within a set, so this is Tau Ceti's
`TauCeti.bundleMpullbackWithin_roughFormWedgeWith` for fixed coefficients; as that definition
is not exposed, the proof reads both sides pointwise through `TauCeti.mpullbackWithin_apply` and
`TauCeti.bundleMpullbackWithin_apply`. The proof is that of Tau Ceti's
`TauCeti.mpullback_wedgeWith`, with the set `s` in place of the whole space.

## Main results

* `TauCeti.RoughForm.sum_wedge`: `(∑ i ∈ s, φ i) ∧ ψ = ∑ i ∈ s, φ i ∧ ψ`.
* `TauCeti.RoughForm.wedge_sum`: `φ ∧ ∑ i ∈ s, ψ i = ∑ i ∈ s, φ ∧ ψ i`.
* `TauCeti.RoughForm.wedge_apply_congr`: if `φ x = φ' x` and `ψ x = ψ' x`, then
  `(φ ∧ ψ) x = (φ' ∧ ψ') x`.
* `TauCeti.mpullbackWithin_wedgeWith`: `f^*(φ ∧_μ ψ) = f^*φ ∧_μ f^*ψ` for the pullback within
  a set.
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

/-- The value of the real wedge of two rough forms at a point depends only on the values of the
two forms at that point. -/
theorem wedge_apply_congr {φ φ' : RoughForm I M ℝ k} {ψ ψ' : RoughForm I M ℝ l} {x : M}
    (hφ : φ x = φ' x) (hψ : ψ x = ψ' x) : φ.wedge ψ x = φ'.wedge ψ' x := by
  rw [wedge_def, wedge_def, wedgeWith_apply', wedgeWith_apply', hφ, hψ]

end TauCeti.RoughForm

namespace TauCeti

variable {E H M E' H' M' F₁ F₂ F₃ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] [TopologicalSpace M']
  [ChartedSpace H' M'] {I' : ModelWithCorners ℝ E' H'} [SeminormedAddCommGroup F₁]
  [NormedSpace ℝ F₁] [SeminormedAddCommGroup F₂] [NormedSpace ℝ F₂] [SeminormedAddCommGroup F₃]
  [NormedSpace ℝ F₃] {k l : ℕ}

/-- Pullback along `f` within a set `s` preserves the paired wedge of fixed-coefficient rough
forms: `f^*(φ ∧_μ ψ) = f^*φ ∧_μ f^*ψ`. -/
theorem mpullbackWithin_wedgeWith (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (f : M' → M) (s : Set M')
    (φ : RoughForm I M F₁ k) (ψ : RoughForm I M F₂ l) :
    mpullbackWithin I' I f s (φ.wedgeWith μ ψ) =
      (mpullbackWithin I' I f s φ).wedgeWith μ (mpullbackWithin I' I f s ψ) := by
  -- `mpullbackWithin` is `bundleMpullbackWithin`, but Tau Ceti does not expose that definition,
  -- so the two pullbacks are compared pointwise, by their evaluation lemmas.
  ext x v
  have hφ : mpullbackWithin I' I f s φ x = bundleMpullbackWithin I' I f s φ x := by
    ext w
    simp only [mpullbackWithin_apply, bundleMpullbackWithin_apply]
  have hψ : mpullbackWithin I' I f s ψ x = bundleMpullbackWithin I' I f s ψ x := by
    ext w
    simp only [mpullbackWithin_apply, bundleMpullbackWithin_apply]
  rw [RoughForm.wedgeWith_apply', hφ, hψ]
  simpa only [RoughForm.wedgeWith_apply', mpullbackWithin_apply, bundleMpullbackWithin_apply]
    using congrArg (fun h ↦ h x v) (bundleMpullbackWithin_roughFormWedgeWith μ f s φ ψ)

end TauCeti

end
