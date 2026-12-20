/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.ExtDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Poincare

/-!
# A primitive near a fixed point of a map that preserves a closed two-form

Let `σ` be a smooth two-form on `M`, closed near a point `p`, and `ψ : M → M` a smooth map that
fixes `p` and whose pullback `ψ^* σ` agrees with `σ` near `p`. Then near `p` there are a smooth
one-form `α` with `dα = σ` and a smooth function `f` with `df = ψ^* α - α`
(`TauCeti.exists_mextDeriv_eq_and_mextDeriv_ofFunction_eq_mpullback_sub`).

Both come from the Poincaré lemma `TauCeti.exists_mextDeriv_eq_nhds`, applied twice: first to
`σ`, and then to the one-form `ψ^* α - α`, which is closed near `p` because
`d(ψ^* α) = ψ^*(dα) = ψ^* σ = σ = dα` there.

Such pairs `(α, f)` compute the area of a map of a rectangle whose top edge is the image of its
bottom edge under `ψ` (`TauCeti.rectangleIntegral_eq_of_apply_one_eq` in
`SymplecticGeometry.Geometry.Manifold.DifferentialForm.Integration.TwistedRectangle`).

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], 2nd ed., Graduate Texts in Mathematics
  218, Springer, 2013, Theorem 17.14 (the Poincaré lemma).
-/

public section

open Filter
open scoped Manifold Topology ContDiff

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **A primitive near a fixed point of a map preserving a closed two-form.** Let `σ` be a
smooth two-form on a finite-dimensional Hausdorff manifold `M`, closed near `p`, and `ψ : M → M`
a smooth map with `ψ p = p` such that `ψ^* σ = σ` near `p`. Then there are a neighbourhood `U`
of `p`, a smooth one-form `α` on `M` and a smooth function `f : M → F` such that `dα = σ` and
`df = ψ^* α - α` on `U`. -/
theorem exists_mextDeriv_eq_and_mextDeriv_ofFunction_eq_mpullback_sub [FiniteDimensional ℝ E]
    [T2Space M] [IsManifold I ∞ M] {σ : RoughForm I M F 2} (hσ : IsSmoothForm I ∞ σ) {p : M}
    (hdσ : ∀ᶠ y in 𝓝 p, mextDeriv σ y = 0) {ψ : M → M} (hψ : ContMDiff I I ∞ ψ) (hp : ψ p = p)
    (hψσ : ∀ᶠ y in 𝓝 p, mpullback I I ψ σ y = σ y) :
    ∃ U ∈ 𝓝 p, ∃ α : RoughForm I M F 1, IsSmoothForm I ∞ α ∧ ∃ f : M → F,
      ContMDiff I 𝓘(ℝ, F) ∞ f ∧ (∀ y ∈ U, mextDeriv α y = σ y) ∧
      ∀ y ∈ U, mextDeriv (RoughForm.ofFunction I f) y = (mpullback I I ψ α - α) y := by
  obtain ⟨U₁, hU₁, α, hα, hdα⟩ := exists_mextDeriv_eq_nhds (k := 1) (r := ⊤) le_top hσ hdσ
  have hψα : IsSmoothForm I ∞ (mpullback I I ψ α) := hα.mpullback (hψ.of_le (by simp))
  have hβ : IsSmoothForm I ∞ (mpullback I I ψ α - α) := by
    rw [sub_eq_add_neg]
    exact hψα.add hα.neg
  -- Near `p`, both `y` and `ψ y` lie in `U₁`, where `dα = σ`.
  have hψU₁ : ∀ᶠ y in 𝓝 p, ψ y ∈ U₁ :=
    hψ.continuous.continuousAt.preimage_mem_nhds (hp.symm ▸ hU₁)
  have hclosed : ∀ᶠ y in 𝓝 p, mextDeriv (mpullback I I ψ α - α) y = 0 := by
    filter_upwards [hU₁, hψU₁, hψσ] with y hy hψy hψσy
    have hpull : mextDeriv (mpullback I I ψ α) y = σ y := by
      rw [← mpullback_mextDeriv_at ((hψ y).of_le (by simp)) ((hα.contMDiff (ψ y)).of_le
        (by simp)), ← hψσy, mpullback_apply_congr (hdα _ hψy)]
    rw [mextDeriv_sub ((hψα.contDiffWithinAt_inChartAt_self y).differentiableWithinAt
      (by simp)) ((hα.contDiffWithinAt_inChartAt_self y).differentiableWithinAt (by simp)),
      hpull, hdα y hy, sub_self]
  obtain ⟨U₂, hU₂, θ, hθ, hdθ⟩ := exists_mextDeriv_eq_nhds (k := 0) (r := ⊤) le_top hβ hclosed
  rw [RoughForm.eq_ofFunction θ] at hθ hdθ
  exact ⟨U₁ ∩ U₂, inter_mem hU₁ hU₂, α, hα, _, isSmoothForm_ofFunction_iff.mp hθ,
    fun y hy ↦ hdα y hy.1, fun y hy ↦ hdθ y hy.2⟩

end TauCeti

end
