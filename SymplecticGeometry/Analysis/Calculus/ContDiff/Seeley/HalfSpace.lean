/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import TauCeti.Analysis.Sobolev.Trace.Reflection.Seeley

/-!
# Local extension of `Cⁿ` maps from a half-space `{0 ≤ ℓ}`

Let `ℓ` be a nonzero continuous linear functional on a finite-dimensional real space `E`. A map
that is `Cⁿ` on the closed half-space `{y | 0 ≤ ℓ y}` near a point agrees there, near that point,
with a map that is `Cⁿ` on all of `E`. This is Tau Ceti's
`TauCeti.HalfSpaceExtension.exists_contDiff_eqOn_upperHalfSpace`, for the half-space
`ℝ≥0 × E'`, carried to `{0 ≤ ℓ}` by the linear equivalence
`ContinuousLinearEquiv.equivOfRightInverse`, `y ↦ (ℓ y, y - ℓ y • v)` with `ℓ v = 1`, from `E` to
`ℝ × ker ℓ`.

## Main results

* `ContDiffOn.exists_contDiff_eqOn_halfSpace`: the local extension above.

## References

* R. T. Seeley, *Extension of $C^\infty$ functions defined in a half space*,
  Proc. Amer. Math. Soc. 15 (1964), 625–626.
-/

public section

open Set Topology

namespace ContDiffOn

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Local extension from a half-space.** Let `ℓ` be a nonzero continuous linear functional on a
finite-dimensional real space `E`. A map that is `Cⁿ` on the part of a neighbourhood `s` of `a` in
the half-space `{0 ≤ ℓ}` agrees, on the half-space near `a`, with a map `Cⁿ` on all of `E`: there
are an open `V ⊆ s` containing `a` and a `Cⁿ` map `f₁ : E → F` equal to `f` on `V ∩ {0 ≤ ℓ}`. -/
theorem exists_contDiff_eqOn_halfSpace {n : ℕ∞} {f : E → F} {ℓ : E →L[ℝ] ℝ} {a : E} {s : Set E}
    (hf : ContDiffOn ℝ n f (s ∩ {y | 0 ≤ ℓ y})) (hs : s ∈ 𝓝 a) (hℓ : ℓ ≠ 0) :
    ∃ f₁ : E → F, ∃ V : Set E, IsOpen V ∧ a ∈ V ∧ V ⊆ s ∧ ContDiff ℝ n f₁ ∧
      EqOn f₁ f (V ∩ {y | 0 ≤ ℓ y}) := by
  obtain ⟨v, hv⟩ := LinearMap.surjective (f := (ℓ : E →ₗ[ℝ] ℝ)) (by exact_mod_cast hℓ) 1
  -- `L y = (ℓ y, y - ℓ y • v)` identifies `{0 ≤ ℓ}` with Tau Ceti's `upperHalfSpace (ker ℓ)`
  let L := ContinuousLinearEquiv.equivOfRightInverse ℓ ((1 : ℝ →L[ℝ] ℝ).smulRight v)
    (fun t ↦ by simp [show ℓ v = 1 from hv])
  have hL (y : E) : (L y).1 = ℓ y := ContinuousLinearEquiv.fst_equivOfRightInverse _ _ _ y
  have hf₀ : ContDiffOn ℝ n (f ∘ L.symm)
      (L.symm ⁻¹' s ∩ TauCeti.HalfSpaceExtension.upperHalfSpace _) :=
    hf.comp L.symm.contDiff.contDiffOn fun z hz ↦
      ⟨hz.1, by simpa [← hL] using TauCeti.HalfSpaceExtension.mem_upperHalfSpace.mp hz.2⟩
  have hs₀ : L.symm ⁻¹' s ∈ 𝓝 (L a) :=
    L.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hs)
  obtain ⟨f₀, r, hr, hrs, hf₀c, heq⟩ :=
    TauCeti.HalfSpaceExtension.exists_contDiff_eqOn_upperHalfSpace hf₀ hs₀
  refine ⟨f₀ ∘ L, L ⁻¹' Metric.ball (L a) r, Metric.isOpen_ball.preimage L.continuous,
    by simpa using hr, fun y hy ↦ by simpa using hrs hy, hf₀c.comp L.contDiff, fun y hy ↦ ?_⟩
  have := heq ⟨hy.1, TauCeti.HalfSpaceExtension.mem_upperHalfSpace.mpr (by rw [hL]; exact hy.2)⟩
  simpa using this

end ContDiffOn

end
