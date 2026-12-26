/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.FixedPoint
import TauCeti.Geometry.Manifold.Diffeomorph.Basic

/-!
# Nondegenerate fixed points of the inverse of a diffeomorphism

A fixed point `x` of a diffeomorphism `Φ` of nonzero regularity is a nondegenerate fixed point of
`Φ⁻¹` exactly when it is one of `Φ` (`Diffeomorph.isNondegenerateFixedPt_symm_iff`), in the sense
of Tau Ceti's `TauCeti.IsNondegenerateFixedPt`. At `x` the differentials of `Φ` and `Φ⁻¹` are
inverse to each other (Tau Ceti's `Diffeomorph.mfderiv_apply_mfderiv_symm_apply`), so a vector
fixed by one is fixed by the other: with `A = dΦ_x`, `1 - A⁻¹ = -A⁻¹ (1 - A)`.
-/

public section

open Function
open scoped Manifold ContDiff

namespace Diffeomorph

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M]
  [ChartedSpace H M] {n : ℕ∞ω} {x : M}

/-- **Nondegeneracy of a fixed point is the same for a diffeomorphism and its inverse.** For a
diffeomorphism `Φ` of `M` of nonzero regularity, `x` is a nondegenerate fixed point of `Φ⁻¹`
exactly when it is a nondegenerate fixed point of `Φ`. -/
theorem isNondegenerateFixedPt_symm_iff (Φ : M ≃ₘ^n⟮I, I⟯ M) (hn : n ≠ 0) :
    TauCeti.IsNondegenerateFixedPt I Φ.symm x ↔ TauCeti.IsNondegenerateFixedPt I Φ x := by
  suffices h : ∀ Ψ : M ≃ₘ^n⟮I, I⟯ M,
      TauCeti.IsNondegenerateFixedPt I Ψ x → TauCeti.IsNondegenerateFixedPt I Ψ.symm x from
    ⟨fun hs ↦ by simpa only [symm_symm] using h Φ.symm hs, h Φ⟩
  intro Ψ hΨ
  have hx : Ψ x = x := hΨ.isFixedPt.eq
  have hsx : Ψ.symm x = x := by
    nth_rw 1 [← hx]
    exact Ψ.symm_apply_apply x
  refine TauCeti.isNondegenerateFixedPt_iff.2
    ⟨hsx, Ψ.symm.mdifferentiable hn x, fun v hv ↦ hΨ.eq_zero_of_mfderiv_apply_eq ?_⟩
  -- `dΨ_x (dΨ⁻¹_x v) = v`, and `dΨ⁻¹_x v = v`.
  have hs : (mfderiv I I Ψ.symm (Ψ x) : E →L[𝕜] E) = mfderiv I I Ψ.symm x := by rw [hx]
  have hr := Ψ.mfderiv_apply_mfderiv_symm_apply hn x v
  rw [hs] at hr
  -- `hv` and `hr` read the differentials in the tangent spaces at `x`, `Ψ x` and `Ψ.symm x`, all
  -- of which are the model space `E`, so they compose as stated.
  exact (congrArg (mfderiv I I Ψ x) hv).symm.trans hr

end Diffeomorph

end
